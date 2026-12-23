/-
Chord diagrams on strands put on top of each other.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSplit
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet

/-!
# Stacked chord diagrams on strands

A chord diagram with `d` chords on `m` strands is given by the lists of the feet of its chords
along the strands. If on every strand the feet of the first `k` chords are met before those of
the others, the diagram is the product of two diagrams, with `k` and with `d - k` chords.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.stackFeet`: the lists of the feet of a product.
* `FurtherTheory.StringLinkIntegral.deframed_stackFeet`: the deframing of a product of chord
  diagrams is the product of their deframings.
* `FurtherTheory.StringLinkIntegral.exists_eq_stackFeet`: the diagrams that are products.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Kontsevich Kontsevich.stringLinkIntegral Kontsevich.Invariance

variable {m d : ℕ} {k : Fin (d + 1)}

/-- The feet of the first `k` of `d` chords and those of the other chords are the feet of the `d`
chords. -/
def footEquiv (d : ℕ) (k : Fin (d + 1)) :
    (Fin k × Bool) ⊕ (Fin (d - k) × Bool) ≃ Fin d × Bool :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((cutEquiv d k).prodCongr (Equiv.refl Bool))

theorem footEquiv_inl (f : Fin k × Bool) :
    footEquiv d k (Sum.inl f) = (cutEquiv d k (Sum.inl f.1), f.2) :=
  rfl

theorem footEquiv_inr (f : Fin (d - k) × Bool) :
    footEquiv d k (Sum.inr f) = (cutEquiv d k (Sum.inr f.1), f.2) :=
  rfl

/-- The lists of the feet of the diagram that consists of a diagram with `k` chords, with the feet
`U`, on top of a diagram with `d - k` chords, with the feet `V`: along every strand the feet of the
first diagram are followed by those of the second. -/
def stackFeet (U : Fin m → List (Fin k × Bool)) (V : Fin m → List (Fin (d - k) × Bool)) :
    Fin m → List (Fin d × Bool) :=
  fun i => ((U i).map Sum.inl ++ (V i).map Sum.inr).map (footEquiv d k)

variable {U : Fin m → List (Fin k × Bool)} {V : Fin m → List (Fin (d - k) × Bool)}

theorem footEquiv_mem_stackFeet {i : Fin m} {x : (Fin k × Bool) ⊕ (Fin (d - k) × Bool)} :
    footEquiv d k x ∈ stackFeet U V i ↔ Sum.elim (· ∈ U i) (· ∈ V i) x := by
  rw [stackFeet, List.mem_map_of_injective (footEquiv d k).injective, List.mem_append]
  cases x <;> simp

/-- The lists of the feet of two chord diagrams give those of their product. -/
theorem isFeetCode_stackFeet (hU : IsFeetCode U) (hV : IsFeetCode V) :
    IsFeetCode (stackFeet U V) := by
  refine ⟨fun i => ?_, fun i i' hi f hf hf' => ?_, fun f => ?_⟩
  · refine List.Nodup.map (footEquiv d k).injective (List.Nodup.append
      ((hU.1 i).map Sum.inl_injective) ((hV.1 i).map Sum.inr_injective) ?_)
    intro x hx hx'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, -, h⟩ := List.mem_map.1 hx'
    exact Sum.inr_ne_inl h
  · obtain ⟨x, rfl⟩ := (footEquiv d k).surjective f
    rw [footEquiv_mem_stackFeet] at hf hf'
    cases x with
    | inl f => exact hU.2.1 i i' hi hf hf'
    | inr f => exact hV.2.1 i i' hi hf hf'
  · obtain ⟨x, rfl⟩ := (footEquiv d k).surjective f
    simp only [footEquiv_mem_stackFeet]
    cases x with
    | inl f => exact hU.2.2 f
    | inr f => exact hV.2.2 f

/-- The lists of the feet of a product determine those of its factors. -/
theorem stackFeet_injective : Function.Injective
    fun p : (Fin m → List (Fin k × Bool)) × (Fin m → List (Fin (d - k) × Bool)) =>
      stackFeet p.1 p.2 := by
  rintro ⟨U, V⟩ ⟨U', V'⟩ h
  have h1 : ∀ i, (U i).map Sum.inl ++ (V i).map Sum.inr =
      ((U' i).map Sum.inl ++ (V' i).map Sum.inr : List ((Fin k × Bool) ⊕ (Fin (d - k) × Bool))) :=
    fun i => List.map_injective_iff.2 (footEquiv d k).injective (congrFun h i)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h2 := congrArg (List.filterMap Sum.getLeft?) (h1 i)
    simpa [List.filterMap_append, List.filterMap_map, Function.comp_def] using h2
  · have h2 := congrArg (List.filterMap Sum.getRight?) (h1 i)
    simpa [List.filterMap_append, List.filterMap_map, Function.comp_def] using h2

/-- The product of the classes of two chord diagrams is the class of the diagram with the first on
top of the second. -/
theorem ofFeet_stackFeet (hU : IsFeetCode U) (hV : IsFeetCode V) :
    ofFeet (stackFeet U V) = ofFeet U * ofFeet V := by
  have hW := isFeetCode_stackFeet hU hV
  unfold ofFeet
  rw [dif_pos hU, dif_pos hV, dif_pos hW, TangleSpace.of_mul_of_eq_of_stack]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (κ := fun _ : Fin m => SiteKind.interval)
    (D := (feetDiagram U hU).stack (feetDiagram V hV)) (E := feetDiagram _ hW)
    (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0)) (footEquiv d k) (fun x => ?_) fun _ => rfl)
  rcases x with ⟨v | v, _⟩ | f | f
  · exact v.elim0
  · exact v.elim0
  · rfl
  · rfl

/-- The deframing of a product of chord diagrams is the product of their deframings. -/
theorem deframed_stackFeet (hU : IsFeetCode U) (hV : IsFeetCode V) :
    deframed (stackFeet U V) = deframed U * deframed V := by
  rw [← deframe_ofFeet (isFeetCode_stackFeet hU hV), ← deframe_ofFeet hU, ← deframe_ofFeet hV,
    ofFeet_stackFeet hU hV, TangleSpace.deframe_mul]

/-- If the lists of the feet of a product are those of a chord diagram, so are the lists of the feet
of its factors. -/
theorem isFeetCode_of_stackFeet (h : IsFeetCode (stackFeet U V)) :
    IsFeetCode U ∧ IsFeetCode V := by
  have hm : ∀ (i : Fin m) x, footEquiv d k x ∈ stackFeet U V i ↔
      Sum.elim (· ∈ U i) (· ∈ V i) x := fun i x => footEquiv_mem_stackFeet
  have hn : ∀ i, ((U i).map Sum.inl ++ (V i).map Sum.inr :
      List ((Fin k × Bool) ⊕ (Fin (d - k) × Bool))).Nodup := fun i => List.Nodup.of_map _ (h.1 i)
  refine ⟨⟨fun i => List.Nodup.of_map _ (List.nodup_append.1 (hn i)).1, fun i i' hi f hf hf' => ?_,
      fun f => ?_⟩, ⟨fun i => List.Nodup.of_map _ (List.nodup_append.1 (hn i)).2.1,
        fun i i' hi f hf hf' => ?_, fun f => ?_⟩⟩
  · exact h.2.1 i i' hi ((hm i (Sum.inl f)).2 hf) ((hm i' (Sum.inl f)).2 hf')
  · obtain ⟨i, hi⟩ := h.2.2 (footEquiv d k (Sum.inl f))
    exact ⟨i, (hm i (Sum.inl f)).1 hi⟩
  · exact h.2.1 i i' hi ((hm i (Sum.inr f)).2 hf) ((hm i' (Sum.inr f)).2 hf')
  · obtain ⟨i, hi⟩ := h.2.2 (footEquiv d k (Sum.inr f))
    exact ⟨i, (hm i (Sum.inr f)).1 hi⟩

/-- A list of elements of two types, in which no element of the first type comes after one of the
second type, consists of its elements of the first type followed by those of the second. -/
theorem eq_map_inl_append_map_inr {A B : Type*} {l : List (A ⊕ B)}
    (h : l.Pairwise fun x y => x.isRight → y.isRight) :
    (l.filterMap Sum.getLeft?).map Sum.inl ++ (l.filterMap Sum.getRight?).map Sum.inr = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    cases x with
    | inl a => exact congrArg (Sum.inl a :: ·) (ih h.2)
    | inr b =>
      have hl : l.filterMap Sum.getLeft? = [] := List.filterMap_eq_nil_iff.2 fun y hy => by
        cases y with
        | inl a => exact absurd (h.1 _ hy rfl) Bool.false_ne_true
        | inr b => rfl
      have h1 := ih h.2
      rw [hl, List.map_nil, List.nil_append] at h1
      change (l.filterMap Sum.getLeft?).map Sum.inl ++
        Sum.inr b :: (l.filterMap Sum.getRight?).map Sum.inr = _
      rw [hl, h1, List.map_nil, List.nil_append]

/-- If on every strand the feet of the first `k` chords come before those of the others, then the
diagram is a product. -/
theorem exists_eq_stackFeet (k : Fin (d + 1)) {W : Fin m → List (Fin d × Bool)}
    (hW : ∀ i, (W i).Pairwise fun f g => (k : ℕ) ≤ f.1 → (k : ℕ) ≤ g.1) :
    ∃ U V, stackFeet (k := k) U V = W := by
  have hr : ∀ x : (Fin k × Bool) ⊕ (Fin (d - k) × Bool),
      x.isRight ↔ (k : ℕ) ≤ (footEquiv d k x).1 := by
    rintro (f | f)
    · simp [footEquiv_inl, cutEquiv_inl]
    · simp [footEquiv_inr, cutEquiv_inr]
  refine ⟨fun i => ((W i).map (footEquiv d k).symm).filterMap Sum.getLeft?,
    fun i => ((W i).map (footEquiv d k).symm).filterMap Sum.getRight?, funext fun i => ?_⟩
  rw [stackFeet, eq_map_inl_append_map_inr, List.map_map, Equiv.self_comp_symm, List.map_id]
  refine List.pairwise_map.2 ((hW i).imp fun {f g} h => ?_)
  simpa only [hr, Equiv.apply_symm_apply] using h

end FurtherTheory.StringLinkIntegral

end
