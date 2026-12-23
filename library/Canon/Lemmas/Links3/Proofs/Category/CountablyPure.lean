import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Closure
import Canon.Published3.Category.CountablyPure

/-!
# Countably pure subfamilies

The proofs on field theories call a subfamily of a family of sets with unary operations pure if it
is closed under the operations and every countable subfamily maps into it, compatibly with the
operations, so that the common elements are fixed.  If countably many operations join any two
sorts, as in these proofs, this is the official countable purity.  With uncountably many operations
it is a stronger condition, because the operations between two elements are then more than a
countable system of equations can ask for.

## Main results

* `Published3.Links.CountablyPure.isPure_iff`: the two notions agree for countably many operations.
* `Published3.Links.CountablyPure.isCountablyPure_of_isPure`: one implication for any number of
  operations.
* `Published3.Links.CountablyPure.exists_isCountablyPure_and_not_isPure`: the other one fails in
  general.
-/

universe v

namespace Published3.Links.CountablyPure

open CategoryTheory BraidedDualizability.FFTEngine

variable {J : Type} [Quiver.{0} J] {F : J ⥤q Type v}

/-- The equations of a system, for unknowns that are known up to an equality of indexed elements. -/
theorem eq_map {p q : Σ j, F.obj j} {x : F.obj p.1} {y : F.obj q.1}
    (h : ∀ f : p.1 ⟶ q.1, F.map f p.2 = q.2 → F.map f x = y) {i j : J} (f : i ⟶ j) {a b : F.obj i}
    {c : F.obj j} (hp : p = ⟨i, a⟩) (hq : q = ⟨j, F.map f a⟩)
    (hx : (⟨i, b⟩ : Σ j, F.obj j) = ⟨p.1, x⟩) (hy : (⟨j, c⟩ : Σ j, F.obj j) = ⟨q.1, y⟩) :
    c = F.map f b := by
  subst hp hq
  obtain rfl : b = x := eq_of_heq (Sigma.mk.inj hx).2
  obtain rfl : c = y := eq_of_heq (Sigma.mk.inj hy).2
  exact (h f rfl).symm

/-- A subfamily that is pure in the sense of the proofs is countably pure, for any number of
operations. -/
theorem isCountablyPure_of_isPure {S : ∀ j, Set (F.obj j)}
    (h : IsPure (E := F.obj) (H := fun i j => i ⟶ j) (fun _ _ f x => F.map f x)
      {x | x.2 ∈ S x.1}) : IsCountablyPure F S := by
  intro s E P x _ hE hP
  obtain ⟨m, h1, h2, h3⟩ := h.exists_map (Set.range fun i => ⟨s i, x i⟩) (Set.countable_range _)
  refine ⟨fun i => m (s i) (x i), fun i => h1 _ _ ⟨i, rfl⟩, fun e he => ?_,
    fun i hi => h2 _ _ ⟨i, rfl⟩ (hP i hi)⟩
  have h4 := h3 e.2.2 (x e.1) ⟨e.1, rfl⟩ ⟨e.2.1, by rw [hE e he]⟩
  rw [hE e he] at h4
  exact h4.symm

/-- **Countable purity**: with countably many operations between any two sorts a subfamily is pure
in the sense of the proofs exactly when it is countably pure. -/
theorem isPure_iff [∀ i j : J, Countable (i ⟶ j)] (F : J ⥤q Type v) (S : ∀ j, Set (F.obj j)) :
    IsPure (E := F.obj) (H := fun i j => i ⟶ j) (fun _ _ f x => F.map f x) {x | x.2 ∈ S x.1} ↔
      IsCountablyPure F S := by
  constructor
  · exact isCountablyPure_of_isPure
  · intro h
    refine ⟨fun {i j} f a ha => ?_, fun T hT => ?_⟩
    · let s : ℕ → J := fun | 0 => i | _ + 1 => j
      obtain ⟨y, h1, h2, h3⟩ := h s {⟨0, 1, f⟩} {0} (fun | 0 => a | _ + 1 => F.map f a)
        (Set.countable_singleton _) (by rintro _ rfl; rfl) (by rintro _ rfl; exact ha)
      have h4 : F.map f (y 0) = y 1 := h2 _ rfl
      have h5 : y 0 = a := h3 0 rfl
      change F.map f a ∈ S j
      rw [← h5, h4]
      exact h1 1
    · classical
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ x => x, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      obtain ⟨e, rfl⟩ := hT.exists_eq_range hne
      obtain ⟨y, h1, h2, h3⟩ := h (fun i => (e i).1) {t | F.map t.2.2 (e t.1).2 = (e t.2.1).2}
        {i | (e i).2 ∈ S (e i).1} (fun i => (e i).2)
        (Set.to_countable _) (fun _ ht => ht) fun _ hi => hi
      have hm : ∀ j (a : F.obj j), ⟨j, a⟩ ∈ Set.range e → ∃ (b : F.obj j) (i : ℕ), e i = ⟨j, a⟩ ∧
          (⟨j, b⟩ : Σ j, F.obj j) = ⟨(e i).1, y i⟩ := by
        rintro j a ⟨i, hi⟩
        have hj : (e i).1 = j := congrArg Sigma.fst hi
        subst hj
        exact ⟨y i, i, hi, rfl⟩
      choose! m n hn hm using hm
      refine ⟨m, fun j a ha => ?_, fun j a ha hS => ?_, fun {i j} f a ha hb => ?_⟩
      · rw [hm j a ha]
        exact h1 _
      · have h4 : (e (n j a)).2 ∈ S (e (n j a)).1 := by
          rw [hn j a ha]
          exact hS
        have h5 := (hm j a ha).trans ((congrArg (Sigma.mk _) (h3 _ h4)).trans (hn j a ha))
        exact eq_of_heq (Sigma.mk.inj h5).2
      · exact eq_map (fun g hg => h2 ⟨_, _, g⟩ hg) f (hn i a ha) (hn j _ hb) (hm i a ha) (hm j _ hb)

open Classical in
/-- With uncountably many operations a countably pure subfamily need not be pure in the sense of the
proofs.  In the example each set `a` of natural numbers acts on the pairs of a nonempty collection
`C` of such sets and a sign, and changes the sign if `a` lies in `C`; the subfamily takes the
countable collections. -/
theorem exists_isCountablyPure_and_not_isPure :
    ∃ (_ : Quiver.{0} Unit) (F : Unit ⥤q Type) (S : ∀ j, Set (F.obj j)), IsCountablyPure F S ∧
      ¬ IsPure (E := F.obj) (H := fun i j => i ⟶ j) (fun _ _ f x => F.map f x)
        {x | x.2 ∈ S x.1} := by
  let _ : Quiver.{0} Unit := ⟨fun _ _ => Set ℕ⟩
  let F : Unit ⥤q Type :=
    { obj := fun _ => {C : Set (Set ℕ) // C.Nonempty} × Bool
      map := fun a => TypeCat.ofHom fun x => (x.1, xor x.2 (decide (a ∈ x.1.1))) }
  refine ⟨inferInstance, F, fun _ => {x | x.1.1.Countable}, fun s E P x hE hx hP => ?_, fun h => ?_⟩
  · let O : Set (Set ℕ) := (fun e : Σ i j, s i ⟶ s j => (e.2.2 : Set ℕ)) '' E
    have hO (a : Set ℕ) : (insert a O).Countable := (hE.image _).insert a
    let φ (C : {C : Set (Set ℕ) // C.Nonempty}) : {C : Set (Set ℕ) // C.Nonempty} :=
      if C.1.Countable then C
      else ⟨C.1 ∩ insert C.2.some O, _, C.2.some_mem, Set.mem_insert _ _⟩
    have hφ (C) (hC : C.1.Countable) : φ C = C := if_pos hC
    have hφ' (C) : (φ C).1.Countable := by
      by_cases hC : C.1.Countable
      · rwa [hφ C hC]
      · simp only [φ, if_neg hC]
        exact (hO _).mono Set.inter_subset_right
    have hmem (C) {a : Set ℕ} (ha : a ∈ O) : a ∈ (φ C).1 ↔ a ∈ C.1 := by
      by_cases hC : C.1.Countable
      · rw [hφ C hC]
      · simp [φ, if_neg hC, ha]
    refine ⟨fun i => (φ (x i).1, (x i).2), fun i => hφ' _, fun e he => ?_,
      fun i hi => Prod.ext (hφ _ (hP i hi)) rfl⟩
    dsimp only
    rw [← hx e he]
    exact Prod.ext rfl (by simp [F, hmem _ (Set.mem_image_of_mem _ he)])
  · obtain ⟨m, h1, -, h3⟩ := h.exists_map
      (Set.range fun b : Bool => ⟨(), (⟨Set.univ, ∅, trivial⟩, b)⟩) (Set.countable_range _)
    let x (b : Bool) : F.obj () := (⟨Set.univ, ∅, trivial⟩, b)
    have hx (a : Set ℕ) : F.map (X := ()) (Y := ()) a (x false) = x true := by simp [F, x]
    have hm (a : Set ℕ) : m () (x true) = F.map (X := ()) (Y := ()) a (m () (x false)) := by
      rw [← hx a]
      exact h3 (d := ()) (d' := ()) a (x false) ⟨false, rfl⟩ ⟨true, by rw [hx]⟩
    have hC : (m () (x false)).1.1.Countable := h1 () _ ⟨false, rfl⟩
    obtain ⟨a, ha⟩ := (m () (x false)).1.2
    have huniv : (m () (x false)).1.1 = Set.univ := Set.eq_univ_of_forall fun b => by
      have h4 := congrArg Prod.snd ((hm a).symm.trans (hm b))
      by_contra hb
      simp [F, ha, hb] at h4
    rw [huniv, Set.countable_univ_iff] at hC
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf

end Published3.Links.CountablyPure
