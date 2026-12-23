/-
The value of a chord diagram on lines as a sum over states.
-/
import Canon.Published2.ChordWord.LieValue
import Mathlib.Data.Fintype.Fin

/-!
# The value of a chord diagram as a sum over states

For a tensor `t = ∑ x s ⊗ y s` the value of a chord diagram on lines is the sum, over all ways to
give an index `s` to every chord, of the products along the lines of the elements `x s` at the first
ends and `y s` at the second ends of the chords.

## Main results

* `Published2.ChordWord.lieValue_sum`: the sum over states.
* `Published2.ChordWord.lieValue_sum_self`: the sum over states for `t = ∑ x s ⊗ x s`, with the
  words of the lines.
-/

open scoped TensorProduct

namespace Published2.ChordWord

open UniversalEnvelopingAlgebra

universe u v

theorem prod_ofFn_eq_single {M : Type*} [Monoid M] {m : ℕ} (f : Fin m → M) (a : Fin m)
    (h : ∀ b, b ≠ a → f b = 1) : (List.ofFn f).prod = f a := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · rw [List.prod_eq_one, mul_one]
      rintro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact h _ (Fin.succ_ne_zero i)
    · rw [h 0 (Fin.succ_ne_zero b).symm, one_mul]
      exact ih (fun i => f i.succ) b fun i hi => h _ fun e => hi (Fin.succ_injective _ e)

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {n m : ℕ}

/-- Every chord has two ends. -/
theorem exists_ends (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    ∃ p q : Fin w.ends.length, p < q ∧ ∀ r, w.ends[r].2 = a ↔ r = p ∨ r = q := by
  have h1 : (w.ends.map Prod.snd).count a = 2 := by
    have h2 : ∑ l, (w.word (.inl l)).count a = 2 := by
      simpa [Fintype.sum_sum_type] using w.count_eq_two a
    rw [← h2, ends, List.map_flatMap, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  have h3 := Fin.card_filter_univ_eq_vector_get_eq_count a
    (⟨w.ends.map Prod.snd, List.length_map _⟩ : List.Vector (Fin m) w.ends.length)
  rw [List.Vector.toList_mk, h1, Finset.card_eq_two] at h3
  obtain ⟨p, q, hpq, h⟩ := h3
  have hr : ∀ r, w.ends[r].2 = a ↔ r = p ∨ r = q := fun r => by
    have h4 := Finset.ext_iff.1 h r
    rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton] at h4
    rw [← h4]
    simp [List.Vector.get]
  rcases lt_or_gt_of_ne hpq with h5 | h5
  · exact ⟨p, q, h5, hr⟩
  · exact ⟨q, p, h5, fun r => (hr r).trans or_comm⟩

/-- The first end of a chord. -/
noncomputable def firstEnd (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    Fin w.ends.length :=
  (w.exists_ends a).choose

/-- The second end of a chord. -/
noncomputable def secondEnd (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    Fin w.ends.length :=
  (w.exists_ends a).choose_spec.choose

theorem firstEnd_lt_secondEnd (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    w.firstEnd a < w.secondEnd a :=
  (w.exists_ends a).choose_spec.choose_spec.1

theorem snd_ends_eq_iff (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m)
    (r : Fin w.ends.length) : w.ends[r].2 = a ↔ r = w.firstEnd a ∨ r = w.secondEnd a :=
  (w.exists_ends a).choose_spec.choose_spec.2 r

/-- The tensor at a chord is the tensor in the factors of its two ends. -/
theorem atChord_eq (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    w.atChord k t a = legPair k g _ (w.firstEnd a) (w.secondEnd a) t := by
  have hlt := w.firstEnd_lt_secondEnd a
  rw [atChord, Finset.sum_eq_single (w.firstEnd a), Finset.sum_eq_single (w.secondEnd a),
    if_pos ⟨hlt, (w.snd_ends_eq_iff a _).2 (.inl rfl), (w.snd_ends_eq_iff a _).2 (.inr rfl)⟩]
  · intro q _ hq
    refine if_neg fun h => ?_
    rcases (w.snd_ends_eq_iff a q).1 h.2.2 with e | e
    · exact absurd h.1 (e ▸ lt_irrefl _)
    · exact hq e
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => if_neg fun h => ?_
    rcases (w.snd_ends_eq_iff a p).1 h.2.1 with e | e
    · exact hp e
    · rcases (w.snd_ends_eq_iff a q).1 h.2.2 with e' | e'
      · exact absurd h.1 (e ▸ e' ▸ hlt.not_gt)
      · exact absurd h.1 (e ▸ e' ▸ lt_irrefl _)
  · exact fun h => absurd (Finset.mem_univ _) h

variable {κ : Type*} (x y : κ → g)

/-- The element at an end of a chord in a state: `x` at the first end and `y` at the second. -/
noncomputable def stateAt (w : ChordWord (Fin n) (Fin 0) (Fin m)) (σ : Fin m → κ)
    (p : Fin w.ends.length) : g :=
  if p = w.firstEnd w.ends[p].2 then x (σ w.ends[p].2) else y (σ w.ends[p].2)

variable (k) in
/-- The product of the tensors at the chords, in a state. -/
theorem prod_legι (w : ChordWord (Fin n) (Fin 0) (Fin m)) (σ : Fin m → κ) :
    (List.ofFn fun a => legι k g _ (w.firstEnd a) (x (σ a)) *
      legι k g _ (w.secondEnd a) (y (σ a))).prod =
      PiTensorProduct.tprod k fun p => ι k (w.stateAt x y σ p) := by
  set F : Fin m → Fin w.ends.length → UniversalEnvelopingAlgebra k g := fun a =>
    Pi.mulSingle (w.firstEnd a) (ι k (x (σ a))) * Pi.mulSingle (w.secondEnd a) (ι k (y (σ a)))
    with hF
  have hF' : ∀ a p, F a p = Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g)
      (w.firstEnd a) (ι k (x (σ a))) p * Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g)
        (w.secondEnd a) (ι k (y (σ a))) p := fun _ _ => rfl
  have h1 : (fun a => legι k g _ (w.firstEnd a) (x (σ a)) *
      legι k g _ (w.secondEnd a) (y (σ a))) = PiTensorProduct.tprodMonoidHom k ∘ F := by
    funext a
    rw [Function.comp_apply, hF, map_mul]
    rfl
  rw [h1, ← List.map_ofFn, ← map_list_prod]
  refine congrArg (PiTensorProduct.tprod k) (funext fun p => ?_)
  rw [Pi.list_prod_apply, List.map_ofFn, prod_ofFn_eq_single _ w.ends[p].2]
  · have hne := (w.firstEnd_lt_secondEnd w.ends[p].2).ne
    rw [Function.comp_apply, hF', stateAt]
    rcases (w.snd_ends_eq_iff _ p).1 rfl with h | h
    · rw [if_pos h, ← h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (h.trans_ne hne), mul_one]
    · rw [if_neg (h.trans_ne hne.symm), ← h, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne (h.trans_ne hne.symm), one_mul]
  · intro b hb
    rw [Function.comp_apply, hF', Pi.mulSingle_eq_of_ne, Pi.mulSingle_eq_of_ne, one_mul]
    · exact fun h => hb ((w.snd_ends_eq_iff b p).2 (.inr h)).symm
    · exact fun h => hb ((w.snd_ends_eq_iff b p).2 (.inl h)).symm

/-- **The value of a chord diagram is a sum over states**: for `t = ∑ x s ⊗ y s`, the sum over all
ways to give an index `s` to every chord. -/
theorem lieValue_sum [Fintype κ] (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    w.lieValue (∑ s, x s ⊗ₜ[k] y s) = ∑ σ : Fin m → κ,
      (List.ofFn fun p => legι k g n w.ends[p].1 (w.stateAt x y σ p)).prod := by
  have h1 : ∀ a, w.atChord k (∑ s, x s ⊗ₜ[k] y s) a = ∑ s, legι k g _ (w.firstEnd a) (x s) *
      legι k g _ (w.secondEnd a) (y s) := fun a => by
    rw [atChord_eq, map_sum]
    rfl
  have h2 := (MultilinearMap.mkPiAlgebraFin k m
    (⨂[k] _ : Fin w.ends.length, UniversalEnvelopingAlgebra k g)).map_sum
      (fun a s => legι k g _ (w.firstEnd a) (x s) * legι k g _ (w.secondEnd a) (y s))
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h2
  simp only [lieValue, h1]
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_legι, mulAlong, PiTensorProduct.lift.tprod]
  rfl

variable (k) in
/-- The product of elements at the ends of the chords is taken along each line. -/
theorem prod_map_ends (w : ChordWord (Fin n) (Fin 0) (Fin m)) (f : Fin n × Fin m → g) :
    (w.ends.map fun e => legι k g n e.1 (f e)).prod =
      PiTensorProduct.tprod k fun l => ((w.word (.inl l)).map fun a => ι k (f (l, a))).prod := by
  have h3 : ∀ l : Fin n, (((w.word (.inl l)).map (Prod.mk l)).map fun e =>
      legι k g n e.1 (f e)).prod = PiTensorProduct.tprodMonoidHom k
        (Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g) l
          ((w.word (.inl l)).map fun a => ι k (f (l, a))).prod) := fun l => by
    rw [List.map_map, ← MonoidHom.mulSingle_apply, map_list_prod, map_list_prod, List.map_map,
      List.map_map]
    rfl
  rw [ends, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  have h4 : (List.prod ∘ List.map fun e : Fin n × Fin m => legι k g n e.1 (f e)) ∘
      (fun l => (w.word (.inl l)).map (Prod.mk l)) = PiTensorProduct.tprodMonoidHom k ∘ fun l =>
        (Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g) l
          ((w.word (.inl l)).map fun a => ι k (f (l, a))).prod) := funext h3
  rw [h4, ← List.map_map, ← map_list_prod, ← List.ofFn_eq_map]
  refine congrArg (PiTensorProduct.tprod k) (funext fun l => ?_)
  rw [Pi.list_prod_apply, List.map_ofFn, prod_ofFn_eq_single _ l]
  · exact Pi.mulSingle_eq_same _ _
  · exact fun l' hl => Pi.mulSingle_eq_of_ne hl.symm _

/-- **The value of a chord diagram is a sum over states**: for `t = ∑ x s ⊗ x s`, in every state the
elements `x s` are multiplied along the words of the lines. -/
theorem lieValue_sum_self [Fintype κ] (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    w.lieValue (∑ s, x s ⊗ₜ[k] x s) = ∑ σ : Fin m → κ, PiTensorProduct.tprod k fun l =>
      ((w.word (.inl l)).map fun a => ι k (x (σ a))).prod := by
  rw [lieValue_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ p, w.stateAt x x σ p = x (σ w.ends[p].2) := fun p => ite_self _
  simp only [h1]
  exact (congrArg List.prod (List.ofFn_getElem_eq_map w.ends fun e =>
    legι k g n e.1 (x (σ e.2)))).trans (prod_map_ends k w fun e => x (σ e.2))

end Published2.ChordWord
