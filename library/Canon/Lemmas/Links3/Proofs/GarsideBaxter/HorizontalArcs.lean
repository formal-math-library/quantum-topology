/-
The arcs of simple horizontal roots in the Tits representation.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Arc
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Basic
import Canon.Lemmas.Links3.Proofs.Coxeter.EulerForm

/-!
# Horizontal roots of an affine Coxeter element

The proofs about the intervals below an affine Coxeter element `c` use the action of `c` on the
roots, the sums `e + c e + ⋯ + c^k e` of simple horizontal roots, and the linear form that vanishes
on the horizontal roots. The action is that of the Tits representation, and the form is the Euler
form paired with the radical vector `δ`.

## Main results

* `Published3.Links.HorizontalArcs.shift_eq`
* `Published3.Links.HorizontalArcs.arcSum_eq`
* `Published3.Links.HorizontalArcs.arcSum_eq_min`
* `Published3.Links.HorizontalArcs.nullForm_eq`
-/

open GarsideBaxter

namespace Published3.Links.HorizontalArcs

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- **The shift is the action of the Coxeter element in the Tits representation.** -/
theorem shift_eq (H : HorizontalSystem M l) :
    H.shift = M.titsRepresentation (M.toCoxeterSystem.wordProd l) :=
  rfl

/-- **The sum of an arc** is `e + c e + ⋯ + c^k e` in the Tits representation, if the arc does not
contain the whole orbit of `e`. -/
theorem arcSum_eq (H : HorizontalSystem M l) {e : B → ℝ} {k : ℕ}
    (h : ∃ j : ℕ, H.shift^[j] e ∉ H.arc e k) :
    H.arcSum e k =
      ∑ i ∈ Finset.range (k + 1), M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ i) e := by
  have hi : ∀ i : ℕ, M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ i) e =
      H.shift^[i] e := fun i => by
    rw [map_pow, Module.End.pow_apply]
  simp only [hi]
  refine Finset.sum_image fun i hik j hjk hij => ?_
  wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_not_gt hlt with h1 | h1
    · exact h1.symm
    · exact (this j hjk i hik hij.symm h1).symm
  obtain ⟨m, hm⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hwrap : H.shift^[d + 1] e = e := by
    refine (H.shift_injective.iterate i) ?_
    rw [← Function.iterate_add_apply]
    exact hij.symm
  have hsub : H.arc e d ⊆ H.arc e k := Finset.image_subset_image
    (Finset.range_subset_range.2 (by simp only [Finset.coe_range, Set.mem_Iio] at hjk; omega))
  exact absurd (hsub (H.iterate_mem_arc hwrap m)) hm

/-- The Coxeter element permutes the simple horizontal roots, so each of them has a period. -/
theorem minimalPeriod_shift_pos (H : HorizontalSystem M l) {e : B → ℝ} (he : e ∈ H.simples) :
    0 < Function.minimalPeriod H.shift e := by
  let f : H.simples → H.simples := fun x => ⟨H.shift x, H.map_mem x x.2⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (H.shift_injective (congrArg Subtype.val h))
  obtain ⟨n, hn, h⟩ := hf.mem_periodicPts ⟨e, he⟩
  exact (h.map (g := Subtype.val) (fb := H.shift) fun _ => rfl).minimalPeriod_pos hn

/-- **The sum of any arc** runs through the orbit of its first simple horizontal root at most
once. -/
theorem arcSum_eq_min (H : HorizontalSystem M l) {e : B → ℝ} (he : e ∈ H.simples) (k : ℕ) :
    H.arcSum e k = ∑ i ∈ Finset.range (min (k + 1) (Function.minimalPeriod H.shift e)),
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ i) e := by
  have hi : ∀ i : ℕ, M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ i) e =
      H.shift^[i] e := fun i => by
    rw [map_pow, Module.End.pow_apply]
  have hp := minimalPeriod_shift_pos H he
  have harc : H.arc e k = (Finset.range (min (k + 1) (Function.minimalPeriod H.shift e))).image
      fun i => H.shift^[i] e := by
    refine (Finset.image_subset_iff.2 fun i hi => Finset.mem_image.2
      ⟨i % Function.minimalPeriod H.shift e, ?_, Function.iterate_mod_minimalPeriod_eq⟩).antisymm
      (Finset.image_subset_image (Finset.range_subset_range.2 (min_le_left _ _)))
    have := Nat.mod_le i (Function.minimalPeriod H.shift e)
    have := Nat.mod_lt i hp
    simp only [Finset.mem_range] at hi ⊢
    omega
  simp only [hi, HorizontalSystem.arcSum, harc]
  refine Finset.sum_image fun i hi j hj hij => ?_
  simp only [Finset.coe_range, Set.mem_Iio, lt_min_iff] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi.2 hj.2 hij

/-- **The null form is the Euler form** paired from the right with the radical vector `δ`. -/
theorem nullForm_eq (x : B → ℝ) : nullForm M l x = Coxeter.eulerForm M l x (nullVector M) := by
  rw [nullForm, EulerForm.eulerForm_eq, LinearMap.BilinForm.flip_apply]

end Published3.Links.HorizontalArcs
