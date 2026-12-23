/-
Functions on the corners of a code and their differences across arcs.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Differences across arcs

The rational functions on the ends of a code which are constant along faces have differences across
the arcs of a family of curves, which are antisymmetric functions on the ends of these arcs.  The
dimensions of these spaces are the numbers of faces and of arcs, so an orthogonal pair of spaces of
differences gives an inequality between the counts of a code.

## Main definitions

* `FloerTheory.BorderedUniqueness.faceFunctions`: the functions constant along faces.
* `FloerTheory.BorderedUniqueness.arcFunctions`: the antisymmetric functions on some ends.
* `FloerTheory.BorderedUniqueness.arcDiff`: the differences across arcs.

## Main results

* `FloerTheory.BorderedUniqueness.two_mul_finrank_arcFunctions`: the number of arcs.
* `FloerTheory.BorderedUniqueness.eq_zero_of_orthogonal`: orthogonality makes disjoint.
-/

noncomputable section

open Finset Function Module HeegaardFloer BorderedFloer.CodeGluing FloerAnalysis.CodeDarts

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (Q : Set (Fin m × ZMod 4))

/-- The functions which are constant along faces. -/
def faceFunctions : Submodule ℚ (Fin m × ZMod 4 → ℚ) where
  carrier := {v | ∀ d, v (faceNext edge d) = v d}
  add_mem' ha hb d := by simp [ha d, hb d]
  zero_mem' _ := rfl
  smul_mem' c _ ha d := by simp [ha d]

/-- The antisymmetric functions on the ends in `Q`, extended by zero. -/
def arcFunctions : Submodule ℚ (Fin m × ZMod 4 → ℚ) where
  carrier := {z | ∀ d, z (edge d) = -z d ∧ (d ∉ Q → z d = 0)}
  add_mem' ha hb d := ⟨by simp [(ha d).1, (hb d).1, add_comm],
    fun h => by simp [(ha d).2 h, (hb d).2 h]⟩
  zero_mem' _ := ⟨by simp, fun _ => rfl⟩
  smul_mem' c _ ha d := ⟨by simp [(ha d).1], fun h => by simp [(ha d).2 h]⟩

open Classical in
/-- The differences of a function across the arcs with ends in `Q`. -/
def arcDiff : (Fin m × ZMod 4 → ℚ) →ₗ[ℚ] (Fin m × ZMod 4 → ℚ) where
  toFun v d := if d ∈ Q then v d - v (edge d) else 0
  map_add' v w := by ext d; by_cases h : d ∈ Q <;> simp [h]; ring
  map_smul' c v := by ext d; by_cases h : d ∈ Q <;> simp [h, mul_sub]

variable {edge Q}

/-- The difference at an end in `Q`. -/
theorem arcDiff_of_mem (v : Fin m × ZMod 4 → ℚ) {d : Fin m × ZMod 4} (h : d ∈ Q) :
    arcDiff edge Q v d = v d - v (edge d) := by simp [arcDiff, h]

/-- The difference at an end off `Q`. -/
theorem arcDiff_of_notMem (v : Fin m × ZMod 4 → ℚ) {d : Fin m × ZMod 4} (h : d ∉ Q) :
    arcDiff edge Q v d = 0 := by simp [arcDiff, h]

variable (hee : ∀ d, edge (edge d) = d) (hQ : ∀ d ∈ Q, edge d ∈ Q)

include hee hQ in
/-- Differences are antisymmetric. -/
theorem arcDiff_mem (v : Fin m × ZMod 4 → ℚ) : arcDiff edge Q v ∈ arcFunctions edge Q := by
  refine fun d => ⟨?_, fun h => arcDiff_of_notMem v h⟩
  by_cases h : d ∈ Q
  · rw [arcDiff_of_mem v h, arcDiff_of_mem v (hQ d h), hee]
    ring
  · rw [arcDiff_of_notMem v h, arcDiff_of_notMem v fun h' => h (hee d ▸ hQ _ h'), neg_zero]

include hee in
/-- The product of an antisymmetric function with differences is twice that with the function. -/
theorem sum_mul_arcDiff {z : Fin m × ZMod 4 → ℚ} (hz : z ∈ arcFunctions edge Q)
    (v : Fin m × ZMod 4 → ℚ) :
    ∑ d, z d * arcDiff edge Q v d = 2 * ∑ d, z d * v d := by
  have h1 : ∀ d, z d * arcDiff edge Q v d = z d * v d - z d * v (edge d) := fun d => by
    by_cases h : d ∈ Q
    · rw [arcDiff_of_mem v h, mul_sub]
    · simp [(hz d).2 h]
  have h2 : ∑ d, z d * v (edge d) = -∑ d, z d * v d := by
    rw [← Equiv.sum_comp (Involutive.toPerm edge hee), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by
      show z (edge d) * v (edge (edge d)) = _
      rw [hee, (hz d).1, neg_mul]
  rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_sub_distrib, h2]
  ring

/-- Two spaces whose members are orthogonal have only zero in common. -/
theorem eq_zero_of_orthogonal {A B : Submodule ℚ (Fin m × ZMod 4 → ℚ)}
    (h : ∀ a ∈ A, ∀ b ∈ B, ∑ d, a d * b d = 0) : A ⊓ B = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => funext fun d => ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_self_nonneg (z e)).1
    (h z hz.1 z hz.2) d (Finset.mem_univ d)
  exact mul_self_eq_zero.1 this

include hee hQ in
open Classical in
/-- There are half as many independent antisymmetric functions as ends. -/
theorem two_mul_finrank_arcFunctions (hne : ∀ d, edge d ≠ d) :
    2 * finrank ℚ (arcFunctions edge Q) = (univ.filter (· ∈ Q)).card := by
  set o := Fintype.equivFin (Fin m × ZMod 4)
  have hlt : ∀ d, ¬o d < o (edge d) → o (edge d) < o d := fun d h =>
    lt_of_le_of_ne (not_lt.1 h) fun e => hne d (o.injective e)
  -- one end of each arc
  set E := univ.filter fun d => d ∈ Q ∧ o d < o (edge d)
  have hE : 2 * E.card = (univ.filter (· ∈ Q)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := univ.filter (· ∈ Q))
      fun d => o d < o (edge d), Finset.filter_filter, Finset.filter_filter, two_mul]
    congr 1
    refine Finset.card_bij' (fun d _ => edge d) (fun d _ => edge d) (fun d hd => ?_)
      (fun d hd => ?_) (fun d _ => hee d) (fun d _ => hee d) <;>
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    · exact ⟨hQ d hd.1, by rw [hee]; exact hd.2.not_gt⟩
    · exact ⟨hQ d hd.1, by rw [hee]; exact hlt d hd.2⟩
  let L : arcFunctions edge Q →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun z d => z.1 d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Bijective L := by
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun z hz => Subtype.ext (funext fun d => ?_)
      show z.1 d = 0
      by_cases hd : d ∈ Q
      · by_cases ho : o d < o (edge d)
        · exact congrFun hz ⟨d, by simp [E, hd, ho]⟩
        · have := congrFun hz ⟨edge d, by simp [E, hQ d hd, hee, hlt d ho]⟩
          have h' : z.1 (edge d) = 0 := this
          rw [(z.2 d).1, neg_eq_zero] at h'
          exact h'
      · exact (z.2 d).2 hd
    · intro f
      refine ⟨⟨fun d => if h : d ∈ E then f ⟨d, h⟩ else
        if h' : edge d ∈ E then -f ⟨edge d, h'⟩ else 0, fun d => ?_⟩, funext fun d => dif_pos d.2⟩
      have hnot : ∀ {d}, d ∈ E → edge d ∉ E := fun {d} h h' => by
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hee] at h h'
        exact lt_asymm h.2 h'.2
      constructor
      · simp only [hee]
        by_cases h : d ∈ E
        · simp [h, hnot h]
        · by_cases h' : edge d ∈ E <;> simp [h, h']
      · intro hd
        have h1 : d ∉ E := fun h => hd (Finset.mem_filter.1 h).2.1
        have h2 : edge d ∉ E := fun h => hd (hee d ▸ hQ _ (Finset.mem_filter.1 h).2.1)
        simp [h1, h2]
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, finrank_pi, Fintype.card_coe, hE]

include hee in
/-- At least as many functions are constant along faces as there are faces. -/
theorem card_le_finrank_faceFunctions :
    (univ.image (faceOf edge)).card ≤ finrank ℚ (faceFunctions edge) := by
  set Φ := univ.image (faceOf edge)
  let L : (Φ → ℚ) →ₗ[ℚ] faceFunctions edge :=
    { toFun := fun c => ⟨fun d => c ⟨faceOf edge d, mem_image_of_mem _ (mem_univ d)⟩, fun d =>
        congrArg c (Subtype.ext (faceOf_eq_of_mem hee ((mem_faceOf_iff hee).2 ⟨1, rfl⟩)))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Injective L := fun c c' h => funext fun ⟨F, hF⟩ => by
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hF
    exact congrFun (congrArg Subtype.val h) d
  simpa using LinearMap.finrank_le_finrank_of_injective hL

include hee in
/-- A function constant along faces is constant on a face. -/
theorem eq_of_mem_faceOf {v : Fin m × ZMod 4 → ℚ} (hv : v ∈ faceFunctions edge)
    {d e : Fin m × ZMod 4} (he : e ∈ faceOf edge d) : v e = v d := by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff hee).1 he
  clear he
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', hv, ih]

include hee in
/-- A space of face functions which vanish as soon as they vanish at the corners of `S` is at most
as large as the number of faces through `S`. -/
theorem finrank_le_card_image {K : Submodule ℚ (Fin m × ZMod 4 → ℚ)} (hK : K ≤ faceFunctions edge)
    {S : Finset (Fin m × ZMod 4)} (h : ∀ v ∈ K, (∀ d ∈ S, v d = 0) → v = 0) :
    finrank ℚ K ≤ (S.image (faceOf edge)).card := by
  classical
  have hd : ∀ F : S.image (faceOf edge), ∃ d ∈ S, faceOf edge d = F.1 := fun F =>
    Finset.mem_image.1 F.2
  choose r hrS hr using hd
  let L : K →ₗ[ℚ] (S.image (faceOf edge) → ℚ) :=
    { toFun := fun v F => v.1 (r F)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    refine Subtype.ext (h v.1 v.2 fun d hd => ?_)
    set F : S.image (faceOf edge) := ⟨_, Finset.mem_image_of_mem _ hd⟩
    have hmem : r F ∈ faceOf edge d :=
      (hr F : faceOf edge (r F) = faceOf edge d).subset (mem_faceOf_self hee _)
    rw [← eq_of_mem_faceOf hee (hK v.2) hmem]
    exact congrFun hv F
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans (le_of_eq ?_)
  rw [finrank_pi, Fintype.card_coe]

/-- A space of functions splits into its differences and its members without differences. -/
theorem finrank_map_arcDiff_add (X : Submodule ℚ (Fin m × ZMod 4 → ℚ)) :
    finrank ℚ (X.map (arcDiff edge Q)) +
      finrank ℚ ↥(X ⊓ LinearMap.ker (arcDiff edge Q)) = finrank ℚ X := by
  have h := LinearMap.finrank_range_add_finrank_ker ((arcDiff edge Q).domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  refine (Submodule.comapSubtypeEquivOfLe inf_le_left).symm.finrank_eq.trans
    (LinearEquiv.ofEq _ _ ?_).finrank_eq
  ext x
  simp

include hee in
/-- The faces are those off a union of faces and those in it. -/
theorem card_image_faceOf_univ {P : Finset (Fin m × ZMod 4)}
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    (univ.image (faceOf edge)).card = (faces edge P).card + (P.image (faceOf edge)).card := by
  classical
  rw [faces, ← card_union_of_disjoint, ← image_union]
  · congr 2
    ext d
    simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]
    exact (em (d ∈ P)).symm
  · refine disjoint_left.2 fun F hF hF' => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hF
    obtain ⟨e, he, hed⟩ := mem_image.1 hF'
    exact (mem_filter.1 hd).2 (faceOf_subset hee hP he
      (hed.symm.subset (mem_faceOf_self hee d)))

open Classical in
/-- Two ends at each crossing other than the extra point are not on α-curves. -/
theorem card_filter_not_isAlphaEnd (p₀ : Fin m) :
    (univ.filter (· ∈ {d | ¬IsAlphaEnd p₀ d})).card = 2 * (m - 1) := by
  have h : univ.filter (· ∈ {d | ¬IsAlphaEnd p₀ d}) =
      (univ.erase p₀) ×ˢ ({1, 3} : Finset (ZMod 4)) := by
    ext ⟨p, j⟩
    simp only [IsAlphaEnd, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_or,
      mem_product, mem_erase, and_true, mem_insert, mem_singleton]
    exact and_congr_right fun _ => (show ∀ j : ZMod 4, (¬j = 0 ∧ ¬j = 2) ↔ (j = 1 ∨ j = 3) by
      decide) j
  rw [h, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    show ({1, 3} : Finset (ZMod 4)).card = 2 from rfl]
  ring

end FloerTheory.BorderedUniqueness

end
