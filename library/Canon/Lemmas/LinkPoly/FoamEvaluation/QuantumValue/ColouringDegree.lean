/-
The degree of a colouring of a web as a sum of exterior angles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.LadderSum
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.TurnAngle
import Canon.Lemmas.LinkPoly.FoamEvaluation.RotationNumber

/-!
# The degree of a colouring by exterior angles

The degree of a colouring of a web is the sum of the rotation numbers of the curves of two letters.
Times `2π` it is a sum over pairs of segments with a common end: an exterior angle for every pair of
letters whose curve turns there.

## Main results

* `GlFoam.PlaneWeb.two_pi_mul_colouringDegree`
-/

namespace GlFoam.PlaneWeb

open QuantumGroup.ExteriorWebs

variable {N : ℕ} {Γ : PlaneWeb} {c : Fin Γ.numEdges → Finset (Fin N)}

/-- The pairs of letters that cross, counted by a sum. -/
theorem cross_mul_eq_sum (S T : Finset (Fin N)) (a : ℝ) :
    (cross S T : ℝ) * a = ∑ i, ∑ j, if i < j then if i ∈ S ∧ j ∈ T then a else 0 else 0 := by
  rw [← Fintype.sum_prod_type' fun i j => if i < j then if i ∈ S ∧ j ∈ T then a else 0 else 0]
  simp only [← ite_and]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cross]
  congr 3
  ext p
  simp [and_comm]

/-- Turning back from one segment to the one before. -/
theorem turnAngle_swap {e e' : Fin Γ.numEdges} (h : Γ.head e = Γ.tail e') :
    turnAngle (Γ.head e' - Γ.tail e') (Γ.head e - Γ.tail e) =
      -turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') := by
  have hne : e ≠ e' := by
    rintro rfl
    exact Γ.tail_ne_head e h.symm
  rw [turnAngle, turnAngle, ← inv_div, Complex.arg_inv, if_neg fun hπ => ?_]
  rw [Complex.arg_eq_pi_iff] at hπ
  set z := Complex.equivRealProd.symm (Γ.head e' - Γ.tail e') /
    Complex.equivRealProd.symm (Γ.head e - Γ.tail e) with hz
  have h0 : Complex.equivRealProd.symm (Γ.head e - Γ.tail e) ≠ 0 :=
    symm_equivRealProd_ne_zero (sub_ne_zero.2 (Γ.tail_ne_head e).symm)
  refine not_opposite (γ := fun _ => ({0} : Finset (Fin 1))) (i := 0) hne (t := -z.re)
    (by simpa [bichromeTarget, bichromeSource] using h) (neg_pos.2 hπ.1) ?_
  have h2 : Complex.equivRealProd.symm (Γ.head e' - Γ.tail e') =
      z * Complex.equivRealProd.symm (Γ.head e - Γ.tail e) := (div_mul_cancel₀ _ h0).symm
  have h3 : z = (z.re : ℂ) := Complex.ext rfl hπ.2
  simp only [bichromeTarget, bichromeSource, Finset.mem_singleton, if_true]
  rw [neg_smul, neg_neg]
  refine Complex.equivRealProd.symm.injective (h2.trans ?_)
  rw [h3]
  refine Complex.ext ?_ ?_ <;> simp

/-- **The degree of a colouring by exterior angles.**  The first sum runs over the segments that
follow each other, the second over those that end at one point, the third over those that start at
one point. -/
theorem two_pi_mul_colouringDegree (h : Γ.IsColouring c) :
    2 * Real.pi * Γ.colouringDegree c =
      (∑ e, ∑ e', if Γ.head e = Γ.tail e' then (crossDiff (c e ∩ c e') (c e ∪ c e')ᶜ : ℝ) *
        turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') else 0) +
      (∑ e, ∑ e', if e ≠ e' ∧ Γ.head e = Γ.head e' then (cross (c e) (c e') : ℝ) *
        turnAngle (Γ.head e - Γ.tail e) (-(Γ.head e' - Γ.tail e')) else 0) +
      ∑ e, ∑ e', if e ≠ e' ∧ Γ.tail e = Γ.tail e' then (cross (c e') (c e) : ℝ) *
        turnAngle (-(Γ.head e - Γ.tail e)) (Γ.head e' - Γ.tail e') else 0 := by
  classical
  have hcol : (2 * Real.pi * Γ.colouringDegree c : ℝ) = ∑ e, ∑ e', ∑ i, ∑ j, if i < j then
      if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
          Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
      then turnAngle (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
        (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e') else 0 else 0 := by
    have h1 : ∀ i j : Fin N,
        2 * Real.pi * ((if i < j then Γ.bichromeRotation c i j else 0 : ℤ) : ℝ) =
        ∑ e, ∑ e', if i < j then
          if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
              Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
          then turnAngle (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
            (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e') else 0 else 0 := by
      intro i j
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact two_pi_mul_bichromeRotation h i j
      · simp [hij]
    rw [colouringDegree, Int.cast_sum]
    simp only [Int.cast_sum, Finset.mul_sum, h1]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun e _ => ?_)
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have key : ∀ e e', (∑ i, ∑ j, if i < j then
      if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
          Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
      then turnAngle (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
        (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e') else 0 else 0) =
      (cross (c e ∩ c e') (c e ∪ c e')ᶜ : ℝ) * (if Γ.head e = Γ.tail e' then
        turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') else 0) +
      (cross (c e ∪ c e')ᶜ (c e ∩ c e') : ℝ) * (if Γ.head e' = Γ.tail e then
        turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') else 0) +
      (cross (c e \ c e') (c e' \ c e) : ℝ) * (if Γ.head e = Γ.head e' then
        turnAngle (Γ.head e - Γ.tail e) (-(Γ.head e' - Γ.tail e')) else 0) +
      (cross (c e' \ c e) (c e \ c e') : ℝ) * (if Γ.tail e = Γ.tail e' then
        turnAngle (-(Γ.head e - Γ.tail e)) (Γ.head e' - Γ.tail e') else 0) := by
    intro e e'
    simp only [cross_mul_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hne : e = e' → Γ.head e ≠ Γ.tail e' ∧ Γ.head e' ≠ Γ.tail e := by
      rintro rfl
      exact ⟨(Γ.tail_ne_head e).symm, (Γ.tail_ne_head e).symm⟩
    have hneg : turnAngle (-(Γ.head e - Γ.tail e)) (-(Γ.head e' - Γ.tail e')) =
        turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') := by
      have h0 : ∀ x : ℝ × ℝ, Complex.equivRealProd.symm (-x) = -Complex.equivRealProd.symm x :=
        fun x => Complex.ext (by simp) (by simp)
      rw [turnAngle, turnAngle, h0, h0, neg_div_neg_eq]
    by_cases hij : i < j
    swap
    · simp [hij]
    by_cases h1 : i ∈ c e <;> by_cases h2 : j ∈ c e <;> by_cases h3 : i ∈ c e' <;>
      by_cases h4 : j ∈ c e' <;>
      simp [hij, h1, h2, h3, h4, IsBichrome, bichromeTarget, bichromeSource]
    · exact if_congr (and_iff_right_of_imp fun he hn => (hne hn).1 he) rfl rfl
    · exact if_congr (and_iff_right fun hn => h3 (hn ▸ h1)) rfl rfl
    · exact if_congr (and_iff_right fun hn => h1 (hn ▸ h3)) rfl rfl
    · rw [neg_sub, neg_sub] at hneg
      rw [hneg]
      exact if_congr ⟨fun he => he.2.symm, fun he => ⟨fun hn => (hne hn).2 he, he.symm⟩⟩ rfl rfl
  have hswap : (∑ e, ∑ e', (cross (c e ∪ c e')ᶜ (c e ∩ c e') : ℝ) * if Γ.head e' = Γ.tail e then
      turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') else 0) =
      ∑ e, ∑ e', (cross (c e ∪ c e')ᶜ (c e ∩ c e') : ℝ) * if Γ.head e = Γ.tail e' then
        -turnAngle (Γ.head e - Γ.tail e) (Γ.head e' - Γ.tail e') else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.union_comm, Finset.inter_comm]
    refine congrArg _ (if_ctx_congr Iff.rfl (fun he => ?_) fun _ => rfl)
    exact turnAngle_swap he
  have hdisj : ∀ {e e'}, Disjoint (c e) (c e') → c e \ c e' = c e ∧ c e' \ c e = c e' := fun hd =>
    ⟨Finset.sdiff_eq_self_of_disjoint hd, Finset.sdiff_eq_self_of_disjoint hd.symm⟩
  rw [hcol]
  simp only [key, Finset.sum_add_distrib]
  rw [hswap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  congr 1
  · congr 1
    · by_cases he : Γ.head e = Γ.tail e'
      · simp only [if_pos he, crossDiff]
        push_cast
        ring
      · simp [he]
    · by_cases hn : e = e'
      · simp [hn]
      · by_cases he : Γ.head e = Γ.head e'
        · simp [hn, he, hdisj (h.2.1 e e' hn he)]
        · simp [he]
  · by_cases hn : e = e'
    · simp [hn]
    · by_cases he : Γ.tail e = Γ.tail e'
      · simp [hn, he, hdisj (h.2.2.1 e e' hn he)]
      · simp [he]

end GlFoam.PlaneWeb
