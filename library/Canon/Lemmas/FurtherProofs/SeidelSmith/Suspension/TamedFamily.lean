/-
Smooth families of tamed almost complex structures between two given ones.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of tamed structures

Two paths of almost complex structures that the Kähler form tames are joined by a smooth family of
such paths.  With `S = (1 - c) (J₀ + i)⁻¹ + c (J₁ + i)⁻¹` the structures `S i S⁻¹` lead from `J₀`
to `J₁`.  Their deviations from `i`, the maps `(J + i)⁻¹ (i - J)`, are the convex combinations of
those of `J₀` and `J₁`, and the tamed structures are those whose deviation shrinks the norm.

## Main definitions

* `SeidelSmith.joinStructure c J₀ J₁ I`: the structure `S I S⁻¹`.
* `SeidelSmith.joinPath c J₀ J₁`: the path of these structures.

## Main results

* `SeidelSmith.joinStructure_spec`: the structures between two tamed ones are tamed.
* `SeidelSmith.exists_isTamedFamily`: the family.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Scaling EmbeddedKahler
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

section Ring

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The element `(1 - c) (J₀ + I)⁻¹ + c (J₁ + I)⁻¹`. -/
def joinInverse (c : ℝ) (J₀ J₁ I : R) : R :=
  (1 - c) • Ring.inverse (J₀ + I) + c • Ring.inverse (J₁ + I)

/-- The element `S I S⁻¹` for `S = (1 - c) (J₀ + I)⁻¹ + c (J₁ + I)⁻¹`.  If the squares of `J₀`,
`J₁` and `I` are `-1`, it is `J₀` for `c = 0` and `J₁` for `c = 1`. -/
def joinStructure (c : ℝ) (J₀ J₁ I : R) : R :=
  joinInverse c J₀ J₁ I * I * Ring.inverse (joinInverse c J₀ J₁ I)

variable {c : ℝ} {J₀ J₁ I : R}

omit [Algebra ℝ R] in
theorem inverse_units_conj (u : Rˣ) (a : R) :
    Ring.inverse ((u : R) * a * ↑u⁻¹) = ↑u * Ring.inverse a * ↑u⁻¹ := by
  rw [Ring.inverse_mul (Or.inr (Units.isUnit _)), Ring.inverse_mul (Or.inl (Units.isUnit _)),
    Ring.inverse_unit, Ring.inverse_unit, inv_inv, mul_assoc]

theorem joinInverse_conj (u : Rˣ) : joinInverse c ((u : R) * J₀ * ↑u⁻¹) (↑u * J₁ * ↑u⁻¹)
    (↑u * I * ↑u⁻¹) = ↑u * joinInverse c J₀ J₁ I * ↑u⁻¹ := by
  rw [joinInverse, ← add_mul, ← add_mul, ← mul_add, ← mul_add, inverse_units_conj,
    inverse_units_conj, joinInverse, mul_add, add_mul]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- The joined structures commute with conjugation. -/
theorem joinStructure_conj (u : Rˣ) : joinStructure c ((u : R) * J₀ * ↑u⁻¹) (↑u * J₁ * ↑u⁻¹)
    (↑u * I * ↑u⁻¹) = ↑u * joinStructure c J₀ J₁ I * ↑u⁻¹ := by
  rw [joinStructure, joinInverse_conj, inverse_units_conj, joinStructure]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Ring

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {c : ℝ} {J₀ J₁ : V →L[ℝ] V}

theorem isUnit_two_smul_mulI : IsUnit ((2 : ℝ) • mulI V) := by
  refine ⟨⟨(2 : ℝ) • mulI V, (-(1 / 2) : ℝ) • mulI V, ?_, ?_⟩, rfl⟩ <;>
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mulI_mul_mulI] <;> module

theorem joinInverse_mul (h₀ : IsUnit (J₀ + mulI V)) (h₁ : IsUnit (J₁ + mulI V)) :
    joinInverse c J₀ J₁ (mulI V) * ((2 : ℝ) • mulI V) =
      1 + ((1 - c) • deviation J₀ + c • deviation J₁) := by
  rw [joinInverse, add_mul, smul_mul_assoc, smul_mul_assoc, ← one_add_deviation h₀,
    ← one_add_deviation h₁]
  module

/-- The deviation from `i` of a structure between two others is between theirs. -/
theorem joinStructure_mulI (h₀ : IsUnit (J₀ + mulI V)) (h₁ : IsUnit (J₁ + mulI V)) :
    joinStructure c J₀ J₁ (mulI V) = ofDeviation ((1 - c) • deviation J₀ + c • deviation J₁) := by
  have hw := isUnit_two_smul_mulI (V := V)
  have h2 : (2 : ℝ) • mulI V * (mulI V * Ring.inverse ((2 : ℝ) • mulI V)) = mulI V := by
    rw [← mul_assoc, smul_mul_assoc, ← mul_smul_comm, Ring.mul_inverse_cancel_right _ _ hw]
  rw [ofDeviation, ← joinInverse_mul h₀ h₁, Ring.inverse_mul (Or.inr hw), joinStructure]
  set S := joinInverse c J₀ J₁ (mulI V)
  calc S * mulI V * Ring.inverse S
      = S * ((2 : ℝ) • mulI V * (mulI V * Ring.inverse ((2 : ℝ) • mulI V))) * Ring.inverse S := by
        rw [h2]
    _ = _ := by simp only [mul_assoc]

theorem joinStructure_zero (hJ : J₀ * J₀ = -1) (h₀ : IsUnit (J₀ + mulI V))
    (h₁ : IsUnit (J₁ + mulI V)) : joinStructure 0 J₀ J₁ (mulI V) = J₀ := by
  rw [joinStructure_mulI h₀ h₁, sub_zero, zero_smul, add_zero]
  exact scaleToI_one hJ h₀

theorem joinStructure_one (hJ : J₁ * J₁ = -1) (h₀ : IsUnit (J₀ + mulI V))
    (h₁ : IsUnit (J₁ + mulI V)) : joinStructure 1 J₀ J₁ (mulI V) = J₁ := by
  rw [joinStructure_mulI h₀ h₁, sub_self, zero_smul, zero_add]
  exact scaleToI_one hJ h₁

theorem joinStructure_self (h : IsUnit (mulI V + mulI V)) :
    joinStructure c (mulI V) (mulI V) (mulI V) = mulI V := by
  rw [joinStructure_mulI h h, ← add_smul, sub_add_cancel]
  exact scaleToI_mulI (E := V) 1

variable [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
  (hI : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
  (hJ₀ : J₀ * J₀ = -1) (h₀ : ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (J₀ v))
  (hJ₁ : J₁ * J₁ = -1) (h₁ : ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (J₁ v)) (hc : c ∈ Icc (0 : ℝ) 1)

include hsymm hI hpos hJ₀ h₀ hJ₁ h₁ hc

/-- **The structures between two tamed ones are tamed.** -/
theorem joinStructure_spec : IsUnit (joinInverse c J₀ J₁ (mulI V)) ∧
    joinStructure c J₀ J₁ (mulI V) * joinStructure c J₀ J₁ (mulI V) = -1 ∧
      ∀ v, v ≠ 0 → 0 < B (Complex.I • v) (joinStructure c J₀ J₁ (mulI V) v) := by
  have hu₀ := isUnit_add_mulI_of_pos B hpos h₀
  have hu₁ := isUnit_add_mulI_of_pos B hpos h₁
  have hlt : ∀ a, a ≠ 0 → B (((1 - c) • deviation J₀ + c • deviation J₁) a)
      (((1 - c) • deviation J₀ + c • deviation J₁) a) < B a a := fun a ha => by
    have h2 : (1 - c) • B (deviation J₀ a) (deviation J₀ a) +
        c • B (deviation J₁ a) (deviation J₁ a) < B a a :=
      convex_Iio (𝕜 := ℝ) (B a a) (deviation_lt B hsymm hI hpos hJ₀ h₀ ha)
        (deviation_lt B hsymm hI hpos hJ₁ h₁ ha) (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)
    have h4 : 0 ≤ B (deviation J₀ a - deviation J₁ a) (deviation J₀ a - deviation J₁ a) := by
      by_cases h : deviation J₀ a - deviation J₁ a = 0
      · rw [h, map_zero]
      · exact (hpos _ h).le
    have h5 := mul_nonneg (mul_nonneg hc.1 (sub_nonneg.2 hc.2)) h4
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      hsymm (deviation J₁ a) (deviation J₀ a)] at h2 h5 ⊢
    linarith
  have hu := isUnit_one_add_of_lt B hlt
  rw [joinStructure_mulI hu₀ hu₁]
  refine ⟨?_, ofDeviation_mul_self hu, fun v hv => ofDeviation_pos B hsymm hI ?_ hlt hv⟩
  · obtain ⟨w, hw⟩ := isUnit_two_smul_mulI (V := V)
    rwa [← joinInverse_mul hu₀ hu₁, ← hw, Units.isUnit_mul_units] at hu
  · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, mulI_mul_deviation hJ₀ hu₀,
      mulI_mul_deviation hJ₁ hu₁, smul_mul_assoc, smul_mul_assoc]
    module

end Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The path of the structures between those of two paths. -/
def joinPath (c : ℝ) (J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M := fun s x =>
  (joinStructure c (endAt J₀ s x) (endAt J₁ s x) (endAt (complexStructurePath M) s x) :
    (Fin d → ℂ) →L[ℝ] Fin d → ℂ)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {K : Set M}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The coefficients of a joined path. -/
theorem coefficients_joinPath (c : ℝ) (x₀ : M) {q : ℝ × (Fin d → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (joinPath c J₀ J₁) x₀ q = joinStructure c (coefficients J₀ x₀ q)
      (coefficients J₁ x₀ q) (coefficients (complexStructurePath M) x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := M) x₀ (y := y) hq
  rw [hu (joinPath c J₀ J₁) s, hu J₀ s, hu J₁ s, hu (complexStructurePath M) s, joinStructure_conj]
  rfl

/-- The Kähler form comes from a metric. -/
theorem exists_metric (hι : IsKahlerEmbedding (d := d) ι) (x : M) :
    ∃ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v w, B v w = B w v) ∧
      (∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        ∀ v w, B (Complex.I • v) w = inducedForm ι x v w := by
  have h : ∀ v w : Fin d → ℂ, inducedForm ι x v (Complex.I • w) =
      (⟪differentialAt ι x v, differentialAt ι x w⟫_ℂ).re := fun v w => by
    rw [inducedForm, symplecticForm, hι.2.2, inner_smul_right, Complex.I_mul_im]
  have h' : ∀ v w : Fin d → ℂ, inducedForm ι x (Complex.I • v) (Complex.I • w) =
      inducedForm ι x v w := fun v w => by
    rw [h, inducedForm, symplecticForm, hι.2.2, inner_smul_left, Complex.conj_I, neg_mul,
      Complex.neg_re, Complex.I_mul_re, neg_neg]
  refine ⟨(kahlerForm ι x).bilinearComp (ContinuousLinearMap.id ℝ _) (mulI _), fun v w => ?_,
    fun v w => h' _ _, fun v hv => ?_, fun v w => h' _ _⟩
  · exact (h v w).trans ((inner_re_symm (𝕜 := ℂ) _ _).trans (h w v).symm)
  · refine lt_of_lt_of_eq ?_ (h v v).symm
    refine re_inner_self_pos (𝕜 := ℂ).2 fun h0 => hv ?_
    exact injective_mfderiv_of_isKahlerEmbedding hι x
      (h0.trans (map_zero (differentialAt ι x)).symm)

/-- **Tamed structures are joined by a smooth family.** -/
theorem exists_isTamedFamily (hι : IsKahlerEmbedding (d := d) ι) (h₀ : IsTamedStructure ι K J₀)
    (h₁ : IsTamedStructure ι K J₁) :
    ∃ J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M, IsTamedFamily ι K J ∧ J 0 = J₀ ∧ J 1 = J₁ := by
  classical
  set β := Real.smoothTransition
  have hβ : ∀ r, β r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hspec : ∀ c ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (endAt J₀ s x + mulI (Fin d → ℂ)) ∧ IsUnit (endAt J₁ s x + mulI (Fin d → ℂ)) ∧
      IsUnit (joinInverse c (endAt J₀ s x) (endAt J₁ s x) (mulI (Fin d → ℂ))) ∧
      endAt (joinPath c J₀ J₁) s x * endAt (joinPath c J₀ J₁) s x = -1 ∧
      ∀ v, v ≠ 0 → 0 < inducedForm ι x v (endAt (joinPath c J₀ J₁) s x v) := by
    intro c hc s hs x
    obtain ⟨B, hB1, hB2, hB3, hB4⟩ := exists_metric hι x
    have h0 := fun v hv => (h₀.pos s hs x v hv).trans_eq (hB4 v _).symm
    have h1 := fun v hv => (h₁.pos s hs x v hv).trans_eq (hB4 v _).symm
    obtain ⟨h2, h3, h4⟩ := joinStructure_spec B hB1 hB2 hB3
      (ContinuousLinearMap.ext (h₀.isAlmostComplexPath.1 s hs x)) h0
      (ContinuousLinearMap.ext (h₁.isAlmostComplexPath.1 s hs x)) h1 hc
    exact ⟨isUnit_add_mulI_of_pos B hB3 h0, isUnit_add_mulI_of_pos B hB3 h1, h2, h3,
      fun v hv => (h4 v hv).trans_eq (hB4 v _)⟩
  have hco : ∀ x₀ : M, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (joinPath (β q.1) J₀ J₁) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ => by
    set S := (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    have hA : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J →
        ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => coefficients J x₀ q.2) S := fun hJ =>
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 x₀).comp contDiff_snd.contDiffOn
        fun q hq => hq.2
    have hI := hA (isAlmostComplexPath_complexStructurePath hι)
    have hu : ∀ q ∈ S,
        IsUnit (coefficients J₀ x₀ q.2 + coefficients (complexStructurePath M) x₀ q.2) ∧
        IsUnit (coefficients J₁ x₀ q.2 + coefficients (complexStructurePath M) x₀ q.2) ∧
        IsUnit (joinInverse (β q.1) (coefficients J₀ x₀ q.2) (coefficients J₁ x₀ q.2)
          (coefficients (complexStructurePath M) x₀ q.2)) := by
      rintro ⟨r, s, y⟩ ⟨-, hs, hy⟩
      obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := M) x₀ (y := y) hy
      obtain ⟨h2, h3, h4, -⟩ := hspec (β r) (hβ r) s hs ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
      rw [hu J₀ s, hu J₁ s, hu (complexStructurePath M) s, joinInverse_conj, ← add_mul, ← mul_add,
        ← add_mul, ← mul_add, Units.isUnit_mul_units, Units.isUnit_units_mul,
        Units.isUnit_mul_units, Units.isUnit_units_mul, Units.isUnit_mul_units,
        Units.isUnit_units_mul]
      exact ⟨h2, h3, h4⟩
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => β q.1) S :=
      Real.smoothTransition.contDiff.comp_contDiffOn contDiffOn_fst
    have hinv := IndexBridge.contDiffOn_ringInverse ((hA h₀.isAlmostComplexPath).add hI)
      fun q hq => (hu q hq).1
    have hinv' := IndexBridge.contDiffOn_ringInverse ((hA h₁.isAlmostComplexPath).add hI)
      fun q hq => (hu q hq).2.1
    have hS : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
        joinInverse (β q.1) (coefficients J₀ x₀ q.2) (coefficients J₁ x₀ q.2)
          (coefficients (complexStructurePath M) x₀ q.2)) S :=
      ((contDiffOn_const.sub hc).smul hinv).add (hc.smul hinv')
    exact ((hS.mul hI).mul (IndexBridge.contDiffOn_ringInverse hS fun q hq => (hu q hq).2.2)).congr
      fun q hq => coefficients_joinPath (β q.1) x₀ hq.2.2
  let J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M := fun r s =>
    if s ∈ Icc (0 : ℝ) 1 then joinPath (β r) J₀ J₁ s else if r = 0 then J₀ s else J₁ s
  have hJ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, J r s = joinPath (β r) J₀ J₁ s := fun r s hs => if_pos hs
  have hJco : ∀ x₀ : M, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (J q.1) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ =>
    (hco x₀).congr fun q hq => by
      obtain ⟨r, s, y⟩ := q
      obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := M) x₀ (y := y) hq.2.2
      exact (hu _ _).trans ((congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => ↑u * A * ↑u⁻¹)
        (congrFun (hJ r s hq.2.1) _)).trans (hu _ _).symm)
  refine ⟨J, ⟨hJco, fun r => ⟨isAlmostComplexPath_of_contDiffOn_coefficients
    (fun s hs x v => ?_) fun x₀ => (hJco x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ r, hq⟩, fun s hs x v hv => ?_, fun s hs x hx => ?_⟩⟩, ?_, ?_⟩
  · rw [hJ r s hs]
    exact ContinuousLinearMap.ext_iff.1 (hspec (β r) (hβ r) s hs x).2.2.2.1 v
  · rw [hJ r s hs]
    exact (hspec (β r) (hβ r) s hs x).2.2.2.2 v hv
  · obtain ⟨h2, -⟩ := hspec 0 ⟨le_rfl, zero_le_one⟩ s hs x
    rw [hJ r s hs]
    show joinStructure (β r) (endAt J₀ s x) (endAt J₁ s x) (mulI (Fin d → ℂ)) = mulI (Fin d → ℂ)
    have h3 : endAt J₀ s x = mulI (Fin d → ℂ) := h₀.eq_complexStructure s hs x hx
    have h4 : endAt J₁ s x = mulI (Fin d → ℂ) := h₁.eq_complexStructure s hs x hx
    rw [h3] at h2 ⊢
    rw [h4]
    exact joinStructure_self h2
  · funext s x
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨h2, h3, -⟩ := hspec 0 ⟨le_rfl, zero_le_one⟩ s hs x
      refine (congrFun (hJ 0 s hs) x).trans ?_
      show joinStructure (β 0) (endAt J₀ s x) (endAt J₁ s x) (mulI (Fin d → ℂ)) = endAt J₀ s x
      rw [show β 0 = 0 from Real.smoothTransition.zero]
      exact joinStructure_zero (ContinuousLinearMap.ext (h₀.isAlmostComplexPath.1 s hs x)) h2 h3
    · exact congrFun ((if_neg hs).trans (if_pos rfl)) x
  · funext s x
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨h2, h3, -⟩ := hspec 0 ⟨le_rfl, zero_le_one⟩ s hs x
      refine (congrFun (hJ 1 s hs) x).trans ?_
      show joinStructure (β 1) (endAt J₀ s x) (endAt J₁ s x) (mulI (Fin d → ℂ)) = endAt J₁ s x
      rw [show β 1 = 1 from Real.smoothTransition.one]
      exact joinStructure_one (ContinuousLinearMap.ext (h₁.isAlmostComplexPath.1 s hs x)) h2 h3
    · exact congrFun ((if_neg hs).trans (if_neg one_ne_zero)) x

end SeidelSmith
