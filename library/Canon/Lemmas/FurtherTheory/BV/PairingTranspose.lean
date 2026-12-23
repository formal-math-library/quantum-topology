/-
Formal transposes of operators that are skew or self adjoint for the pairing of the fields.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FurtherTheory.BVFields.MulVec
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Transpose

/-!
# Transposes through the pairing

An operator on the fields that passes through the pairing `ω` up to a sign `ε` in each degree has
the formal transpose `ε ω A X`, where `X` inverts `ω` on the fibres.  So transposes of the
differential, of a gauge fixing operator and of their anticommutator exist without analysis.

## Main results

* `FurtherTheory.BV.pairing_mulVec_inverse`: the inverse of the pairing is two-sided.
* `FurtherTheory.BV.exists_transpose_of_pairing`: the transpose.
* `FurtherTheory.BV.exists_transpose_anticommutator`: that of an anticommutator.
-/

open scoped Manifold ContDiff Matrix Topology
open MeasureTheory Filter Set

noncomputable section

universe u

namespace FurtherTheory.BV

open BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- The inverse of the pairing, with its sign, is also a right inverse on the fibres. -/
theorem pairing_mulVec_inverse (T : PairedBundle n M) (x : M) :
    T.pairing x * (Matrix.diagonal (fun a => (-1 : ℝ) ^ T.bundle.degree a) * T.coevaluation x) =
      T.bundle.proj x := by
  set P := T.bundle.proj x
  set s := Matrix.diagonal fun a => (-1 : ℝ) ^ T.bundle.degree a
  set X := s * T.coevaluation x
  have hP : P * P = P := T.bundle.proj_mul_proj x
  have hs : s * P = P * s := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : T.bundle.degree a = T.bundle.degree b
    · rw [h, mul_comm]
    · simp [P, T.bundle.proj_eq_zero x a b h]
  have hXw : X * T.pairing x = P := by
    ext a c
    rw [Matrix.mul_apply]
    simp only [X, s, Matrix.diagonal_mul]
    exact T.coevaluation_pairing x a c
  have hPc : P * T.coevaluation x = T.coevaluation x ∧ T.coevaluation x * P = T.coevaluation x := by
    constructor <;> rw [← T.coevaluation_eq x] <;> simp only [P, Matrix.mul_assoc, hP,
      ← Matrix.mul_assoc (T.bundle.proj x) (T.bundle.proj x)]
  have hPw : P * T.pairing x = T.pairing x ∧ T.pairing x * P = T.pairing x := by
    constructor <;> rw [← T.pairing_eq x] <;> simp only [P, Matrix.mul_assoc, hP,
      ← Matrix.mul_assoc (T.bundle.proj x) (T.bundle.proj x)]
  have hPX : P * X = X ∧ X * P = X :=
    ⟨by rw [← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, hPc.1],
      by rw [Matrix.mul_assoc, hPc.2]⟩
  have h1 : (X + (1 - P)) * (T.pairing x + (1 - P)) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hXw, hPX.2, hPw.1,
      hP, sub_self, sub_zero]
    abel
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add] at h2
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPw.2, hPX.1,
    hP, sub_self, sub_zero] at h2
  simp only [add_zero, zero_add] at h2
  rw [eq_sub_of_add_eq h2, sub_sub_cancel]

/-- An operator on the fields that passes through the pairing up to a sign in each degree has a
formal transpose. -/
theorem exists_transpose_of_pairing (T : PairedBundle n M) {d : ℤ} {A : FieldOp T.bundle}
    (hA : IsFieldOperator d A) (ε : ℤ → ℝ)
    (h : ∀ (p : ℤ) (u v : M → Fin T.bundle.size → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v → HasCompactSupport v →
      (∀ x a, T.bundle.degree a ≠ p → u x a = 0) →
        pairingIntegral T.density T.pairing (A u) v =
          ε p * pairingIntegral T.density T.pairing u (A v)) :
    ∃ B : FieldOp T.bundle, (∃ r, IsDiffOpOfOrder (𝓡 n) r B) ∧
      ∀ u v : M → Fin T.bundle.size → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v → HasCompactSupport v →
          ∫ x, ∑ a, A u x a * v x a ∂T.density = ∫ x, ∑ a, u x a * B v x a ∂T.density := by
  classical
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have := T.isSmoothPositiveDensity.isLocallyFiniteMeasure
  obtain ⟨r, hr⟩ := hA.isDiffOp
  let s : Matrix (Fin T.bundle.size) (Fin T.bundle.size) ℝ :=
    Matrix.diagonal fun a => (-1 : ℝ) ^ T.bundle.degree a
  let m : M → Matrix (Fin T.bundle.size) (Fin T.bundle.size) ℝ := fun x =>
    Matrix.diagonal (fun a => ε (T.bundle.degree a)) * T.pairing x
  let X : M → Matrix (Fin T.bundle.size) (Fin T.bundle.size) ℝ := fun x => s * T.coevaluation x
  have hm := isDiffOpOfOrder_mulVec (n := n) (A := m) fun a b => by
    simp only [m, Matrix.diagonal_mul]
    exact contMDiff_const.mul (T.contMDiff_pairing a b)
  have hX := isDiffOpOfOrder_mulVec (n := n) (A := X) fun a b => by
    simp only [X, s, Matrix.diagonal_mul]
    exact contMDiff_const.mul (T.contMDiff_coevaluation a b)
  refine ⟨_, ⟨_, hm.comp (hr.comp hX)⟩, fun u v hu huc hv hvc => ?_⟩
  set w : M → Fin T.bundle.size → ℝ := fun x => X x *ᵥ v x
  have hw := hX.contMDiff_apply v hv
  have hwc : HasCompactSupport w := hvc.mono fun x hx h0 => hx (by simp [w, h0])
  have hl : ∀ u', ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' →
      ∀ x, ∑ a, A u' x a * v x a = ∑ a, ∑ b, A u' x a * T.pairing x a b * w x b := by
    intro u' hu' x
    have e1 : T.pairing x *ᵥ w x = T.bundle.proj x *ᵥ v x := by
      rw [Matrix.mulVec_mulVec, show T.pairing x * X x = _ from pairing_mulVec_inverse T x]
    have e2 : T.bundle.proj x *ᵥ A u' x = A u' x := congrFun (hA.projectField_apply u' hu') x
    calc ∑ a, A u' x a * v x a = (T.bundle.proj x *ᵥ A u' x) ⬝ᵥ v x := by rw [e2]; rfl
      _ = A u' x ⬝ᵥ (T.pairing x *ᵥ w x) := by
        rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, T.bundle.proj_transpose]
      _ = _ := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  let part : ℤ → M → Fin T.bundle.size → ℝ := fun p x a =>
    if T.bundle.degree a = p then u x a else 0
  have hp : ∀ p, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (part p) := fun p =>
    contMDiff_pi_space.2 fun a => by
      by_cases h : T.bundle.degree a = p
      · simpa [part, h] using contMDiff_pi_space.1 hu a
      · simpa [part, h] using contMDiff_const
  have hpc : ∀ p, HasCompactSupport (part p) := fun p =>
    huc.mono fun x hx h0 => hx (funext fun a => by simp [part, h0])
  have heach : ∀ p, ∫ x, ∑ a, A (part p) x a * v x a ∂T.density =
      ∫ x, ∑ a, part p x a * (m x *ᵥ A w x) a ∂T.density := by
    intro p
    have e := h p (part p) w (hp p) (hpc p) hw hwc fun x a ha => if_neg ha
    simp only [pairingIntegral, ← hl _ (hp p)] at e
    rw [e, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : T.bundle.degree a = p
    · simp only [m, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum, ← ha]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp [part, ha]
  have hsum : u = ∑ p ∈ Finset.univ.image T.bundle.degree, part p :=
    funext fun x => funext fun a => by
    simp [Finset.sum_apply, part]
  have hout : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ fun x => m x *ᵥ A w x :=
    hm.contMDiff_apply _ (hr.contMDiff_apply _ hw)
  have hadd : ∀ S : Finset ℤ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (∑ p ∈ S, part p) ∧
      ∫ x, ∑ a, A (∑ p ∈ S, part p) x a * v x a ∂T.density =
        ∫ x, ∑ a, (∑ p ∈ S, part p) x a * (m x *ᵥ A w x) a ∂T.density := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨contMDiff_const, by simp [hr.map_zero]⟩
    | insert p S hpS ih =>
      rw [Finset.sum_insert hpS]
      refine ⟨(hp p).add ih.1, ?_⟩
      have hi : ∀ u', ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' →
          Integrable (fun x => ∑ a, A u' x a * v x a) T.density := fun u' hu' => by
        simpa only [mul_comm] using integrable_sum_mul hv.continuous hvc
          (hr.contMDiff_apply u' hu').continuous
      have hcS : HasCompactSupport (∑ p ∈ S, part p) :=
        huc.mono fun x hx h0 => hx (funext fun a => by simp [part, h0, Finset.sum_apply])
      simp only [hr.map_add _ _ (hp p) ih.1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [integral_add (hi _ (hp p)) (hi _ ih.1),
        integral_add (integrable_sum_mul (hp p).continuous (hpc p) hout.continuous)
          (integrable_sum_mul ih.1.continuous hcS hout.continuous),
        heach p, ih.2]
  conv_lhs => rw [hsum]
  rw [(hadd _).2, ← hsum]

omit [MeasurableSpace M] in
/-- A differential operator takes test maps to test maps. -/
theorem hasCompactSupport_apply [T2Space M] [IsManifold (𝓡 n) ∞ M] {N r : ℕ}
    {A : (M → Fin N → ℝ) → M → Fin N → ℝ} (hA : IsDiffOpOfOrder (𝓡 n) r A)
    {u : M → Fin N → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (huc : HasCompactSupport u) :
    HasCompactSupport (A u) :=
  huc.of_isClosed_subset (isClosed_tsupport _) <| closure_minimal (fun _ hx =>
    by_contra fun h => hx
      (hA.apply_eq_zero_of_eventuallyEq hu (notMem_tsupport_iff_eventuallyEq.1 h)))
    (isClosed_tsupport u)

/-- Operators with formal transposes have one for their anticommutator. -/
theorem exists_transpose_anticommutator [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    {μ : Measure M} [IsLocallyFiniteMeasure μ] {E : FieldBundle n M} {A A' B B' : FieldOp E}
    (hA : ∃ r, IsDiffOpOfOrder (𝓡 n) r A) (hB : ∃ r, IsDiffOpOfOrder (𝓡 n) r B)
    (hA' : (∃ r, IsDiffOpOfOrder (𝓡 n) r A') ∧ ∀ u v : M → Fin E.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * A' v x a ∂μ)
    (hB' : (∃ r, IsDiffOpOfOrder (𝓡 n) r B') ∧ ∀ u v : M → Fin E.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        ∫ x, ∑ a, B u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B' v x a ∂μ) :
    ∃ C : FieldOp E, (∃ r, IsDiffOpOfOrder (𝓡 n) r C) ∧ ∀ u v : M → Fin E.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        ∫ x, ∑ a, (A (B u) + B (A u)) x a * v x a ∂μ = ∫ x, ∑ a, u x a * C v x a ∂μ := by
  obtain ⟨r, hA⟩ := hA
  obtain ⟨q, hB⟩ := hB
  obtain ⟨⟨r', hr'⟩, hA'⟩ := hA'
  obtain ⟨⟨q', hq'⟩, hB'⟩ := hB'
  refine ⟨_, ⟨_, (hq'.comp hr').add (hr'.comp hq')⟩, fun u v hu huc hv hvc => ?_⟩
  have hAu := hA.contMDiff_apply u hu
  have hBu := hB.contMDiff_apply u hu
  have hA'v := hr'.contMDiff_apply v hv
  have hB'v := hq'.contMDiff_apply v hv
  have hvi : ∀ w : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w →
      Integrable (fun x => ∑ a, w x a * v x a) μ := fun w hw => by
    simpa only [mul_comm] using integrable_sum_mul hv.continuous hvc hw.continuous
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [integral_add (hvi _ (hA.contMDiff_apply _ hBu)) (hvi _ (hB.contMDiff_apply _ hAu)),
    integral_add (integrable_sum_mul hu.continuous huc (hq'.contMDiff_apply _ hA'v).continuous)
      (integrable_sum_mul hu.continuous huc (hr'.contMDiff_apply _ hB'v).continuous),
    hA' _ v hBu (hasCompactSupport_apply hB hu huc) hv hvc,
    hB' u _ hu huc hA'v (hasCompactSupport_apply hr' hv hvc),
    hB' _ v hAu (hasCompactSupport_apply hA hu huc) hv hvc,
    hA' u _ hu huc hB'v (hasCompactSupport_apply hq' hv hvc)]

end FurtherTheory.BV

end
