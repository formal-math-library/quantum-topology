/-
Linear gluing of solutions of two operators with one end.
-/
import Canon.Lemmas.Supplements.DeterminantLine.SolutionBases
import Canon.Lemmas.KnotContact.LinearGluing.GluedSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists

/-!
# Linear gluing

A capping and a cocapping operator of a chord are glued to an operator on the closed disc.  With
translation at the neck as an additional unknown, the solutions of the glued equation correspond to
the pairs of solutions of the two equations: before the neck a solution is near the first element of
the pair, and after translation it is near the second one behind it.

## Main definitions

* `KnotContact.gluedKernel`: the solutions of the glued equation.
* `KnotContact.IsLinearGluing`: linear gluing.

## Main results

* `KnotContact.IsCapping.eventually_exists_isLinearGluing`: linear gluing exists.
* `KnotContact.eventually_det_pos`: it preserves the orientations given by the equations of the
  two operators.
-/

open Set Filter Topology SingularInstanton
open Supplements.DeterminantLine (extendedKernel mem_extendedKernel exists_equiv_extendedKernel)
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {C C' : EndOperator} {r : Vec} {R R₀ ε : ℝ} {Φ : ℂ → Vec →L[ℂ] Vec}

/-- The image of translation at the neck, in the frame `Φ`. -/
def neckVector (C' : EndOperator) (r : Vec) (R : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) (_ : Fin 1) (z : ℂ) :
    Vec :=
  (Φ z).inverse (invertForm (C'.operator (neckVariation r R)) z)

/-- Solutions of the glued equation in a trivialisation over the closed disc. -/
theorem IsClosedGauge.isGluedSolution (hΦ : IsClosedGauge C C' ε Φ) (h : C.IsOpposite C' R₀)
    (hε : 0 < ε) (hεR : 2 * √ε * R₀ ≤ 1) (hF : Continuous C'.frame) {ξ : ℂ → Vec}
    (hξ : ξ ∈ closedSections) {v : ℝ}
    (hD : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ (closedPotential C C' ε)) ξ +
      v • neckVector C' r R Φ 0 = 0) :
    C.IsGluedSolution C' r R ε (fun z => Φ z (ξ z)) v := by
  obtain ⟨hs, hb, ⟨Ψ, hΨ, hΨ0, hΨΦ⟩, hfr⟩ := hΦ
  obtain ⟨-, hξs, hξr, g, hg, hgr, hgξ⟩ := hξ
  refine ⟨contDiffOn_frame_apply hs hξs, fun s => ⟨fun i => (ξ s i).re, ?_⟩,
    ⟨fun z => Ψ z (g z), contDiffOn_frame_apply hΨ hg, ⟨fun i => (g 0 i).re, ?_⟩,
      fun z hz h0 => ?_⟩, fun z hz => ?_⟩
  · exact (hfr s _).trans (congrArg (Φ s) (funext fun i => Complex.ext rfl (hξr s i).symm))
  · have h1 : Continuous fun s : ℝ => Ψ s := hΨ.continuousOn.comp_continuous
      Complex.continuous_ofReal fun s => (Complex.ofReal_im s).ge
    have h2 (v : Fin 3 → ℝ) : C'.frame 0 v = Ψ (0 : ℝ) fun i => (v i : ℂ) := by
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℝ))
        (((hF.clm_apply continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds)
        (((h1.clm_apply continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      have h3 : ∀ᶠ s : ℝ in 𝓝 0, ε * R₀ * |s| < 1 :=
        (continuous_const.mul continuous_abs).continuousAt.eventually_lt_const (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with s hs0 h4
      rw [hΨΦ s (Complex.ofReal_im s).ge (by exact_mod_cast hs0), invert_ofReal, ← hfr,
        h.closedFrame_of_ge hε hεR (by
          rw [abs_div, abs_neg, abs_one, le_div_iff₀ (abs_pos.2 hs0)]
          exact h4.le), div_div_cancel₀ (neg_ne_zero.2 one_ne_zero)]
    exact (h2 _).trans (congrArg₂ (fun z v => Ψ z v) Complex.ofReal_zero
      (funext fun i => Complex.ext rfl (hgr i).symm))
  · change Ψ z (g z) = Φ (invert z) (ξ (invert z))
    rw [hΨΦ z hz h0, hgξ z hz h0]
  · have h1 := congrFun hD z
    have hi := isInvertible_of_bijective (hb z hz)
    rw [Pi.add_apply, dbarOperator_gaugePotential_apply hs hz (hb z hz)
      ((hξs z hz).differentiableWithinAt (by simp))] at h1
    have h2 := congrArg (Φ z) h1
    rw [map_add, hi.self_apply_inverse, Pi.smul_apply, neckVector,
      ContinuousLinearMap.map_smul_of_tower, hi.self_apply_inverse, Pi.zero_apply, map_zero] at h2
    exact h2

/-- Admitted forms depend on finitely many values. -/
theorem exists_abs_sub_le_of_mem_discForms {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms x) : ∃ A N : ℝ, 0 ≤ A ∧ ∀ {u u' : ℂ → Vec} {δ : ℝ},
      (∀ z ∈ puncturedHalf x, ‖z‖ ≤ N → ‖u z - u' z‖ ≤ δ) → |q u - q u'| ≤ A * δ := by
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_eq hq
  obtain ⟨N, hN⟩ := (f.support.finite_toSet.image norm).bddAbove
  refine ⟨∑ z ∈ f.support, ‖f z‖, N, by positivity, fun {u u' δ} h => ?_⟩
  change |∑ z ∈ f.support, f z (u z) - ∑ z ∈ f.support, f z (u' z)| ≤ _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [← map_sub]
  exact ((f z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (h z (hf z hz) (hN (mem_image_of_mem _ hz))) (norm_nonneg _))

/-- The operators on the closed disc are linear. -/
theorem isLinearMap_closed (B : ℂ → Vec →L[ℝ] Vec) : IsLinearMap ℝ fun ξ : closedSectionSpace =>
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ := by
  have h (ξ : closedSectionSpace) : ContDiffOn ℝ ∞ ξ.1 (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) := by
    rw [puncturedHalf_elim0]
    exact ξ.2.2.1
  exact ⟨fun ξ η => dbarOperator_add (h ξ) (h η), fun a ξ => dbarOperator_smul (h ξ) a⟩

/-- The solutions on the closed disc of the equation glued from `C` and `C'` at the scale `ε`, with
translation at the neck as an additional unknown, in the trivialisation `Φ`. -/
def gluedKernel (C C' : EndOperator) (r : Vec) (R ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) :
    Submodule ℝ (closedSectionSpace × (Fin 1 → ℝ)) :=
  extendedKernel (isLinearMap_closed (gaugePotential Φ (closedPotential C C' ε)))
    (neckVector C' r R Φ)

/-- **Linear gluing** up to `η`.  Solutions `ξ` of the first equation and `ξ'` of the second one
correspond to the solution of the glued equation that is near `ξ` before the neck and, after
translation, near `ξ'` behind it. -/
def IsLinearGluing (C C' : EndOperator) (r : Vec) (R ε η : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec)
    (G : (halfPlaneSolutions C.frame C.potential r ×
      halfPlaneSolutions C'.frame C'.potential r) ≃ₗ[ℝ] gluedKernel C C' r R ε Φ) : Prop :=
  ∀ (ξ : halfPlaneSolutions C.frame C.potential r)
    (ξ' : halfPlaneSolutions C'.frame C'.potential r) (κ : ℝ), (∀ z ∈ upperHalf, ‖ξ.1 z‖ ≤ κ) →
      (∀ z ∈ upperHalf, ‖ξ'.1 z‖ ≤ κ) →
        IsGluedFrom r R ε (η * κ) ξ ξ' (fun z => Φ z ((G (ξ, ξ')).1.1.1 z)) ((G (ξ, ξ')).1.2 0)

/-- The equations of a framed operator are coordinates of its solutions. -/
theorem EndOperator.IsFramed.exists_equiv (h : C.IsFramed r) :
    ∃ F : halfPlaneSolutions C.frame C.potential r ≃ₗ[ℝ] (Fin C.index → ℝ),
      ∀ ξ i, F ξ i = C.forms i ξ := by
  have hQ : ∀ i, C.forms i ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := h.2.2.2.2.1
  exact ⟨.ofBijective (LinearMap.pi fun i => (isLinearMap_discForm (hQ i)).mk' _ ∘ₗ
    (halfPlaneSolutions C.frame C.potential r).subtype)
      ((isFraming_iff_bijective hQ).1 h.2.2.2).2, fun _ _ => rfl⟩

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}

/-- The values of the equations on translation at the neck. -/
def neckMatrix (C C' : EndOperator) (r : Vec) (R : ℝ) :
    Matrix (Fin (C.index + C'.index)) (Fin 1) ℝ :=
  Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
    (fun i => C'.forms i (neckVariation r R)) i

/-- The equations of the first operator on a solution of the glued equation. -/
theorem glued_castAdd (ξ : ℂ → Vec) (v : Fin 1 → ℝ) (i : Fin C.index) :
    (pairForms C C' ε Φ ξ + (neckMatrix C C' r R).mulVec v) (i.castAdd C'.index) =
      C.forms i fun z => Φ (ε * z) (ξ (ε * z)) := by
  simp [neckMatrix, pairForms, Matrix.mulVec, dotProduct]

/-- The equations of the second operator on a solution of the glued equation. -/
theorem glued_natAdd (ξ : ℂ → Vec) (v : Fin 1 → ℝ) (i : Fin C'.index) :
    (pairForms C C' ε Φ ξ + (neckMatrix C C' r R).mulVec v) (i.natAdd C.index) =
      C'.forms i (fun z => Φ (invert z) (ξ (invert z))) +
        v 0 * C'.forms i (neckVariation r R) := by
  simp [neckMatrix, pairForms, Matrix.mulVec, dotProduct, mul_comm]

/-- Equations that have a sign frame the operator. -/
theorem HasClosedSign.closedFrames {B : ℂ → Vec →L[ℝ] Vec} {b : Border (ℂ → Vec) (ℂ → Vec)}
    {s : ℤ} (h : HasClosedSign B b s) (hs : s ≠ 0) : ClosedFrames b B := by
  have := (TransportSign.isFraming h hs).1
  simp only [segment_start] at this
  exact this

/-- **Linear gluing exists** for a capping and a cocapping operator of a chord, at each small
scale. -/
theorem IsCapping.eventually_exists_isLinearGluing (h : HasMorseLinkChords K p)
    (hC : IsCapping J c C) (hC' : IsCocapping J c C') (hR : C'.IsStatic R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Φ, IsClosedGauge C C' ε Φ →
      ∃ G, IsLinearGluing C C' (c.radial J) R ε η Φ G := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasClosedSign h hC'
  obtain ⟨ε₀, hε₀, hκ⟩ := hκ R hR
  obtain ⟨R₀, hR₀⟩ := hC.exists_isOpposite hC'
  have h0 : Tendsto (fun ε : ℝ => 2 * √ε * R₀) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₀),
    h0.eventually_le_const one_pos,
    hR₀.eventually_isGluedFrom (hC.isCap h) (hC'.isCap h) hC'.2.2.2.2 hR hη]
    with ε hε hε' hεR hglue Φ hΦ
  replace hε : 0 < ε := hε
  have hb : ClosedFrames ⟨1, C.index + C'.index, neckVector C' (c.radial J) R Φ, pairForms C C' ε Φ,
      neckMatrix C C' (c.radial J) R⟩ (gaugePotential Φ (closedPotential C C' ε)) :=
    ((hκ ε ⟨hε, hε'⟩).2 Φ hΦ).closedFrames κ.ne_zero
  obtain ⟨E, hE⟩ := exists_equiv_extendedKernel (T0 := closedTargetSpace)
    (hD := isLinearMap_closed (gaugePotential Φ (closedPotential C C' ε))) hb
  obtain ⟨F, hF⟩ := hC.2.2.exists_equiv
  obtain ⟨F', hF'⟩ := hC'.2.2.2.1.exists_equiv
  let A : ((Fin C.index → ℝ) × (Fin C'.index → ℝ)) ≃ₗ[ℝ] (Fin (C.index + C'.index) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)
  refine ⟨((F.prodCongr F').trans A).trans E.symm, fun ξ ξ' κ hκ hκ' => ?_⟩
  set x := (((F.prodCongr F').trans A).trans E.symm) (ξ, ξ')
  have hx : E x = A (F ξ, F' ξ') := E.apply_symm_apply _
  rw [hE] at hx
  refine hglue (hΦ.isGluedSolution hR₀ hε hεR hC'.2.2.2.1.1.continuous x.1.1.2 ?_) ξ.2 ξ'.2
    (fun i => ?_) (fun i => ?_) hκ hκ'
  · have := mem_extendedKernel.1 x.2
    rwa [Fin.sum_univ_one] at this
  · refine (glued_castAdd (R := R) (r := c.radial J) x.1.1 x.1.2 i).symm.trans
      ((congrFun hx (i.castAdd _)).trans ?_)
    simp [A, hF]
  · refine (glued_natAdd (R := R) (r := c.radial J) x.1.1 x.1.2 i).symm.trans
      ((congrFun hx (i.natAdd _)).trans ?_)
    simp [A, hF']

/-- Solutions on the half plane are bounded. -/
theorem exists_norm_le_of_mem_halfPlaneSolutions {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} (hξ : ξ ∈ halfPlaneSolutions F B r) :
    ∃ κ : ℝ, ∀ z ∈ upperHalf, ‖ξ z‖ ≤ κ := by
  obtain ⟨hs, -⟩ := mem_halfPlaneSolutions.1 hξ
  obtain ⟨a, ha⟩ := hs.2.2.2.2
  obtain ⟨N, hN⟩ := ha.exists_norm_lt one_pos
  rw [← puncturedHalf_elim0]
  refine exists_norm_le_of_ends hs.2.1.continuousOn fun e => ?_
  obtain _ | i := e
  · refine ⟨1 + ‖a • r‖, N, fun w hw hwN => ?_⟩
    rw [endPoint_none]
    have := hN w hw (by simpa [endSign] using hwN)
    linarith [norm_le_norm_sub_add (ξ (Complex.exp w)) (a • r)]
  · exact i.elim0

/-- Matrices near one with a positive determinant have a positive determinant. -/
private theorem exists_det_pos {N : ℕ} {X₀ : Fin N → Fin N → ℝ} (h : 0 < (Matrix.of X₀).det) :
    ∃ ρ > 0, ∀ X : Fin N → Fin N → ℝ, (∀ i j, |X i j - X₀ i j| ≤ ρ) → 0 < (Matrix.of X).det := by
  have hc : Continuous fun X : Fin N → Fin N → ℝ => (Matrix.of X).det := continuous_id.matrix_det
  obtain ⟨ρ, hρ, h1⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc) X₀ h
  exact ⟨ρ / 2, half_pos hρ, fun X hX => h1 (((dist_pi_le_iff (half_pos hρ).le).2 fun i =>
    (dist_pi_le_iff (half_pos hρ).le).2 fun j => hX i j).trans_lt (half_lt_self hρ))⟩

/-- A pair of bases of the solutions of two equations. -/
def pairBasis (b : Fin C.index → halfPlaneSolutions C.frame C.potential r)
    (b' : Fin C'.index → halfPlaneSolutions C'.frame C'.potential r) :
    Fin (C.index + C'.index) →
      halfPlaneSolutions C.frame C.potential r × halfPlaneSolutions C'.frame C'.potential r :=
  Fin.append (fun i => (b i, 0)) fun i => (0, b' i)

/-- **Linear gluing carries the orientations** that the equations of two operators give to the
solutions to that which these equations give to the solutions of the glued equation. -/
theorem eventually_det_pos (hf : ∀ i, C.forms i ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    (hf' : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    {b : Fin C.index → halfPlaneSolutions C.frame C.potential r}
    (hb : 0 < (Matrix.of fun i j => C.forms i (b j)).det)
    {b' : Fin C'.index → halfPlaneSolutions C'.frame C'.potential r}
    (hb' : 0 < (Matrix.of fun i j => C'.forms i (b' j)).det) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Φ G, IsLinearGluing C C' r R ε η Φ G →
      0 < (Matrix.of fun i j => (pairForms C C' ε Φ (G (pairBasis b b' j)).1.1 +
        (neckMatrix C C' r R).mulVec (G (pairBasis b b' j)).1.2) i).det := by
  have hl (i) : IsLinearMap ℝ (C.forms i) := isLinearMap_discForm (hf i)
  have hl' (i) : IsLinearMap ℝ (C'.forms i) := isLinearMap_discForm (hf' i)
  obtain ⟨ρ, hρ, hdet⟩ := exists_det_pos (X₀ := fun i j => Fin.append
    (fun i => C.forms i (pairBasis b b' j).1) (fun i => C'.forms i (pairBasis b b' j).2) i) (by
      have h1 : (Matrix.of fun i j => Fin.append (fun i => C.forms i (pairBasis b b' j).1)
          (fun i => C'.forms i (pairBasis b b' j).2) i) = (Matrix.fromBlocks
            (Matrix.of fun i j => C.forms i (b j)) 0 0
            (Matrix.of fun i j => C'.forms i (b' j))).submatrix finSumFinEquiv.symm
              finSumFinEquiv.symm := by
        ext i j
        cases i using Fin.addCases <;> cases j using Fin.addCases <;>
          simp [pairBasis, (hl _).map_zero, (hl' _).map_zero]
      rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
      exact mul_pos hb hb')
  choose κ hκ using fun j =>
    exists_norm_le_of_mem_halfPlaneSolutions (pairBasis b b' j).1.2
  choose κ' hκ' using fun j =>
    exists_norm_le_of_mem_halfPlaneSolutions (pairBasis b b' j).2.2
  choose A N hA hN using fun i => exists_abs_sub_le_of_mem_discForms (hf i)
  choose A' N' hA' hN' using fun i => exists_abs_sub_le_of_mem_discForms (hf' i)
  set κ₀ := ∑ j, (|κ j| + |κ' j|) + 1
  set S := ∑ i, A i + ∑ i, A' i + 1
  have hκ₀ : 0 < κ₀ := by positivity
  have hS : 0 < S := by
    have h1 : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
    have h2 : 0 ≤ ∑ i, A' i := Finset.sum_nonneg fun i _ => hA' i
    positivity
  have h0 (N : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), √ε * N ≤ 1 :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => √ε * N) (𝓝[>] 0) (𝓝 0)).eventually_le_const one_pos
  refine ⟨ρ / (S * κ₀), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => h0 (N i),
    eventually_all.2 fun i => h0 (N' i)] with ε hε h1 h2 Φ G hG
  replace hε : 0 < ε := hε
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  have h3 : ρ / (S * κ₀) * κ₀ = ρ / S := by field_simp
  refine hdet _ fun i j => ?_
  have h4 := hG (pairBasis b b' j).1 (pairBasis b b' j).2 κ₀ (fun z hz => (hκ j z hz).trans ?_)
    fun z hz => (hκ' j z hz).trans ?_
  · rw [h3] at h4
    have h5 {a : ℝ} (ha : a ≤ S) : a * (ρ / S) ≤ ρ :=
      (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (mul_div_cancel₀ ρ hS.ne')
    cases i using Fin.addCases with
    | left i =>
      rw [glued_castAdd, Fin.append_left]
      refine (hN i fun z hz hzN => ?_).trans (h5 ?_)
      · have h6 := h4.1 (ε * z) (by
          rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
          exact mul_nonneg hε.le hz.1) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
          calc ε * ‖z‖ = √ε * (√ε * ‖z‖) := by rw [← mul_assoc, Real.mul_self_sqrt hε.le]
            _ ≤ √ε := mul_le_of_le_one_right hs.le
              ((mul_le_mul_of_nonneg_left hzN hs.le).trans (h1 i)))
        rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hε.ne')] at h6
      · have := Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ i)
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hA' i]
    | right i =>
      rw [glued_natAdd, Fin.append_right, ← smul_eq_mul, ← (hl' i).map_smul, ← (hl' i).map_add]
      refine (hN' i fun z hz hzN => ?_).trans (h5 ?_)
      · obtain ⟨hz, h0⟩ := mem_puncturedHalf_zero.1 hz
        have h6 := h4.2 (invert z) (invert_mem_upperHalf hz) (by
          rw [norm_invert, ← one_div, le_div_iff₀ (norm_pos_iff.2 h0)]
          exact (mul_le_mul_of_nonneg_left hzN hs.le).trans (h2 i))
        rwa [invert_invert h0] at h6
      · have := Finset.single_le_sum (fun i _ => hA' i) (Finset.mem_univ i)
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hA i]
  · have := Finset.single_le_sum (f := fun j => |κ j| + |κ' j|) (fun j _ => by positivity)
      (Finset.mem_univ j)
    linarith [le_abs_self (κ j), abs_nonneg (κ' j)]
  · have := Finset.single_le_sum (f := fun j => |κ j| + |κ' j|) (fun j _ => by positivity)
      (Finset.mem_univ j)
    linarith [le_abs_self (κ' j), abs_nonneg (κ j)]

end KnotContact

end
