/-
The anti-self-dual connections over the product of a sphere and a torus with almost equal areas, as
a family over a complex plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.KernelSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TranslateDistance

/-!
# The family of small solutions near the wall

Let the area of the torus be a little smaller than that of the sphere.  The small anti-self-dual
connections in the slice through the reducible connection correspond to the directions in the kernel
of the linearised equation, which is a complex plane.  Constant gauge transformations turn this
plane.  Each anti-self-dual connection is a translate of one of them, up to gauge transformations.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPlaneFamily r ε a`: the family `a` consists of these connections,
  with norms at most `ε`.

## Main results

* `FurtherProofs.InstantonKnot.exists_isPlaneFamily`: such families exist.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The small solutions near the wall**, parametrised by the non-zero vectors of a complex plane.
They are in the slice through the reducible connection, and each solution is a translate of one of
them. -/
structure IsPlaneFamily (r ε : ℝ)
    (a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) : Prop where
  isSmoothFamily : (wallLine r).toQuaternionBundle.forms.IsSmoothFamily {0}ᶜ a
  isSolution {v : ℂ × ℂ} (hv : v ≠ 0) : (wallLine r).toQuaternionBundle.IsSolution 0 (a v)
  isCoclosed {v : ℂ × ℂ} (hv : v ≠ 0) : (wallLine r).toQuaternionBundle.IsCoclosed 0 (a v)
  integral_eq_zero {v : ℂ × ℂ} (hv : v ≠ 0) (j : Fin 4) (hj : 2 ≤ j) :
    ∫ x, (a v x j).imI ∂(wallMetric r).volume = 0
  eLpNorm_le {v : ℂ × ℂ} (hv : v ≠ 0) :
    (eLpNorm (a v) 2 (wallMetric r).volume).toReal ≤ ε ∧
      (eLpNorm (a v) 4 (wallMetric r).volume).toReal ≤ ε
  apply_smul {v : ℂ × ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) : a (t • v) = a v
  apply_circle_smul {v : ℂ × ℂ} (hv : v ≠ 0) (c : Circle) : a ((c : ℂ) • v) = phaseForm c (a v)
  exists_norm_sub_le {v : ℂ × ℂ} (hv : v ≠ 0) : ∃ C : ℝ, ∀ v' ≠ 0, ∃ t : ℝ,
    ‖v - t • v'‖ ≤ C * (eLpNorm (fun x => a v x - a v' x) 2 (wallMetric r).volume).toReal
  exists_isGaugeEquivalent {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) : ∃ (τ : EuclideanSpace ℝ (Fin 2)),
      ∃ v ≠ 0, (wallLine r).toQuaternionBundle.IsGaugeEquivalent A (wallTranslate r τ (a v))

/-- A map from a space to the solutions of an equation, determined by its products with the space,
commutes with symmetries. -/
private theorem apply_eq_of_symmetry {G Y X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {W : Submodule ℝ Y} (e : G ≃L[ℝ] W) {ι : W → X} {R : X → X} {S : G → G}
    (hι : ∀ χ χ', ⟪ι χ, ι χ'⟫ = ⟪χ, χ'⟫) (hR : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫)
    (hS : ∀ v, R (ι (e v)) = ι (e (S v))) (hS' : Function.Surjective S) {u : W → X} {P : X → Prop}
    (hu : ∀ ψ ≠ 0, P (u ψ) ∧ ∃ s : ℝ, 0 < s ∧ ∀ χ, ⟪u ψ, ι χ⟫ = s * ⟪ψ, χ⟫)
    (hs : ∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) (hex : ∀ x, P x → ∃ ψ ≠ 0, u ψ = x)
    (hP : ∀ x, P x → P (R x)) {v : G} (hv : v ≠ 0) : u (e (S v)) = R (u (e v)) := by
  obtain ⟨h1, s, hs0, h2⟩ := hu (e v) (e.map_ne_zero_iff.2 hv)
  obtain ⟨ψ', hψ', h3⟩ := hex _ (hP _ h1)
  obtain ⟨-, s', hs', h4⟩ := hu ψ' hψ'
  have h5 : s' • ψ' = s • e (S v) := by
    refine ext_inner_right ℝ fun χ => ?_
    obtain ⟨v', rfl⟩ := (e.surjective.comp hS') χ
    rw [Function.comp_apply, real_inner_smul_left, real_inner_smul_left, ← h4, h3, ← hι, ← hS,
      ← hS, hR, hR, h2, hι]
  rw [← h3, ← hs ψ' s' hs', h5, hs _ s hs0]

/-- Products which determine a vector up to a factor bound the distance of the lines. -/
private theorem exists_norm_sub_smul_le {G Y X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {W : Submodule ℝ Y} (e : G ≃L[ℝ] W) {ι : W → X} {u : W → X}
    (hu : ∀ ψ ≠ 0, ∃ s : ℝ, 0 < s ∧ ∀ χ, ⟪u ψ, ι χ⟫ = s * ⟪ψ, χ⟫) {v : G} (hv : v ≠ 0)
    {N : G → ℝ} (hN : ∀ χ, ∃ C : ℝ, ∀ v' ≠ 0, |⟪u (e v) - u (e v'), ι χ⟫| ≤ C * N v') :
    ∃ C : ℝ, ∀ v' ≠ 0, ∃ t : ℝ, ‖v - t • v'‖ ≤ C * N v' := by
  have := e.toLinearEquiv.finiteDimensional
  let b := stdOrthonormalBasis ℝ W
  choose C hC using fun i => hN (b i)
  obtain ⟨s₀, hs₀, h0⟩ := hu (e v) (e.map_ne_zero_iff.2 hv)
  refine ⟨‖(e.symm : W →L[ℝ] G)‖ * (s₀⁻¹ * ∑ i, C i), fun v' hv' => ?_⟩
  obtain ⟨s, -, h1⟩ := hu (e v') (e.map_ne_zero_iff.2 hv')
  have h2 : ‖s₀ • e v - s • e v'‖ ≤ (∑ i, C i) * N v' := by
    rw [← b.sum_repr' (s₀ • e v - s • e v'), Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, real_inner_comm, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, ← h0, ← h1, ← inner_sub_left]
    exact hC i v' hv'
  refine ⟨s₀⁻¹ * s, ?_⟩
  have h3 : v - (s₀⁻¹ * s) • v' = (e.symm : W →L[ℝ] G) (s₀⁻¹ • (s₀ • e v - s • e v')) := by
    rw [smul_sub, inv_smul_smul₀ hs₀.ne', ← mul_smul, ContinuousLinearEquiv.coe_coe, map_sub,
      map_smul, e.symm_apply_apply, e.symm_apply_apply]
  rw [h3, mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs₀.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs₀.le)

/-- The same for vectors with representatives. -/
private theorem exists_norm_sub_smul_le_of_represents {G Y X S : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {W : Submodule ℝ Y} (e : G ≃L[ℝ] W)
    {ι : W → X} {u : W → X} {P : X → Prop}
    (hu : ∀ ψ ≠ 0, P (u ψ) ∧ ∃ s : ℝ, 0 < s ∧ ∀ χ, ⟪u ψ, ι χ⟫ = s * ⟪ψ, χ⟫) {v : G} (hv : v ≠ 0)
    {R : X → S → Prop} {w : X → S} (hw : ∀ J, P J → R J (w J)) {d : S → S → S}
    (hd : ∀ {J J' f f'}, R J f → R J' f' → R (J - J') (d f f')) {N : S → ℝ}
    (hN : ∀ χ, ∃ C : ℝ, ∀ J f, R J f → |⟪J, ι χ⟫| ≤ C * N f) :
    ∃ C : ℝ, ∀ v' ≠ 0, ∃ t : ℝ, ‖v - t • v'‖ ≤ C * N (d (w (u (e v))) (w (u (e v')))) := by
  refine exists_norm_sub_smul_le e (ι := ι) (fun ψ hψ => (hu ψ hψ).2) hv fun χ => ?_
  obtain ⟨C, hC⟩ := hN χ
  exact ⟨C, fun v' hv' => hC _ _ (hd (hw _ (hu _ (e.map_ne_zero_iff.2 hv)).1)
    (hw _ (hu _ (e.map_ne_zero_iff.2 hv')).1))⟩

variable {r : ℝ}

/-- The rotation of the one-forms with imaginary values. -/
private def turnMap (c : Circle) : ImaginaryForm 4 →ₗ[ℝ] ImaginaryForm 4 :=
  imaginaryPart.toLinearMap ∘ₗ mapForm 4 (lineTurn c).toLinearEquiv.toLinearMap ∘ₗ
    toForm.toLinearMap

private theorem toForm_turnMap (c : Circle) (a : ImaginaryForm 4) (i : Fin 4) :
    toForm (turnMap c a) i = lineTurn c (toForm a i) := by
  refine congrArg (fun b : FormSpace => b i) (toForm_imaginaryPart (n := 4)
    (a := mapForm 4 (lineTurn c).toLinearEquiv.toLinearMap (toForm a)) fun i => ?_)
  exact re_toForm a i

private theorem isParallel_turnMap (c : Circle) :
    IsParallel (wallLine r).toQuaternionBundle.imaginaryForms
      (wallLine r).toQuaternionBundle.imaginaryForms (turnMap c) :=
  QuaternionBundle.isParallel_imaginaryPart.comp
    (((wallLine r).isParallel_lineTurn c).forms.comp QuaternionBundle.isParallel_toForm)

private theorem inner_turnMap (c : Circle) (a b : ImaginaryForm 4) :
    ⟪turnMap c a, turnMap c b⟫ = ⟪a, b⟫ := by
  rw [← (toForm (n := 4)).inner_map_map, ← (toForm (n := 4)).inner_map_map a b, PiLp.inner_apply,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toForm_turnMap, toForm_turnMap]
  exact (lineTurn c).inner_map_map _ _

private theorem turnMap_lineForm (c : Circle) (b : PiLp 2 fun _ : Fin 4 => ℂ) :
    turnMap c (lineForm b) = lineForm ((c : ℂ) • b) := by
  refine (toForm (n := 4)).injective (PiLp.ext fun i => ?_)
  rw [toForm_turnMap, toForm_lineForm, toForm_lineForm, lineTurn_timesJ]
  rfl

/-- The inclusion of the kernel in the forms of class `L²_1`. -/
private def inclusion (r : ℝ) (χ : (wallLine r).toMetricBundle.formDeformation.ker) :
    (wallLine r).toQuaternionBundle.imaginaryForms.jets :=
  MetricBundle.mapJets (wallLine r).isParallel_lineForm χ.1

private theorem inner_inclusion (χ χ' : (wallLine r).toMetricBundle.formDeformation.ker) :
    ⟪inclusion r χ, inclusion r χ'⟫ = ⟪χ, χ'⟫ :=
  MetricBundle.inner_mapJets _ lineForm.inner_map_map _ _

variable {e : (ℂ × ℂ) ≃L[ℝ] (wallLine r).toMetricBundle.formDeformation.ker}
  (he : ∀ (c : ℂ) ψ, (wallLine r).toMetricBundle.forms.jetValue (e (c • ψ)).1
    =ᵐ[(wallMetric r).volume] fun x => c • (wallLine r).toMetricBundle.forms.jetValue (e ψ).1 x)
include he

private theorem mapJets_inclusion (c : Circle) (v : ℂ × ℂ) :
    MetricBundle.mapJets (isParallel_turnMap c) (inclusion r (e v)) =
      inclusion r (e ((c : ℂ) • v)) := by
  refine MetricBundle.injective_jetValue _ (Lp.ext ?_)
  filter_upwards [MetricBundle.coeFn_jetValue_mapJets (isParallel_turnMap c) (inclusion r (e v)),
    MetricBundle.coeFn_jetValue_mapJets (wallLine r).isParallel_lineForm (e v).1,
    MetricBundle.coeFn_jetValue_mapJets (wallLine r).isParallel_lineForm (e ((c : ℂ) • v)).1,
    he c v] with x h1 h2 h3 h4
  refine h1.trans ((congrArg (turnMap c) h2).trans ((turnMap_lineForm c _).trans ?_))
  exact (congrArg lineForm h4.symm).trans h3.symm

omit he in
/-- **Constant rotations** are gauge transformations. -/
theorem isGaugeEquivalent_phaseForm (c : Circle)
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    (wallLine r).toQuaternionBundle.IsGaugeEquivalent A (phaseForm c A) := by
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
        ((Circle.exp (-((c : ℂ).arg / 2)) : Circle) : ℂ) := contMDiff_const
  refine ⟨_, (wallLine r).coe_mem_gaugeGroup h1, funext fun x => PiLp.ext fun i => ?_⟩
  rw [LineBundle.gaugeTransform_coe _ h1 (ρ := 0) (fun i => ?_)]
  · have h2 : (Circle.exp (-((c : ℂ).arg / 2)))⁻¹ ^ 2 = c := by
      rw [← Circle.exp_neg, pow_two, ← Circle.exp_add, neg_neg, add_halves, Circle.exp_arg]
    rw [h2]
    simp [phaseForm]
  · rw [frameDeriv_fun_const]
    simp

omit he in
/-- Rotations of solutions. -/
private theorem isSolution_phaseForm (c : Circle)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) :
    (wallLine r).toQuaternionBundle.IsSolution 0 (phaseForm c A) := by
  obtain ⟨u, hu, h⟩ := isGaugeEquivalent_phaseForm (r := r) c A
  rw [← h]
  exact hA.gaugeTransform hu fun x i => by simp

omit he in
/-- Rotations of forms in the slice through the reducible connection. -/
private theorem isCoclosed_zero_phaseForm (c : Circle)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsCoclosed 0 A) :
    (wallLine r).toQuaternionBundle.IsCoclosed 0 (phaseForm c A) := by
  have h2 : wallForm 0 = 0 := by
    refine funext fun x => PiLp.ext fun i => (wallForm_apply 0 x i).trans ?_
    fin_cases i <;> simp
  rw [← h2] at hA ⊢
  exact isCoclosed_phaseForm c hA

omit he in
private theorem isWallZero_mapJets {K : ℝ≥0} {h : IsWallBound r K} (c : Circle)
    {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets} (hJ : IsWallZero h J) :
    IsWallZero h (MetricBundle.mapJets (isParallel_turnMap c) J) := by
  have h0 := hJ.exists_isJet
  obtain ⟨w, hw, hs, hc⟩ := h0
  have h1 : (fun x => toForm (turnMap c (w x))) = phaseForm c fun x => toForm (w x) :=
    funext fun x => PiLp.ext fun i => toForm_turnMap c (w x) i
  have h2 : (wallLine r).toQuaternionBundle.IsSolution 0 fun x => toForm (turnMap c (w x)) := by
    rw [h1]
    exact isSolution_phaseForm c hs
  have h3 : (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (turnMap c (w x)) := by
    rw [h1]
    exact isCoclosed_zero_phaseForm c hc
  have h4 (j : Fin 4) (hj : 2 ≤ j) :
      ∫ x, (toForm (turnMap c (w x)) j).imI ∂(wallMetric r).volume = 0 := by
    refine (integral_congr_ae ?_).trans (hJ.integral_eq_zero hj)
    filter_upwards [hw.fst_ae_eq] with x hx
    have h5 : (toForm (turnMap c (w x)) j).imI = (toForm (w x) j).imI := by
      rw [toForm_turnMap]
      rfl
    exact h5.trans (congrArg (fun a : ImaginaryForm 4 => (toForm a j).imI) hx.symm)
  have h5 := hw.mapJet (isParallel_turnMap c)
  exact isWallZero_of_isSolution (w := fun x => turnMap c (w x)) h5 h2 h3 h4

omit he in
/-- The rotations of the forms of class `L²_1`. -/
private def turn (r : ℝ) (c : Circle) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets) :
    (wallLine r).toQuaternionBundle.imaginaryForms.jets :=
  MetricBundle.mapJets (isParallel_turnMap c) J

omit he in
private theorem inner_turn (c : Circle)
    (J J' : (wallLine r).toQuaternionBundle.imaginaryForms.jets) :
    ⟪turn r c J, turn r c J'⟫ = ⟪J, J'⟫ :=
  MetricBundle.inner_mapJets _ (inner_turnMap c) J J'

omit he in
private theorem norm_turn (c : Circle) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets) :
    ‖turn r c J‖ = ‖J‖ :=
  MetricBundle.norm_mapJets_eq _ (inner_turnMap c) J

omit he in
private theorem surjective_circle (c : Circle) :
    Function.Surjective fun v : ℂ × ℂ => (c : ℂ) • v :=
  fun v => ⟨(c : ℂ)⁻¹ • v, smul_inv_smul₀ (Circle.coe_ne_zero c) v⟩

/-- **The solutions for rotated vectors** are rotated. -/
private theorem apply_circle {K : ℝ≥0} {h : IsWallBound r K} {η : ℝ}
    {u : (wallLine r).toMetricBundle.formDeformation.ker →
      (wallLine r).toQuaternionBundle.imaginaryForms.jets}
    (hu : ∀ ψ ≠ 0, (‖u ψ‖ < η ∧ IsWallZero h (u ψ)) ∧ ∃ s : ℝ, 0 < s ∧ ∀ χ,
      ⟪u ψ, inclusion r χ⟫ = s * ⟪ψ, χ⟫)
    (hs : ∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ)
    (hex : ∀ J, ‖J‖ < η ∧ IsWallZero h J → ∃ ψ ≠ 0, u ψ = J) (c : Circle) {v : ℂ × ℂ}
    (hv : v ≠ 0) : u (e ((c : ℂ) • v)) = turn r c (u (e v)) :=
  apply_eq_of_symmetry (W := (wallLine r).toMetricBundle.formDeformation.ker)
    (ι := inclusion r) (u := u) (R := turn r c) (S := fun v => (c : ℂ) • v)
    (P := fun J => ‖J‖ < η ∧ IsWallZero h J) e inner_inclusion (inner_turn c)
    (mapJets_inclusion he c) (surjective_circle c) hu hs hex
    (fun J hJ => ⟨(norm_turn c J).trans_lt hJ.1, isWallZero_mapJets c hJ.2⟩) hv

omit he

/-- The products with the forms in the kernel are continuous in `L²`. -/
private theorem exists_abs_inner_inclusion_le
    (χ : (wallLine r).toMetricBundle.formDeformation.ker) :
    ∃ C : ℝ, ∀ (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets) w,
      (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w →
        |⟪J, inclusion r χ⟫| ≤ C * (eLpNorm w 2 (wallMetric r).volume).toReal := by
  have h1 := (hasConstantCurvature_wallLine r).exists_isJet_typeForm
    (isSurfaceTimesPlane_wallMetric r) (by simp) (by norm_num) (by positivity) χ.2
  obtain ⟨f, -, hf, -⟩ := h1
  exact (hf.mapJet (wallLine r).isParallel_lineForm).exists_abs_inner_le (X := inclusion r χ)

private theorem map_ne_zero {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {W : Submodule ℝ Y} (e : (ℂ × ℂ) ≃L[ℝ] W) {v : ℂ × ℂ} (hv : v ≠ 0) : e v ≠ 0 :=
  e.map_ne_zero_iff.2 hv

private theorem contDiffOn_comp {Y X : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {W : Submodule ℝ Y} (e : (ℂ × ℂ) ≃L[ℝ] W)
    {u : W → X} (hu : ContDiffOn ℝ ∞ u {0}ᶜ) : ContDiffOn ℝ ∞ (fun v => u (e v)) {0}ᶜ :=
  hu.comp e.contDiff.contDiffOn fun _ hv => map_ne_zero e hv

/-- The norms of a form of class `L²_1`. -/
private theorem toReal_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {K : ℝ≥0} (hK : F.imaginaryForms.IsEmbedded K)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w)
    {η ε : ℝ} (hJ : ‖J‖ < η) (hη : (K + 1) * η ≤ ε) :
    (eLpNorm (fun x => toForm (w x)) 2 T.volume).toReal ≤ ε ∧
      (eLpNorm (fun x => toForm (w x)) 4 T.volume).toReal ≤ ε := by
  have h0 (p : ℝ≥0∞) : eLpNorm (fun x => toForm (w x)) p T.volume = eLpNorm w p T.volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => toForm.norm_map (w x))
  have h1 := hw.eLpNorm_le.1
  have h2 := (eLpNorm_congr_ae hw.fst_ae_eq).symm.trans_le (hK J)
  have h3 : K * ‖J‖ₑ = ((K * ‖J‖₊ : ℝ≥0) : ℝ≥0∞) := by rw [enorm_eq_nnnorm, ENNReal.coe_mul]
  have h4 : (0 : ℝ) ≤ ‖J‖ := norm_nonneg J
  have h5 : (K : ℝ) * ‖J‖ ≤ K * η := mul_le_mul_of_nonneg_left hJ.le K.coe_nonneg
  have h6 : 0 ≤ (K : ℝ) * η := mul_nonneg K.coe_nonneg (h4.trans hJ.le)
  rw [h0, h0]
  refine ⟨(ENNReal.toReal_le_coe_of_le_coe h1).trans ?_,
    (ENNReal.toReal_le_coe_of_le_coe (h2.trans_eq h3)).trans ?_⟩
  · rw [coe_nnnorm]
    linarith
  · rw [NNReal.coe_mul, coe_nnnorm]
    linarith

private theorem apply_symm {Y X : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {W : Submodule ℝ Y} (e : (ℂ × ℂ) ≃L[ℝ] W) {P : X → Prop} {u : W → X}
    (hex : ∀ J, P J → ∃ ψ ≠ 0, u ψ = J) {J : X} (hJ : P J) : ∃ v ≠ 0, u (e v) = J := by
  obtain ⟨ψ, hψ, h⟩ := hex J hJ
  exact ⟨e.symm ψ, e.symm.map_ne_zero_iff.2 hψ, by rw [e.apply_symm_apply, h]⟩

private theorem apply_smul {Y X : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {W : Submodule ℝ Y} (e : (ℂ × ℂ) ≃L[ℝ] W) {u : W → X}
    (hs : ∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) (v : ℂ × ℂ) {t : ℝ} (ht : 0 < t) :
    u (e (t • v)) = u (e v) := by
  rw [map_smul, hs _ t ht]

private theorem eLpNorm_toForm_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w w' : X → ImaginaryForm 4) (p : ℝ≥0∞) :
    eLpNorm (fun x => toForm (w x) - toForm (w' x)) p μ = eLpNorm (fun x => w x - w' x) p μ :=
  eLpNorm_congr_norm_ae (.of_forall fun x => by rw [← map_sub, LinearIsometry.norm_map])

section Existence

variable {K : ℝ≥0} {h : IsWallBound r K} {η : ℝ}
  {u : (wallLine r).toMetricBundle.formDeformation.ker →
    (wallLine r).toQuaternionBundle.imaginaryForms.jets}
  {w : (wallLine r).toQuaternionBundle.imaginaryForms.jets →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4}
  (hw : ∀ J, IsWallZero h J → (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 (w J) ∧
    (wallLine r).toQuaternionBundle.IsSolution 0 (fun x => toForm (w J x)) ∧
    (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (w J x))
  (hu : ∀ ψ ≠ 0, (‖u ψ‖ < η ∧ IsWallZero h (u ψ)) ∧ ∃ s : ℝ, 0 < s ∧ ∀ χ,
    ⟪u ψ, inclusion r χ⟫ = s * ⟪ψ, χ⟫)
include hw hu

/-- The distance of the solutions in `L²`. -/
private theorem exists_norm_sub_le
    (e : (ℂ × ℂ) ≃L[ℝ] (wallLine r).toMetricBundle.formDeformation.ker) {v : ℂ × ℂ}
    (hv : v ≠ 0) : ∃ C : ℝ, ∀ v' ≠ 0, ∃ t : ℝ, ‖v - t • v'‖ ≤
      C * (eLpNorm (fun x => w (u (e v)) x - w (u (e v')) x) 2 (wallMetric r).volume).toReal :=
  exists_norm_sub_smul_le_of_represents e (ι := inclusion r)
    (P := fun J => ‖J‖ < η ∧ IsWallZero h J)
    (R := fun J f => (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 f) (w := w)
    (d := fun f f' x => f x - f' x) (N := fun f => (eLpNorm f 2 (wallMetric r).volume).toReal)
    hu hv (fun J hJ => (hw J hJ.2).1) (fun h h' => h.sub h') exists_abs_inner_inclusion_le

omit hu in
/-- The representatives of rotated forms. -/
private theorem representative_turn (c : Circle)
    {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets} (hJ : IsWallZero h J) :
    (fun x => toForm (w (turn r c J) x)) = phaseForm c fun x => toForm (w J x) := by
  have h1 := (hw _ (isWallZero_mapJets c hJ)).1
  have h2 := (hw J hJ).1.mapJet (isParallel_turnMap c)
  have h3 : w (turn r c J) = fun x => turnMap c (w J x) := h1.section_eq h2
  rw [h3]
  exact funext fun x => PiLp.ext fun i => toForm_turnMap c (w J x) i

omit hu in
/-- The norms of the representatives. -/
private theorem eLpNorm_representative_le {ε : ℝ} (hη : (K + 1) * η ≤ ε)
    {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets} (hJ : IsWallZero h J)
    (hJη : ‖J‖ < η) : (eLpNorm (fun x => toForm (w J x)) 2 (wallMetric r).volume).toReal ≤ ε ∧
      (eLpNorm (fun x => toForm (w J x)) 4 (wallMetric r).volume).toReal ≤ ε :=
  toReal_eLpNorm_le h.isSliceBound.isEmbedded (hw J hJ).1 hJη hη

omit hu in
/-- The representatives are orthogonal to the harmonic forms. -/
private theorem integral_representative {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets}
    (hJ : IsWallZero h J) (j : Fin 4) (hj : 2 ≤ j) :
    ∫ x, (toForm (w J x) j).imI ∂(wallMetric r).volume = 0 := by
  refine (integral_congr_ae ?_).trans (hJ.integral_eq_zero hj)
  filter_upwards [(hw J hJ).1.fst_ae_eq] with x hx
  exact congrArg (fun a : ImaginaryForm 4 => (toForm a j).imI) hx.symm

variable {ε : ℝ}
  (hs : ∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ)
  (hex : ∀ J, ‖J‖ < η ∧ IsWallZero h J → ∃ ψ ≠ 0, u ψ = J) (hη : (K + 1) * η ≤ ε)
  (hd : ContDiffOn ℝ ∞ u {0}ᶜ)
  (hall : ∀ A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace,
    (wallLine r).toQuaternionBundle.IsSolution 0 A →
      ∃ (τ : EuclideanSpace ℝ (Fin 2)) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets)
        (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4), ‖J‖ < η ∧
        IsWallZero h J ∧ (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
        (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
          (wallTranslate r τ fun x => toForm (w x)))

include hd in
private theorem isSmoothFamily_representative :
    (wallLine r).toQuaternionBundle.forms.IsSmoothFamily {0}ᶜ
      fun (v : ℂ × ℂ) x => toForm (w (u (e v)) x) := by
  refine QuaternionBundle.isParallel_toForm.isSmoothFamily
    (QuaternionBundle.isSmoothFamily_of_isJet (by simp) h.isSliceBound.isEmbedded
      isOpen_compl_singleton (contDiffOn_comp e hd)
      (fun v hv => (hw _ (hu _ (map_ne_zero e hv)).1.2).1) fun v hv => ?_)
  have h2 := (hw _ (hu _ (map_ne_zero e hv)).1.2).2
  exact ⟨h2.2, h2.1⟩

omit hu in
include hex hall in
private theorem exists_representative {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 →
    FormSpace} (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) :
    ∃ (τ : EuclideanSpace ℝ (Fin 2)), ∃ v ≠ 0, (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
      (wallTranslate r τ fun x => toForm (w (u (e v)) x)) := by
  have h0 := hall A hA
  obtain ⟨τ, J, w', hJ, hJ', hw', h1⟩ := h0
  refine ⟨τ, ?_⟩
  have h2 := apply_symm (W := (wallLine r).toMetricBundle.formDeformation.ker) e
    (P := fun J => ‖J‖ < η ∧ IsWallZero h J) (u := u) hex (J := J) ⟨hJ, hJ'⟩
  have h4 : w J = w' := (hw _ hJ').1.section_eq hw'
  refine h2.imp fun v h3 => ⟨h3.1, ?_⟩
  have h5 : (fun x => toForm (w (u (e v)) x)) = fun x => toForm (w' x) :=
    (congrArg (fun J x => toForm (w J x)) h3.2).trans (congrArg (fun w x => toForm (w x)) h4)
  exact (congrArg (fun a => (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
    (wallTranslate r τ a)) h5).mpr h1

include he hs hex hη hd hall in
/-- **The family of all small solutions.** -/
private theorem isPlaneFamily : IsPlaneFamily r ε fun v x => toForm (w (u (e v)) x) where
  isSmoothFamily := isSmoothFamily_representative hw hu hd
  isSolution {v} hv := (hw _ (hu _ (map_ne_zero e hv)).1.2).2.1
  isCoclosed {v} hv := (hw _ (hu _ (map_ne_zero e hv)).1.2).2.2
  integral_eq_zero {v} hv := integral_representative hw (hu _ (map_ne_zero e hv)).1.2
  eLpNorm_le {v} hv := eLpNorm_representative_le hw hη (hu _ (map_ne_zero e hv)).1.2
    (hu _ (map_ne_zero e hv)).1.1
  apply_smul {v} _ t ht := congrArg (fun J x => toForm (w J x)) (apply_smul e hs v ht)
  apply_circle_smul {v} hv c :=
    (congrArg (fun J x => toForm (w J x)) (apply_circle he hu hs hex c hv)).trans
      (representative_turn hw c (hu _ (map_ne_zero e hv)).1.2)
  exists_norm_sub_le {v} hv := by
    have h1 := exists_norm_sub_le hw hu e hv
    refine h1.imp fun C hC v' hv' => ?_
    rw [eLpNorm_toForm_sub]
    exact hC v' hv'
  exists_isGaugeEquivalent {A} hA := exists_representative hw hex hall hA

end Existence

/-- **The small solutions near the wall**, which are all solutions up to translations and gauge
transformations. -/
theorem exists_isPlaneFamily (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, IsWallBound r K → ∃ a, IsPlaneFamily r ε a := by
  obtain ⟨η₁, hη₁, h1⟩ := exists_isWallZero K
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hη : 0 < min η₁ (ε / (K + 1)) := lt_min hη₁ (div_pos hε hK)
  obtain ⟨δ₁, hδ₁, h2⟩ := h1 _ ⟨hη, min_le_left _ _⟩
  obtain ⟨δ₂, hδ₂, h3⟩ := exists_isWallZero_of_isSolution K
    (η := (min η₁ (ε / (K + 1)) / 2).toNNReal) (Real.toNNReal_pos.2 (half_pos hη))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr h => ?_⟩
  have h4 := h2 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ h
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := h4
  have h5 := exists_kernelEquiv r
  obtain ⟨e, he⟩ := h5
  have h6 (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets) :
      ∃ w, IsWallZero h J → (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
        (wallLine r).toQuaternionBundle.IsSolution 0 (fun x => toForm (w x)) ∧
        (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (w x) := by
    by_cases hJ : IsWallZero h J
    · exact hJ.exists_isJet.imp fun w hw _ => hw
    · exact ⟨0, fun h => (hJ h).elim⟩
  choose w hw using h6
  refine ⟨_, isPlaneFamily (η := min η₁ (ε / (K + 1))) he hw
    (fun ψ hψ => ⟨⟨(hu2 ψ hψ).1, (hu2 ψ hψ).2.1⟩, (hu2 ψ hψ).2.2⟩) hu3
    (fun J hJ => hu4 J hJ.1 hJ.2) ?_ hu1 fun A hA => ?_⟩
  · rw [← le_div_iff₀' hK]
    exact min_le_right _ _
  · have h7 := h3 r hr.1.le (hr.2.trans_le (min_le_right _ _)) h A hA
    obtain ⟨τ, J, w', hJ, h8⟩ := h7
    refine ⟨τ, J, w', hJ.trans_lt ?_, h8⟩
    rw [Real.coe_toNNReal _ (half_pos hη).le]
    exact half_lt_self hη

end FurtherProofs.InstantonKnot
