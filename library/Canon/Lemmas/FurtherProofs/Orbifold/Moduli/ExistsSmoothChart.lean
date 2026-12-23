/-
Smooth parametrisations of the solutions over an orbifold near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TranslateOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.FamilyJets
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.GaugeDirections
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.SmoothChart
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.ZeroFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.BracketComm

/-!
# Smooth parametrisations of the solutions over an orbifold near a given one

The solutions near a regular solution are, up to gauge equivalence, its sums with the small zeros of
the equation with gauge fixing.  A parametrisation of these zeros which is smooth in the Sobolev
space `L²_1` gives a smooth parametrisation of the solutions.

## Main results

* `Perturbation.toForm_sliceDeriv_succ`: the linearised equation at a sum.
* `Perturbation.hasFDerivAt_coordinates`: the derivatives of coordinates.
* `Perturbation.locallyLipschitzOn`: distances of solutions.
* `QuaternionBundle.Ends.IsRegularUpTo.exists_isSmoothChart_of_isZeroChart`: smooth
  parametrisations.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Function Module Filter Metric
open FurtherProofs.PropertyP (FormSpace formBracket_apply_succ_comm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsOrbitChart IsZeroChart
  exists_isOrbitChart_of_zeros imaginaryBracket imaginaryPart_toForm innerCoordinates
  innerCoordinates_apply toForm toForm_imaginaryBracket)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {A : M → FormSpace} {C : ℝ≥0}

omit [SigmaCompactSpace M] in
/-- **The linearised equation at a sum** of the connection `A` and a form.  The gauge fixing
condition is that of `A`. -/
theorem Perturbation.toForm_sliceDeriv_succ {B : M → FormSpace} {w v : M → ImaginaryForm 4}
    {J K : F.imaginaryForms.jets} (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hJ : F.imaginaryForms.IsJet J.1 w)
    (hB : F.IsConnection B) (hb' : ∃ K, ∀ x, ‖B x‖ ≤ K) (hBA : B = A + fun x => toForm (w x))
    (hK : F.imaginaryForms.IsJet K.1 v) : ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      toForm (P.sliceDeriv hB hb' hC 0 K x) i.succ =
        toForm (P.sliceDeriv hA hb hC J K x) i.succ := by
  subst hBA
  set D := F.deformationOperator hA hb K
  set b := MetricBundle.jetProduct hC imaginaryBracket
  set R := P.jetDeriv hA hC J K
  have h0 : P.sliceDeriv hA hb hC J K = D + (1 / 2 : ℝ) • (b J K + b K J) + R := rfl
  rw [h0]
  filter_upwards [P.toForm_sliceDeriv hB hb' hC hK,
    Lp.coeFn_add (D + (1 / 2 : ℝ) • (b J K + b K J)) R,
    Lp.coeFn_add D ((1 / 2 : ℝ) • (b J K + b K J)), Lp.coeFn_smul (1 / 2 : ℝ) (b J K + b K J),
    Lp.coeFn_add (b J K) (b K J), QuaternionBundle.toForm_deformationOperator hA hb hK,
    MetricBundle.coeFn_jetProduct hC imaginaryBracket J K,
    MetricBundle.coeFn_jetProduct hC imaginaryBracket K J,
    toForm_jetDeriv (P := P) hA hC hJ hK, hJ.fst_ae_eq, hK.fst_ae_eq]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 i
  have h10 : F.imaginaryForms.jetValue J x = w x := h10
  have h11 : F.imaginaryForms.jetValue K x = v x := h11
  have h6 : toForm (D x) = F.deformation A (fun y => toForm (v y)) x := h6
  have h9 : toForm (R x) = P.deriv (A + fun y => toForm (w y)) (fun y => toForm (v y)) x := h9
  rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.add_apply, h7, h8, h10, h11]
  simp only [map_add, map_smul, toForm_imaginaryBracket]
  rw [h6, h9, QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq, Pi.add_apply,
    map_add]
  simp only [PiLp.add_apply, PiLp.smul_apply, _root_.add_apply,
    formBracket_apply_succ_comm (toForm (v x))]
  module

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

/-- **The orbits near a solution**, for a given parametrisation of the small solutions. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isOrbitChart_of_isZeroChart
    (hW : W.IsRegularUpTo P k)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    (hC : F.imaginaryForms.IsEmbedded C) {r : ℝ} (hr : 0 < r) {U : Set F.imaginaryForms.jets}
    {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
    (hj : IsZeroChart (fun J => P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hC J = 0)
      U r j) :
    ∃ r' > 0, r' ≤ r ∧ ∃ γ : EuclideanSpace ℝ (Fin k) →
      P.problem.SolutionSpace (W.ofDimension P.problem x k), γ 0 = z ∧
        (∀ s ∈ ball 0 r', F.theory.IsTranslate (z.parameter, z.field) ((), j s)
          ((γ s).parameter, (γ s).field)) ∧
        IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) (ball 0 r') γ := by
  choose O hO using fun z => W.exists_isSlice (fun k => (hW.isMorse k).isRegular) hM (x := x)
    (d := k) (P := P) z hC
  have hreg := fun z : P.problem.SolutionSpace (W.ofDimension P.problem x k) =>
    hW.isRegularPoint le_rfl z
  let t (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    (v : Unit × F.imaginaryForms.jets)
    (y : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : Prop :=
      F.theory.IsTranslate (z.parameter, z.field) v (y.parameter, y.field)
  have ht0 (z) : t z 0 z := Theory.isTranslate_zero (𝒯 := F.theory) (z.parameter, z.field)
  have ht (z v y y') (h : t z v y) (h' : t z v y') : y = y' := by
    have h0 := Theory.IsTranslate.eq h h'
    exact Problem.SolutionSpace.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  have hj0 : ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), s ∈ ball 0 r := ball_mem_nhds 0 hr
  have hjs {s} (hs : s ∈ ball 0 r) : ContDiffAt ℝ 1 j s :=
    (hj.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hs)).of_le (by exact_mod_cast le_top)
  have hder : Injective (fderiv ℝ (fun s => ((), j s)) 0) := fun v v' h => by
    have h1 := (hasFDerivAt_const () (0 : EuclideanSpace ℝ (Fin k))).prodMk
      ((hjs (mem_ball_self hr)).differentiableAt one_ne_zero).hasFDerivAt
    rw [h1.fderiv] at h
    exact hj.injective_fderiv (mem_ball_self hr) (congrArg Prod.snd h)
  have himage (V : Set (EuclideanSpace ℝ (Fin k))) (hV : V ∈ 𝓝 0) :
      ∀ᶠ v : Unit × F.imaginaryForms.jets in 𝓝 0, ((P.sliceMap z.isSolution.isField.1
        z.isSolution.isField.2 hC v.2, ()) : _ × Unit) = 0 → v ∈ (fun s => ((), j s)) '' V := by
    filter_upwards [(continuous_snd.tendsto' (0 : Unit × F.imaginaryForms.jets) 0 rfl).eventually
      (hj.eventually_mem_image hV)] with v hv hv0
    obtain ⟨s, hs, hsv⟩ := hv (congrArg Prod.fst hv0)
    exact ⟨s, hs, Prod.ext rfl hsv⟩
  obtain ⟨r', hr', γ, hγ0, hγ, h⟩ := exists_isOrbitChart_of_zeros
    (t := t) (fun z => (hO z).toIsTranslateChart) ht0
    (fun z v y y' h h' => ⟨1, (one_smul _ y).trans (ht z v y y' h h')⟩) (z := z)
    (θ := fun s => ((), j s)) (Prod.ext rfl hj.apply_zero)
    (hj0.mono fun s hs => ⟨contDiffAt_const.prodMk (hjs hs), Prod.ext (hj.apply hs) rfl⟩)
    ⟨_, ball_mem_nhds 0 hr, fun s hs u hu h => hj.injOn hs hu (congrArg Prod.snd h)⟩ hder himage
    (Perturbation.exists_coordinates_of_isSlice hreg hC (hO z) (ht0 z) (ht z) rfl)
  exact ⟨min r r', lt_min hr hr', min_le_left _ _, γ, hγ0,
    fun s hs => hγ s (ball_subset_ball (min_le_right _ _) hs),
    h.mono isOpen_ball (ball_subset_ball (min_le_right _ _))⟩

section

variable {K : Set (Unit × (M → FormSpace))} {z : Unit × (M → FormSpace)}
  {V : Set (EuclideanSpace ℝ (Fin k))} {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}
  {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets} {s u v : EuclideanSpace ℝ (Fin k)}
  (hV : IsOpen V) (hC : F.imaginaryForms.IsEmbedded C)
  (hγ : ∀ s ∈ V, F.theory.IsTranslate z ((), j s) ((γ s).parameter, (γ s).field))
include hC hγ

omit [T2Space M] [SigmaCompactSpace M] in
private theorem edist_le (hs : s ∈ V) (hu : u ∈ V) :
    edist (γ s) (γ u) ≤ (max 1 C : ℝ≥0) * edist (j s) (j u) := by
  refine (Problem.SolutionSpace.edist_le_of_isTranslate (𝒯 := F.theory) hC (hγ s hs)
    (hγ u hu)).trans_eq (congrArg _ ?_)
  rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
  rfl

include hV

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The derivatives of coordinates** in a family of solutions which are sums of one connection and
of forms. -/
theorem Perturbation.hasFDerivAt_coordinates (hs : s ∈ V) (hj : DifferentiableAt ℝ j s) :
    HasFDerivAt (fun u => Problem.coordinates k (γ s) (γ u))
      (innerCoordinates (P.frameValue k (γ s).field) ∘L F.imaginaryForms.jetValue ∘L fderiv ℝ j s)
      s := by
  have h1 : (fun u => Problem.coordinates k (γ s) (γ u)) =ᶠ[𝓝 s] fun u =>
      innerCoordinates (P.frameValue k (γ s).field) (F.imaginaryForms.jetValue (j u - j s)) := by
    filter_upwards [hV.mem_nhds hs] with u hu
    rw [Perturbation.coordinates_eq ((edist_le hC hγ hs hu).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top _ _))).ne, innerCoordinates_apply]
    exact congrArg (WithLp.toLp 2) (funext fun i => congrArg _
      (Theory.IsTranslate.difference_eq (hγ s hs) (hγ u hu)))
  exact ((innerCoordinates (P.frameValue k (γ s).field)).hasFDerivAt.comp s
    (F.imaginaryForms.jetValue.hasFDerivAt.comp s
      (hj.hasFDerivAt.sub_const (j s)))).congr_of_eventuallyEq h1

omit [T2Space M] [SigmaCompactSpace M] in
/-- The derivatives of coordinates in one direction. -/
theorem Perturbation.transition_apply (hs : s ∈ V) (hj : DifferentiableAt ℝ j s) :
    Problem.transition γ s v = innerCoordinates (P.frameValue k (γ s).field)
      (F.imaginaryForms.jetValue (fderiv ℝ j s v)) :=
  DFunLike.congr_fun (Perturbation.hasFDerivAt_coordinates hV hC hγ hs hj).fderiv v

omit hV [T2Space M] [SigmaCompactSpace M] in
/-- Smooth families of solutions are Lipschitz. -/
theorem Perturbation.locallyLipschitzOn (hj : ∀ s ∈ V, ContDiffAt ℝ 1 j s) :
    LocallyLipschitzOn V γ := fun s hs => by
  obtain ⟨B, S, hS, hB⟩ := (hj s hs).exists_lipschitzOnWith
  refine ⟨max 1 C * B, S ∩ V, inter_mem (mem_nhdsWithin_of_mem_nhds hS) self_mem_nhdsWithin,
    fun u hu u' hu' => (edist_le hC hγ hu.2 hu'.2).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hB hu.1 hu'.1) _

end

omit [SigmaCompactSpace M] in
/-- Variations of a solution in a slice through another one are sums of tangent vectors and of
covariant derivatives. -/
private theorem exists_eq_add_covForm {B : M → FormSpace} {w v : M → ImaginaryForm 4}
    {J K : F.imaginaryForms.jets} (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hJ : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) (h0 : P.sliceDeriv hA hb hC J K = 0)
    (hBA : B = A + fun x => toForm (w x)) (hB : P.problem.IsSolution ((), B))
    (h : P.IsRegularPoint k B) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hx : B ∈ W.withLimits x) :
    ∃ ξ, F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧ ∀ x, toForm (v x) =
      ∑ i, innerCoordinates (P.frameValue k B) (F.imaginaryForms.jetValue K) i •
        toForm ((P.problem.frameAt ((), B) k i).2.1 x) + F.covForm B ξ x := by
  obtain ⟨c, hc⟩ := W.exists_hasGap hM (fun k B _ f hf hf0 h0 =>
    (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace f, hf0⟩ h0) hB.isField.1 hx
  have hsol : F.IsSolution P.toFun B := Family.isSolution_of_metric_eq_one
    (fun _ => rfl) (P.family_term ()).symm hB
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound
    fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  rw [innerCoordinates_apply]
  refine h.exists_eq_add_covForm hsol hB.isField.2 hC hc W.isEndSystem.isExhaustion
    (R := ⟨R, hR.nonneg⟩) hR hK ?_
  filter_upwards [Perturbation.toForm_sliceDeriv_succ (P := P) hA hb hC hJ hsol.isConnection
    hB.isField.2 hBA hK, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2 i
  rw [h1, h0, h2, Pi.zero_apply, map_zero]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- The derivative of a family of solutions which are sums of one connection and of forms. -/
private theorem snd_derivative_apply {K : Set (Unit × (M → FormSpace))}
    {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}
    {w : EuclideanSpace ℝ (Fin k) → M → ImaginaryForm 4} {s : EuclideanSpace ℝ (Fin k)}
    (hγ : ∀ᶠ s in 𝓝 s, (γ s).field = A + fun x => toForm (w s x)) {y : M}
    (hw : DifferentiableAt ℝ (fun s => w s y) s) (v : EuclideanSpace ℝ (Fin k)) :
    (Problem.derivative γ s v).2 y = toForm (fderiv ℝ (fun s => w s y) s v) := by
  have h2 : HasFDerivAt (fun u => (γ u).field y) (toForm.toContinuousLinearMap ∘L
      fderiv ℝ (fun u => w u y) s) s :=
    ((toForm.toContinuousLinearMap.hasFDerivAt.comp s hw.hasFDerivAt).const_add
      (A y)).congr_of_eventuallyEq (hγ.mono fun u hu => congrFun hu y)
  exact DFunLike.congr_fun h2.fderiv v

/-- **Smooth parametrisations of the solutions** near a given one, from a parametrisation of the
small solutions with gauge fixing. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isSmoothChart_of_isZeroChart
    (hW : W.IsRegularUpTo P k) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    (hC : F.imaginaryForms.IsEmbedded C) {r : ℝ} (hr : 0 < r) {U : Set F.imaginaryForms.jets}
    {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
    (hj : IsZeroChart (fun J => P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hC J = 0)
      U r j) :
    ∃ r' > 0, r' ≤ r ∧ ∃ γ : EuclideanSpace ℝ (Fin k) →
      P.problem.SolutionSpace (W.ofDimension P.problem x k), γ 0 = z ∧
        Problem.IsSmoothChart (P := P.problem) (k := k) (ball 0 r') γ ∧
        ∀ s ∈ ball 0 r', F.theory.IsTranslate (z.parameter, z.field) ((), j s)
          ((γ s).parameter, (γ s).field) := by
  obtain ⟨r', hr', hr'r, γ, hγ0, hγ, h⟩ := hW.exists_isOrbitChart_of_isZeroChart hM z hC hr hj
  have hsub : ball (0 : EuclideanSpace ℝ (Fin k)) r' ⊆ ball 0 r := ball_subset_ball hr'r
  have hA := z.isSolution.isField.1
  have hb := z.isSolution.isField.2
  obtain ⟨w, hw, hwf⟩ := Perturbation.exists_isSmoothFamily_of_sliceMap hE hA hb hC isOpen_ball
    hj.contDiffOn fun s hs => hj.apply hs
  have hjs {s} (hs : s ∈ ball 0 r') : ContDiffAt ℝ ∞ j s :=
    hj.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hsub hs))
  have hfield {s} (hs : s ∈ ball 0 r') : (γ s).field = z.field + fun x => toForm (w s x) := by
    obtain ⟨w', hw', h1⟩ := hγ s hs
    obtain rfl := hw'.section_eq (hw s (hsub hs)).1
    exact congrArg Prod.snd h1
  have hwf' : F.imaginaryForms.IsSmoothFamily (ball 0 r) w :=
    (QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily hwf).congr fun s _ x =>
      (imaginaryPart_toForm (w s x)).symm
  refine ⟨r', hr', hr'r, γ, hγ0, ⟨h, ?_, ?_, fun s hs v => ?_⟩, hγ⟩
  · exact (hA.1.isSmoothFamily.add (hwf.mono hsub)).congr fun s hs x => congrFun (hfield hs) x
  · exact contDiff_of_subsingleton.contDiffOn
  · have h0 : P.sliceDeriv hA hb hC (j s) (fderiv ℝ j s v) = 0 :=
      DFunLike.congr_fun (((Perturbation.hasFDerivAt_sliceMap hA hb hC (j s)).comp s
        ((hjs hs).differentiableAt (by simp)).hasFDerivAt).unique
          ((hasFDerivAt_const 0 s).congr_of_eventuallyEq (Filter.mem_of_superset
            (isOpen_ball.mem_nhds (hsub hs)) fun u hu => hj.apply hu))) v
    obtain ⟨ξ, hξ, hξ0, h1⟩ := exists_eq_add_covForm hA hb hC (hw s (hsub hs)).1
      (MetricBundle.isJet_fderiv isOpen_ball (hsub hs) ((hjs hs).differentiableAt (by simp))
        (fun q hq => (hw q hq).1) hwf' v) h0 (hfield hs) (γ s).isSolution
      (hW.isRegularPoint le_rfl (γ s)) hM (fun k => (hW.isMorse k).isRegular) (γ s).mem.1
    refine ⟨ξ, hξ, hξ0, Prod.ext rfl (funext fun y => ?_)⟩
    rw [snd_derivative_apply (Filter.mem_of_superset (isOpen_ball.mem_nhds hs)
      fun u hu => hfield hu) (((hwf'.contDiffOn y).contDiffAt
        (isOpen_ball.mem_nhds (hsub hs))).differentiableAt (by simp)), h1,
          Perturbation.transition_apply isOpen_ball hC hγ hs ((hjs hs).differentiableAt (by simp)),
          Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    rfl

end FurtherProofs.Orbifold
