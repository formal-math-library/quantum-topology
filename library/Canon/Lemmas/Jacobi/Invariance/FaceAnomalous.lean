/-
The face where all the vertices run together to a point of the knot.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceDefs
import Canon.Lemmas.Jacobi.Invariance.LineForm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The anomalous face

When all the vertices of a diagram with at least two legs run together, the screen is a
configuration on the tangent line of the curve.  The form of the face is the area swept by the
direction of the tangent times the form of the bundle over the directions, so its integral is the
number of the diagram on the line times the integral of that area.

## Main definitions

* `Jacobi.Invariance.anomalousFace`, `Jacobi.Invariance.anomalousGauge` and
  `Jacobi.Invariance.increasingScreens`.

## Main results

* `Jacobi.Invariance.setIntegral_anomalousFace`
* `Jacobi.Invariance.integrableOn_anomalyDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence renaming Space → Vec
open Convergence (Config configBasis pairForm pairForm_apply edgeVelocity tripleDet)

variable {t m : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- All the vertices, anchored at the first leg. -/
def anomalousFace (t m : ℕ) : Face t (m + 2) where
  A := Finset.univ
  a := Sum.inr 0
  a_mem := Finset.mem_univ _
  two_le := by simp; omega
  anchor_leg _ _ := ⟨0, rfl⟩

/-- The logarithm of the offset of the last leg. -/
def anomalousGauge (t m : ℕ) (c : Config t (m + 2)) : ℝ := Real.log (c.1 (Fin.last (m + 1)))

/-- The offsets of the legs from the first, which has none. -/
def screenParameter (c : Config t (m + 2)) (l : Fin (m + 2)) : ℝ := if l = 0 then 0 else c.1 l

/-- The screens with the legs in their order. -/
def increasingScreens (t m : ℕ) : Set (Config t (m + 2)) := {c | StrictMono (screenParameter c)}

theorem mem_moving_iff (v : Fin t ⊕ Fin (m + 2)) :
    v ∈ (anomalousFace t m).moving ↔ v ≠ Sum.inr 0 := by
  simp [Face.moving, anomalousFace]

theorem screen_anomalousFace (γ : ℝ → Vec) (c : Config t (m + 2)) :
    (anomalousFace t m).screen γ c = linePlace (deriv γ (c.1 0)) (screenParameter c) c.2 := by
  funext v
  rw [Face.screen]
  simp only [mem_moving_iff]
  rcases v with v | l
  · simp [linePlace]
  · rcases eq_or_ne l 0 with rfl | hl
    · simp [linePlace, screenParameter]
    · simp [linePlace, screenParameter, hl, Face.baseParam, anomalousFace]

theorem mem_domain_iff (γ : ℝ → Vec) (c : Config t (m + 2)) :
    c ∈ (anomalousFace t m).domain γ ↔
      Function.Injective (linePlace (deriv γ (c.1 0)) (screenParameter c) c.2) := by
  simp [Face.domain, screen_anomalousFace, show (anomalousFace t m).A = Finset.univ from rfl,
    Set.injOn_univ]

/-- The gauge is one. -/
theorem isGauge_anomalousGauge (γ : ℝ → Vec) :
    (anomalousFace t m).IsGauge γ (anomalousGauge t m) := by
  have hne : ∀ c ∈ (anomalousFace t m).domain γ, c.1 (Fin.last (m + 1)) ≠ 0 := fun c hc e => by
    have h := (mem_domain_iff γ c).1 hc
    have := @h (Sum.inr (Fin.last (m + 1))) (Sum.inr 0)
      (by simp [linePlace, screenParameter, e, Fin.last_pos.ne'])
    exact Fin.last_pos.ne' (Sum.inr_injective this)
  refine ⟨fun c hc => ?_, fun c hc μ hμ => ?_⟩
  · exact (Real.contDiffAt_log.2 (hne c hc)).comp c
      ((contDiff_apply ℝ ℝ (Fin.last (m + 1))).comp contDiff_fst).contDiffAt
  · simp [anomalousGauge, Face.scale, mem_moving_iff, Fin.last_pos.ne',
      Real.log_mul hμ.ne' (hne c hc), add_comm]

/-- The moving screen. -/
theorem hasFDerivAt_screen (hγ : ContDiff ℝ ∞ (Γ.curve u₀)) (u : ℝ) (c : Config t (m + 2)) :
    ∃ P' : ℝ × Config t (m + 2) →L[ℝ] Fin t ⊕ Fin (m + 2) → Vec,
      HasFDerivAt (fun q : ℝ × Config t (m + 2) =>
        linePlace (deriv (Γ.curve u₀) (q.2.1 0)) (screenParameter q.2) q.2.2) P' (u, c) ∧
      ∀ x, P' x = Sum.elim x.2.2 fun l => (if l = 0 then 0 else x.2.1 l) • deriv (Γ.curve u₀) (c.1 0) +
        screenParameter c l • x.2.1 0 • deriv (deriv (Γ.curve u₀)) (c.1 0) := by
  set T := deriv (Γ.curve u₀) (c.1 0)
  set T' := deriv (deriv (Γ.curve u₀)) (c.1 0)
  set π : Fin (m + 2) → ℝ × Config t (m + 2) →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin (m + 2) => ℝ) l).comp
      ((ContinuousLinearMap.fst ℝ (Fin (m + 2) → ℝ) (Fin t → Vec)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config t (m + 2))))
  set ψ : Fin t → ℝ × Config t (m + 2) →L[ℝ] Vec := fun v =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin t => Vec) v).comp
      ((ContinuousLinearMap.snd ℝ (Fin (m + 2) → ℝ) (Fin t → Vec)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config t (m + 2))))
  set σ : Fin (m + 2) → ℝ × Config t (m + 2) →L[ℝ] ℝ := fun l => if l = 0 then 0 else π l
  refine ⟨ContinuousLinearMap.pi (Sum.elim ψ fun l => (σ l).smulRight T +
    screenParameter c l • (π 0).smulRight T'), hasFDerivAt_pi.2 fun v => ?_, fun x => ?_⟩
  · rcases v with v | l
    · exact (ψ v).hasFDerivAt
    · have hT : HasFDerivAt (fun q : ℝ × Config t (m + 2) => deriv (Γ.curve u₀) (q.2.1 0))
          ((π 0).smulRight T') (u, c) := by
        have h := ((contDiff_infty_iff_deriv.1 hγ).2.differentiable (by simp)
          (c.1 0)).hasFDerivAt.comp ((u, c) : ℝ × Config t (m + 2)) (π 0).hasFDerivAt
        refine h.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
        simp [fderiv_eq_smul_deriv, T']
      have hσ : HasFDerivAt (fun q : ℝ × Config t (m + 2) => screenParameter q.2 l) (σ l) (u, c) := by
        rcases eq_or_ne l 0 with rfl | hl
        · simpa [screenParameter, σ] using hasFDerivAt_const (0 : ℝ) ((u, c) : ℝ × Config t (m + 2))
        · simp only [screenParameter, σ, hl, if_false]
          exact (π l).hasFDerivAt
      exact (hσ.smul hT).congr_fderiv (add_comm _ _)
  · funext v
    rcases v with v | l
    · simp [ψ]
    · rcases eq_or_ne l 0 with rfl | hl <;> simp [σ, π, screenParameter, *]

variable {D : Diagram (Fin t) (Fin (m + 2))} {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}

/-- **The form of the face is the one of a moving line.** -/
theorem density_anomalousFace (V : Variation Γ u₀) (hT : D.IsEdgeDirection T)
    (c : Config t (m + 2)) (hc : c.1 (Fin.last (m + 1)) ≠ 0) :
    (anomalousFace t m).density V D hT (anomalousGauge t m) c =
      (c.1 (Fin.last (m + 1)))⁻¹ * lineValue D T (deriv (Γ.curve u₀) (c.1 0)) (screenParameter c) c.2
        (deriv (deriv (Γ.curve u₀)) (c.1 0))
        (deriv (fun u => deriv (Γ.curve u) (c.1 0)) u₀) := by
  set F := anomalousFace t m
  set γ := Γ.curve u₀
  have hγ : ContDiff ℝ ∞ γ := Γ.contDiff_curve u₀
  set N := deriv γ (c.1 0) with hN
  set σ := screenParameter c
  set τ := c.1 (Fin.last (m + 1))
  set Ψ : ℝ × Config t (m + 2) → Vec →L[ℝ] Vec := fun q => fderiv ℝ (V.move q.1) (γ (q.2.1 0))
  have hΨ : ContDiff ℝ ∞ Ψ :=
    ContDiff.fderiv (f := fun (q : ℝ × Config t (m + 2)) x => V.move q.1 x) (n := ∞) (m := ∞)
      (V.contDiff_move.comp (contDiff_fst.fst.prodMk contDiff_snd))
      (hγ.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)) (by simp)
  have hΨ0 : ∀ c, Ψ (u₀, c) = ContinuousLinearMap.id ℝ Vec := fun c => by
    simp only [Ψ, show V.move u₀ = id from funext V.move_center, fderiv_id]
  have hΨd := (hΨ.differentiable (by simp) (u₀, c)).hasFDerivAt
  set B := fderiv ℝ Ψ (u₀, c) (1, 0)
  have hΨ' : ∀ x : ℝ × Config t (m + 2), fderiv ℝ Ψ (u₀, c) x = x.1 • B := fun x => by
    have h0 := (hΨd.comp c (hasFDerivAt_prodMk_right u₀ c)).unique
      ((hasFDerivAt_const (ContinuousLinearMap.id ℝ Vec) c).congr_of_eventuallyEq
        (Eventually.of_forall hΨ0))
    have h1 : fderiv ℝ Ψ (u₀, c) (0, x.2) = 0 := by simpa using DFunLike.congr_fun h0 x.2
    rw [← map_smul, show x.1 • ((1 : ℝ), (0 : Config t (m + 2))) = x - (0, x.2) by
      ext <;> simp, map_sub, h1, sub_zero]
  have hBN : B N = deriv (fun u => deriv (Γ.curve u) (c.1 0)) u₀ := by
    have h1 := (((ContinuousLinearMap.apply ℝ Vec N).hasFDerivAt.comp (u₀, c) hΨd).comp_hasDerivAt u₀
      ((hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ c)))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv.symm
    have h2 := ((V.contDiff_move_apply u).differentiable (by simp) (γ (c.1 0))).hasFDerivAt
      |>.comp_hasDerivAt (c.1 0) (hγ.differentiable (by simp) (c.1 0)).hasDerivAt
    exact ((h2.congr_of_eventuallyEq
      (Eventually.of_forall fun θ => (V.move_curve u θ).symm)).deriv)
  obtain ⟨P', hP', hP'x⟩ := hasFDerivAt_screen (t := t) (m := m) hγ u₀ c
  set P := linePlace N σ c.2
  set Λ : ℝ × Config t (m + 2) →ₗ[ℝ] Fin t ⊕ Fin (m + 2) → Vec :=
    P'.toLinearMap +
      (LinearMap.fst ℝ ℝ (Config t (m + 2))).smulRight (fun v => B (P v))
  have hΛx : ∀ x, Λ x = P' x + x.1 • fun v => B (P v) := fun x => rfl
  have hedge : ∀ h, F.edgeDiff V D h = fun q : ℝ × Config t (m + 2) =>
      Ψ q (edgeVelocity D h (linePlace (deriv γ (q.2.1 0)) (screenParameter q.2) q.2.2)) :=
    fun h => by
      funext q
      simp [Face.edgeDiff, F, screen_anomalousFace, Ψ, γ, Face.basePoint,
        show (anomalousFace t m).A = Finset.univ from rfl,
        show (anomalousFace t m).a = Sum.inr 0 from rfl, Diagram.knotPosition, edgeVelocity]
  have hy : ∀ h, F.edgeDiff V D h (u₀, c) = lineDiff D N σ c.2 h := fun h => by
    simp [hedge, hΨ0, lineDiff, edgeVelocity, hN, σ]
  have hL : ∀ h x, fderiv ℝ (F.edgeDiff V D h) (u₀, c) x = edgeVelocity D h (Λ x) := fun h x => by
    let E : (Fin t ⊕ Fin (m + 2) → Vec) →L[ℝ] Vec :=
      LinearMap.toContinuousLinearMap (edgeVelocity D h)
    have h1 : HasFDerivAt (F.edgeDiff V D h) _ (u₀, c) :=
      (hΨd.clm_apply (E.hasFDerivAt.comp ((u₀, c) : ℝ × Config t (m + 2)) hP')).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by rw [hedge]; rfl)
    rw [h1.fderiv, hΛx, map_add, map_smul]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply,
      hΨ0, ContinuousLinearMap.id_apply, hΨ', smul_apply]
    simp [E, edgeVelocity, P, hN, σ, γ, map_sub, smul_sub]
  have hρ : ∀ x : Config t (m + 2),
      fderiv ℝ (anomalousGauge t m) c x = τ⁻¹ * x.1 (Fin.last (m + 1)) := fun x => by
    have h : HasFDerivAt (fun c : Config t (m + 2) => c.1 (Fin.last (m + 1)))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) (Fin.last (m + 1))).comp
          (ContinuousLinearMap.fst ℝ (Fin (m + 2) → ℝ) (Fin t → Vec))) c :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) (Fin.last (m + 1))).comp
          (ContinuousLinearMap.fst ℝ (Fin (m + 2) → ℝ) (Fin t → Vec))).hasFDerivAt
    have h' : HasFDerivAt (anomalousGauge t m) _ c := h.log hc
    rw [h'.fderiv]
    simp [τ]
  set a := deriv (deriv γ) (c.1 0) with ha
  set b := deriv (fun u => deriv (Γ.curve u) (c.1 0)) u₀
  set L : Fin (m + 2) := Fin.last (m + 1)
  have h0 : L ≠ 0 := Fin.last_pos.ne'
  have hw : (fun k => Λ (fderiv ℝ (anomalousGauge t m) c (configBasis k), configBasis k)) =
      Function.update (lineMotion N σ a b) (Sum.inr L) (Pi.single (Sum.inr L) N +
        τ⁻¹ • (Sum.elim (fun i => B (c.2 i)) (0 : Fin (m + 2) → Vec) +
          Sum.elim (0 : Fin t → Vec) fun u => σ u • b)) := by
    funext k
    rw [hΛx, hP'x, hρ]
    rcases k with ⟨u, i⟩ | l
    · rw [Function.update_of_ne (by simp)]
      funext v
      rcases v with v | l
      · rcases eq_or_ne v u with rfl | hv <;> simp [configBasis, lineMotion, L, *]
      · simp [configBasis, lineMotion, L]
    · funext v
      rcases eq_or_ne l L with rfl | hl
      · rw [Function.update_self]
        rcases v with v | k
        · simp [configBasis, P, linePlace, hN, σ, γ, L]
        · rcases eq_or_ne k L with rfl | hk
          · simp [configBasis, P, linePlace, σ, h0, h0.symm, hBN, L, map_smul]
            simp [N, γ]
          · rcases eq_or_ne k 0 with rfl | hk0
            · simp [configBasis, P, linePlace, σ, h0.symm, L, screenParameter]
            · simp [configBasis, P, linePlace, σ, h0.symm, hBN, L, map_smul,
                screenParameter, hk, hk0]
      · rw [Function.update_of_ne (by simpa using hl)]
        rcases eq_or_ne l 0 with rfl | hl0
        · rcases v with v | k
          · simp [configBasis, lineMotion, L]
          · rcases eq_or_ne k 0 with rfl | hk0 <;>
              simp [configBasis, lineMotion, L, screenParameter, σ, a, γ, *]
        · rcases v with v | k
          · simp [configBasis, lineMotion, hl, hl0, L]
          · rcases eq_or_ne k l with rfl | hk
            · simp [configBasis, lineMotion, hl, Ne.symm hl, hl0, Ne.symm hl0, L, N, γ]
            · rcases eq_or_ne k 0 with rfl | hk0 <;>
                simp [configBasis, lineMotion, Ne.symm hl, Ne.symm hl0, L, *]
  have hd : F.density V D hT (anomalousGauge t m) c = lineForm hT N σ c.2
      (fun k => Λ (fderiv ℝ (anomalousGauge t m) c (configBasis k), configBasis k)) := by
    rw [Face.density, formValue, lineForm, AlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    simp only [pairForm_apply, hy, ContinuousLinearMap.coe_coe, hL]
  rw [hd, hw, AlternatingMap.map_update_add, lineForm_update_last_single hT _ _
      (by simp [σ, screenParameter]) (by simp [σ, screenParameter, h0, L]; exact hc),
    AlternatingMap.map_update_smul, AlternatingMap.map_update_add, lineForm_update_trivalent,
    zero_add, zero_add, ← lineMotion_inr_last, ← lineValue_eq hT, smul_eq_mul]

/-- The parameters of the inner legs. -/
def innerParameter (c : Config t (m + 2)) (l : Fin m) : ℝ := c.1 l.castSucc.succ

/-- The parameters on the screen are a multiple of those of a configuration on the line. -/
theorem screenParameter_eq (c : Config t (m + 2)) (hc : c.1 (Fin.last (m + 1)) ≠ 0) :
    screenParameter c = c.1 (Fin.last (m + 1)) •
      Diagram.lineParameter ((c.1 (Fin.last (m + 1)))⁻¹ • innerParameter c) := by
  funext l
  refine Fin.cases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) l
  · simp [screenParameter, Diagram.lineParameter]
  · simp [screenParameter, Diagram.lineParameter]
  · simp [screenParameter, Diagram.lineParameter, innerParameter, Fin.succ_ne_zero,
      hc]

/-- The first axis. -/
def axis : Vec := EuclideanSpace.single 0 1

/-- The form of the configurations on the first axis, extended by zero. -/
def axisIntegrand (D : Diagram (Fin t) (Fin (m + 2))) : (Fin m → ℝ) × (Fin t → Vec) → ℝ :=
  indicator {p | StrictMono (Diagram.lineParameter p.1) ∧
      Function.Injective (linePlace axis (Diagram.lineParameter p.1) p.2)}
    fun p => standardLineValue D D.edgeTails (Diagram.lineParameter p.1) p.2

/-- Positive factors and a rotation do not change integrals over configurations on the line. -/
theorem integral_comp_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (R : Vec ≃ₗᵢ[ℝ] Vec)
    (hR : LinearMap.det R.toLinearMap = 1) (f : (Fin m → ℝ) × (Fin t → Vec) → ℝ) :
    (∫ p : (Fin m → ℝ) × (Fin t → Vec),
        a ^ m * b ^ (3 * t) * f (a • p.1, fun i => b • R.symm (p.2 i))) = ∫ p, f p ∧
      (Integrable (fun p : (Fin m → ℝ) × (Fin t → Vec) =>
          a ^ m * b ^ (3 * t) * f (a • p.1, fun i => b • R.symm (p.2 i))) ↔
        Integrable f) := by
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin m → ℝ) × (Fin t → Vec))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set L : (Fin m → ℝ) × (Fin t → Vec) →ₗ[ℝ] (Fin m → ℝ) × (Fin t → Vec) :=
    (a • LinearMap.id).prodMap
      (LinearMap.pi fun i => (b • R.symm.toLinearMap).comp (LinearMap.proj i))
  have hR' : LinearMap.det R.symm.toLinearMap = 1 := by
    have h : LinearMap.det (R.symm.toLinearMap.comp R.toLinearMap) = 1 := by
      rw [show R.symm.toLinearMap.comp R.toLinearMap = LinearMap.id from
        LinearMap.ext fun x => R.symm_apply_apply x, LinearMap.det_id]
    rwa [LinearMap.det_comp, hR, mul_one] at h
  have hdet : LinearMap.det L = a ^ m * b ^ (3 * t) := by
    simp only [L, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_pi,
      hR', Module.finrank_fin_fun, finrank_euclideanSpace_fin, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_mul]
  have hpos : 0 < a ^ m * b ^ (3 * t) := by positivity
  have hne : LinearMap.det L ≠ 0 := hdet ▸ hpos.ne'
  set e := (L.equivOfDetNeZero hne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e volume =
      ENNReal.ofReal (a ^ m * b ^ (3 * t))⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure ((Fin m → ℝ) × (Fin t → Vec)))) hne
    rw [hdet, abs_inv, abs_of_pos hpos] at h
    exact h
  have hp : ∀ p, f (a • p.1, fun i => b • R.symm (p.2 i)) = f (e p) := fun p => rfl
  simp only [hp]
  constructor
  · rw [integral_const_mul, ← integral_map_equiv, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
  · rw [integrable_const_mul_iff (Ne.isUnit hpos.ne')]
    refine (integrable_map_equiv e f).symm.trans ?_
    rw [hmap, integrable_smul_measure]
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 hpos)).ne'
    · exact ENNReal.ofReal_ne_top

/-- A configuration on a line is one on the first axis turned and scaled. -/
theorem linePlace_scaled {s : ℕ} (R : Vec ≃ₗᵢ[ℝ] Vec) {κ τ : ℝ} (hκ : κ ≠ 0) (hτ : τ ≠ 0) (x : Vec)
    (σ : Fin s → ℝ) (z : Fin t → Vec) :
    linePlace (κ • R x) (τ • σ) z =
      fun v => (κ * τ) • R (linePlace x σ (fun i => (κ * τ)⁻¹ • R.symm (z i)) v) := by
  funext v
  rcases v with v | l
  · simp [linePlace, map_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero hκ hτ), -mul_inv_rev]
  · simp only [linePlace, Sum.elim_inr, map_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring

theorem injective_linePlace_scaled {s : ℕ} (R : Vec ≃ₗᵢ[ℝ] Vec) {κ τ : ℝ} (hκ : κ ≠ 0)
    (hτ : τ ≠ 0) (x : Vec) (σ : Fin s → ℝ) (z : Fin t → Vec) :
    Function.Injective (linePlace (κ • R x) (τ • σ) z) ↔
      Function.Injective (linePlace x σ fun i => (κ * τ)⁻¹ • R.symm (z i)) := by
  rw [linePlace_scaled R hκ hτ]
  exact ((smul_right_injective Vec (mul_ne_zero hκ hτ)).comp R.injective).of_comp_iff _

/-- **The form of the face in the coordinates of the line.** -/
theorem density_anomalousFace_eq_standard (V : Variation Γ u₀) (hT : D.IsEdgeDirection T)
    (c : Config t (m + 2)) (hc : 0 < c.1 (Fin.last (m + 1))) (R : Vec ≃ₗᵢ[ℝ] Vec)
    (hRn : R axis = ‖deriv (Γ.curve u₀) (c.1 0)‖⁻¹ • deriv (Γ.curve u₀) (c.1 0))
    (hR : LinearMap.det R.toLinearMap = 1) :
    (anomalousFace t m).density V D hT (anomalousGauge t m) c =
      (c.1 (Fin.last (m + 1)))⁻¹ * (4 * Real.pi * tangentForm Γ u₀ (c.1 0)) *
        ((c.1 (Fin.last (m + 1)))⁻¹ ^ m *
          (‖deriv (Γ.curve u₀) (c.1 0)‖ * c.1 (Fin.last (m + 1)))⁻¹ ^ (3 * t) *
          standardLineValue D D.edgeTails
            (Diagram.lineParameter ((c.1 (Fin.last (m + 1)))⁻¹ • innerParameter c))
            fun i => (‖deriv (Γ.curve u₀) (c.1 0)‖ * c.1 (Fin.last (m + 1)))⁻¹ •
              R.symm (c.2 i)) := by
  rw [density_anomalousFace V hT c hc.ne', lineValue_tails hT (isEdgeDirection_edgeTails D),
    screenParameter_eq c hc.ne', tangentForm, Convergence.solidAngleForm_eq]
  set N := deriv (Γ.curve u₀) (c.1 0)
  set A := deriv (deriv (Γ.curve u₀)) (c.1 0)
  set B := deriv (fun u => deriv (Γ.curve u) (c.1 0)) u₀
  set τ := c.1 (Fin.last (m + 1))
  set κ := ‖N‖
  set σ := Diagram.lineParameter (τ⁻¹ • innerParameter c)
  have hκ : 0 < κ := norm_pos_iff.2 (Γ.immersion u₀ (c.1 0))
  have hμ : 0 < κ * τ := mul_pos hκ hc
  have hN : N = κ • R axis := by rw [hRn, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have h1 : lineValue D D.edgeTails N (τ • σ) c.2 A B = κ ^ m *
      lineValue D D.edgeTails (R axis) ((κ * τ) • σ) c.2 (κ⁻¹ • A) (κ⁻¹ • B) := by
    rw [hN, lineValue_smul_line (isEdgeDirection_edgeTails D) hκ.ne', smul_smul]
  have h2 := lineValue_homogeneous (isEdgeDirection_edgeTails D) hμ (R axis) σ
    ((κ * τ)⁻¹ • c.2) (κ⁻¹ • A) (κ⁻¹ • B)
  rw [smul_inv_smul₀ hμ.ne', lineValue_eq_mul_standardLineValue (isEdgeDirection_edgeTails D) R
    (show R (EuclideanSpace.single 0 1) = R axis from rfl) hR σ] at h2
  have h3 : tripleDet (R axis) (κ⁻¹ • A) (κ⁻¹ • B) = tripleDet N A B / κ ^ 3 := by
    rw [hRn]
    simp [tripleDet]
    field_simp
  rw [h1, eq_div_iff (pow_ne_zero _ hμ.ne') |>.2 ((mul_comm _ _).trans h2), h3]
  simp only [Pi.smul_apply, map_smul]
  rw [pow_add, inv_pow, inv_pow, mul_pow κ τ m]
  field_simp

/-- The coordinates of a screen: the base, the last leg, the inner legs and the vertices. -/
def screenEquiv (t m : ℕ) :
    Config t (m + 2) ≃ᵐ (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) :=
  ((((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last m)))).trans
      MeasurableEquiv.prodAssoc.symm).prodCongr (MeasurableEquiv.refl _)).trans
    MeasurableEquiv.prodAssoc

theorem screenEquiv_apply (c : Config t (m + 2)) :
    screenEquiv t m c = ((c.1 0, c.1 (Fin.last (m + 1))), innerParameter c, c.2) := by
  simp [screenEquiv, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rfl

theorem measurePreserving_screenEquiv : MeasurePreserving (screenEquiv t m) :=
  ((((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)))).trans
      (measurePreserving_prodAssoc volume volume volume).symm).prod
    (MeasurePreserving.id volume)).trans
    (measurePreserving_prodAssoc volume volume volume)

theorem isClosed_setOf_eq_linePlace {X : Type*} [TopologicalSpace X] {n : X → Vec}
    {σ : X → Fin (m + 2) → ℝ} {z : X → Fin t → Vec} (hn : Continuous n) (hσ : Continuous σ)
    (hz : Continuous z) (v w : Fin t ⊕ Fin (m + 2)) :
    IsClosed {x | linePlace (n x) (σ x) (z x) v = linePlace (n x) (σ x) (z x) w} := by
  refine isClosed_eq ?_ ?_ <;> [cases v; cases w] <;> simp only [linePlace, Sum.elim_inl,
    Sum.elim_inr] <;> fun_prop

/-- Increasing parameters and distinct places make a measurable set. -/
theorem measurableSet_lineScreens {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n : X → Vec} {σ : X → Fin (m + 2) → ℝ} {z : X → Fin t → Vec}
    (hn : Continuous n) (hσ : Continuous σ) (hz : Continuous z) :
    MeasurableSet {x | StrictMono (σ x) ∧ Function.Injective (linePlace (n x) (σ x) (z x))} := by
  have e : {x | StrictMono (σ x) ∧ Function.Injective (linePlace (n x) (σ x) (z x))} =
      (⋂ (i : Fin (m + 2)) (j : Fin (m + 2)) (_ : i < j), {x | σ x i < σ x j}) ∩
        ⋂ (v : Fin t ⊕ Fin (m + 2)) (w : Fin t ⊕ Fin (m + 2)) (_ : v ≠ w),
          {x | linePlace (n x) (σ x) (z x) v = linePlace (n x) (σ x) (z x) w}ᶜ := by
    ext x
    simp [StrictMono, Function.Injective, not_imp_not]
  rw [e]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt ((continuous_apply i).comp hσ) ((continuous_apply j).comp hσ)).measurableSet).inter
    (MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (isClosed_setOf_eq_linePlace hn hσ hz v w).measurableSet.compl)

theorem continuous_screenParameter :
    Continuous (screenParameter : Config t (m + 2) → Fin (m + 2) → ℝ) :=
  continuous_pi fun l => by
    rcases eq_or_ne l 0 with rfl | hl
    · simpa [screenParameter] using continuous_const
    · simp only [screenParameter, hl, if_false]
      exact (continuous_apply l).comp continuous_fst

/-- The screens over one period with the gauge in the unit interval. -/
theorem window_inter_eq (γ : ℝ → Vec) :
    (anomalousFace t m).window γ (anomalousGauge t m) ∩ increasingScreens t m =
      {c | StrictMono (screenParameter c) ∧
          Function.Injective (linePlace (deriv γ (c.1 0)) (screenParameter c) c.2)} ∩
        {c | c.1 0 ∈ Ico 0 (2 * Real.pi) ∧
          c.1 (Fin.last (m + 1)) ∈ Ioo 1 (Real.exp 1)} := by
  ext c
  have hmem : ∀ l : Fin (m + 2), Sum.inr l ∉ (anomalousFace t m).moving ↔ l = 0 := fun l => by
    simp [mem_moving_iff]
  simp only [Face.window, increasingScreens, mem_inter_iff, mem_ofPred_eq, mem_domain_iff, hmem,
    forall_eq, anomalousGauge, mem_Ioo]
  constructor
  · rintro ⟨⟨hi, hθ, h1, h2⟩, hs⟩
    have hτ : 0 < c.1 (Fin.last (m + 1)) := by
      simpa [screenParameter, Fin.last_pos.ne'] using hs (Fin.last_pos (n := m))
    exact ⟨⟨hs, hi⟩, hθ, (Real.log_pos_iff hτ.le).1 h1, by
      simpa [Real.exp_log hτ] using Real.exp_lt_exp.2 h2⟩
  · rintro ⟨⟨hs, hi⟩, hθ, h1, h2⟩
    exact ⟨⟨hi, hθ, Real.log_pos h1, (Real.log_lt_iff_lt_exp (one_pos.trans h1)).2 h2⟩, hs⟩

theorem measurableSet_window_inter {γ : ℝ → Vec} (hγ : ContDiff ℝ ∞ γ) :
    MeasurableSet ((anomalousFace t m).window γ (anomalousGauge t m) ∩ increasingScreens t m) := by
  rw [window_inter_eq]
  have hp : ∀ l, Continuous fun c : Config t (m + 2) => c.1 l := fun l =>
    (continuous_apply l).comp continuous_fst
  exact (measurableSet_lineScreens ((hγ.continuous_deriv (by simp)).comp (hp 0))
      continuous_screenParameter continuous_snd).inter
    ((measurableSet_Ico.preimage (hp 0).measurable).inter
      (measurableSet_Ioo.preimage (hp _).measurable))

/-- The factor of the base and the last leg in the coordinates of a screen. -/
def baseFactor (Γ : CurveFamily) (u₀ : ℝ) (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (Ico 0 (2 * Real.pi)).indicator (fun θ => f θ * (4 * Real.pi * tangentForm Γ u₀ θ)) q.1 *
    (Ioo 1 (Real.exp 1)).indicator (fun τ => τ⁻¹) q.2

/-- The factor of the fibre in the coordinates of a screen. -/
def fibreFactor (D : Diagram (Fin t) (Fin (m + 2))) (κ : ℝ) (R : Vec ≃ₗᵢ[ℝ] Vec) (τ : ℝ)
    (p : (Fin m → ℝ) × (Fin t → Vec)) : ℝ :=
  τ⁻¹ ^ m * (κ * τ)⁻¹ ^ (3 * t) *
    axisIntegrand D (τ⁻¹ • p.1, fun i => (κ * τ)⁻¹ • R.symm (p.2 i))

/-- **The form of the face on the window in the coordinates of a screen.** -/
theorem indicator_window_mul_density (V : Variation Γ u₀) (hT : D.IsEdgeDirection T)
    (R : ℝ → Vec ≃ₗᵢ[ℝ] Vec)
    (hRn : ∀ θ, R θ axis = ‖deriv (Γ.curve u₀) θ‖⁻¹ • deriv (Γ.curve u₀) θ)
    (hR : ∀ θ, LinearMap.det (R θ).toLinearMap = 1) (f : ℝ → ℝ) (c : Config t (m + 2)) :
    ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩
        increasingScreens t m).indicator
      (fun c => f (c.1 0) * (anomalousFace t m).density V D hT (anomalousGauge t m) c) c =
      baseFactor Γ u₀ f (screenEquiv t m c).1 *
        fibreFactor D ‖deriv (Γ.curve u₀) (c.1 0)‖ (R (c.1 0)) (c.1 (Fin.last (m + 1)))
          (screenEquiv t m c).2 := by
  rw [window_inter_eq, screenEquiv_apply, baseFactor]
  by_cases hq : c.1 0 ∈ Ico 0 (2 * Real.pi) ∧ c.1 (Fin.last (m + 1)) ∈ Ioo 1 (Real.exp 1)
  swap
  · rw [indicator_of_notMem (fun h => hq h.2)]
    rcases not_and_or.1 hq with h | h <;> rw [indicator_of_notMem h] <;> simp
  have hτ : 0 < c.1 (Fin.last (m + 1)) := one_pos.trans hq.2.1
  have hκ : 0 < ‖deriv (Γ.curve u₀) (c.1 0)‖ := norm_pos_iff.2 (Γ.immersion u₀ (c.1 0))
  have hS : (StrictMono (screenParameter c) ∧ Function.Injective
        (linePlace (deriv (Γ.curve u₀) (c.1 0)) (screenParameter c) c.2)) ↔
      StrictMono (Diagram.lineParameter ((c.1 (Fin.last (m + 1)))⁻¹ • innerParameter c)) ∧
        Function.Injective (linePlace axis
          (Diagram.lineParameter ((c.1 (Fin.last (m + 1)))⁻¹ • innerParameter c)) fun i =>
            (‖deriv (Γ.curve u₀) (c.1 0)‖ * c.1 (Fin.last (m + 1)))⁻¹ • (R (c.1 0)).symm (c.2 i)) := by
    rw [screenParameter_eq c hτ.ne',
      ← injective_linePlace_scaled (R (c.1 0)) hκ.ne' hτ.ne' axis, hRn, smul_smul,
      mul_inv_cancel₀ hκ.ne', one_smul]
    refine and_congr_left' ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
    · exact lt_of_mul_lt_mul_left (h hij) hτ.le
    · exact mul_lt_mul_of_pos_left (h hij) hτ
  rw [indicator_of_mem hq.1, indicator_of_mem hq.2, fibreFactor, axisIntegrand]
  by_cases h : StrictMono (screenParameter c) ∧ Function.Injective
      (linePlace (deriv (Γ.curve u₀) (c.1 0)) (screenParameter c) c.2)
  · rw [indicator_of_mem, indicator_of_mem,
      density_anomalousFace_eq_standard V hT c hτ _ (hRn _) (hR _)]
    · ring
    · exact hS.1 h
    · exact ⟨h, hq⟩
  · rw [indicator_of_notMem (fun h' => h h'.1), indicator_of_notMem]
    · simp
    · exact fun h' => h (hS.2 h')

/-- The form of the configurations in the coordinates of directions on the rectangle. -/
theorem indicator_anomalyDomain (D : Diagram (Fin t) (Fin (m + 2)))
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec)) (R : Vec ≃ₗᵢ[ℝ] Vec)
    (hRn : R axis = Diagram.lineDirection c.1) (hR : LinearMap.det R.toLinearMap = 1) :
    D.anomalyDomain.indicator D.anomalyDensity c =
      (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)).indicator (fun q => Real.sin q.1) c.1 *
        ((1 : ℝ) ^ m * (1 : ℝ) ^ (3 * t) *
          axisIntegrand D ((1 : ℝ) • c.2.1, fun i => (1 : ℝ) • R.symm (c.2.2 i))) := by
  have hS : Function.Injective (Diagram.linePosition c) ↔ Function.Injective
      (linePlace axis (Diagram.lineParameter c.2.1) fun i => R.symm (c.2.2 i)) := by
    have h := injective_linePlace_scaled R (one_ne_zero (α := ℝ)) (one_ne_zero (α := ℝ)) axis
      (Diagram.lineParameter c.2.1) c.2.2
    simp only [one_smul, mul_one, inv_one, hRn] at h
    exact h
  simp only [one_pow, one_mul, one_smul, axisIntegrand]
  by_cases h : c ∈ D.anomalyDomain
  · rw [indicator_of_mem h, indicator_of_mem h.1, indicator_of_mem (by exact ⟨h.2.1, hS.1 h.2.2⟩),
      anomalyDensity_eq_lineValue,
      lineValue_eq_mul_standardLineValue (isEdgeDirection_edgeTails D) R hRn hR]
    congr 1
    simp [tripleDet, Diagram.lineDirection, Diagram.lineDirectionTheta, Diagram.lineDirectionPhi]
    linear_combination (Real.sin c.1.1) * ((Real.sin c.1.1) ^ 2 + (Real.cos c.1.1) ^ 2) *
        Real.sin_sq_add_cos_sq c.1.2 + (Real.sin c.1.1) * Real.sin_sq_add_cos_sq c.1.1
  · rw [indicator_of_notMem h]
    by_cases hq : c.1 ∈ Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)
    · rw [indicator_of_mem hq, indicator_of_notMem, mul_zero]
      exact fun h' => h ⟨hq, h'.1, hS.2 h'.2⟩
    · rw [indicator_of_notMem hq, zero_mul]

/-- The frames of the directions. -/
theorem exists_directionFrame (q : ℝ × ℝ) : ∃ R : Vec ≃ₗᵢ[ℝ] Vec,
    R axis = Diagram.lineDirection q ∧ LinearMap.det R.toLinearMap = 1 :=
  exists_frame (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Diagram.lineDirection]
    linear_combination (Real.sin q.1) ^ 2 * Real.sin_sq_add_cos_sq q.2 +
      Real.sin_sq_add_cos_sq q.1)

theorem measurableSet_anomalyDomain (D : Diagram (Fin t) (Fin (m + 2))) :
    MeasurableSet D.anomalyDomain := by
  have hn : Continuous fun c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) =>
      Diagram.lineDirection c.1 := by
    unfold Diagram.lineDirection; fun_prop
  have hσ : Continuous fun c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) =>
      Diagram.lineParameter c.2.1 := by
    unfold Diagram.lineParameter; fun_prop
  exact ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_fst).inter
    (measurableSet_lineScreens hn hσ (continuous_snd.comp continuous_snd))

/-- The form on the bundle over the directions is measurable. -/
theorem measurable_anomalyDensity (D : Diagram (Fin t) (Fin (m + 2))) :
    Measurable D.anomalyDensity := by
  unfold Diagram.anomalyDensity Diagram.directionFormValue
  simp only [Convergence.solidAngleForm_eq]
  have hpos : ∀ v, Continuous fun c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) =>
      Diagram.linePosition c v := fun v => by
    unfold Diagram.linePosition Diagram.lineDirection Diagram.lineParameter
    cases v <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hframe : ∀ h v, Continuous fun c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) =>
      Diagram.lineFrame c h v := fun h v => by
    unfold Diagram.lineFrame Diagram.lineParameter Diagram.lineDirection
      Diagram.lineDirectionTheta Diagram.lineDirectionPhi
    rcases h with q | l
    · exact continuous_const
    · simp only [Sum.elim_inr]
      split_ifs <;> cases v <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_apply,
        Pi.zero_apply] <;> (try split_ifs) <;> fun_prop
  have hcoord : ∀ i, Continuous fun v : Vec => v i := fun i => by fun_prop
  refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun h _ => Measurable.div ?_ ?_))
  · unfold Convergence.tripleDet
    fun_prop
  · fun_prop

/-- The area of the sphere in spherical coordinates. -/
theorem integral_rectangle_sin :
    ∫ q, (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)).indicator (fun q : ℝ × ℝ => Real.sin q.1) q =
      4 * Real.pi := by
  rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    Real.sin (fun _ => (1 : ℝ)) (Ioo 0 Real.pi) (Ioo 0 (2 * Real.pi))
  simp only [mul_one, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le
    Real.two_pi_pos.le, sub_zero] at h
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- A form on the axis gives one on all lines. -/
theorem integrableOn_anomalyDensity_of_axis (D : Diagram (Fin t) (Fin (m + 2)))
    (h : Integrable (axisIntegrand D)) : IntegrableOn D.anomalyDensity D.anomalyDomain := by
  choose R hRn hR using exists_directionFrame
  rw [← integrable_indicator_iff (measurableSet_anomalyDomain D), Measure.volume_eq_prod,
    integrable_prod_iff ((measurable_anomalyDensity D).indicator
      (measurableSet_anomalyDomain D)).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun q => ?_, ?_⟩
  · simp_rw [fun p => indicator_anomalyDomain D (q, p) (R q) (hRn q) (hR q)]
    exact ((integral_comp_scale one_pos one_pos (R q) (hR q) (axisIntegrand D)).2.2 h).const_mul _
  · have e : ∀ q, ∫ p, ‖D.anomalyDomain.indicator D.anomalyDensity (q, p)‖ =
        ‖(Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)).indicator (fun q : ℝ × ℝ => Real.sin q.1) q‖ *
          ∫ p, ‖axisIntegrand D p‖ := fun q => by
      simp_rw [fun p => indicator_anomalyDomain D (q, p) (R q) (hRn q) (hR q), norm_mul,
        norm_pow, norm_one]
      rw [integral_const_mul, (integral_comp_scale one_pos one_pos (R q) (hR q) fun p => ‖axisIntegrand D p‖).1]
    simp_rw [e]
    refine (Integrable.norm ?_).mul_const _
    rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact ((Real.continuous_sin.comp continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- **The number of a diagram on the line is the area of the sphere times a number on the axis.** -/
theorem anomalyIntegral_eq (D : Diagram (Fin t) (Fin (m + 2))) :
    D.anomalyIntegral = 4 * Real.pi * ∫ p, axisIntegrand D p := by
  choose R hRn hR using exists_directionFrame
  by_cases h : IntegrableOn D.anomalyDensity D.anomalyDomain
  · rw [Diagram.anomalyIntegral, ← integral_indicator (measurableSet_anomalyDomain D),
      Measure.volume_eq_prod, integral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact (integrable_indicator_iff (measurableSet_anomalyDomain D)).2 h),
      ← integral_rectangle_sin, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp_rw [fun p => indicator_anomalyDomain D (q, p) (R q) (hRn q) (hR q)]
    rw [integral_const_mul, (integral_comp_scale one_pos one_pos (R q) (hR q) (axisIntegrand D)).1]
  · rw [Diagram.anomalyIntegral, integral_undef h,
      integral_undef fun h' => h (integrableOn_anomalyDensity_of_axis D h'), mul_zero]

/-- **The face where all the vertices run together gives the number of the diagram on the line
times the area swept by the tangent.** -/
theorem setIntegral_anomalousFace (V : Variation Γ u₀) (hT : D.IsEdgeDirection T)
    (hint : IntegrableOn ((anomalousFace t m).density V D hT (anomalousGauge t m))
      ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩ increasingScreens t m))
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ θ, |f θ| ≤ C) :
    ∫ c in (anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩ increasingScreens t m,
        f (c.1 0) * (anomalousFace t m).density V D hT (anomalousGauge t m) c =
      D.anomalyIntegral * ∫ θ in Ico 0 (2 * Real.pi), f θ * tangentForm Γ u₀ θ := by
  choose R hRn hR using fun θ => exists_frame (norm_smul_inv_norm (𝕜 := ℝ) (Γ.immersion u₀ θ))
  have hS := measurableSet_window_inter (t := t) (m := m) (Γ.contDiff_curve u₀)
  set g := fun q : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) => baseFactor Γ u₀ f q.1 *
    fibreFactor D ‖deriv (Γ.curve u₀) q.1.1‖ (R q.1.1) q.1.2 q.2
  have hg : ∀ c, ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩
        increasingScreens t m).indicator
      (fun c => f (c.1 0) * (anomalousFace t m).density V D hT (anomalousGauge t m) c) c =
        g (screenEquiv t m c) := fun c => by
    rw [indicator_window_mul_density V hT R hRn hR]
    simp [g, screenEquiv_apply]
  have hi : IntegrableOn (fun c : Config t (m + 2) =>
      f (c.1 0) * (anomalousFace t m).density V D hT (anomalousGauge t m) c)
      ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩ increasingScreens t m) :=
    hint.bdd_mul (hf.comp ((measurable_pi_apply 0).comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun c => hC (c.1 0))
  rw [← integrable_indicator_iff hS, show Set.indicator _ _ = _ from funext hg] at hi
  rw [← integral_indicator hS]
  simp only [hg]
  rw [(measurePreserving_screenEquiv (t := t) (m := m)).integral_comp' g, Measure.volume_eq_prod,
    integral_prod g ((measurePreserving_screenEquiv (t := t) (m := m)).integrable_comp_emb
      (screenEquiv t m).measurableEmbedding |>.1 hi)]
  have hfib : ∀ q, ∫ p, g (q, p) = baseFactor Γ u₀ f q * ∫ p, axisIntegrand D p := fun q => by
    simp only [g, integral_const_mul]
    by_cases hq : q.2 ∈ Ioo 1 (Real.exp 1)
    · congr 1
      have hτ : 0 < q.2 := one_pos.trans hq.1
      exact (integral_comp_scale (inv_pos.2 hτ)
        (inv_pos.2 (mul_pos (norm_pos_iff.2 (Γ.immersion u₀ q.1)) hτ)) (R q.1) (hR q.1) _).1
    · simp [baseFactor, indicator_of_notMem hq]
  simp only [hfib]
  have hlog : ∫ τ, (Ioo 1 (Real.exp 1)).indicator (fun τ : ℝ => τ⁻¹) τ = 1 := by
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one),
      integral_inv_of_pos one_pos (Real.exp_pos 1)]
    simp
  rw [integral_mul_const, Measure.volume_eq_prod]
  unfold baseFactor
  rw [integral_prod_mul, hlog, mul_one, integral_indicator measurableSet_Ico, anomalyIntegral_eq,
    show (fun θ => f θ * (4 * Real.pi * tangentForm Γ u₀ θ)) =
      fun θ => 4 * Real.pi * (f θ * tangentForm Γ u₀ θ) from funext fun θ => by ring,
    integral_const_mul]
  ring

/-- A curve in space is differentiable by its coordinates. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {a b c θ : ℝ} (hf : HasDerivAt f a θ)
    (hg : HasDerivAt g b θ) (hh : HasDerivAt h c θ) :
    HasDerivAt (fun x => (!₂[f x, g x, h x] : Vec)) !₂[a, b, c] θ := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [hf, hg, hh]

/-- The ellipses over the unit circle in the planes through the first axis. -/
def tiltedEllipse : CurveFamily where
  curve u θ := !₂[Real.cos θ, Real.sin θ, u * Real.sin θ]
  smooth := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  periodic u θ := by simp
  immersion u θ h := by
    have hd : HasDerivAt (fun θ => (!₂[Real.cos θ, Real.sin θ, u * Real.sin θ] : Vec))
        !₂[-Real.sin θ, Real.cos θ, u * Real.cos θ] θ := by
      exact hasDerivAt_vec (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ) ((Real.hasDerivAt_sin θ).const_mul u)
    rw [hd.deriv] at h
    have h1 : -Real.sin θ = 0 := congrArg (· 0) h
    have h2 : Real.cos θ = 0 := congrArg (· 1) h
    nlinarith [Real.sin_sq_add_cos_sq θ]
  embedded u θ θ' h := by
    have h1 : Real.cos θ = Real.cos θ' := congrArg (· 0) h
    have h2 : Real.sin θ = Real.sin θ' := congrArg (· 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h1 h2)
    exact ⟨k, by rw [hk]; ring⟩

/-- The area swept by the tangents of the ellipses. -/
theorem tangentForm_tiltedEllipse (θ : ℝ) :
    tangentForm tiltedEllipse 0 θ = Real.cos θ / (4 * Real.pi) := by
  have hd : ∀ u, deriv (tiltedEllipse.curve u) =
      fun θ => !₂[-Real.sin θ, Real.cos θ, u * Real.cos θ] := fun u => by
    funext θ
    refine HasDerivAt.deriv ?_
    exact hasDerivAt_vec (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ) ((Real.hasDerivAt_sin θ).const_mul u)
  have h2 : deriv (deriv (tiltedEllipse.curve 0)) θ =
      !₂[-Real.cos θ, -Real.sin θ, 0 * -Real.sin θ] := by
    rw [hd]
    refine HasDerivAt.deriv ?_
    exact hasDerivAt_vec ((Real.hasDerivAt_sin θ).neg) (Real.hasDerivAt_cos θ) ((Real.hasDerivAt_cos θ).const_mul 0)
  have h3 : deriv (fun u => deriv (tiltedEllipse.curve u) θ) 0 = !₂[0, 0, 1 * Real.cos θ] := by
    simp only [hd]
    refine HasDerivAt.deriv ?_
    exact hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_const _ _) ((hasDerivAt_id 0).mul_const _)
  have hn : ‖(!₂[-Real.sin θ, Real.cos θ, 0] : Vec)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three]
  rw [tangentForm, h2, h3, hd, Convergence.solidAngleForm_eq]
  simp [tripleDet, hn]
  linear_combination Real.cos θ * Real.sin_sq_add_cos_sq θ

/-- **If the anomalous face is integrable for all families, the number of the diagram on the line
converges absolutely.** -/
theorem integrableOn_anomalyDensity (D : Diagram (Fin t) (Fin (m + 2)))
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T)
    (hint : ∀ (Γ : CurveFamily) (u₀ : ℝ) (V : Variation Γ u₀),
      IntegrableOn ((anomalousFace t m).density V D hT (anomalousGauge t m))
        ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩ increasingScreens t m)) :
    IntegrableOn D.anomalyDensity D.anomalyDomain := by
  obtain ⟨V⟩ := nonempty_variation tiltedEllipse 0
  choose R hRn hR using fun θ => exists_frame (norm_smul_inv_norm (𝕜 := ℝ)
    (tiltedEllipse.immersion 0 θ))
  set g := fun q : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec) => baseFactor tiltedEllipse 0 1 q.1 *
    fibreFactor D ‖deriv (tiltedEllipse.curve 0) q.1.1‖ (R q.1.1) q.1.2 q.2
  have hg : Integrable g := by
    rw [← (measurePreserving_screenEquiv (t := t) (m := m)).integrable_comp_emb
      (screenEquiv t m).measurableEmbedding]
    refine ((integrable_indicator_iff (measurableSet_window_inter
      (tiltedEllipse.contDiff_curve 0))).2 (hint _ _ V)).congr (Eventually.of_forall fun c => ?_)
    have h := indicator_window_mul_density V hT R hRn hR 1 c
    simp only [Pi.one_apply, one_mul] at h
    simpa [g, screenEquiv_apply] using h
  rw [Measure.volume_eq_prod] at hg
  have hpos : (volume : Measure (ℝ × ℝ)) (Ioo 0 1 ×ˢ Ioo 1 (Real.exp 1)) ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp
  obtain ⟨q, ⟨hθ, hτ⟩, hq⟩ : ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 1 (Real.exp 1),
      Integrable fun p => g (q, p) := by
    by_contra! h
    exact hpos (measure_mono_null (fun q hq => h q hq) (ae_iff.1 hg.prod_right_ae))
  have hb : baseFactor tiltedEllipse 0 1 q ≠ 0 := by
    have h1 : q.1 ∈ Ico 0 (2 * Real.pi) := ⟨hθ.1.le, by linarith [hθ.2, Real.pi_gt_three]⟩
    simp only [baseFactor, indicator_of_mem h1, indicator_of_mem hτ, tangentForm_tiltedEllipse,
      Pi.one_apply, one_mul]
    have hc : 0 < Real.cos q.1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_gt_three]⟩
    have h0 : 0 < q.2 := one_pos.trans hτ.1
    positivity
  refine integrableOn_anomalyDensity_of_axis D ?_
  have h0 : 0 < q.2 := one_pos.trans hτ.1
  exact (integral_comp_scale (inv_pos.2 h0)
    (inv_pos.2 (mul_pos (norm_pos_iff.2 (tiltedEllipse.immersion 0 q.1)) h0)) (R q.1) (hR q.1) _).2.1
    ((integrable_const_mul_iff (Ne.isUnit hb) _).1 hq)

end Jacobi.Invariance
