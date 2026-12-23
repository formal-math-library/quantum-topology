/-
The value of the full face of the angular form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.PolarShape
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceScreen
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceSum

/-!
# The full face of the angular form

On the block of all vertices the angular form is, in the framing, the transgressed form of the
connection on screens, up to a shear from the parameter and the place to screens.  So the face is
a coefficient of the graph times the integral over the place of the square of the curvature with
the parameter inserted.

## Main definitions

* `Gauge.AxelrodSinger.faceAnomalyCoefficient`: the coefficient.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.integrable_faceAngularForms`: the face is integrable.
* `Gauge.AxelrodSinger.graphFace_faceAngularForms`: its value.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open scoped Manifold ContDiff Topology
open Manifold3.KKT (anomalyConstant anomalyCoefficient transgressedForm screenValue gaugeSlope
  rateDirections framedScreen edgeDifference screenOf anchoredOffsets distinctScreens BlockMap
  twoFormBilin position pairForms placeSign KillsRadial screenWindow)

noncomputable section

namespace Gauge.AxelrodSinger

/-- The coefficient of a graph on the full face: the sign of minus the angular form on every edge,
the normalisation and the coefficient of the graph in the anomaly. -/
def faceAnomalyCoefficient {m : ℕ} [NeZero m] (D : Diagram (Fin m) Empty) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ((-1) ^ D.tailSlots.card *
    anomalyCoefficient (0 : Fin m) (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant)

section Screens

variable {V : Type*} {p : V × Fin 3 → V × Fin 3}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {A : Q → Q →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {y : Q}

/-- The transgressed form of a connection as the angular value. -/
theorem transgressedForm_eq_angularValue (u : V → EuclideanSpace ℝ (Fin 3)) (h : V × Fin 3)
    (X Z : Q × (V → EuclideanSpace ℝ (Fin 3))) :
    transgressedForm anomalyConstant p u (A y).toLinearMap (connectionDifferential A y) h X Z =
      angularValue (edgeDifference p h u) (edgeDifference p h X.2) (edgeDifference p h Z.2)
        (A y X.1) (A y Z.1) (fderiv ℝ A y X.1 Z.1 - fderiv ℝ A y Z.1 X.1) := by
  simp [transgressedForm, Manifold3.KKT.flatEdgeForm_apply, angularValue,
    connectionDifferential_apply]
  ring

variable {T : Finset (V × Fin 3)}

/-- The transgressed forms kill the radial vector of a screen without collisions. -/
theorem killsRadial_neg_transgressedForm {u : V → EuclideanSpace ℝ (Fin 3)}
    (hne : ∀ h ∈ T, edgeDifference p h u ≠ 0) :
    KillsRadial T (fun h => (-1 : ℝ) • transgressedForm anomalyConstant p u (A y).toLinearMap
      (connectionDifferential A y) h) u := by
  intro h hh x
  have h1 := angularValue_radial (hne h hh) 1 (edgeDifference p h x.2) (A y x.1)
  rw [one_smul] at h1
  refine ⟨?_, ?_⟩ <;>
    simp only [LinearMap.smul_apply, transgressedForm_eq_angularValue, map_zero, sub_self,
      zero_apply, h1, smul_zero]
  have h2 : angularValue (edgeDifference p h u) (edgeDifference p h x.2) (edgeDifference p h u)
      (A y x.1) 0 0 = -angularValue (edgeDifference p h u) (edgeDifference p h u)
        (edgeDifference p h x.2) 0 (A y x.1) 0 := by
    simp [angularValue, real_inner_comm, Jacobi.Convergence.solidAngleForm_eq,
      Jacobi.Convergence.tripleDet]
    ring
  rw [h2, h1, neg_zero, smul_zero]

end Screens

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f₀ : E3 → M} {r ε : ℝ}

/-- A velocity at a place in a chart, read in the framing. -/
theorem blockVelocity_eq {x₀ : M} (hmap : placeMap f₀ x₀ = (extChartAt (𝓡 3) x₀).symm) {c : E3}
    (hc : c ∈ (extChartAt (𝓡 3) x₀).target) {t : ℝ} (v : E3) :
    (τ t (placeMap f₀ x₀ c)).symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ x₀) c v) =
      frameReading τ x₀ (t, c) v := by
  have hm := mfderiv_chart_symm x₀ hc
  rw [hmap]
  exact congrArg (τ t ((extChartAt (𝓡 3) x₀).symm c)).symm (DFunLike.congr_fun hm v)

/-- The square of the curvature on the velocities of a chart. -/
theorem curvatureSquareForm_placeMap
    (hα : ∀ x₀ : M, ContDiffOn ℝ ∞ (connectionInChart α x₀)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) {x₀ : M} (hx : x₀ ≠ f₀ 0) {c : E3}
    (hc : c ∈ (extChartAt (𝓡 3) x₀).target) (t : ℝ) :
    curvatureSquareForm α t (placeMap f₀ x₀ c) (fun i =>
        mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ x₀) c (EuclideanSpace.single i 1)) =
      ∑ i, Manifold3.KKT.fourValue
        (Manifold3.KKT.curvature (connectionInChart α x₀ (t, c)).toLinearMap
          (connectionDifferential (connectionInChart α x₀) (t, c)) i)
        (Manifold3.KKT.curvature (connectionInChart α x₀ (t, c)).toLinearMap
          (connectionDifferential (connectionInChart α x₀) (t, c)) i)
        (rateDirections fun i => EuclideanSpace.single i 1) := by
  rw [← curvatureSquareForm_apply hα x₀ hc, placeMap_finite hx]
  have hm := mfderiv_chart_symm x₀ hc
  refine congrArg (curvatureSquareForm α t ((extChartAt (𝓡 3) x₀).symm c)) (funext fun i => ?_)
  exact DFunLike.congr_fun hm _

section Smooth

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} {f : BlockMap cl}
  {z : Fin m → M}

omit [DecidableEq ι] in
/-- The angular form inside a block is continuous in the offsets. -/
theorem continuousAt_faceAngularForms (hd : IsFamilyData o τ α) {a b : Fin m}
    (heq : f.first (some a) = f.first (some b)) (hza : z a ≠ f₀ 0) {t : ℝ} {q : Fin m → E3}
    (hq : position (f.first (some a)) q ∈ (extChartAt (𝓡 3) (z a)).target)
    (hδ : f.offsetVector (some b, some a) q ≠ 0) :
    ContinuousAt (fun q => faceAngularForms f₀ z f τ α a b (t, q)) q := by
  have hnear : ∀ᶠ w in 𝓝 (t, q),
      position (f.first (some a)) w.2 ∈ (extChartAt (𝓡 3) (z a)).target :=
    ((position (f.first (some a))).continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (z a)).mem_nhds hq)
  have hG : ContDiffAt ℝ ∞ (blockDirection f₀ z f τ a b) (t, q) :=
    (((hd.contDiffAt_frameReading (z a) (z := blockBase f a (t, q)) hq).comp (t, q)
      (blockBase f a).contDiff.contDiffAt).clm_apply
        ((f.offsetVector (some b, some a)).contDiff.comp contDiff_snd).contDiffAt).congr_of_eventuallyEq
      (hnear.mono fun w hw => blockDirection_eq f (t := w.1) (q := w.2) (b := b) hza hw)
  have hA : ContDiffAt ℝ ∞ (blockConnection f₀ z f α a) (t, q) :=
    ((((hd.smooth_form (z a)).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (z a))).mem_nhds
      (x := blockBase f a (t, q)) ⟨mem_univ _, hq⟩)).comp (t, q)
        (blockBase f a).contDiff.contDiffAt).clm_comp (contDiffAt_const (c := blockBase f a))).congr_of_eventuallyEq
      (hnear.mono fun w hw => blockConnection_eq f (t := w.1) (q := w.2) (b := b) hza hw)
  have h0 : blockDirection f₀ z f τ a b (t, q) ≠ 0 := by
    rw [blockDirection_eq f (b := b) hza hq]
    exact fun h => hδ (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hq h)
  have hlin := Manifold3.KKT.isBoundedLinearMap_twoFormBilin (X := ℝ × (Fin m → E3))
  have hneg : ∀ θ : (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ, -twoFormBilin θ = twoFormBilin (-θ) :=
    fun θ => ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by
      simp [Manifold3.KKT.twoFormBilin_apply]
  simp only [faceAngularForms, if_pos heq, hneg]
  exact (((IsBoundedLinearMap.continuous (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ) hlin).continuousAt.comp
    (((contDiffAt_angularForm hG hA h0).neg.continuousAt).comp
      (f := fun q => (t, q)) (continuous_const.prodMk continuous_id).continuousAt)))

end Smooth

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  [T2Space M] {m : ℕ} {ι : Type*} {f₀ : ι → E3 → M}
  {z : ι → Fin m → M} {ε : ι → ℝ} {w : ι → (Fin m → M) → ℝ}
  {U : ι → Set M} {s : ι → M → P.E} {J : Set ℝ} {b : Basis (Fin (finrank ℝ E)) ℝ E}

open scoped Classical in
/-- **The full face of the angular form is integrable** as soon as there is a colour. -/
theorem IsPolarFamily.integrable_faceAngularForms (h : IsPolarFamily Θ B τ α Ω ρ)
    (hd : IsFamilyData o τ α) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (he : ∀ k, IsEndParametrisation o (f₀ k)) (hε : ∀ k, IsRadius (f₀ k) 1 (z k) (ε k))
    (hε2 : ∀ k, ε k ≤ 1 / 2) (hz : ∀ k v, z k v ≠ f₀ k 0)
    (hzU : ∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f₀ k) (z k v)) (ε k),
      placeMap (f₀ k) (z k v) u ∈ U k)
    (hs : ∀ k, IsParallelSection Θ (U k) (s k))
    (hws : ∀ k, Manifold3.KKT.IsSmoothOnTuples (w k))
    (hwK : ∀ k, Manifold3.KKT.IsPieceSupported (f₀ k) (z k) (ε k) (w k)) (hJ : IsCompact J)
    (ξ : Fin (finrank ℝ E)) {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) (k : ι)
    {f : BlockMap (place (f₀ k) (z k))} (hf : f.IsFullFace) (hf' : f.Nontrivial) {t : ℝ}
    (ht : t ∈ J) :
    Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (Manifold3.KKT.pieceWeight (f₀ k) (z k) (ε k) (w k))
      (pairForms D.slotPair (faceAngularForms (f₀ k) (z k) f τ α)) t) := by
  classical
  have hγ := h.hasColourShape_pairFaceForms f (he k) le_rfl (hε k) (hz k) (hzU k)
    (fun _ _ => Iff.rfl) (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) (hs k) hd hb
    J
  exact ((h.integrable_colourFace hd he hε hε2 hz hzU hs hws hwK hJ (hD :) (⇑b) (fun _ => ξ) k
    hf').1 t ht).congr (faceDensity_colouringForms_ae_eq_of_full hγ ht
      (Manifold3.KKT.tsupport_pieceWeight (he k) le_rfl (hε k) (hwK k)).2 hD hf
      (c := fun _ => ξ) fun _ => rfl)

end Integrable

section Full

variable {n : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin (n + 1)) → ι}
  (f : BlockMap cl) {z : Fin (n + 1) → M} {N : Set (Fin (n + 1) → E3)}
  (hfull : ∀ u, f.first (some u) = some 0) (he : IsEndParametrisation o f₀) (hr : r ≤ 1)
  (hε : IsRadius f₀ r z ε) (hz : ∀ v, z v ≠ f₀ 0)
  (hcl : ∀ a b, cl a = cl b ↔ place f₀ z a = place f₀ z b)
  (hN : ∀ x ∈ N, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε)
  (hd : IsFamilyData o τ α) {D : Diagram (Fin (n + 1)) Empty} (hD : D.IsLoopFree) (t : ℝ)

/-- The value on a screen of minus the transgressed forms of the data at `c` in the chart at
`x₀`. -/
def angularScreenDensity (D : Diagram (Fin (n + 1)) Empty) (α : ℝ × M →
      ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x₀ : M) (t : ℝ) (c : E3) (u : Fin (n + 1) → E3) : ℝ :=
  screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
    (fun h => (-1 : ℝ) • transgressedForm anomalyConstant D.slotPair u
      (connectionInChart α x₀ (t, c)).toLinearMap
      (connectionDifferential (connectionInChart α x₀) (t, c)) h)
    (gaugeSlope u) (rateDirections fun i => EuclideanSpace.single i 1)

/-- Minus the transgressed forms have a homogeneous value on screens. -/
theorem angularScreenDensity_smul (x₀ : M) (c : E3) {u : Fin (n + 1) → E3}
    {σ : ℝ} (hσ : 0 < σ) :
    σ ^ (3 * n) * angularScreenDensity D α x₀ t c (σ • u) = angularScreenDensity D α x₀ t c u :=
  Manifold3.KKT.screenValue_smul _ _ hσ (fun h _ X Z => by
    simp only [LinearMap.smul_apply, transgressedForm_eq_angularValue, map_smul]
    rw [angularValue_smul hσ.ne', Real.sign_of_pos hσ, one_mul]) u _

include hfull hε hz hcl hN hd hD

/-- **The flux on the full face of the angular form.** -/
theorem fluxDensity_faceAngularForms {q : Fin (n + 1) → E3} (hq : q ∈ f.genericSet N)
    (ℓ : (Fin (n + 1) → E3) →L[ℝ] ℝ) :
    Manifold3.KKT.fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
        (pairForms D.slotPair (faceAngularForms f₀ z f τ α)) (t, q) ℓ =
      ℓ (f.movedPart q) * (LinearMap.det (frameReading τ (z 0) (t, q 0)).toLinearMap ^ n *
        angularScreenDensity D α (z 0) t (q 0)
          (framedScreen (frameReading τ (z 0) (t, q 0)).toLinearMap fun u => q u.1)) := by
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have htarget : ∀ a, position (f.first (some a)) q ∈ (extChartAt (𝓡 3) (z a)).target := fun a =>
    hε.mem_target (some a) (hz a) _ (f.position_first_mem_ball hε hN hq (some a))
  have hc : position (f.first (some (0 : Fin (n + 1)))) q = q 0 := by
    simp [hfull, Manifold3.KKT.position_apply]
  have hq0 : q 0 ∈ (extChartAt (𝓡 3) (z 0)).target := hc ▸ htarget 0
  have hza : ∀ a, z a = z 0 := fun a =>
    f.place_eq_of_first_eq hcl ((hfull a).trans (hfull 0).symm)
  have hbase : ∀ a X, blockBase f a X = (X.1, X.2 0) := fun a X => by
    show (X.1, position (f.first (some a)) X.2) = _
    simp [hfull, Manifold3.KKT.position_apply]
  set L := frameReading τ (z 0) (t, q 0) with hL
  set off : Fin (n + 1) → E3 := screenOf 0 fun u => q u.1 with hoff
  have hLinj : Function.Injective L.toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv =>
      Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hq0 hv
  let S : ℝ × E3 →ₗ[ℝ] Fin (n + 1) → E3 := LinearMap.pi fun v =>
    ((fderiv ℝ (frameReading τ (z 0)) (t, q 0)).flip (off v)).toLinearMap
  have hS : ∀ X, S X 0 = 0 := fun X => by simp [S, hoff]
  set u := framedScreen L.toLinearMap (fun w : {v : Fin (n + 1) // v ≠ 0} => q w.1) with hu
  have hrad : KillsRadial D.tailSlots (fun h => (-1 : ℝ) • transgressedForm anomalyConstant
      D.slotPair u (connectionInChart α (z 0) (t, q 0)).toLinearMap
      (connectionDifferential (connectionInChart α (z 0)) (t, q 0)) h) u :=
    killsRadial_neg_transgressedForm fun h _ e => hloop h (f.injective_screen_of_mem hfull hq
      (hLinj (by simpa [edgeDifference, sub_eq_zero, hu, Manifold3.KKT.framedScreen_eq] using e)))
  have hform : ∀ h : Fin (n + 1) × Fin 3, ∀ X Z,
      Manifold3.KKT.formsAt (pairForms D.slotPair (faceAngularForms f₀ z f τ α)) (t, q) h X Z =
      ((-1 : ℝ) • transgressedForm anomalyConstant D.slotPair u
        (connectionInChart α (z 0) (t, q 0)).toLinearMap
        (connectionDifferential (connectionInChart α (z 0)) (t, q 0)) h)
      ((X.1, X.2 0), fun v => L (screenOf 0 (fun w => X.2 w.1) v) + S (X.1, X.2 0) v)
      ((Z.1, Z.2 0), fun v => L (screenOf 0 (fun w => Z.2 w.1) v) + S (Z.1, Z.2 0) v) := by
    intro h X Z
    have hne := hloop h
    have hδ := f.offsetVector_ne_zero hq (a := some (D.slotPair h).1) (b := some h.1)
      (fun e => hne (Option.some_inj.1 e)) ((hfull _).trans (hfull _).symm)
    simp only [Manifold3.KKT.formsAt_apply, pairForms]
    rw [faceAngularForms_apply f hd ((hfull _).trans (hfull _).symm) (hz _) (htarget _) hδ]
    simp only [LinearMap.smul_apply, transgressedForm_eq_angularValue, smul_eq_mul, neg_one_mul,
      hbase, hza h.1]
    have hsc : ∀ x, f.offsetVector (some (D.slotPair h).1, some h.1) x =
        screenOf 0 (fun w => x w.1) (D.slotPair h).1 - screenOf 0 (fun w => x w.1) h.1 :=
      fun x => by simp [BlockMap.offsetVector, f.offset_full hfull]
    have hu' : edgeDifference D.slotPair h u =
        L (f.offsetVector (some (D.slotPair h).1, some h.1) q) := by
      simp [edgeDifference, hu, Manifold3.KKT.framedScreen_eq, hsc]
    have hvel : ∀ X : ℝ × (Fin (n + 1) → E3),
        edgeDifference D.slotPair h
          (fun v => L (screenOf 0 (fun w => X.2 w.1) v) + S (X.1, X.2 0) v) =
        fderiv ℝ (frameReading τ (z 0)) (t, q 0) (X.1, X.2 0)
            (f.offsetVector (some (D.slotPair h).1, some h.1) q) +
          L (f.offsetVector (some (D.slotPair h).1, some h.1) X.2) := fun X => by
      simp [edgeDifference, S, hsc, hoff]
      abel
    rw [hu', hvel, hvel]
  exact f.fluxDensity_eq_screenValue hfull (slotPair_involutive D) (mem_tailSlots_iff D) hloop t hq
    hLinj LinearMap.id S hS hrad (fun h _ => hform h) ℓ

include he hr

/-- **The full face of the angular form** is the coefficient times the integral of the square of
the curvature over the place. -/
theorem graphFace_faceAngularForms {W : (Fin (n + 1) → E3) → ℝ} (hWN : tsupport W ⊆ N)
    (hi : Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (pairForms D.slotPair (faceAngularForms f₀ z f τ α)) t)) :
    f.graphFace W (faceAngularForms f₀ z f τ α) t D =
      faceAnomalyCoefficient D * (placeSign o f₀ (z 0) * ∫ c, W (fun _ => c) *
        curvatureSquareForm α t (placeMap f₀ (z 0) c) (fun i =>
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z 0)) c (EuclideanSpace.single i 1))) := by
  classical
  set hp := slotPair_involutive D
  set hT := mem_tailSlots_iff D
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have hcard := Manifold3.KKT.two_mul_card_chosen hp hT
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hn : Odd n := by rw [Nat.odd_iff]; omega
  obtain ⟨hae, hsplit⟩ := Manifold3.KKT.integral_eq_integral_anchoredOffsets hi
  rw [BlockMap.graphFace, hsplit, faceAnomalyCoefficient, mul_assoc]
  refine congrArg (fun x : ℝ => ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * x) ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae, Measure.ae_ne volume (0 : E3)] with c hc hc0
  by_cases hw0 : W (fun _ => c) = 0
  · simp [BlockMap.faceDensity, f.scaleMap_zero_anchoredOffsets hfull, hw0]
  have hcN : (fun _ => c) ∈ N := hWN (subset_tsupport W (by simpa using hw0))
  have hball : c ∈ Metric.closedBall (placeCentre f₀ (z 0)) ε := hN _ hcN 0
  have hct : c ∈ (extChartAt (𝓡 3) (z 0)).target := hε.mem_target (some 0) (hz 0) c hball
  have hmap : placeMap f₀ (z 0) = (extChartAt (𝓡 3) (z 0)).symm := placeMap_finite (hz 0)
  have hLinj : Function.Injective (frameReading τ (z 0) (t, c)).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv =>
      Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hct hv
  have hcont : ∀ h ∈ D.tailSlots, ContinuousOn
      (fun q => pairForms D.slotPair (faceAngularForms f₀ z f τ α) h (t, q)) (f.genericSet N) := by
    intro h _ q hq
    exact (continuousAt_faceAngularForms hd ((hfull _).trans (hfull _).symm) (hz _)
      (hε.mem_target (some h.1) (hz _) _ (f.position_first_mem_ball hε hN hq (some h.1)))
      (f.offsetVector_ne_zero hq (fun e => hloop h (Option.some_inj.1 e))
        ((hfull _).trans (hfull _).symm))).continuousWithinAt
  rw [f.integral_faceDensity_of_screenFlux hfull hp hT hcont hn hcN hc0 hLinj
    (S := angularScreenDensity D α (z 0) t c)
    (fun u _ σ hσ => angularScreenDensity_smul t (z 0) c hσ) (fun y hy ℓ => by
      rw [fluxDensity_faceAngularForms f hfull hε hz hcl hN hd hD t
        (f.anchoredOffsets_mem_genericSet hfull hcN hc0 hy) ℓ,
        Manifold3.KKT.anchoredOffsets_screen, Manifold3.KKT.anchoredOffsets_zero]) hc]
  -- the sign of the chart and the integral over the window
  have hsign : Real.sign (LinearMap.det (frameReading τ (z 0) (t, c)).toLinearMap) =
      placeSign o f₀ (z 0) := by
    rw [← Manifold3.KKT.placeSign_eq_sign_det_of_positive he hr hε 0 hball (τ t _)
      (hd.positive t _)]
    refine congrArg (fun T : E3 →ₗ[ℝ] E3 => Real.sign (LinearMap.det T)) (LinearMap.ext fun v => ?_)
    exact (blockVelocity_eq (t := t) hmap hct v).symm
  have hwin : ∫ y in screenWindow 0, angularScreenDensity D α (z 0) t c (screenOf 0 y) =
      (-1) ^ D.tailSlots.card * anomalyCoefficient 0 hp hT anomalyConstant *
        curvatureSquareForm α t (placeMap f₀ (z 0) c) (fun i =>
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z 0)) c (EuclideanSpace.single i 1)) := by
    rw [mul_assoc, curvatureSquareForm_placeMap (fun x₀ => hd.smooth_form x₀) (hz 0) hct t,
      ← Manifold3.KKT.setIntegral_screenValue_transgressed hp hT (fun h _ => hloop h),
      ← integral_const_mul]
    refine setIntegral_congr_fun (Manifold3.KKT.measurableSet_screenWindow 0) fun y _ => ?_
    rw [angularScreenDensity, screenValue, Manifold3.KKT.edgeForm_smul_forms hp hT,
      Finset.prod_const]
    rfl
  rw [hsign, hwin]
  ring

end Full

end Gauge.AxelrodSinger

end
