/-
Connections and one-forms of a bundle read in a frame of its lift.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.GaugeAnalysis.WebValueDerivative
import Canon.Lemmas.Manifold.DerivativeSection
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftFrame

/-!
# Connections in a frame of the lift

A frame of the lift of a bundle over an open set `U` reads the connections and the one-forms of
the bundle as connections of the trivial `SU(2)` bundle over `U`.  The reading does not depend on
the piece, so it is smooth, also in the time for paths.

## Main definitions

* `FurtherProofs.InstantonKnot.frameCoefficients`: the coefficients of a connection in the frame,
  at a point of a piece.

## Main results

* `FurtherProofs.InstantonKnot.read_eq`, `FurtherProofs.InstantonKnot.form_eq`: the reading in
  any piece.
* `FurtherProofs.InstantonKnot.isConnection_read`,
  `FurtherProofs.InstantonKnot.isConnection_form`: connections.
* `FurtherProofs.InstantonKnot.isSmoothPath_read`,
  `FurtherProofs.InstantonKnot.isSmoothPath_form`: paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis
open FarTopology.Excision
open FarTopology.InstantonClosed (IsSmoothFamily IsSmoothPath)
open InstantonFloer.Closed (OrientedFrame)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] starModule_quaternion_real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}

/-! ### Components of tangent vectors -/

/-- The components of the image of a vector under a chart. -/
theorem components_mfderiv {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) (v : Coord 3) :
    LiftFrame.components A i x (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v) = v :=
  (Manifold.isInvertible_mfderiv_of_bijective
    (A.bijective_mfderiv i x hx.1 hx.2)).inverse_apply_self v

/-- A tangent vector is the image of its components. -/
theorem mfderiv_components {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x)
    (w : TangentSpace (𝓡 3) (A.chart i x)) :
    mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x (LiftFrame.components A i x w) = w :=
  (Manifold.isInvertible_mfderiv_of_bijective
    (A.bijective_mfderiv i x hx.1 hx.2)).self_apply_inverse w

/-- The components change with the chart by the derivative of the change of charts. -/
theorem components_change {i j : A.Index} {x y : Coord 3} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) {ψ : Coord 3 → Coord 3} (hψ : DifferentiableAt ℝ ψ x)
    (hψx : ψ x = y) (hl : ∀ᶠ r in 𝓝 x, A.chart j (ψ r) = A.chart i r)
    (w : TangentSpace (𝓡 3) (A.chart i x)) :
    LiftFrame.components A j y w = fderiv ℝ ψ x (LiftFrame.components A i x w) := by
  subst hψx
  have hev : A.chart i =ᶠ[𝓝 x] A.chart j ∘ ψ := hl.mono fun r hr => hr.symm
  have hd : ∀ v : Coord 3, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart j) (ψ x) (fderiv ℝ ψ x v) := fun v => by
    rw [hev.mfderiv_eq, mfderiv_comp x ((A.contMDiffAt_chart j _ hy.1 hy.2).mdifferentiableAt
      (by simp)) hψ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have h := components_mfderiv hy (fderiv ℝ ψ x (LiftFrame.components A i x w))
  rw [← hd, mfderiv_components hx] at h
  exact h

/-- The components are the derivative of a local inverse of the chart. -/
theorem components_eq_mfderiv {i : A.Index} {V : Set (Coord 3)} {τ : M → Coord 3}
    (hVo : IsOpen V) (hV : V ⊆ {r | A.IsRegularPoint i r}) (ho : IsOpen (A.chart i '' V))
    (hτ : ∀ r ∈ V, τ (A.chart i r) = r)
    (hτs : ContMDiffOn (𝓡 3) 𝓘(ℝ, Coord 3) ∞ τ (A.chart i '' V)) {x : Coord 3} (hx : x ∈ V)
    (w : TangentSpace (𝓡 3) (A.chart i x)) :
    LiftFrame.components A i x w = mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ (A.chart i x) w := by
  have hid : τ ∘ A.chart i =ᶠ[𝓝 x] id := eventually_of_mem (hVo.mem_nhds hx) hτ
  have h := hid.mfderiv_eq (I := 𝓘(ℝ, Coord 3)) (I' := 𝓘(ℝ, Coord 3))
  rw [mfderiv_comp x ((hτs.contMDiffAt (ho.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp))
    ((A.contMDiffAt_chart i x (hV hx).1 (hV hx).2).mdifferentiableAt (by simp)), mfderiv_id] at h
  have h' := congrArg (fun T : Coord 3 →L[ℝ] Coord 3 => T (LiftFrame.components A i x w)) h
  exact h'.symm.trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ (A.chart i x))
    (mfderiv_components (hV hx) w))

/-! ### The reading in any piece -/

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : BifoldBundle A} {U : Opens M} {L : SpinLift P U} (σ : LiftFrame L) {B b : FrameOneForm A}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients of a one-form in the lift as a sum. -/
theorem spinPotential_eq_sum (p : L.pieces) (x v : Coord 3) :
    spinPotential L b p x v = ∑ μ, v μ • spinValue (b p.1.1 x μ) := by
  simp only [spinPotential, ContinuousLinearMap.comp_apply, formPotential_apply, map_sum, map_smul,
    ParallelFrame.spinCLM_apply]

omit [IsManifold (𝓡 3) ∞ M] in
/-- One-forms follow the changes of frames of the lift. -/
theorem spinPotential_change (hb : P.IsOneForm b) {p q : L.pieces} {x y : Coord 3}
    (hx : x ∈ p.1.2) (hy : y ∈ q.1.2) (h : A.chart p.1.1 x = A.chart q.1.1 y)
    (w : TangentSpace (𝓡 3) (A.chart p.1.1 x)) :
    spinPotential L b q y (LiftFrame.components A q.1.1 y w) = L.lift p.1 q.1 x y *
      spinPotential L b p x (LiftFrame.components A p.1.1 x w) * star (L.lift p.1 q.1 x y) := by
  have hxr := ((L.isOpen_piece p.1 p.2).2 x hx).1
  have hyr := ((L.isOpen_piece q.1 q.2).2 y hy).1
  obtain ⟨W, ψ, hψ, hxW, hψx, -⟩ := exists_lift_regular hxr hyr.1 h
  have hψs : DifferentiableAt ℝ ψ x :=
    (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hxW)).differentiableAt (by simp)
  have hl := L.liftsRotation p.1 p.2 q.1 q.2 x hx y hy h
  set T := P.transition p.1.1 q.1.1 x y with hT
  set v := LiftFrame.components A p.1.1 x w with hv
  rw [components_change hxr hyr hψs hψx (eventually_of_mem (hψ.1.mem_nhds hxW) hψ.2.2.2.2) w]
  have hlaw : formPotential b q.1.1 y (fderiv ℝ ψ x v) * T = T * formPotential b p.1.1 x v := by
    have hv' : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    nth_rewrite 1 [hv']
    simp only [formPotential_apply, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have := fun μ => hb.2.2.2 p.1.1 q.1.1 W ψ hψ x hxW hxr.2 μ
    simp only [hT, hψx] at this ⊢
    simp only [← this, jacobian, Matrix.of_apply, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
      smul_smul]
  rw [spinPotential_apply, spinPotential_apply,
    ← spinValue_conj hl (star_formPotential hb _ _ _), ← hlaw, mul_assoc,
    (ParallelFrame.lifts_star hl).2, mul_one]

/-- The coefficients of a connection in the frame `σ` of the lift, at a point of the piece `p`. -/
def frameCoefficients (σ : LiftFrame L) (B : FrameOneForm A) (p : L.pieces) (x v : Coord 3) :
    ℍ[ℝ] :=
  star (σ.toFun p x) * spinPotential L B p x v * σ.toFun p x +
    star (σ.toFun p x) * fderiv ℝ (σ.toFun p) x v

/-- The coefficients of a connection in a frame of the lift do not depend on the piece. -/
theorem frameCoefficients_change (hB : P.IsConnection B) {p q : L.pieces} {x y : Coord 3}
    (hx : x ∈ p.1.2) (hy : y ∈ q.1.2) (h : A.chart p.1.1 x = A.chart q.1.1 y)
    (w : TangentSpace (𝓡 3) (A.chart p.1.1 x)) :
    frameCoefficients σ B q y (LiftFrame.components A q.1.1 y w) =
      frameCoefficients σ B p x (LiftFrame.components A p.1.1 x w) := by
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece p.1 p.2
  obtain ⟨hqo, hqr⟩ := L.isOpen_piece q.1 q.2
  obtain ⟨ψ, g, hψ, hg, hψx, hl, hev⟩ := exists_change_lift L p.2 q.2 hx hy h
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
  have hpair : Tendsto (fun r => (r, ψ r)) (𝓝 x) (𝓝 (x, y)) := by
    rw [← hψx]
    exact continuousAt_id.prodMk hψ.continuousAt
  have hgl : ∀ᶠ r in 𝓝 x, r ∈ p.1.2 → L.lift p.1 q.1 r (ψ r) = g r := by
    filter_upwards [hpair.eventually hev, hl] with r hr hr' hrp
    exact (hr hrp hr'.1 hr'.2.symm).2
  rw [components_change (hpr x hx).1 (hqr y hy).1 hψd hψx (hl.mono fun r hr => hr.2) w]
  set v := LiftFrame.components A p.1.1 x w
  have hα := (isPotential_spinPotential L hB).2.2 p q x hx y hy ψ g hψ hg hψx hl hgl v
  -- the frame at the other end
  have hσ : (fun r => σ.toFun q (ψ r)) =ᶠ[𝓝 x] fun r => g r * σ.toFun p r := by
    filter_upwards [hl, hgl, hpo.mem_nhds hx] with r hr hr' hrp
    rw [← hr' hrp, σ.lift_mul p.1 p.2 q.1 q.2 r hrp (ψ r) hr.1 hr.2.symm]
  have hσp : DifferentiableAt ℝ (σ.toFun p) x :=
    ((σ.contDiffOn_toFun p.1 p.2).contDiffAt (hpo.mem_nhds hx)).differentiableAt (by simp)
  have hσq : DifferentiableAt ℝ (σ.toFun q) (ψ x) := by
    rw [hψx]
    exact ((σ.contDiffOn_toFun q.1 q.2).contDiffAt (hqo.mem_nhds hy)).differentiableAt (by simp)
  have hd : fderiv ℝ (σ.toFun q) y (fderiv ℝ ψ x v) =
      g x * fderiv ℝ (σ.toFun p) x v + fderiv ℝ g x v * σ.toFun p x := by
    have h1 := (hσq.hasFDerivAt.comp x hψd.hasFDerivAt).congr_of_eventuallyEq hσ.symm
    have h2 := h1.unique (hgd.hasFDerivAt.mul' hσp.hasFDerivAt)
    rw [hψx] at h2
    exact congrArg (fun T : Coord 3 →L[ℝ] ℍ[ℝ] => T v) h2
  have hσx : σ.toFun q y = g x * σ.toFun p x := by
    have := hσ.self_of_nhds
    simpa only [hψx] using this
  have hgx : star (g x) * g x = 1 := by
    rw [← hgl.self_of_nhds hx, hψx]
    exact (ParallelFrame.unit_mul_star
      (L.liftsRotation p.1 p.2 q.1 q.2 x hx y hy h).1).2
  rw [frameCoefficients, frameCoefficients, hd, hα, hσx, star_mul]
  set s := star (σ.toFun p x)
  set X := spinPotential L B q y (fderiv ℝ ψ x v)
  calc s * star (g x) * X * (g x * σ.toFun p x) + s * star (g x) *
        (g x * fderiv ℝ (σ.toFun p) x v +
          (g x * spinPotential L B p x v - X * g x) * σ.toFun p x)
      = s * (star (g x) * g x) * spinPotential L B p x v * σ.toFun p x +
          s * (star (g x) * g x) * fderiv ℝ (σ.toFun p) x v := by noncomm_ring
    _ = _ := by rw [hgx, mul_one]

/-- The fields of a frame at equal points are equal. -/
private theorem toFun_congr (a : Fin 3) {m m' : M} (h : m = m') :
    (e.toFun a m : EuclideanSpace ℝ (Fin 3)) = e.toFun a m' := by
  subst h
  rfl

/-- **The reading of a one-form does not depend on the piece.** -/
theorem read_eq (hb : P.IsOneForm b) {p : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces)
    {x : Coord 3} (hx : x ∈ p.2) {u : U} (hu : A.chart p.1 x = u) (a : Fin 3) :
    σ.read e b a u = star (σ.toFun p x) * (∑ μ, LiftFrame.components A p.1 x
      (e.toFun a (A.chart p.1 x)) μ • spinValue (b p.1 x μ)) * σ.toFun p x := by
  obtain ⟨hq, hy, hqy⟩ := LiftFrame.piece_mem L u
  have h := hqy.trans hu.symm
  have hc := spinPotential_change hb (p := ⟨_, hq⟩) (q := ⟨p, hp⟩) hy hx h
    (e.toFun a (A.chart (LiftFrame.piece L u).1 (LiftFrame.point L u)))
  simp only [spinPotential_eq_sum] at hc
  have hσ := σ.lift_mul _ hq p hp _ hy x hx h
  have hl := (ParallelFrame.unit_mul_star (L.liftsRotation _ hq p hp _ hy x hx h).1).2
  rw [show LiftFrame.components A p.1 x (e.toFun a (A.chart p.1 x)) = LiftFrame.components A p.1 x
    (e.toFun a (A.chart (LiftFrame.piece L u).1 (LiftFrame.point L u))) from
      congrArg (LiftFrame.components A p.1 x) (toFun_congr e a h.symm), hc, ← hσ, star_mul]
  set ℓ := L.lift (LiftFrame.piece L u) p (LiftFrame.point L u) x
  set s := σ.toFun (LiftFrame.piece L u) (LiftFrame.point L u)
  rw [LiftFrame.read]
  set X := ∑ μ, LiftFrame.components A (LiftFrame.piece L u).1 (LiftFrame.point L u)
    (e.toFun a (A.chart (LiftFrame.piece L u).1 (LiftFrame.point L u))) μ •
      spinValue (b (LiftFrame.piece L u).1 (LiftFrame.point L u) μ)
  calc star s * X * s = star s * (star ℓ * ℓ) * X * (star ℓ * ℓ) * s := by
        rw [hl, mul_one, mul_one]
    _ = _ := by noncomm_ring

/-- **The reading of a connection does not depend on the piece.** -/
theorem form_eq (hB : P.IsConnection B) (p : L.pieces) {x : Coord 3} (hx : x ∈ p.1.2) {u : U}
    (hu : A.chart p.1.1 x = u) (a : Fin 3) :
    σ.form e B a u = frameCoefficients σ B p x
      (LiftFrame.components A p.1.1 x (e.toFun a (A.chart p.1.1 x))) := by
  obtain ⟨hq, hy, hqy⟩ := LiftFrame.piece_mem L u
  have h := hqy.trans hu.symm
  have hc := frameCoefficients_change σ hB (p := ⟨_, hq⟩) (q := p) hy hx h
    (e.toFun a (A.chart (LiftFrame.piece L u).1 (LiftFrame.point L u)))
  rw [show LiftFrame.components A p.1.1 x (e.toFun a (A.chart p.1.1 x)) =
    LiftFrame.components A p.1.1 x
      (e.toFun a (A.chart (LiftFrame.piece L u).1 (LiftFrame.point L u))) from
      congrArg (LiftFrame.components A p.1.1 x) (toFun_congr e a h.symm), hc, frameCoefficients,
    spinPotential_eq_sum]
  rfl

/-- Functions that are smooth functions of the points of the pieces and of the components of a
field are smooth. -/
theorem isSmoothFamily_of_pieces {F : ℝ → U → ℍ[ℝ]} (a : Fin 3)
    (G : L.pieces → (ℝ × Coord 3) × Coord 3 → ℍ[ℝ])
    (hG : ∀ p, ContDiffOn ℝ ∞ (G p) ((univ ×ˢ p.1.2) ×ˢ univ))
    (hF : ∀ t (u : U) (p : L.pieces) (x : Coord 3), x ∈ p.1.2 → A.chart p.1.1 x = u →
      F t u = G p ((t, x), LiftFrame.components A p.1.1 x (e.toFun a (A.chart p.1.1 x)))) :
    IsSmoothFamily F := by
  rintro ⟨t₀, u₀⟩
  obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece u₀ u₀.2
  obtain ⟨V, τ, hVo, hxV, hVp, ho, hτ, hτs⟩ := (spinFrames L).exists_inverse ⟨p, hp⟩ x hx
  have hreg : V ⊆ {r | A.IsRegularPoint p.1 r} := fun r hr =>
    ((L.isOpen_piece p hp).2 r (hVp hr)).1
  have hu₀ : (u₀ : M) ∈ A.chart p.1 '' V := ⟨x, hxV, hpx⟩
  have hev : ∀ᶠ z : ℝ × U in 𝓝 (t₀, u₀), (z.2 : M) ∈ A.chart p.1 '' V :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds (ho.mem_nhds hu₀)
  have hsub : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × U => (z.2 : M)) (t₀, u₀) :=
    contMDiff_subtype_val.contMDiffAt.comp (t₀, u₀) contMDiffAt_snd
  have hτu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Coord 3) ∞ (fun z : ℝ × U => τ z.2)
      (t₀, u₀) := (hτs.contMDiffAt (ho.mem_nhds hu₀)).comp (t₀, u₀) hsub
  have hde : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Coord 3) ∞ (fun z : ℝ × U =>
      (mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ z.2 (e.toFun a z.2) : Coord 3)) (t₀, u₀) :=
    (Manifold.contMDiffAt_mfderiv_section ho hu₀ hτs
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a _)).comp (t₀, u₀) hsub
  have hx' : τ u₀ = x := by rw [← hpx]; exact hτ x hxV
  have hGp := (hG ⟨p, hp⟩).contDiffAt (((isOpen_univ.prod (L.isOpen_piece p hp).1).prod
    isOpen_univ).mem_nhds (show ((t₀, τ u₀), (mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ u₀
      (e.toFun a u₀) : Coord 3)) ∈ _ from ⟨⟨trivial, by rwa [hx']⟩, trivial⟩))
  refine (hGp.comp_contMDiffAt (f := fun z : ℝ × U => ((z.1, τ z.2),
    (mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ z.2 (e.toFun a z.2) : Coord 3)))
      ((contMDiffAt_fst.prodMk_space hτu).prodMk_space hde)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  obtain ⟨r, hr, hrz⟩ := hz
  rw [hF z.1 z.2 ⟨p, hp⟩ r (hVp hr) hrz, Function.comp_apply,
    components_eq_mfderiv hVo hreg ho hτ hτs hr, ← hrz]
  exact congrArg (fun y : Coord 3 => G ⟨p, hp⟩ ((z.1, y), _)) (hτ r hr).symm

/-! ### Connections and paths -/

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients in the lift of a path of forms that is smooth in the charts are smooth. -/
theorem contDiffOn_spinPotential {v : ℝ → FrameOneForm A}
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => v p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (p : L.pieces) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × Coord 3) × Coord 3 => spinPotential L (v z.1.1) p z.1.2 z.2)
      ((univ ×ˢ p.1.2) ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × Coord 3 => spinPotential L (v z.1) p z.2)
      (univ ×ˢ p.1.2) :=
    (contDiff_const (c := ParallelFrame.spinCLM)).contDiffOn.clm_comp
      ((contDiffOn_formPotential (B := fun z : ℝ × Coord 3 => v z.1) (f := Prod.snd)
        (hs p.1.1)).mono (prod_mono_right fun x hx => ((L.isOpen_piece p.1 p.2).2 x hx).1.1))
  exact (h.comp contDiff_fst.contDiffOn fun z hz => hz.1).clm_apply contDiff_snd.contDiffOn

/-- **A path of one-forms that is smooth in the charts is smooth in the frame.** -/
theorem isSmoothPath_read {v : ℝ → FrameOneForm A} (hv : ∀ t, P.IsOneForm (v t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => v p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    IsSmoothPath fun t => σ.read e (v t) := fun a => by
  refine isSmoothFamily_of_pieces e a (fun p z => star (σ.toFun p z.1.2) *
    spinPotential L (v z.1.1) p z.1.2 z.2 * σ.toFun p z.1.2) (fun p => ?_)
    fun t u p x hx hu => ?_
  · have hσ : ContDiffOn ℝ ∞ (fun z : (ℝ × Coord 3) × Coord 3 => σ.toFun p z.1.2)
        ((univ ×ˢ p.1.2) ×ˢ univ) :=
      (σ.contDiffOn_toFun p.1 p.2).comp (contDiff_snd.comp contDiff_fst).contDiffOn
        fun z hz => hz.1.2
    exact (((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hσ).mul
      (contDiffOn_spinPotential hs p)).mul hσ
  · simp only [spinPotential_eq_sum]
    exact read_eq e σ (hv t) p.2 hx hu a

/-- **A path of connections that is smooth in the charts is smooth in the frame.** -/
theorem isSmoothPath_form {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    IsSmoothPath fun t => σ.form e (B t) := fun a => by
  refine isSmoothFamily_of_pieces e a (fun p z => frameCoefficients σ (B z.1.1) p z.1.2 z.2)
    (fun p => ?_) fun t u p x hx hu => form_eq e σ (hB t) p hx hu a
  have hσ : ContDiffOn ℝ ∞ (fun z : (ℝ × Coord 3) × Coord 3 => σ.toFun p z.1.2)
      ((univ ×ˢ p.1.2) ×ˢ univ) :=
    (σ.contDiffOn_toFun p.1 p.2).comp (contDiff_snd.comp contDiff_fst).contDiffOn
      fun z hz => hz.1.2
  have hdσ : ContDiffOn ℝ ∞ (fun z : (ℝ × Coord 3) × Coord 3 =>
      fderiv ℝ (σ.toFun p) z.1.2 z.2) ((univ ×ˢ p.1.2) ×ˢ univ) :=
    (((σ.contDiffOn_toFun p.1 p.2).fderiv_of_isOpen (L.isOpen_piece p.1 p.2).1 (by simp)).comp
      (contDiff_snd.comp contDiff_fst).contDiffOn fun z hz => hz.1.2).clm_apply
        contDiff_snd.contDiffOn
  have hσ' := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hσ
  exact ((hσ'.mul (contDiffOn_spinPotential hs p)).mul hσ).add (hσ'.mul hdσ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients of a form in the lift, read in the frame, are imaginary. -/
theorem re_star_mul_spinPotential (B : FrameOneForm A) (p : L.pieces) {x : Coord 3} (hx : x ∈ p.1.2)
    (v : Coord 3) : (star (σ.toFun p x) * spinPotential L B p x v * σ.toFun p x).re = 0 :=
  InstantonFloer.Closed.re_star_mul_mul
    (ParallelFrame.unit_mul_star (σ.norm_eq_one p.1 p.2 x hx)).2 _

/-- **A one-form in a frame of the lift is a smooth form with imaginary values.** -/
theorem isConnection_read (hb : P.IsOneForm b) :
    InstantonFloer.Closed.IsConnection (σ.read e b) := fun a => by
  refine ⟨FarTopology.InstantonClosed.contMDiff_slice (isSmoothPath_read e σ (v := fun _ => b)
    (fun _ => hb) (fun i μ => (hb.1 i μ).comp contDiff_snd.contDiffOn fun z hz => hz.2) a) 0,
    fun u => ?_⟩
  obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece u u.2
  rw [read_eq e σ hb hp hx hpx, ← spinPotential_eq_sum ⟨p, hp⟩]
  exact re_star_mul_spinPotential σ b ⟨p, hp⟩ hx _

/-- **A connection in a frame of the lift is a connection of the trivial bundle.** -/
theorem isConnection_form (hB : P.IsConnection B) :
    InstantonFloer.Closed.IsConnection (σ.form e B) := fun a => by
  refine ⟨FarTopology.InstantonClosed.contMDiff_slice (isSmoothPath_form e σ (B := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiff_snd.contDiffOn fun z hz => hz.2) a) 0,
    fun u => ?_⟩
  obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece u u.2
  rw [form_eq e σ hB ⟨p, hp⟩ hx hpx, frameCoefficients, Quaternion.re_add,
    re_star_mul_spinPotential σ B ⟨p, hp⟩ hx, zero_add]
  generalize LiftFrame.components A p.1 x (e.toFun a (A.chart p.1 x)) = v
  have hpo := (L.isOpen_piece p hp).1
  have hσ : DifferentiableAt ℝ (σ.toFun p) x :=
    ((σ.contDiffOn_toFun p hp).contDiffAt (hpo.mem_nhds hx)).differentiableAt (by simp)
  have h1 := hσ.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
    (eventually_of_mem (hpo.mem_nhds hx) fun r hr => by simp [σ.norm_eq_one p hp r hr]))
  have h2 := congrArg (fun T : Coord 3 →L[ℝ] ℝ => T v) h1
  simp [Quaternion.inner_def, Quaternion.re_mul] at h2 ⊢
  linarith

end FurtherProofs.InstantonKnot
