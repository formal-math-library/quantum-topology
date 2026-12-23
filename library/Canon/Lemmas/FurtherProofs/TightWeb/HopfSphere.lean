/-
The orbifold of the Hopf link exists.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Scaled
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignChange
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Agree
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapSphere
import Canon.Lemmas.FurtherProofs.TightWeb.HopfCollar

/-!
# The orbifold of the Hopf link

The three-sphere is the orbifold of its two complex coordinates.  Off the Hopf link it is the
cylinder over the torus, with the bundle of the lines over the torus.

## Main results

* `FurtherProofs.TightWeb.exists_isHopfSphere`: the orbifold exists.
* `FurtherProofs.TightWeb.IsHopfSphere.agreesAt`,
  `FurtherProofs.TightWeb.IsHopfSphere.exists_torusBundle`: the tori round the link.
* `FurtherProofs.TightWeb.agreesAt_of_consistsOf`: tori in other manifolds.
-/

open Set Function Topology Module
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace
open InstantonKnot (IsLineField surjective_mfderiv_sphere)
open Lasagna.SphereSquare (complexCoords)

attribute [local instance 100] plainSpace

/-- The coordinates of the three-sphere are a Hopf map. -/
theorem isHopfMap_sphereMap : IsHopfMap (𝓡 3) sphereMap := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have h (L : ℂ × ℂ →L[ℝ] ℂ) (hL : Surjective L)
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : L (sphereMap x) = 0) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => L (sphereMap y)) x) :=
    surjective_mfderiv_sphere
      (L.comp (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)).hasFDerivAt hx
        (hL.comp complexCoords.surjective)
  exact ⟨complexCoords.contDiff.contMDiff.comp contMDiff_coe_sphere,
    fun x hx => ne_zero_of_mem_unit_sphere x (complexCoords.map_eq_zero_iff.1 hx),
    h (.fst ℝ ℂ ℂ) Prod.fst_surjective, h (.snd ℝ ℂ ℂ) Prod.snd_surjective⟩

/-- **The bundle of a line** over an oriented manifold. -/
theorem exists_consistsOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {n : ℕ} (o : Manifold.Orientation I M) (hn : finrank ℝ E = n) (h0 : 0 < n) {m : ℕ}
    {P : M → Matrix (Fin m) (Fin m) ℂ} (hP : IsLineField I P) :
    ∃ (T : InstantonKnot.MetricFrame I M n) (G : InstantonKnot.QuaternionBundle T),
      T.IsOriented o ∧ G.ConsistsOf P := by
  obtain ⟨T, hT⟩ := InstantonKnot.MetricFrame.exists_isOriented o hn h0
  obtain ⟨ι, _, s, hs, h, G, hG⟩ := hP.exists_consistsOf T
  exact ⟨_, G, hT, hG⟩

/-- The frames of an oriented manifold belong to its orientation. -/
private theorem isOver_plainFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {n : ℕ} {o : Manifold.Orientation I M} {T : InstantonKnot.MetricFrame I M n}
    (h : T.IsOriented o) : (plainFrame T).IsOver o := by
  obtain ⟨hn, h1⟩ := h
  refine ⟨hn, fun (y : M) _ => (congrArg (Manifold.frameSign _) (funext fun i => ?_)).trans (h1 y)⟩
  show mfderiv I I id y _ = _
  rw [mfderiv_id]
  rfl

/-- A collar of a torus as a partial diffeomorphism, with the height first. -/
private theorem exists_openPartialHomeomorph {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {u : (Circle × Circle) × ℝ → N} (hu : IsOpenEmbedding u)
    (hu' : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (ho : (Surface.torusOrientation.prod Manifold3.realLine).Preserves o u) :
    ∃ c : OpenPartialHomeomorph (ℝ × Circle × Circle) N, c.source = univ ∧
      (∀ p, c p = u (p.2, p.1)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞ c c.source ∧
      ContMDiffOn (𝓡 3) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞ c.symm c.target ∧
      (Manifold3.realLine.prod Surface.torusOrientation).Preserves o c := by
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞ (u ∘ Prod.swap) :=
    hu'.comp' (Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph
  exact ⟨(hu.comp (Homeomorph.prodComm _ _).isOpenEmbedding).toOpenPartialHomeomorph, rfl,
    fun p => rfl, h1.contMDiff.contMDiffOn,
    Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt fun p _ => h1 p, fun p =>
      (ho _).comp (Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp) p)
        ((hu' _).mdifferentiableAt (by simp)) (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)⟩

variable {T : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : InstantonKnot.QuaternionBundle T}

/-- The bundle of the lines over the torus is that of the two coordinates. -/
private theorem isHopfBy_torus (hG : G.ConsistsOf torusLine) :
    (plainQuaternions G).IsHopfBy (fun z => ((z.1 : ℂ), (z.2 : ℂ))) torusTurn := by
  have h := QuaternionBundle.isHopfBy_of_torusLine (F := plainQuaternions G) (e := .refl _)
    (f := id) contMDiff_id (isPlain_plainBundle G.toMetricBundle).toIsWindow hG
  exact h

/-- The torus is the orbifold of its two coordinates. -/
private theorem isHopfSpace_torus (hG : G.ConsistsOf torusLine) :
    IsHopfSpace ((𝓡 1).prod (𝓡 1)) fun z : Circle × Circle => ((z.1 : ℂ), (z.2 : ℂ)) where
  contMDiff_proj := contMDiff_id
  mem_regular_iff {y} := ⟨fun _ => ⟨Circle.coe_ne_zero _, Circle.coe_ne_zero _⟩,
    fun _ => mem_univ (y : Circle × Circle)⟩
  exists_isRoot y := by
    obtain ⟨W, r, -, hy, hr, -⟩ := (isHopfBy_torus hG).exists_frame y
    refine ⟨W, r, hy, hr, fun z hz v w h => ?_⟩
    have h1 := mfderiv_prodMk (I := (𝓡 1).prod (𝓡 1)) (I' := (𝓡 1).prod (𝓡 1))
      (mdifferentiableAt_id (M := Circle × Circle) (x := z))
      ((hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_id] at h1
    exact congrArg Prod.fst ((congrArg (fun L => L v) h1).symm.trans
      (h.trans (congrArg (fun L => L w) h1)))

/-- The coordinates in the collar are positive multiples of those of the torus. -/
private theorem exists_sphereMap_eq : ∃ c : ℝ × Circle × Circle → ℝ × ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ × ℝ) ∞ c ∧
      (∀ p, 0 < (c p).1 ∧ 0 < (c p).2) ∧ (fun p => sphereMap (hopfCollar (p.2, p.1))) =
        fun p => ((c p).1 • (p.2.1 : ℂ), (c p).2 • (p.2.2 : ℂ)) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => (√(Real.exp x ^ 2 + 1))⁻¹ :=
    (((Real.contDiff_exp.pow 2).add contDiff_const).sqrt fun x => by positivity).inv
      fun x => by positivity
  refine ⟨_, ((h1.mul Real.contDiff_exp).prodMk h1).contMDiff.comp contMDiff_fst,
    fun p => ⟨by dsimp; positivity, by dsimp; positivity⟩, funext fun p =>
      Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)⟩ <;>
    simp [sphereMap, hopfCollar, mul_assoc, Complex.exp_ofReal_re]

/-- The bundle over the cylinder of the torus covers the part of the sphere off the link. -/
private theorem exists_isCovered
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {F : QuaternionBundle T₀}
    {U : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsHopfOver (Manifold.sphereOrientation 3) sphereMap U)
    (hT : T.IsOriented Surface.torusOrientation) (hG : G.ConsistsOf torusLine) :
    ∃ c : OpenPartialHomeomorph (ℝ × Circle × Circle)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), c.source = univ ∧
      (∀ p, c p = hopfCollar (p.2, p.1)) ∧ (plainFrame T).cylinder.IsPositive T₀ c ∧
      (plainQuaternions G).cylinder.IsCovered F.toMetricBundle c fun p =>
        (torusTurn p.2).symm.trans (U (hopfCollar (p.2, p.1))) := by
  obtain ⟨c, hcs, hc, hc1, hc2, ho⟩ := exists_openPartialHomeomorph isOpenEmbedding_hopfCollar
    isLocalDiffeomorph_hopfCollar preserves_hopfCollar
  obtain ⟨a, ha, ha0, h1⟩ := exists_sphereMap_eq
  have h2 := (isHopfSpace_torus hG).cylinder.smul ha ha0
  have h3 := (isHopfBy_torus hG).cylinder.smul ha ha0
  rw [← h1] at h2 h3
  have hψ : ∀ p ∈ c.source, sphereMap (c p) = sphereMap (hopfCollar (p.2, p.1)) := fun p _ => by
    rw [hc]
  have h4 := h3.isCovered h.isHopfMap h.isHopfSpace h2 h.toIsHopfBy hc1 hc2 hψ
  simp only [hc] at h4
  exact ⟨c, hcs, hc, (isOver_plainFrame hT).cylinder.isPositive h.isHopfMap h.isHopfSpace h2
    h.isOver hc1 hc2 hψ fun p _ => ho p, h4⟩

/-- **The orbifold of the Hopf link exists.** -/
theorem exists_isHopfSphere :
    ∃ (_ : OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
      (F₀ : QuaternionBundle T₀)
      (U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      IsHopfSphere F₀ U₀ ∧ IsLocallyDouble (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        IsSharp (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨_, hS, hd, -, T₀, F, U, hT, hF⟩ := isHopfMap_sphereMap.exists_isHopfBy
    (Manifold.sphereOrientation 3) finrank_euclideanSpace_fin three_pos
  obtain ⟨T, G, hTo, hG⟩ := exists_consistsOf (n := 2) Surface.torusOrientation (by simp) two_pos
    isLineOf_torusLine.toIsLineField
  obtain ⟨c, hcs, hc, hp, hm⟩ := exists_isCovered ⟨hF, isHopfMap_sphereMap, hS, hT⟩ hTo hG
  -- other identifications of the fibres off the link
  have h1 (z) (u v : ℍ[ℝ]) :
      (torusTurn z).symm (u * v) = (torusTurn z).symm u * (torusTurn z).symm v :=
    (torusTurn z).injective (by simp [(isHopfBy_torus hG).map_mul])
  obtain ⟨F₁, R, hR, hRF, h2⟩ := F.exists_withFibres (η := Unit)
    (fun _ => (plainQuaternions G).cylinder) (fun _ => hp) (fun _ p u v => by
      simp only [LinearIsometryEquiv.trans_apply, h1, hF.map_mul]) (fun _ => hm)
        Subsingleton.pairwise
  refine ⟨_, T₀, F₁, fun x => (U x).trans (R x).symm,
    ⟨⟨hF.comp hR hRF rfl, isHopfMap_sphereMap, hS, hT⟩,
      fun p => LinearIsometryEquiv.ext fun v => ?_⟩, hd, hS.isSharp isHopfMap_sphereMap⟩
  have h3 : R (c (p.2, p.1)) = (torusTurn p.1).symm.trans (U (hopfCollar p)) :=
    (h2 ()).2 (p.2, p.1) ⟨mem_univ _, mem_univ _⟩ (hcs ▸ mem_univ _)
  rw [hc] at h3
  rw [h3]
  exact congrArg (torusTurn p.1) ((U (hopfCollar p)).symm_apply_apply v)

namespace IsHopfSphere

variable [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀}
  {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h₀ : IsHopfSphere F₀ U₀)
include h₀

private theorem exists_agreesAlong (hT : T.IsOriented Surface.torusOrientation)
    (hG : G.ConsistsOf torusLine) :
    ∃ c : OpenPartialHomeomorph (ℝ × Circle × Circle)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), c.source = univ ∧
      (∀ p, c p = hopfCollar (p.2, p.1)) ∧
        (plainQuaternions G).cylinder.AgreesAlong F₀.toMetricBundle c := by
  obtain ⟨c, hcs, hc, h1, h2⟩ := exists_isCovered h₀.isHopfOver hT hG
  simp only [h₀.eq_torusTurn, LinearIsometryEquiv.symm_trans_self] at h2
  exact ⟨c, hcs, hc, h1, h2⟩

/-- **The tori round the link** agree with the cylinder over the torus. -/
theorem agreesAt (hT : T.IsOriented Surface.torusOrientation) (hG : G.ConsistsOf torusLine)
    (p : ℝ × Circle × Circle) : (plainQuaternions G).cylinder.AgreesAt F₀.toMetricBundle
      (fun p => hopfCollar (p.2, p.1)) p := by
  obtain ⟨c, hcs, hc, h⟩ := h₀.exists_agreesAlong hT hG
  exact ⟨c, hcs ▸ mem_univ p, .of_forall hc, h⟩

/-- **The collar of the torus** round the link is the cylinder over the torus with the bundle of its
lines. -/
theorem exists_torusBundle : ∃ (_ : OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2) (G : QuaternionBundle TS)
    (c : OpenPartialHomeomorph (ℝ × Circle × Circle)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    c.source = univ ∧ (∀ t z, c (t, z) = hopfCollar (z, t)) ∧
      G.IsHopfBy (fun z => ((z.1 : ℂ), (z.2 : ℂ))) torusTurn ∧
        G.cylinder.AgreesAlong F₀.toMetricBundle c := by
  obtain ⟨T, G, hT, hG⟩ := exists_consistsOf (n := 2) Surface.torusOrientation (by simp) two_pos
    isLineOf_torusLine.toIsLineField
  obtain ⟨c, hcs, hc, h⟩ := h₀.exists_agreesAlong hT hG
  exact ⟨_, _, _, c, hcs, fun t z => hc (t, z), isHopfBy_torus hG, h⟩

end IsHopfSphere

/-- **Tori in a manifold** with the bundle of a line agree with the cylinder over the torus. -/
theorem agreesAt_of_consistsOf {Z : Type} [TopologicalSpace Z] [T2Space Z] [SigmaCompactSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {o : Manifold.Orientation (𝓡 3) Z} {P : Z → Matrix (Fin 2) (Fin 2) ℂ}
    {TZ : InstantonKnot.MetricFrame (𝓡 3) Z 3} {FZ : InstantonKnot.QuaternionBundle TZ}
    (hTZ : TZ.IsOriented o) (hFZ : FZ.ConsistsOf P) {u : (Circle × Circle) × ℝ → Z}
    (hu : IsOpenEmbedding u)
    (hu' : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (ho : (Surface.torusOrientation.prod Manifold3.realLine).Preserves o u)
    (hP : ∀ p, P (u p) = torusLine p.1) (hT : T.IsOriented Surface.torusOrientation)
    (hG : G.ConsistsOf torusLine) (p : ℝ × Circle × Circle) :
    (plainQuaternions G).cylinder.AgreesAt (plainBundle FZ.toMetricBundle)
      (fun p => u (p.2, p.1)) p := by
  obtain ⟨c, hcs, hc, hc1, hc2, hco⟩ := exists_openPartialHomeomorph hu hu' ho
  exact ⟨c, hcs ▸ mem_univ p, .of_forall hc, (isPlain_plainBundle FZ.toMetricBundle).agreesAlong
    (isPlain_plainBundle G.toMetricBundle).cylinder (hG.cylinder.agreesAlong hFZ
      (hT.cylinder.isPositive hTZ hc1 hc2 fun p _ => hco p) (fun p _ => by rw [hc, hP])
        fun _ _ => rfl)⟩

end FurtherProofs.TightWeb

end
