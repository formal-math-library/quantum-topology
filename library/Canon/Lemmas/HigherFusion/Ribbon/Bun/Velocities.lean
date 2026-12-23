import Canon.Lemmas.HigherFusion.Ribbon.Bun.Curves
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalRestrictions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.MapsInCharts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameMaps

/-!
# Velocities in `ℝ³`

A framing of the frames of a resolved bundle takes the tangent vectors of the strata of the fibres
to `ℝ³`.  So it gives velocities in `ℝ³` to the smooth curves in these strata, and it is determined
by them.

## Main definitions

* `HigherFusion.WalledBundle.velocity`: the velocity of a curve in a stratum of a fibre.

## Main results

* `HigherFusion.WalledBundle.TangentFrame.exists_isVelocity`
* `HigherFusion.WalledBundle.velocity_injective`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (unzipMap_mem unzipMap_mem_Ioc)

variable {P Q : ParameterSpace} {m n q : ℕ}

/-- The multiples of the derivative of a curve in a set are tangent vectors. -/
theorem _root_.HasDerivAt.smul_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ → E} {v : E} {S : Set E} {t : ℝ} (h : HasDerivAt p v t)
    (hS : ∀ᶠ u in 𝓝 t, p u ∈ S) (r : ℝ) : r • v ∈ tangentConeAt ℝ S (p t) :=
  tangentConeAt_mono (image_subset_iff.2 fun _ hu => hu)
    ((h.hasFDerivAt.hasFDerivWithinAt (s := p ⁻¹' S)).mapsTo_tangent_cone
      ((tangentConeAt_of_mem_nhds hS).ge (mem_univ r)))

/-- The linear map from `ℝ¹` with the value `v`, which is not zero, is injective. -/
theorem injective_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : Function.Injective ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v) :=
  fun x y h => PiLp.ext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    exact smul_left_injective ℝ hv h

/-- The tangent vectors of the strata are the velocities of the smooth curves in them. -/
theorem WalledFamily.IsManifold.exists_hasDerivAt {C : Set Q.Point} {W : WalledFamily Q}
    (hW : W.IsManifold C) {w : Q.Points W.dim} (hw : w ∈ W.space) {v : Fin W.dim → ℝ}
    (hv : v ∈ W.tangent w) :
    ∃ p : ℝ → Fin W.dim → ℝ, p 0 = w.1 ∧ HasDerivAt p v 0 ∧
      ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ p t ∧ p t ∈ W.stratum w := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  obtain ⟨a, ha, rfl⟩ := (tangent_eq_image h hW.subset hw).le hv
  let c (t : ℝ) : (Fin 3 → ℝ) × Q.Vec := (φ (Q.toVec w) + t • a, Q.vec w.2)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hc0 : c 0 = (φ (Q.toVec w), Q.vec w.2) := by simp [c]
  have hct : Tendsto c (𝓝 0) (𝓝 (φ (Q.toVec w), Q.vec w.2)) := hc0 ▸ hc.continuous.tendsto 0
  have hκ : κ (φ (Q.toVec w), Q.vec w.2) = w.1 := (h.mem_space.self_of_nhds.1 hw).2.2
  have hz : Tendsto (fun t => (κ (c t), w.2)) (𝓝 0) (𝓝 w) := by
    have := (h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp hct).prodMk_nhds
      (tendsto_const_nhds (x := w.2))
    rwa [hκ] at this
  have hm : ∀ᶠ t in 𝓝 0, (c t).1 2 ∈ m.1 ∧ ((c t).1 2 ∈ m.2 ↔ w ∈ W.wall) := by
    have h₁ := (h.mem_space.self_of_nhds.1 hw).2.1
    have h₂ : w ∈ W.wall ↔ φ (Q.toVec w) 2 ∈ m.2 := h.mem_wall.self_of_nhds.trans (and_iff_right hw)
    by_cases hw' : w ∈ W.wall
    · refine .of_forall fun t => ?_
      have ht : (c t).1 2 = φ (Q.toVec w) 2 := by simp [c, ha hw']
      rw [ht]
      exact ⟨h₁, h₂.symm⟩
    · have ho := (isOpen_diff_of_mem_wallModels h.mem_wallModels).1.mem_nhds ⟨h₁, h₂.not.1 hw'⟩
      filter_upwards [((continuous_apply 2).comp continuous_fst).continuousAt.tendsto.comp hct ho]
        with t ht
      exact ⟨ht.1, iff_of_false ht.2 hw'⟩
  refine ⟨fun t => κ (c t), (congrArg κ hc0).trans hκ, ?_, ?_⟩
  · have h₁ := (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [← hc0] at h₁
    have h₂ : HasDerivAt c (a, 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (φ (Q.toVec w))).prodMk
        (hasDerivAt_const (0 : ℝ) (Q.vec w.2))
    exact hc0 ▸ h₁.comp_hasDerivAt 0 h₂
  · filter_upwards [hct.eventually h.contDiffAt_symm, hct.eventually h.left_inv,
      hz.eventually h.mem_space, hz.eventually h.mem_wall, hm] with t h₁ h₂ h₃ h₄ h₅
    have h₂ : φ (Q.toVec (κ (c t), w.2)) = (c t).1 := h₂
    rw [h₂] at h₃ h₄
    have h₆ := h₃.2 ⟨(h.mem_space.self_of_nhds.1 hw).1, h₅.1, rfl⟩
    exact ⟨h₁.comp t hc.contDiffAt, h₆, h₄.trans ((and_iff_right h₆).trans h₅.2)⟩

namespace WalledBundle

variable {B : WalledBundle P n} {j : Fin (n + 1)} {b : overCube P j}
  {s : P.Point × stdSimplex ℝ (Fin (n + 1))} {γ : ℝ → Place}

/-- The frame `y` of rank one is the velocity at the time `0` of the curve `γ` in a stratum of the
fibre over `s`. -/
def TangentFrame.IsVelocity (y : B.TangentFrame 1)
    (s : P.Point × stdSimplex ℝ (Fin (n + 1))) (γ : ℝ → Place) : Prop :=
  B.smoothSpace.IsCurve s γ ∧
    toPlaces (B := B) ⟨y.stratum, y.frame.1.1, y.frame.2.1, y.mem_overStratum⟩ = (s, γ 0) ∧
      HasDerivAt (fun t => Place.position _ (γ t)) (y.frame.1.2 (EuclideanSpace.single 0 1)) 0

open Classical in
/-- The velocity in `ℝ³` at the time `0` of the curve `γ` in a stratum of the fibre over `s`, for a
framing of the frames. -/
def velocity (ψ : B.frames.Framing 3) (s : P.Point × stdSimplex ℝ (Fin (n + 1))) (γ : ℝ → Place) :
    Fin 3 → ℝ :=
  if h : ∃ y : B.TangentFrame 1, y.IsVelocity s γ then
    WithLp.ofLp ((ψ.map 1 h.choose).1 (EuclideanSpace.single 0 1)) else 0

/-- The frame of rank one of a tangent vector. -/
def TangentFrame.ofVector {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hb : w.2 ∈ overStratum P j) {v : Fin (B.unzip j).dim → ℝ}
    (ht : ∀ r : ℝ, r • v ∈ (B.unzip j).tangent w) (hv : v ≠ 0) : B.TangentFrame 1 where
  stratum := j
  frame := ⟨(w, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v), hw,
    injective_smulRight hv, fun x => ht (x 0)⟩
  mem_overStratum := hb

/-- A smooth curve in a stratum of the fibre over a point is one in a space `ℝ^N`. -/
theorem exists_hasDerivAt (hb : b.1 ∈ overStratum P j)
    (h : B.smoothSpace.IsCurve (overSimplex j b) γ) :
    ∃ (p : ℝ → Fin (B.unzip j).dim → ℝ) (v : Fin (B.unzip j).dim → ℝ), HasDerivAt p v 0 ∧
      (∀ᶠ t in 𝓝 0, p t ∈ (B.unzip j).stratum (p 0, b.1)) ∧ ∀ᶠ t in 𝓝 0, γ t = ⟨_, p t⟩ := by
  obtain ⟨U, hU, h, hw⟩ := (SmoothSpace.isCurve_iff hb).1 h
  obtain ⟨p, hp, h⟩ := (mem_smooth_iff fun _ _ => hb).1 h
  have h₀ := mem_of_mem_nhds hU
  have hd : DifferentiableWithinAt ℝ (fun t : ℝ => p fun _ => t) U 0 :=
    ((hp.differentiableOn (by simp)) (fun _ => 0) h₀).comp 0
      (differentiableWithinAt_pi.2 fun _ => differentiableWithinAt_id) fun t ht => ht
  have hγ t (ht : t ∈ U) : (p fun _ => t, b.1) ∈ (B.unzip j).space ∧ γ t = ⟨_, p fun _ => t⟩ :=
    (h (fun _ => t) ht).imp_right Eq.symm
  have hγ' t (ht : t ∈ U) : (overSimplex j b, γ t) ∈ B.smoothSpace.wall ↔
      (p fun _ => t, b.1) ∈ (B.unzip j).wall := by
    rw [(hγ t ht).2]
    exact mem_wall_smoothSpace_iff hb
  refine ⟨_, _, (hd.differentiableAt hU).hasDerivAt, Filter.mem_of_superset hU fun t ht =>
    ⟨(hγ t ht).1, (hγ' t ht).symm.trans ((hw t ht).trans (hγ' 0 h₀))⟩,
      Filter.mem_of_superset hU fun t ht => (hγ t ht).2⟩

/-- The frame of rank one that is the velocity of a curve is that of its derivative. -/
theorem TangentFrame.isVelocity_iff (hb : b.1 ∈ overStratum P j)
    (h : B.smoothSpace.IsCurve (overSimplex j b) γ) {p : ℝ → Fin (B.unzip j).dim → ℝ}
    {v : Fin (B.unzip j).dim → ℝ} (hv : HasDerivAt p v 0)
    (hs : ∀ᶠ t in 𝓝 0, p t ∈ (B.unzip j).stratum (p 0, b.1)) (hp : ∀ᶠ t in 𝓝 0, γ t = ⟨_, p t⟩)
    {y : B.TangentFrame 1} : y.IsVelocity (overSimplex j b) γ ↔
      ∃ h₀ : v ≠ 0, y = ofVector hs.self_of_nhds.1 hb (hv.smul_mem_tangentConeAt hs) h₀ := by
  have hd : HasDerivAt (fun t => Place.position (B.unzip j).dim (γ t)) v 0 :=
    hv.congr_of_eventuallyEq (hp.mono fun t ht =>
      (congrArg (Place.position _) ht).trans (Place.position_mk _))
  constructor
  · rintro ⟨-, hz, hd'⟩
    obtain ⟨i, ⟨⟨w, A⟩, hw, hA, ht⟩, hi⟩ := y
    have e := toPlaces_injective (hz.trans (show _ = toPlaces (B.ofStratum j
      ⟨(p 0, b.1), hs.self_of_nhds.1, hb⟩) from Prod.ext rfl hp.self_of_nhds))
    obtain rfl : i = j := congrArg Sigma.fst e
    obtain rfl : w = (p 0, b.1) := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2)
    have hAv : A (EuclideanSpace.single 0 1) = v := hd'.unique hd
    refine ⟨fun h₀ => ?_, ?_⟩
    · have := hA ((hAv.trans h₀).trans (map_zero A).symm)
      simpa using congrFun (congrArg WithLp.ofLp this) 0
    · refine TangentFrame.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl
        (ContinuousLinearMap.ext fun x => ?_))))
      have hx : x = x 0 • EuclideanSpace.single 0 1 := PiLp.ext fun i => by
        obtain rfl := Subsingleton.elim 0 i
        simp
      exact (congrArg A hx).trans ((A.map_smul _ _).trans (congrArg (x 0 • ·) hAv))
  · rintro ⟨h₀, rfl⟩
    have e : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v (EuclideanSpace.single 0 1) =
        v := by simp
    exact ⟨h, Prod.ext rfl hp.self_of_nhds.symm, (congrArg (HasDerivAt _ · 0) e).mpr hd⟩

/-- The velocity of a curve with a derivative that is not zero. -/
theorem velocity_eq (φ : B.frames.Framing 3) (hb : b.1 ∈ overStratum P j)
    (h : B.smoothSpace.IsCurve (overSimplex j b) γ) {p : ℝ → Fin (B.unzip j).dim → ℝ}
    {v : Fin (B.unzip j).dim → ℝ} (hv : HasDerivAt p v 0)
    (hs : ∀ᶠ t in 𝓝 0, p t ∈ (B.unzip j).stratum (p 0, b.1)) (hp : ∀ᶠ t in 𝓝 0, γ t = ⟨_, p t⟩)
    (h₀ : v ≠ 0) : velocity φ (overSimplex j b) γ = WithLp.ofLp ((φ.map 1 (.ofVector
      hs.self_of_nhds.1 hb (hv.smul_mem_tangentConeAt hs) h₀)).1 (EuclideanSpace.single 0 1)) := by
  have H : ∃ y : B.TangentFrame 1, y.IsVelocity (overSimplex j b) γ :=
    ⟨_, (TangentFrame.isVelocity_iff hb h hv hs hp).2 ⟨h₀, rfl⟩⟩
  obtain ⟨_, e⟩ := (TangentFrame.isVelocity_iff hb h hv hs hp).1 H.choose_spec
  rw [velocity, dif_pos H, e]

/-- The velocity of a curve with derivative zero. -/
theorem velocity_eq_zero (φ : B.frames.Framing 3) (hb : b.1 ∈ overStratum P j)
    (h : B.smoothSpace.IsCurve (overSimplex j b) γ) {p : ℝ → Fin (B.unzip j).dim → ℝ}
    (hv : HasDerivAt p 0 0) (hs : ∀ᶠ t in 𝓝 0, p t ∈ (B.unzip j).stratum (p 0, b.1))
    (hp : ∀ᶠ t in 𝓝 0, γ t = ⟨_, p t⟩) : velocity φ (overSimplex j b) γ = 0 :=
  dif_neg fun ⟨_, hy⟩ => ((TangentFrame.isVelocity_iff hb h hv hs hp).1 hy).1 rfl

/-- Only smooth curves in the strata have a velocity. -/
theorem velocity_of_not_isCurve (φ : B.frames.Framing 3)
    {s : P.Point × stdSimplex ℝ (Fin (n + 1))} (h : ¬B.smoothSpace.IsCurve s γ) :
    velocity φ s γ = 0 :=
  dif_neg fun h' => h h'.choose_spec.1

/-- At most one frame of rank one is the velocity of a curve. -/
theorem TangentFrame.IsVelocity.unique {y z : B.TangentFrame 1} (hy : y.IsVelocity s γ)
    (hz : z.IsVelocity s γ) : y = z := by
  obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
  obtain ⟨p, v, hv, hs, hp⟩ := exists_hasDerivAt hb hy.1
  obtain ⟨_, ey⟩ := (isVelocity_iff hb hy.1 hv hs hp).1 hy
  obtain ⟨_, ez⟩ := (isVelocity_iff hb hy.1 hv hs hp).1 hz
  exact ey.trans ez.symm

/-- The velocity in `ℝ³` is the value at the frame of rank one that is the velocity. -/
theorem TangentFrame.IsVelocity.velocity_eq {y : B.TangentFrame 1} (hy : y.IsVelocity s γ)
    (ψ : B.frames.Framing 3) :
    velocity ψ s γ = WithLp.ofLp ((ψ.map 1 y).1 (EuclideanSpace.single 0 1)) := by
  have h : ∃ y : B.TangentFrame 1, y.IsVelocity s γ := ⟨y, hy⟩
  rw [velocity, dif_pos h, h.choose_spec.unique hy]

/-- The velocity of a curve depends only on the curve near the time `0`. -/
theorem velocity_congr (ψ : B.frames.Framing 3) {γ' : ℝ → Place} (h : γ =ᶠ[𝓝 0] γ') :
    velocity ψ s γ = velocity ψ s γ' := by
  have key {γ γ' : ℝ → Place} (h : γ =ᶠ[𝓝 0] γ') {y : B.TangentFrame 1} (hy : y.IsVelocity s γ) :
      y.IsVelocity s γ' := by
    obtain ⟨⟨j, b, hb, hs, c, hc, H⟩, h₁, h₂⟩ := hy
    refine ⟨⟨j, b, hb, hs, c, hc, ?_⟩, h.self_of_nhds ▸ h₁, h₂.congr_of_eventuallyEq ?_⟩
    · filter_upwards [H, h] with t ht h'
      exact h' ▸ h.self_of_nhds ▸ ht
    · exact h.symm.fun_comp (Place.position _)
  by_cases H : ∃ y : B.TangentFrame 1, y.IsVelocity s γ
  · obtain ⟨y, hy⟩ := H
    rw [hy.velocity_eq, (key h hy).velocity_eq]
  · have H' : ¬∃ y : B.TangentFrame 1, y.IsVelocity s γ' := fun ⟨y, hy⟩ => H ⟨y, key h.symm hy⟩
    rw [velocity, velocity, dif_neg H, dif_neg H']

/-- Every frame of rank one is the velocity of a curve. -/
theorem TangentFrame.exists_isVelocity (y : B.TangentFrame 1) : ∃ s γ, y.IsVelocity s γ := by
  obtain ⟨j, ⟨⟨w, A⟩, hw, hA, ht⟩, hb⟩ := y
  obtain ⟨p, hp₀, hp, H⟩ := (B.isManifold j).exists_hasDerivAt hw (ht (EuclideanSpace.single 0 1))
  let b : overCube P j := ⟨w.2, fun i => Ioc_subset_Icc_self (hb i)⟩
  refine ⟨overSimplex j b, fun t => ⟨_, p t⟩, (SmoothSpace.isCurve_iff hb).2 ⟨_, H, ?_, ?_⟩, ?_, ?_⟩
  · exact (mem_smooth_iff fun _ _ => hb).2 ⟨fun v => p (v 0), fun v hv =>
      (ContDiffAt.comp v (g := p) hv.1 (contDiff_apply ℝ ℝ 0).contDiffAt).contDiffWithinAt,
        fun v hv => ⟨hv.2.1, rfl⟩⟩
  · exact fun t ht => (mem_wall_smoothSpace_iff (b := b) hb).trans ((ht.2.2.trans
      H.self_of_nhds.2.2.symm).trans (mem_wall_smoothSpace_iff (b := b) hb).symm)
  · exact Prod.ext rfl (congrArg (Sigma.mk _) hp₀.symm)
  · simpa only [Place.position_mk] using hp

/-- A framing of the frames is determined by its velocities. -/
theorem velocity_injective : Function.Injective (velocity (B := B)) := by
  intro φ ψ h
  have h₁ (y : B.TangentFrame 1) : (φ.map 1 y).1 (EuclideanSpace.single 0 1) =
      (ψ.map 1 y).1 (EuclideanSpace.single 0 1) := by
    obtain ⟨s, γ, hy⟩ := y.exists_isVelocity
    exact WithLp.ofLp_injective 2 ((hy.velocity_eq φ).symm.trans
      ((congrFun (congrFun h s) γ).trans (hy.velocity_eq ψ)))
  refine VectInj.FrameSpace.Framing.ext fun m x => Subtype.ext (ContinuousLinearMap.ext fun u => ?_)
  by_cases hu : u = 0
  · rw [hu, map_zero, map_zero]
  let f : VectInj.Framed.Inj 1 m :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight u, injective_smulRight hu⟩
  have hf (χ : B.frames.Framing 3) : (χ.map m x).1 u =
      (χ.map 1 (B.frames.restrict f x)).1 (EuclideanSpace.single 0 1) := by
    rw [χ.map_restrict]
    exact congrArg (χ.map m x).1 (by simp [f])
  exact (hf φ).trans ((h₁ _).trans (hf ψ).symm)

/-- The velocities for a framing of a family over other parameters. -/
theorem velocity_comap_pullFrames {g : Q.Point → P.Point} (hg : IsSmooth g)
    (ψ : B.frames.Framing 3) (s : Q.Point × stdSimplex ℝ (Fin (n + 1))) (γ : ℝ → Place) :
    velocity (ψ.comap (B.pullFrames hg)) s γ = velocity ψ (g s.1, s.2) γ := by
  have hc : (B.pull g hg).smoothSpace.IsCurve s γ ↔ B.smoothSpace.IsCurve (g s.1, s.2) γ :=
    (B.smoothSpace_pull hg).symm ▸ SmoothSpace.isCurve_pull hg
  by_cases h : (B.pull g hg).smoothSpace.IsCurve s γ
  · obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
    obtain ⟨p, v, hv, hs, hp⟩ := exists_hasDerivAt hb h
    let b' : overCube P j := ⟨(g b.1.1, b.1.2), b.2⟩
    by_cases h₀ : v = 0
    · subst h₀
      exact (velocity_eq_zero _ hb h hv hs hp).trans
        (velocity_eq_zero ψ (b := b') hb (hc.1 h) hv hs hp).symm
    · exact (velocity_eq _ hb h hv hs hp h₀).trans
        (velocity_eq ψ (b := b') hb (hc.1 h) hv hs hp h₀).symm
  · rw [velocity_of_not_isCurve _ h, velocity_of_not_isCurve _ (hc.not.1 h)]

/-- The velocities for a framing of a restriction to another simplex. -/
theorem velocity_comap_reindexFrames (θ : Fin (m + 1) →o Fin (n + 1))
    (ψ : B.frames.Framing 3) (s : P.Point × stdSimplex ℝ (Fin (m + 1))) (γ : ℝ → Place) :
    velocity (ψ.comap (B.reindexFrames θ)) s γ = velocity ψ (s.1, stdSimplex.map θ s.2) γ := by
  have hc : (B.reindex θ).smoothSpace.IsCurve s γ ↔
      B.smoothSpace.IsCurve (s.1, stdSimplex.map θ s.2) γ :=
    (B.smoothSpace_reindex θ).symm ▸ SmoothSpace.isCurve_reindex θ
  by_cases h : (B.reindex θ).smoothSpace.IsCurve s γ
  · obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
    obtain ⟨p, v, hv, hs, hp⟩ := exists_hasDerivAt hb h
    let b' : overCube P (θ j) := ⟨(b.1.1, Region.unzipMap θ j b.1.2), unzipMap_mem θ j b.2⟩
    have e : (b.1.1, stdSimplex.map θ (overSimplex j b).2) = overSimplex (θ j) b' :=
      Prod.ext rfl (Region.simplexPoint_unzipMap θ j ⟨_, b.2⟩).symm
    have hs' : ∀ᶠ t in 𝓝 0, p t ∈ (B.unzip (θ j)).stratum (p 0, b'.1) :=
      hs.mono fun t ht => ⟨ht.1.1, and_congr_left_iff.1 ht.2 b.2⟩
    refine .trans ?_ (congrArg (velocity ψ · γ) e).symm
    have hb' := unzipMap_mem_Ioc θ j hb
    by_cases h₀ : v = 0
    · subst h₀
      exact (velocity_eq_zero _ hb h hv hs hp).trans
        (velocity_eq_zero ψ (b := b') hb' (e ▸ hc.1 h) hv hs' hp).symm
    · exact (velocity_eq _ hb h hv hs hp h₀).trans
        (velocity_eq ψ (b := b') hb' (e ▸ hc.1 h) hv hs' hp h₀).symm
  · rw [velocity_of_not_isCurve _ h, velocity_of_not_isCurve _ (hc.not.1 h)]

/-- The velocities of the images of curves under an isomorphism. -/
theorem Chain.velocity_comap_isoFrames (c : Chain P q n) (a b : Fin (q + 1))
    (ψ : (c.bundle b).frames.Framing 3) (h : (c.bundle a).smoothSpace.IsCurve s γ) :
    velocity (ψ.comap (c.isoFrames a b)) s γ = velocity ψ s fun t => c.placeMap a b (s, γ t) := by
  have hc := (c.isSmoothMap_placeMap a b).isCurve (c.isSmoothMap_placeMap b a) (fun x hx =>
    (c.placeMap_trans a b a hx).trans (c.placeMap_refl a hx)) h
  have hi (j) (w) (hw : w ∈ ((c.bundle a).unzip j).space) := (c.trans a b a j w hw).trans
    (c.refl a j w hw)
  obtain ⟨j, u, hu, rfl⟩ := exists_overSimplex_eq s
  obtain ⟨p, v, hv, hs, hp⟩ := exists_hasDerivAt hu h
  have hw := hs.self_of_nhds.1
  have hf := c.isSmoothMap a b j
  have hL := hf.hasFDerivWithinAt hw u.2
  have hL' := hf.derivative_mem_tangent (c.isSmoothMap b a j) (fun w hw _ => hi j w hw) hw u.2 hL
  have hv' := (hL.comp_hasDerivWithinAt 0 hv.hasDerivWithinAt fun _ h => h).hasDerivAt
    (hs.mono fun t ht => ht.1)
  have hwall (w) (hw : w ∈ ((c.bundle a).unzip j).space) (hu : w.2 ∈ overCube P j) :
      (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).wall ↔ w ∈ ((c.bundle a).unzip j).wall :=
    ⟨fun h => (congrArg (fun y => (y, w.2) ∈ ((c.bundle a).unzip j).wall) (hi j w hw)).mp
      ((c.isSmoothMap b a j).mapsTo_wall _ h hu), fun h => hf.mapsTo_wall w h hu⟩
  have hs' : ∀ᶠ t in 𝓝 0, c.iso a b j (p t, u.1) ∈
      ((c.bundle b).unzip j).stratum (c.iso a b j (p 0, u.1), u.1) :=
    hs.mono fun t ht => ⟨hf.mapsTo _ ht.1 u.2,
      (hwall _ ht.1 u.2).trans (ht.2.trans (hwall _ hw u.2).symm)⟩
  have hp' : ∀ᶠ t in 𝓝 0, c.placeMap a b (overSimplex j u, γ t) = ⟨_, c.iso a b j (p t, u.1)⟩ :=
    (hs.and hp).mono fun t ht => ht.2 ▸ (Prod.mk.inj (c.placeMap_toPlaces a b
      (ofStratum _ j ⟨(p t, u.1), ht.1.1, hu⟩))).2
  symm
  by_cases h₀ : v = 0
  · subst h₀
    rw [map_zero] at hv'
    exact (velocity_eq_zero ψ hu hc hv' hs' hp').trans (velocity_eq_zero _ hu h hv hs hp).symm
  · have ht := hv.smul_mem_tangentConeAt hs
    refine (velocity_eq ψ hu hc hv' hs' hp' fun h => h₀ (hL'.2 (one_smul ℝ v ▸ ht 1)
      (zero_smul ℝ v ▸ ht 0) (h.trans (map_zero _).symm))).trans (.trans ?_
        (velocity_eq _ hu h hv hs hp h₀).symm)
    refine congrArg (fun y => WithLp.ofLp ((ψ.map 1 y).1 (EuclideanSpace.single 0 1)))
      (TangentFrame.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl
        (ContinuousLinearMap.ext fun x => ?_)))))
    exact (ContinuousLinearMap.map_smul _ (x 0) v).symm

end WalledBundle

end HigherFusion

end
