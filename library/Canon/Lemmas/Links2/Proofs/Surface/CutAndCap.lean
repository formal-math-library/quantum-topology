/-
Surfaces cut along a curve and capped by discs: the notion of the proofs and the official one.
-/
import Canon.Lemmas.FiniteGauge.SmoothBundleExamples
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.PreservesAt
import Canon.Lemmas.Links2.Proofs.Surface.FramedCircle
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Canon.Manifold.Surgery

/-!
# Cut and capped surfaces

`Canon.SimpleClosedCurve.CutAndCap` is the data of a closed oriented surface made from a closed
oriented surface `S` by cutting it along a simple closed curve and capping the two sides by discs.
Officially this is surgery along a framed circle: the tube `S¹ × D¹` around the curve is replaced
by the handle `D² × S⁰`, two discs.

## Main results

* `Published2.Links.CutAndCap.exists_cutAndCap_iff`: the surfaces cut along a given curve and capped
  are the results of surgery along the framed circles with that curve as core.
-/

open Function Metric Module Set Filter Published2.Links.FramedCircle
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published2.Links.CutAndCap

variable {S : Canon.ClosedOrientedManifold 2} {γ : Canon.SimpleClosedCurve (𝓡 2) S.carrier}

/-- A cut and capped surface, with the two sides of the curve exchanged. -/
def flipCutAndCap (c : γ.CutAndCap) : γ.CutAndCap where
  surface := c.surface
  band := fun q => c.band (q.1, -q.2)
  isAnnularBand_band := c.isAnnularBand_band.flip
  band_core t := by simpa using c.band_core t
  toFun := c.toFun
  invFun := c.invFun
  disc₁ := c.disc₂
  disc₂ := c.disc₁
  isLocalDiffeomorph_disc₁ := c.isLocalDiffeomorph_disc₂
  isLocalDiffeomorph_disc₂ := c.isLocalDiffeomorph_disc₁
  injective_disc₁ := c.injective_disc₂
  injective_disc₂ := c.injective_disc₁
  disjoint_discs := c.disjoint_discs.symm
  contMDiffOn_toFun := c.contMDiffOn_toFun
  contMDiffOn_invFun := by rw [Set.pair_comm]; exact c.contMDiffOn_invFun
  mapsTo_toFun := by rw [Set.pair_comm]; exact c.mapsTo_toFun
  mapsTo_invFun := by rw [Set.pair_comm]; exact c.mapsTo_invFun
  leftInvOn := c.leftInvOn
  rightInvOn := by rw [Set.pair_comm]; exact c.rightInvOn
  preservesOrientationAt := c.preservesOrientationAt
  toFun_band_pos q hq := by simpa using c.toFun_band_neg (q.1, -q.2) (by simpa using hq)
  toFun_band_neg q hq := c.toFun_band_pos (q.1, -q.2) (by simpa using hq)

/-- The zero-sphere is discrete. -/
theorem discreteTopology_sphere_zero :
    DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := by
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    Finite.of_injective (fun v => 0 < (v : EuclideanSpace ℝ (Fin 1)) 0) fun v w h => by
      have h' : 0 < (v : EuclideanSpace ℝ (Fin 1)) 0 ↔ 0 < (w : EuclideanSpace ℝ (Fin 1)) 0 :=
        iff_of_eq h
      rcases Manifold.coe_sphere_zero_apply_eq_one_or v with hv | hv <;>
        rcases Manifold.coe_sphere_zero_apply_eq_one_or w with hw | hw <;>
        rw [hv, hw] at h' <;>
        first | exact Manifold.sphere_zero_ext (hv.trans hw.symm) | norm_num at h'
  infer_instance

attribute [local instance] discreteTopology_sphere_zero

/-- The band of a cut and capped surface meets the curve only in its core. -/
theorem band_mem_compl_range (c : γ.CutAndCap) {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    c.band q ∈ γ.rangeᶜ := by
  rintro ⟨t, ht⟩
  exact hq (c.isAnnularBand_band.injective_mod (t, 0) q ((c.band_core t).trans ht)).1.symm

/-- The map back from a cut and capped surface preserves orientation off the centres of the two
discs. -/
theorem preservesOrientationAt_invFun (c : γ.CutAndCap) {x : S.carrier} (hx : x ∈ γ.rangeᶜ) :
    Canon.PreservesOrientationAt c.surface.orientation S.orientation c.invFun (c.toFun x) := by
  have hU : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
  have hV : IsOpen ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)ᶜ :=
    (Set.toFinite _).isClosed.isOpen_compl
  refine Canon.PreservesOrientationAt.of_comp_right (c.preservesOrientationAt x hx)
    ((Canon.preservesOrientationAt_id x).congr ?_)
    ((c.contMDiffOn_invFun.contMDiffAt (hV.mem_nhds (c.mapsTo_toFun hx))).mdifferentiableAt
      (by simp))
    ((c.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  filter_upwards [hU.mem_nhds hx] with y hy using c.leftInvOn hy

/-- A framed circle that agrees with the band of a cut and capped surface follows the curve. -/
theorem apply_core {o : Manifold.Orientation (𝓡 2) S.carrier} (c : γ.CutAndCap)
    (T : Manifold.FramedSphere.Embedding o 1 1)
    (hT : ∀ p q, annulusPoint q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) →
      T.toFun p = c.band q) (t : ℝ) :
    T.toFun ((annulusPoint (t, 0)).1, ⟨0, mem_closedBall_self zero_le_one⟩) = γ t :=
  (hT _ (t, 0) (Prod.ext rfl (by simp [annulusPoint]))).trans (c.band_core t)

/-- The core of a framed circle that follows the curve `γ` is the set of points of `γ`. -/
theorem core_eq_range {o : Manifold.Orientation (𝓡 2) S.carrier}
    (T : Manifold.FramedSphere.Embedding o 1 1)
    (hT : ∀ t, T.toFun ((annulusPoint (t, 0)).1, ⟨0, mem_closedBall_self zero_le_one⟩) = γ t) :
    T.core = γ.range := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨q, hq⟩ := surjective_annulusPoint (u, 0)
    obtain rfl : (annulusPoint q).1 = u := congrArg Prod.fst hq
    exact ⟨q.1, (hT q.1).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, hT t⟩

/-- A cut and capped surface is the result of surgery along the framed circle that its band
forms. -/
theorem isSurgery_cutAndCap (c : γ.CutAndCap)
    (T : Manifold.FramedSphere.Embedding (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1)
    (hT : ∀ p q, annulusPoint q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) →
      T.toFun p = c.band q) :
    T.IsSurgery (Manifold.Orientation.otherEquiv.symm c.surface.orientation) := by
  have hU : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
  have hV : IsOpen ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)ᶜ :=
    (Set.toFinite _).isClosed.isOpen_compl
  let g : EuclideanSpace ℝ (Fin (1 + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 →
      c.surface.carrier := fun p =>
    if 0 < (p.2 : EuclideanSpace ℝ (Fin 1)) 0 then c.disc₁ p.1 else c.disc₂ p.1
  have hpos : ∀ {p}, 0 < (p.2 : EuclideanSpace ℝ (Fin 1)) 0 → g p = c.disc₁ p.1 :=
    fun h => if_pos h
  have hneg : ∀ {p}, (p.2 : EuclideanSpace ℝ (Fin 1)) 0 < 0 → g p = c.disc₂ p.1 :=
    fun h => if_neg h.not_gt
  have hg : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞ g := fun p => by
    have hev : ∀ᶠ p' in 𝓝 p, p'.2 = p.2 :=
      continuous_snd.continuousAt.eventually ((isOpen_discrete {p.2}).mem_nhds rfl)
    have hfst : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞ Prod.fst p :=
      FiniteGauge.isLocalDiffeomorph_fst_of_discreteTopology (𝓡 2) (𝓡 0) ∞ p
    rcases Manifold.coe_sphere_zero_apply_pos_or_neg p.2 with hp | hp
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hfst.comp (𝓡 2) _ (c.isLocalDiffeomorph_disc₁ p.1))
        (hev.mono fun p' hp' => (hpos (by rwa [hp'])).symm)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hfst.comp (𝓡 2) _ (c.isLocalDiffeomorph_disc₂ p.1))
        (hev.mono fun p' hp' => (hneg (by rwa [hp'])).symm)
  have hne : ∀ v w, c.disc₁ v ≠ c.disc₂ w := fun v w =>
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨v, rfl⟩ ⟨w, rfl⟩
  have hgi : Injective g := fun p q h => by
    rcases Manifold.coe_sphere_zero_apply_eq_one_or p.2 with hp | hp <;>
      rcases Manifold.coe_sphere_zero_apply_eq_one_or q.2 with hq | hq
    · rw [hpos (by rw [hp]; norm_num), hpos (by rw [hq]; norm_num)] at h
      exact Prod.ext (c.injective_disc₁ h) (Manifold.sphere_zero_ext (hp.trans hq.symm))
    · rw [hpos (by rw [hp]; norm_num), hneg (by rw [hq]; norm_num)] at h
      exact absurd h (hne _ _)
    · rw [hneg (by rw [hp]; norm_num), hpos (by rw [hq]; norm_num)] at h
      exact absurd h.symm (hne _ _)
    · rw [hneg (by rw [hp]; norm_num), hneg (by rw [hq]; norm_num)] at h
      exact Prod.ext (c.injective_disc₂ h) (Manifold.sphere_zero_ext (hp.trans hq.symm))
  refine ⟨c.invFun, {c.disc₁ 0, c.disc₂ 0}, ⟨g, hgi.injOn, hg.contMDiff.contMDiffOn, fun q _ =>
    ((hg q).mfderivToContinuousLinearEquiv (by simp)).bijective, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(0, Manifold.sphereZeroPos), ⟨rfl, trivial⟩, hpos (by simp)⟩
      · exact ⟨(0, Manifold.sphereZeroNeg), ⟨rfl, trivial⟩, hneg (by simp)⟩
    · rintro ⟨⟨x, v⟩, ⟨rfl : x = 0, -⟩, rfl⟩
      exact (Manifold.coe_sphere_zero_apply_pos_or_neg v).imp (fun h => hpos h) fun h => hneg h
  · intro u v w θ hθ hw
    obtain ⟨q, hq⟩ := surjective_annulusPoint (u, (w : EuclideanSpace ℝ (Fin 1)))
    have hu : (annulusPoint q).1 = u := congrArg Prod.fst hq
    have hq2 : q.2 = θ * (v : EuclideanSpace ℝ (Fin 1)) 0 := by
      have h := congrArg (fun x => x.2 0) hq
      simpa [annulusPoint, hw] using h
    rw [hT (u, w) q hq]
    rcases Manifold.coe_sphere_zero_apply_eq_one_or v with hv | hv
    · rw [hv, mul_one] at hq2
      rw [hpos (by simp [hv]), ← hu, ← hq2, smul_annulusPoint_fst,
        ← c.toFun_band_pos q (hq2 ▸ hθ.1),
        c.leftInvOn (band_mem_compl_range c (hq2 ▸ hθ.1.ne'))]
    · have hθ2 : θ = -q.2 := by rw [hq2, hv]; ring
      have h0 : q.2 < 0 := by linarith [hθ.1]
      rw [hneg (by simp [hv]), ← hu, hθ2]
      exact (congrArg _ ((congrArg _ (smul_annulusPoint_fst (q.1, -q.2))).trans
        (c.toFun_band_neg q h0).symm)).trans (c.leftInvOn (band_mem_compl_range c h0.ne))
  · intro y
    exact ⟨{ toFun := c.invFun
             invFun := c.toFun
             source := {c.disc₁ 0, c.disc₂ 0}ᶜ
             target := γ.rangeᶜ
             map_source' := c.mapsTo_invFun
             map_target' := c.mapsTo_toFun
             left_inv' := c.rightInvOn
             right_inv' := c.leftInvOn
             open_source := hV
             open_target := hU
             contMDiffOn_toFun := c.contMDiffOn_invFun
             contMDiffOn_invFun := c.contMDiffOn_toFun }, y.2, fun _ _ => rfl⟩
  · exact fun y hy z hz h => by rw [← c.rightInvOn hy, ← c.rightInvOn hz, h]
  · intro y hy
    rw [ManifoldOrientation.preservesAt_otherEquiv_symm_iff, ← c.rightInvOn hy]
    exact preservesOrientationAt_invFun c (c.mapsTo_invFun hy)
  · rw [core_eq_range T (apply_core c T hT)]
    exact (c.mapsTo_invFun.image_subset).antisymm fun x hx =>
      ⟨c.toFun x, c.mapsTo_toFun hx, c.leftInvOn hx⟩

/-- The inclusion of a plane in the product with the zero-sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMk_sphere_zero
    (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    IsLocalDiffeomorph (𝓡 2) ((𝓡 2).prod (𝓡 0)) ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x, v) := by
  intro x
  have h : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞ Prod.fst (x, v) :=
    FiniteGauge.isLocalDiffeomorph_fst_of_discreteTopology (𝓡 2) (𝓡 0) ∞ (x, v)
  have hx : h.localInverse x = (x, v) := h.localInverse_left_inv h.localInverse_mem_target
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.localInverse_isLocalDiffeomorphAt ?_
  have hc : ContinuousAt (fun y => (h.localInverse y).2) x :=
    continuous_snd.continuousAt.comp h.localInverse_contMDiffAt.continuousAt
  filter_upwards [h.localInverse_eventuallyEq_right,
    hc.eventually ((isOpen_discrete {v}).mem_nhds (congrArg Prod.snd hx))] with y hy hy'
  exact Prod.ext hy hy'

/-- The two discs of an embedded handle `D² × S⁰`, their interiors stretched to planes, are
embedded planes with disjoint images. -/
theorem exists_discs {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N]
    {g : EuclideanSpace ℝ (Fin (1 + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → N}
    (hgi : InjOn g (closedBall 0 1 ×ˢ univ))
    (hgs : ContMDiffOn ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞ g (ball 0 1 ×ˢ univ))
    (hgd : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)),
        Bijective (mfderiv ((𝓡 2).prod (𝓡 0)) (𝓡 2) g q)) :
    ∃ d : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → EuclideanSpace ℝ (Fin 2) → N,
      (∀ v x, d v x = g (OpenPartialHomeomorph.univUnitBall x, v)) ∧
      (∀ v w x y, d v x = d w y → v = w ∧ x = y) ∧
      ∀ v, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d v) := by
  have hψ : ∀ v : EuclideanSpace ℝ (Fin (1 + 1)), OpenPartialHomeomorph.univUnitBall v ∈
      ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 := fun v =>
    OpenPartialHomeomorph.univUnitBall.map_source trivial
  refine ⟨fun v x => g (OpenPartialHomeomorph.univUnitBall x, v), fun _ _ => rfl,
    fun v w x y h => ?_, fun v x => ?_⟩
  · have h1 := hgi (mk_mem_prod (ball_subset_closedBall (hψ x)) (mem_univ v))
      (mk_mem_prod (ball_subset_closedBall (hψ y)) (mem_univ w)) h
    exact ⟨congrArg Prod.snd h1,
      OpenPartialHomeomorph.univUnitBall.injOn trivial trivial (congrArg Prod.fst h1)⟩
  · have hU : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1))) := isOpen_ball.prod isOpen_univ
    have hx := mk_mem_prod (hψ x) (mem_univ v)
    have h1 := (isLocalDiffeomorph_univUnitBall x).comp ((𝓡 2).prod (𝓡 0)) _
      (isLocalDiffeomorph_prodMk_sphere_zero v (OpenPartialHomeomorph.univUnitBall x))
    refine h1.comp (𝓡 2) N (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' _) ?_ (hgd _ hx))
    filter_upwards [hU.mem_nhds hx] with p hp using hgs.contMDiffAt (hU.mem_nhds hp)

/-- The discs of a handle glued in along a framed circle, their interiors stretched to planes: the
belt sphere consists of their centres, and they meet the tube along the rays of the planes. -/
theorem exists_discs_of_isBeltSphere {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    {o : Manifold.Orientation (𝓡 2) M} (T : Manifold.FramedSphere.Embedding o 1 1) {i : N → M}
    {B : Set N} (h : T.IsBeltSphere i B) :
    ∃ d : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → EuclideanSpace ℝ (Fin 2) → N,
      (∀ v w x y, d v x = d w y → v = w ∧ x = y) ∧
      (∀ v, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d v)) ∧ (B = range fun v => d v 0) ∧
      ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
          closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) (s : ℝ), 0 < s →
        (p.2 : EuclideanSpace ℝ (Fin 1)) =
          OpenPartialHomeomorph.univUnitBall (s • (v : EuclideanSpace ℝ (Fin 1))) →
        i (d v (s • (p.1 : EuclideanSpace ℝ (Fin (1 + 1))))) = T.toFun p := by
  obtain ⟨g, hgi, hgs, hgd, rfl, hglue⟩ := h
  obtain ⟨d, hd, hdi, hdl⟩ := exists_discs hgi hgs hgd
  refine ⟨d, hdi, hdl, ?_, fun p v s hs hp => ?_⟩
  · have h0 : ∀ v, d v 0 = g (0, v) := fun v => by
      rw [hd, OpenPartialHomeomorph.univUnitBall_apply_zero]
    ext y
    constructor
    · rintro ⟨⟨x, v⟩, ⟨rfl : x = 0, -⟩, rfl⟩
      exact ⟨v, h0 v⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(0, v), ⟨rfl, trivial⟩, (h0 v).symm⟩
  · have hsq : 0 < √(1 + s ^ 2) := by positivity
    have hle : s ≤ √(1 + s ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hnorm : ∀ {n : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        OpenPartialHomeomorph.univUnitBall (s • (x : EuclideanSpace ℝ (Fin n))) =
          ((√(1 + s ^ 2))⁻¹ * s) • (x : EuclideanSpace ℝ (Fin n)) := fun x => by
      rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, sq_abs, smul_smul]
    rw [hd, hnorm]
    exact hglue p.1 v p.2 _ ⟨by positivity, by rwa [inv_mul_le_one₀ hsq]⟩ (hp.trans (hnorm v))

/-- A closed oriented surface that results from surgery along a framed circle with core `γ` is cut
along `γ` and capped. -/
theorem exists_cutAndCap_of_isSurgery (N : Canon.ClosedOrientedManifold 2)
    (T : Manifold.FramedSphere.Embedding (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1)
    (hT : ∀ t, T.toFun ((annulusPoint (t, 0)).1, ⟨0, mem_closedBall_self zero_le_one⟩) = γ t)
    (h : T.IsSurgery (Manifold.Orientation.otherEquiv.symm N.orientation)) :
    ∃ c : γ.CutAndCap, c.surface = N := by
  obtain ⟨i, B, hbelt, hloc, hinj, hor, himg⟩ := h
  rw [core_eq_range T hT] at himg
  obtain ⟨e, he, heT⟩ := exists_band T
  obtain ⟨d, hdi, hd, hB, hglue⟩ := exists_discs_of_isBeltSphere T hbelt
  have : Nonempty N.carrier := ⟨d Manifold.sphereZeroPos 0⟩
  have hB' : B = {d Manifold.sphereZeroPos 0, d Manifold.sphereZeroNeg 0} := by
    rw [hB]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      refine (Manifold.coe_sphere_zero_apply_eq_one_or v).imp (fun h => ?_) fun h => ?_
      · rw [← Manifold.sphere_zero_ext (Manifold.coe_sphereZeroPos_apply.trans h.symm)]
      · rw [← Manifold.sphere_zero_ext (Manifold.coe_sphereZeroNeg_apply.trans h.symm)]
        rfl
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hBo : IsOpen Bᶜ := hB' ▸ (Set.toFinite _).isClosed.isOpen_compl
  have hinv : ∀ y ∈ Bᶜ, invFunOn i Bᶜ (i y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hsmooth : ∀ y ∈ Bᶜ, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFunOn i Bᶜ) (i y) := fun y hy =>
    (Canon.map_nhds_and_contMDiffAt_invFunOn hBo hloc.contMDiffOn hinj hy
      ((hloc ⟨y, hy⟩).mfderivToContinuousLinearEquiv (by simp)).bijective).2
  have hband : ∀ (q : ℝ × ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) (s : ℝ), 0 < s →
      q.2 = s * (v : EuclideanSpace ℝ (Fin 1)) 0 →
      invFunOn i Bᶜ (e q) = d v (s • ((annulusPoint q).1 : EuclideanSpace ℝ (Fin (1 + 1)))) := by
    intro q v s hs hq
    have h1 : (annulusPoint q).2 = s • (v : EuclideanSpace ℝ (Fin 1)) := by
      ext j
      fin_cases j
      simp [annulusPoint, hq]
    let p : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
        closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ((annulusPoint q).1, ⟨OpenPartialHomeomorph.univUnitBall (annulusPoint q).2,
        ball_subset_closedBall (OpenPartialHomeomorph.univUnitBall.map_source trivial)⟩)
    rw [heT p q rfl, ← hglue p v s hs (congrArg OpenPartialHomeomorph.univUnitBall h1 :)]
    refine hinv _ ?_
    rw [hB]
    rintro ⟨w, hw⟩
    have h3 := congrArg (‖·‖) (hdi _ _ _ _ hw).2
    simp only [norm_zero, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at h3
    exact (abs_pos.2 hs.ne').ne h3
  exact ⟨{
    surface := N
    band := e
    isAnnularBand_band := he
    band_core := fun t => by
      have h0 : (annulusPoint (t, 0)).2 = 0 := by simp [annulusPoint]
      exact (heT _ _ (Prod.ext rfl ((congrArg OpenPartialHomeomorph.univUnitBall h0 :).trans
        OpenPartialHomeomorph.univUnitBall_apply_zero))).trans (hT t)
    toFun := invFunOn i Bᶜ
    invFun := i
    disc₁ := d Manifold.sphereZeroPos
    disc₂ := d Manifold.sphereZeroNeg
    isLocalDiffeomorph_disc₁ := hd _
    isLocalDiffeomorph_disc₂ := hd _
    injective_disc₁ := fun x y h => (hdi _ _ x y h).2
    injective_disc₂ := fun x y h => (hdi _ _ x y h).2
    disjoint_discs := Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => by
      have h := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
        (v : EuclideanSpace ℝ (Fin 1)) 0) (hdi _ _ _ _ (hx.trans hy.symm)).1
      norm_num at h
    contMDiffOn_toFun := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (himg.symm ▸ hx : x ∈ i '' Bᶜ)
      exact (hsmooth y hy).contMDiffWithinAt
    contMDiffOn_invFun := by
      rw [← hB']
      exact hloc.contMDiffOn
    mapsTo_toFun := fun x hx => by
      rw [← hB']
      exact invFunOn_mem (himg.symm ▸ hx : x ∈ i '' Bᶜ)
    mapsTo_invFun := by
      rw [← hB', ← himg]
      exact mapsTo_image _ _
    leftInvOn := fun x hx => invFunOn_eq (himg.symm ▸ hx : x ∈ i '' Bᶜ)
    rightInvOn := by
      rw [← hB']
      exact hinv
    preservesOrientationAt := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (himg.symm ▸ hx : x ∈ i '' Bᶜ)
      exact Canon.PreservesOrientationAt.of_comp_right
        ((ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).1 (hor y hy))
        ((Canon.preservesOrientationAt_id y).congr (eventually_of_mem (hBo.mem_nhds hy) hinv))
        ((hsmooth y hy).mdifferentiableAt (by simp)) ((hloc ⟨y, hy⟩).mdifferentiableAt (by simp))
    toFun_band_pos := fun q hq => by
      rw [← smul_annulusPoint_fst]
      exact hband q Manifold.sphereZeroPos q.2 hq (by simp)
    toFun_band_neg := fun q hq => by
      rw [← smul_annulusPoint_fst]
      exact hband q Manifold.sphereZeroNeg (-q.2) (neg_pos.2 hq) (by simp) }, rfl⟩

/-- The closed oriented surfaces made from `S` by cutting along the curve `γ` and capping the two
sides by discs are the results, in the official sense, of surgery on `S` along the framed circles
whose core is parametrised by `γ`. -/
theorem exists_cutAndCap_iff (γ : Canon.SimpleClosedCurve (𝓡 2) S.carrier)
    (N : Canon.ClosedOrientedManifold 2) :
    (∃ c : γ.CutAndCap, c.surface = N) ↔ ∃ T : Manifold.FramedSphere.Embedding
        (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1,
      (∀ t, T.toFun ((annulusPoint (t, 0)).1, ⟨0, mem_closedBall_self zero_le_one⟩) = γ t) ∧
        (Manifold.FramedSphere.sphere 1 1 finrank_euclideanSpace_fin.symm T).IsSurgery
          (Manifold.Orientation.otherEquiv.symm N.orientation) := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨T, hT | hT⟩ := exists_framedCircle c.isAnnularBand_band
      (Manifold.Orientation.otherEquiv.symm S.orientation)
    · exact ⟨T, apply_core c T hT, isSurgery_cutAndCap c T hT⟩
    · exact ⟨T, apply_core (flipCutAndCap c) T hT, isSurgery_cutAndCap (flipCutAndCap c) T hT⟩
  · rintro ⟨T, hT, h⟩
    exact exists_cutAndCap_of_isSurgery N T hT h

end Published2.Links.CutAndCap

end
