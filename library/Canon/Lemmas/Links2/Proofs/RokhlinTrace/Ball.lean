import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Cap
import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Profile
import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Within
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBordism

/-!
# The four-ball in the trace of integral surgery

The closed unit ball is mapped into the trace of the proofs: it is pushed outwards, up to the
handles over the closed unit tubes of the link and to the boundary of the trace elsewhere.

## Main definitions

* `Published2.Links.RokhlinTrace.ballMap`: the map.
-/

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree OpenGluing ClosedOrientedManifold)
open Canon.Manifold Canon.RokhlinTrace
open Canon.SpinBall (V)
open Canon.SpinBall.Ball (direction coe_direction contMDiffOn_direction)
open Canon.Link.IsOpenTubeFamily (sphereTube)

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

open Classical in
/-- A point of four-space as a point of the ball piece of the trace, if it is one. -/
def toPiece (L : Canon.Link) (x : V) : ballPart L :=
  if hx : x ∈ ballPart L then ⟨x, hx⟩ else ⟨0, zero_mem_ballPart⟩

theorem coe_toPiece {x : V} (hx : x ∈ ballPart L) : (toPiece L x : V) = x := by
  rw [toPiece, dif_pos hx]

theorem toPiece_coe (x : ballPart L) : toPiece L x = x :=
  Subtype.ext (coe_toPiece x.2)

theorem isLocalDiffeomorphAt_toPiece {x : V} (hx : x ∈ ballPart L) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (toPiece L) x := by
  have he : Subtype.val ∘ toPiece L =ᶠ[𝓝 x] id := by
    filter_upwards [(ballPart L).isOpen.mem_nhds hx] with y hy using coe_toPiece hy
  refine ((ballPart L).isLocalDiffeomorph_val _).of_comp ?_
    (((Diffeomorph.refl 𝓘(ℝ, V) V ∞).isLocalDiffeomorph x).congr_of_eventuallyEq he)
  exact IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.congr he.symm)

/-- The points which are pushed to a finite distance go to the ball piece. -/
theorem push_mem_ballPart (h : L.IsOpenTubeFamily τ) {x : V} (hx : ‖x‖ ≤ 1)  :
    push (cap τ) x ∈ ballPart L := by
  rw [mem_ballPart_iff]
  by_cases h0 : x = 0
  · simp [h0, push_zero]
  by_cases h1 : direction x ∈ L.sphereImage
  · obtain ⟨i, e, he⟩ := h.mem_sphereImage_iff.1 h1
    have h2 : cap τ (direction x) = 1 := by
      rw [← he, cap_sphereTube h (by simp)]
      simp
    have h3 := log_norm_push_le (cap_le_one h) h0 hx (by rw [h2]; exact one_pos)
    rw [h2] at h3
    norm_num at h3
    exact .inl ((Real.log_neg_iff (norm_pos_iff.2 (push_ne_zero h0))).1 (by linarith))
  · exact .inr ⟨push_ne_zero h0, by rwa [direction_push h0]⟩

variable [NeZero L.numComponents] {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier} (g : L.IsSurgeryGluing M.orientation τ ψ σ)

/-- The point of the trace at a point of four-space off the rays over the link. -/
def spaceMap (x : V) : (traceBordism g).carrier :=
  intoTrace g (OpenGluing.left _ (toPiece L x))

theorem isLocalDiffeomorphAt_spaceMap {x : V} (hx : x ∈ ballPart L) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) (Canon.collarModel 3) ∞ (spaceMap g) x :=
  ((isLocalDiffeomorphAt_toPiece hx).comp _ _ (OpenGluing.isLocalDiffeomorph_left _)).comp _ _
    (isLocalDiffeomorph_intoTrace g _)

open Classical in
/-- The map of the closed unit ball into the trace. -/
def ballMap (x : V) : (traceBordism g).carrier :=
  if ‖x‖ < 1 ∨ 0 < cap τ (direction x) then spaceMap g (push (cap τ) x)
  else (traceBordism g).inCollar (ψ (direction x), 0)

theorem ballMap_eq {x : V} (hx : ‖x‖ < 1 ∨ 0 < cap τ (direction x)) :
    ballMap g x = spaceMap g (push (cap τ) x) :=
  if_pos hx

theorem ballMap_eq_inCollar {x : V} (hx : ‖x‖ = 1) (h : cap τ (direction x) ≤ 0) :
    ballMap g x = (traceBordism g).inCollar (ψ (direction x), 0) :=
  if_neg (not_or.2 ⟨hx.not_lt, h.not_gt⟩)

/-- Above height one a point of the interior lies in the collar of the boundary. -/
theorem intoTrace_eq_inCollar {x : TraceInterior g.tubes} (hx : 1 < height g.tubes x) :
    intoTrace g x = (traceBordism g).inCollar
      ((collarEnd g x).1, halfLineMk (Real.log (height g.tubes x))⁻¹) := by
  obtain ⟨h1, h2⟩ := collarGluing_eq g hx
  exact ((OpenGluing.right_of_mem h1).trans (congrArg (OpenGluing.left _) h2)).symm

/-- Above height one a point of four-space lies in the collar of the boundary. -/
theorem spaceMap_eq_inCollar {x : V} (hx : x ∈ ballPart L) (h : 0 < Real.log ‖x‖) :
    spaceMap g x = (traceBordism g).inCollar (ψ (direction x), halfLineMk (Real.log ‖x‖)⁻¹) := by
  have h1 : height g.tubes (OpenGluing.left _ (toPiece L x)) = ‖x‖ := by
    rw [height_left, coe_toPiece hx]
  rw [spaceMap, intoTrace_eq_inCollar g, h1, collarEnd_left, coe_toPiece hx]
  rw [h1]
  exact not_le.1 fun h2 => h.not_ge (Real.log_nonpos (norm_nonneg x) h2)

/-- Near the points which are pushed to infinity the map of the ball in the collar. -/
theorem eventually_ballMap_eq {x : V} (hx : ‖x‖ = 1) (h : cap τ (direction x) ≤ 0) :
    ∀ᶠ y in 𝓝[closedBall 0 1] x, 0 ≤ slope (cap τ) y ∧
      ballMap g y = (traceBordism g).inCollar (ψ (direction y), halfLineMk (slope (cap τ) y)) := by
  filter_upwards [nhdsWithin_le_nhds (eventually_slope_pos (contMDiff_cap g.tubes) hx h),
    self_mem_nhdsWithin] with y hy hy1
  rw [mem_closedBall_zero_iff] at hy1
  by_cases hy2 : ‖y‖ < 1 ∨ 0 < cap τ (direction y)
  · have h1 := rim_pos hy1 hy2
    have h2 := hy.2 h1
    have h0 : y ≠ 0 := fun h0 => by norm_num [h0] at hy
    rw [slope_eq hy.1 h1.ne'] at h2 ⊢
    refine ⟨h2.le, ?_⟩
    rw [ballMap_eq g hy2, spaceMap_eq_inCollar g (push_mem_ballPart g.tubes hy1) (inv_pos.1 h2),
      direction_push h0]
  · obtain ⟨h1, h2⟩ := not_or.1 hy2
    have h3 := hy1.antisymm (not_lt.1 h1)
    rw [slope_eq_zero h3 (not_lt.1 h2), ballMap_eq_inCollar g h3 (not_lt.1 h2),
      halfLineMk_of_nonpos le_rfl]
    exact ⟨le_rfl, rfl⟩

omit [NeZero L.numComponents] in
/-- A direction where the adapted function is not positive is not in the link. -/
theorem notMem_sphereImage (h : L.IsOpenTubeFamily τ) {y : SphereThree} (hy : cap τ y ≤ 0) :
    y ∉ L.sphereImage := fun h1 => by
  obtain ⟨i, e, rfl⟩ := h.mem_sphereImage_iff.1 h1
  rw [cap_sphereTube h (by simp)] at hy
  norm_num at hy

/-- The differential of the direction has the radial line as kernel. -/
theorem exists_eq_smul_of_mfderiv_direction {x v : V} (hx : x ≠ 0)
    (h : mfderiv 𝓘(ℝ, V) (𝓡 3) direction x v = 0) : ∃ a : ℝ, v = a • x := by
  have : Fact (finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val ∘ direction) x v = 0 := by
    rw [mfderiv_comp x ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)
      ((contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt
        (by simp))]
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) Subtype.val (direction x)) h).trans (map_zero _)
  have h2 : Subtype.val ∘ direction =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ • y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using coe_direction hy
  have h3 := ((((contDiffAt_norm ℝ hx).inv hn).differentiableAt one_ne_zero).hasFDerivAt.smul
    (hasFDerivAt_id x)).fderiv
  rw [mfderiv_eq_fderiv, h2.fderiv_eq] at h1
  have h4 : ‖x‖⁻¹ • v + fderiv ℝ (fun y : V => ‖y‖⁻¹) x v • x = 0 :=
    (congrArg (fun A : V →L[ℝ] V => A v) h3).symm.trans h1
  refine ⟨-(‖x‖ * fderiv ℝ (fun y : V => ‖y‖⁻¹) x v), ?_⟩
  rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h4, smul_inv_smul₀ hn]

theorem continuousWithinAt_ballMap_of_le {x : V} (hx : ‖x‖ = 1) (h : cap τ (direction x) ≤ 0) :
    ContinuousWithinAt (ballMap g) (closedBall 0 1) x := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have h1 := eventually_ballMap_eq g hx h
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (h1.mono fun y hy => hy.2)
    (h1.self_of_nhdsWithin (mem_closedBall_zero_iff.2 hx.le)).2
  have h2 : ContinuousAt direction x := (contMDiffOn_direction.contMDiffAt
    (isOpen_compl_singleton.mem_nhds h0)).continuousAt
  exact ((traceBordism g).isOpenEmbedding_inCollar.continuous.continuousAt.comp
    (f := fun y => (ψ (direction y), halfLineMk (slope (cap τ) y)))
    (((g.exterior_localDiffeomorph _ (notMem_sphereImage g.tubes
      h)).contMDiffAt.continuousAt.comp h2).prodMk (continuous_halfLineMk.continuousAt.comp
        (continuousAt_slope (contMDiff_cap g.tubes) hx h)))).continuousWithinAt

/-- The map of the ball is a local diffeomorphism up to the boundary, except at the boundary tori of
the closed unit tubes. -/
theorem isLocalDiffeomorphWithinAt_ballMap {x : V} (hx : ‖x‖ ≤ 1)
    (h : ‖x‖ < 1 ∨ cap τ (direction x) ≠ 0) :
    Kirby.IsLocalDiffeomorphWithinAt (Canon.collarModel 3) (ballMap g) (closedBall 0 1) x := by
  by_cases h1 : ‖x‖ < 1 ∨ 0 < cap τ (direction x)
  · refine isLocalDiffeomorphWithinAt_comp (mem_closedBall_zero_iff.2 hx)
      (isLocalDiffeomorphAt_spaceMap g (push_mem_ballPart g.tubes hx))
      (contDiffAt_push (contMDiff_cap g.tubes) hx h1)
      (bijective_fderiv_push (cap_le_one g.tubes) (contMDiff_cap g.tubes) hx h1)
      (nhdsWithin_le_nhds ?_)
    by_cases h2 : ‖x‖ < 1
    · filter_upwards [continuous_norm.continuousAt.eventually_lt_const h2] with y hy
        using ballMap_eq g (.inl hy)
    · have h0 : x ≠ 0 := fun h0 => h2 (by simp [h0])
      filter_upwards [(contDiffAt_comp_direction (contMDiff_cap g.tubes)
        h0).continuousAt.eventually_const_lt (h1.resolve_left h2)] with y hy
        using ballMap_eq g (.inr hy)
  · obtain ⟨h2, h3⟩ := not_or.1 h1
    have h4 : ‖x‖ = 1 := hx.antisymm (not_lt.1 h2)
    have h5 : cap τ (direction x) < 0 := lt_of_le_of_ne (not_lt.1 h3) (h.resolve_left h2)
    have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [h4]; exact one_ne_zero)
    have hd : ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ direction x :=
      contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds h0)
    have hψ := g.exterior_localDiffeomorph _ (notMem_sphereImage g.tubes h5.le)
    refine isLocalDiffeomorphWithinAt_collar (J := 𝓡 3) (k := (traceBordism g).inCollar)
      (F := ψ ∘ direction) (mem_closedBall_zero_iff.2 hx)
      ((traceBordism g).isLocalDiffeomorph_inCollar _) (hψ.contMDiffAt.comp x hd)
      (contDiffAt_slope (contMDiff_cap g.tubes) h4 h5) ?_ (eventually_ballMap_eq g h4 h5.le)
    let D : V →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
      (mfderiv 𝓘(ℝ, V) (𝓡 3) (ψ ∘ direction) x).prod (fderiv ℝ (slope (cap τ)) x)
    have hi : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
      have hv3 : mfderiv (𝓡 3) (𝓡 3) ψ (direction x) (mfderiv 𝓘(ℝ, V) (𝓡 3) direction x v) = 0 := by
        rw [mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))] at hv1
        exact hv1
      obtain ⟨a, rfl⟩ := exists_eq_smul_of_mfderiv_direction h0
        ((hψ.mfderivToContinuousLinearEquiv (by simp)).injective (hv3.trans (map_zero _).symm))
      have hv4 : a * fderiv ℝ (slope (cap τ)) x x = 0 :=
        ((fderiv ℝ (slope (cap τ)) x).map_smul a x).symm.trans hv2
      rw [(mul_eq_zero.1 hv4).resolve_right (fderiv_slope_ne_zero (contMDiff_cap g.tubes) h4 h5),
        zero_smul]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hi⟩

/-- The map of the ball is continuous. -/
theorem continuousOn_ballMap : ContinuousOn (ballMap g) (closedBall 0 1) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  by_cases h : ‖x‖ < 1 ∨ cap τ (direction x) ≠ 0
  · exact (isLocalDiffeomorphWithinAt_ballMap g hx h).1.continuousWithinAt
  · obtain ⟨h1, h2⟩ := not_or.1 h
    exact continuousWithinAt_ballMap_of_le g (hx.antisymm (not_lt.1 h1)) (not_not.1 h2).le

theorem spaceMap_inj {x y : V} (hx : x ∈ ballPart L) (hy : y ∈ ballPart L)
    (h : spaceMap g x = spaceMap g y) : x = y := by
  have h1 := OpenGluing.left_injective ((isOpenEmbedding_intoTrace g).injective h)
  rw [← coe_toPiece hx, h1, coe_toPiece hy]

theorem intoTrace_ne (x : TraceInterior g.tubes) (m : M.carrier) :
    intoTrace g x ≠ (traceBordism g).inCollar (m, 0) := fun h =>
  (range_intoTrace g).subset ⟨x, rfl⟩ ⟨m, h.symm⟩

/-- The map of the ball is injective. -/
theorem injOn_ballMap : InjOn (ballMap g) (closedBall 0 1) := by
  intro x hx y hy e
  rw [mem_closedBall_zero_iff] at hx hy
  have key {x : V} (hx : ‖x‖ ≤ 1) (h : ¬(‖x‖ < 1 ∨ 0 < cap τ (direction x))) :
      ‖x‖ = 1 ∧ cap τ (direction x) ≤ 0 :=
    ⟨hx.antisymm (not_lt.1 (not_or.1 h).1), not_lt.1 (not_or.1 h).2⟩
  by_cases h : ‖x‖ < 1 ∨ 0 < cap τ (direction x) <;> by_cases h' : ‖y‖ < 1 ∨ 0 < cap τ (direction y)
  · rw [ballMap_eq g h, ballMap_eq g h'] at e
    exact injOn_push (cap_le_one g.tubes) ⟨hx, h⟩ ⟨hy, h'⟩
      (spaceMap_inj g (push_mem_ballPart g.tubes hx) (push_mem_ballPart g.tubes hy) e)
  · rw [ballMap_eq g h, ballMap_eq_inCollar g (key hy h').1 (key hy h').2] at e
    exact absurd e (intoTrace_ne g _ _)
  · rw [ballMap_eq g h', ballMap_eq_inCollar g (key hx h).1 (key hx h).2] at e
    exact absurd e.symm (intoTrace_ne g _ _)
  · obtain ⟨h1, h2⟩ := key hx h
    obtain ⟨h3, h4⟩ := key hy h'
    rw [ballMap_eq_inCollar g h1 h2, ballMap_eq_inCollar g h3 h4] at e
    have h5 := congrArg Subtype.val (g.exterior_injective (notMem_sphereImage g.tubes h2)
      (notMem_sphereImage g.tubes h4)
      (congrArg Prod.fst ((traceBordism g).isOpenEmbedding_inCollar.injective e)))
    have h0 {z : V} (hz : ‖z‖ = 1) : (direction z : V) = z := by
      rw [coe_direction (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, inv_one, one_smul]
    rwa [h0 h1, h0 h3] at h5

end Published2.Links.RokhlinTrace
