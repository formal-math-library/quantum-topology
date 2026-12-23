/-
The sum in the torus of a long neck is nearly holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PinchDeriv
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathFields

/-!
# The sum in the torus is nearly holomorphic

Along a lift of the path of a long neck the sum of the derivatives of the pinch differs from a
complex linear one by the twist and by the derivative of the pinch in the annulus of the cut-off
only, both of which are small.  So the square of its `∂̄` is a small multiple of the area.

## Main results

* `FloerAnalysis.Stab.torusDeriv_pinchMap_newMap`: the derivative on the piece of the torus.
* `FloerAnalysis.Stab.IsShrunkCoordinate.norm_torusDeriv_pinchMap_oldMap_le`: on the old piece.
* `FloerAnalysis.Stab.IsNeckZone.stabPath_dbar_le`: the bound.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- The derivative of a map to the plane is that of its reading in the chart. -/
theorem planeDeriv_eq_fderiv {f : X → ℂ} {x : X} (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    Stab.planeDeriv f x = fderiv ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [Stab.planeDeriv, h.mfderiv]
  simp [writtenInExtChartAt, fderivWithin_univ]
  rfl

/-- In the charts the inclusion of the old piece is the identity. -/
theorem planeDeriv_oldMap (c : BoundaryCoordinates X 1) {x : X} (hx : x ∈ (oldMap c).source) :
    Stab.planeDeriv (oldMap c) x = ContinuousLinearMap.id ℝ ℂ := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap c) x :=
    (((contMDiffOn_real (contMDiffOn_oldMap c).1) x hx).contMDiffAt
      ((oldMap c).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  set e := chartAt ℂ x
  have hcont : ContinuousAt e.symm (e x) :=
    e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))
  have hev : (chartAt ℂ (oldMap c x) ∘ oldMap c ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x)),
      hcont.preimage_mem_nhds ((oldMap c).open_source.mem_nhds
        ((e.left_inv (mem_chart_source ℂ x)).symm ▸ hx))] with v hv hv'
    rw [Function.comp_apply, Function.comp_apply, chartAt_oldMap c hx]
    show e ((oldMap c).symm (oldMap c (e.symm v))) = v
    rw [(oldMap c).left_inv hv', e.right_inv hv]
  rw [Stab.planeDeriv, hd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.range_id,
    fderivWithin_univ]
  exact hev.fderiv_eq.trans fderiv_id

variable {c c₀ : BoundaryCoordinates X 1} {g : X → ℂ}

/-- **On the piece of the torus** the derivative of the pinch inverts that of the inclusion. -/
theorem torusDeriv_pinchMap_newMap (hg : IsPinchFunction c g) {e : AngleTorus}
    (he : e ∈ (newMap c).source) (b : ℂ) :
    torusDeriv (pinchMap c g) (newMap c e) (Stab.planeDeriv (newMap c) e b) = b := by
  have hn : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) e :=
    (((contMDiffOn_real (contMDiffOn_newMap c).1) e he).contMDiffAt
      ((newMap c).open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hid : pinchMap c g ∘ newMap c =ᶠ[𝓝 e] id := by
    filter_upwards [(newMap c).open_source.mem_nhds he] with y hy using pinchMap_newMap c g hy
  have h := (mfderiv_comp e ((hg.contMDiff _).mdifferentiableAt (by simp)) hn).symm.trans
    (hid.mfderiv_eq.trans mfderiv_id)
  exact ContinuousLinearMap.ext_iff.1 h b

variable {l r B : ℝ} {β : ℂ → ℝ}

/-- **On the old piece** the derivative of the pinch is small against the coordinate. -/
theorem IsShrunkCoordinate.norm_torusDeriv_pinchMap_oldMap_le (hc : IsShrunkCoordinate c c₀ l)
    (hβ : IsNeckCutoff β B r) (hlr : 4 * l ≤ r) {x : X} (hx : x ∈ (oldMap c).source)
    (hx₀ : x ∈ (c₀.coord 0).source) (hrx : r ≤ ‖c₀.coord 0 x‖) (v : ℂ) :
    ‖torusDeriv (pinchMap c (neckFunction c₀ β l)) (oldMap c x) (Stab.planeDeriv (oldMap c) x v)‖ ≤
      (B + 1) * (l / r ^ 2) * ‖Stab.planeDeriv (c₀.coord 0) x v‖ := by
  have hv : Stab.planeDeriv (oldMap c) x v = v := by rw [planeDeriv_oldMap c hx]; rfl
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c₀.coord 0) x :=
    (((contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0))) x hx₀).contMDiffAt
      ((c₀.coord 0).open_source.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hr := hβ.pos
  rw [hv, planeDeriv_eq_fderiv hd]
  refine (norm_torusDeriv_pinchMap_le hc hβ hlr hx hx₀
    (norm_pos_iff.1 (hr.trans_le hrx)) v).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith [hβ.nonneg]))
    (norm_nonneg _)
  exact div_le_div_of_nonneg_left hc.pos.le (by positivity) (pow_le_pow_left₀ hr.le hrx 2)

/-- Outside the closed cut-off the derivative of the pinch vanishes. -/
theorem IsShrunkCoordinate.torusDeriv_pinchMap_oldMap_eq_zero (hc : IsShrunkCoordinate c c₀ l)
    (hβ : IsNeckCutoff β B r) (hlr : 4 * l ≤ r) {x : X} (hx : x ∈ (oldMap c).source)
    (h : x ∈ (c₀.coord 0).source → 2 * r < ‖c₀.coord 0 x‖) :
    torusDeriv (pinchMap c (neckFunction c₀ β l)) (oldMap c x) = 0 := by
  refine torusDeriv_eq_zero ?_
  have h4 : 2 * r < 4 := by linarith [hβ.le_one]
  have hout : x ∈ ((c₀.coord 0).symm '' closedBall 0 (2 * r))ᶜ := by
    rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ (c₀.coord 0).target := hc.target₀ ▸ closedBall_subset_ball h4 hw
    have := h ((c₀.coord 0).map_target hwt)
    rw [(c₀.coord 0).right_inv hwt] at this
    linarith [mem_closedBall_zero_iff.1 hw]
  have hU : (oldMap c).source ∩ ((c₀.coord 0).symm '' closedBall 0 (2 * r))ᶜ ∈ 𝓝 x :=
    ((oldMap c).open_source.inter (isClosed_disc hc.target₀ h4).isOpen_compl).mem_nhds ⟨hx, hout⟩
  rw [← (oldMap c).map_nhds_eq hx]
  show ∀ᶠ y in 𝓝 x, pinchMap c (neckFunction c₀ β l) (oldMap c y) = torusCenter
  filter_upwards [hU] with y hy
  exact hc.pinchMap_eq_center hβ hlr hy.1 fun hy₀ => not_lt.1 fun hlt =>
    hy.2 ⟨_, mem_closedBall_zero_iff.2 hlt.le, (c₀.coord 0).left_inv hy₀⟩

variable [Nonempty X] {m : ℕ} {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)}

namespace IsNeckZone

variable (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hV : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ, J s x v = Complex.I • v)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ J))

omit [RiemannSurface X] [Nonempty X] h hV hJI hJ in
/-- A vector of the surface is the image of its reading in the coordinate. -/
theorem planeDeriv_coord_symm {ζ : ℂ} (hζ : ζ ∈ (c₀.coord 0).target) (v : ℂ) :
    Stab.planeDeriv (c₀.coord 0) ((c₀.coord 0).symm ζ) (Stab.planeDeriv (c₀.coord 0).symm ζ
        v) = v := by
  have h := (biholomorphism_derivative (c₀.coord 0).symm
    (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0))
    (by simpa using contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0))).2.2 ζ hζ v
  simpa using h

include h hV hJI hJ in
/-- **The sum in the torus is nearly holomorphic.**  For sizes of the metric at least `μ` on the
annulus and off the puncture and a twist and derivative of the pinch at most `η` the square of its
`∂̄` on a lift of the path is at most a multiple of `η ^ 2` times the area. -/
theorem stabPath_dbar_le [CompactSpace X] (hg : IsInvariantI g) {μ M η : ℝ} (hμ : 0 < μ)
    (hsize : ∀ q ∈ zoneCore r K₃,
      g.inner (oldPiece c ((neckAnnulus c₀ r).symm q.2.1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1)) ∈ Icc μ M ∧
        g.inner (puncturedPiece c q.2.2) (Stab.planeDeriv (puncturedPiece c) q.2.2 1)
          (Stab.planeDeriv (puncturedPiece c) q.2.2 1) ∈ Icc μ M ∧
        32 * M * ‖neckTwist χ₃ κ l β q‖ ≤ μ)
    (hneck : ∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source → r ≤ ‖c₀.coord 0 x‖ →
      ‖c₀.coord 0 x‖ ≤ 2 * r → ∀ v : ℂ, μ * ‖Stab.planeDeriv (c₀.coord 0) x v‖ ^ 2 ≤
        g.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x v))
    (hnew : ∀ e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2, ∀ v : ℂ,
      μ * ‖v‖ ^ 2 ≤ g.inner (newMap c e) (Stab.planeDeriv (newMap c) e v) (Stab.planeDeriv
          (newMap c) e v))
    (hη : ∀ q ∈ zoneCore r K₃, ‖neckTwist χ₃ κ l β q‖ ≤ η) (hη' : (B + 1) * (l / r ^ 2) ≤ η)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin (m + 1 + 1) → ModelSurface c}
    {v w : Fin (m + 1 + 1) → ℂ} (hp : Function.Injective p)
    (hw : stabPath c c₀ r χ χ₃ κ l β J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv p w)
    (harea : 0 ≤ factorArea g p v w) :
    ‖∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (v k) +
        Complex.I * ∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (w k)‖ ^ 2 ≤
      (m + 2) * 256 / μ * η ^ 2 * factorArea g p v w := by
  set π' := pinchMap c (neckFunction c₀ β l) with hπ'
  let G : ModelSurface c → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun x => g.inner x
  let T : ModelSurface c → ℂ → ℂ → ℂ := fun x a b =>
    torusDeriv π' x a + Complex.I * torusDeriv π' x b
  have hnn : ∀ x (a : ℂ), 0 ≤ G x a a := fun x a => inner_self_nonneg_of_metric g x a
  have hr := h.cutoff.pos
  have hl := h.shrunk.pos
  have hη0 : 0 ≤ η := le_trans (mul_nonneg (by linarith [h.cutoff.nonneg])
    (div_nonneg hl.le (sq_nonneg _))) hη'
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  show ‖∑ k, T (p k) (v k) (w k)‖ ^ 2 ≤ _
  have hT0 : ∀ {x : X}, x ∈ (oldMap c).source → (x ∈ (c₀.coord 0).source →
      2 * r < ‖c₀.coord 0 x‖) → ∀ a b, T (oldMap c x) a b = 0 := fun hx hx' a b => by
    simp [T, hπ', h.shrunk.torusDeriv_pinchMap_oldMap_eq_zero h.cutoff h.four_mul_le hx hx']
  have hTI : ∀ {z : ModelSurface c}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π' z →
      ∀ a, T z a (Complex.I * a) = 0 := fun hz a => by
    simp only [T, torusDeriv_mul_I hz, ← mul_assoc, Complex.I_mul_I]
    ring
  have hTold : ∀ {x : X}, x ∈ (oldMap c).source → x ∈ (c₀.coord 0).source →
      r ≤ ‖c₀.coord 0 x‖ → ∀ a b, ‖T (oldMap c x) (Stab.planeDeriv (oldMap c) x a)
        (Stab.planeDeriv (oldMap c) x b)‖ ≤
        η * (‖Stab.planeDeriv (c₀.coord 0) x a‖ + ‖Stab.planeDeriv (c₀.coord 0) x b‖) := by
    intro x hx hx₀ hrx a b
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, mul_add]
    exact add_le_add
      ((h.shrunk.norm_torusDeriv_pinchMap_oldMap_le h.cutoff h.four_mul_le hx hx₀ hrx a).trans
        (mul_le_mul_of_nonneg_right hη' (norm_nonneg _)))
      ((h.shrunk.norm_torusDeriv_pinchMap_oldMap_le h.cutoff h.four_mul_le hx hx₀ hrx b).trans
        (mul_le_mul_of_nonneg_right hη' (norm_nonneg _)))
  by_cases hcore : SymmetricProductSpace.mk p ∈ neckZoneChart c c₀ r '' zoneCore r K₃
  · -- on the core: the frame
    obtain ⟨⟨x, ζ, e⟩, hqc, hqe⟩ := hcore
    obtain ⟨ρ, rfl⟩ := mk_surjective x
    have hq := h.zoneCore_subset hqc
    obtain ⟨hfar, ⟨-, -⟩, he2⟩ := (h.mem_source_iff).1 hq
    obtain ⟨hUf, hζa, hfζ, he, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
    obtain ⟨v₀, u, hframe⟩ :=
      exists_frame_stabPath (nodup_points_mk.1 (h.nodup _ hqc.1)) hq hp hqe hw
    set cu := conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) u with hcu
    obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone hq
    have hζt : ζ ∈ (c₀.coord 0).target := by
      rw [h.shrunk.target₀, mem_ball_zero_iff]
      linarith [hqc.2.1.2, h.radius]
    set x₁ := (c₀.coord 0).symm ζ with hx₁
    have hx₁o : x₁ ∈ (oldMap c).source := oldPiece_source_subset c hfζ
    have hx₁₀ : x₁ ∈ (c₀.coord 0).source := (c₀.coord 0).map_target hζt
    have hx₁v : c₀.coord 0 x₁ = ζ := (c₀.coord 0).right_inv hζt
    have hN := hη _ hqc
    have hcu1 : ‖cu - (Complex.I * u.1, Complex.I * u.2)‖ ≤ 4 * η * ‖u‖ :=
      ((ContinuousLinearMap.le_opNorm
        (conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) - Scaling.mulI (ℂ × ℂ))
          u).trans (mul_le_mul_of_nonneg_right
            (norm_conjI_sub_le (h.norm_neckTwist_le hq).1) (norm_nonneg u))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
    have hcu2 : ‖cu.1‖ ≤ 3 * ‖u‖ := by
      have h1 := (norm_fst_le (cu - (Complex.I * u.1, Complex.I * u.2))).trans
        ((ContinuousLinearMap.le_opNorm
          (conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) -
            Scaling.mulI (ℂ × ℂ)) u).trans (mul_le_mul_of_nonneg_right
              ((norm_conjI_sub_le (h.norm_neckTwist_le hq).1).trans
                (mul_le_mul_of_nonneg_left (h.norm_neckTwist_le hq).1 (by norm_num)))
              (norm_nonneg u)))
      have h2 := norm_le_norm_add_norm_sub' cu.1 (Complex.I * u.1)
      rw [norm_mul, Complex.norm_I, one_mul] at h2
      simp only [Prod.fst_sub] at h1
      linarith [norm_fst_le u]
    -- the point of the torus
    have htor : ∀ b, torusDeriv π' (puncturedPiece c e) (Stab.planeDeriv (puncturedPiece c) e
        b) = b :=
      torusDeriv_pinchMap_newMap (h.shrunk.isPinchFunction h.cutoff h.four_mul_le) he.1
    have h1 : ‖T (puncturedPiece c e) (Stab.planeDeriv (puncturedPiece c) e u.2)
        (Stab.planeDeriv (puncturedPiece c) e cu.2)‖ ≤ 4 * η * ‖u‖ := by
      show ‖torusDeriv π' _ _ + Complex.I * torusDeriv π' _ _‖ ≤ _
      rw [htor, htor, show u.2 + Complex.I * cu.2 =
        Complex.I * (cu.2 - Complex.I * u.2) by linear_combination u.2 * Complex.I_mul_I,
        norm_mul, Complex.norm_I, one_mul]
      exact (norm_snd_le (cu - (Complex.I * u.1, Complex.I * u.2))).trans hcu1
    -- the point of the annulus
    have h2 : ‖T (oldPiece c ((neckAnnulus c₀ r).symm ζ))
        (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
          (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ u.1))
        (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
          (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ cu.1))‖ ≤ 4 * η * ‖u‖ := by
      refine (hTold (x := x₁) hx₁o hx₁₀ (hx₁v.symm ▸ hqc.2.1.1)
        (Stab.planeDeriv (c₀.coord 0).symm ζ u.1) (Stab.planeDeriv (c₀.coord 0).symm ζ
            cu.1)).trans ?_
      rw [hx₁, planeDeriv_coord_symm hζt, planeDeriv_coord_symm hζt]
      nlinarith [norm_fst_le u, norm_nonneg u]
    have hsum : ‖∑ k, T (p k) (v k) (w k)‖ ≤ 8 * η * ‖u‖ := by
      rw [hframe T, Finset.sum_eq_zero (s := Finset.univ) (f := fun k => T (oldPiece c (ρ k))
        (Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))
        (Complex.I * Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))) fun k _ => ?_, add_zero]
      · exact (norm_add_le _ _).trans (by linarith)
      · have hk : ρ k ∈ points (SymmetricProductSpace.mk ρ) := mem_points_mk.2 ⟨k, rfl⟩
        exact hT0 (oldPiece_source_subset c (hUf _ hk).2) (fun hk₀ => by
          linarith [norm_coord_of_mem_farSide (hfar _ hk) hk₀, h.radius]) _ _
    -- the energy
    have hay : oldMap c a ∈ points (SymmetricProductSpace.mk p) := by
      rw [← hqe, hpts]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    obtain ⟨k, hk⟩ := mem_points_mk.1 hay
    have hζ' : c₀.coord 0 a = ζ := hval
    have hE := h.stabPath_energy_le hV hJI hJ hg hμ hsize hs hp
      ⟨k, hk ▸ ⟨a, ⟨has, ha₀, show r / 2 < ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ < 3 * r from
        hζ'.symm ▸ ⟨by linarith [hqc.2.1.1], by linarith [hqc.2.1.2]⟩⟩, rfl⟩⟩
      hw
    rw [show ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) =
      ∑ k, (G (p k) (v k) (v k) + G (p k) (w k) (w k)) from rfl,
      hframe fun x a b => G x a a + G x b b] at hE
    have hu₁ := hneck x₁ hx₁o hx₁₀ (hx₁v.symm ▸ hqc.2.1.1) (hx₁v.symm ▸ hqc.2.1.2)
      (Stab.planeDeriv (c₀.coord 0).symm ζ u.1)
    rw [hx₁, planeDeriv_coord_symm hζt] at hu₁
    have hu₂ : μ * ‖u.2‖ ^ 2 ≤ G (puncturedPiece c e) (Stab.planeDeriv (puncturedPiece c) e u.2)
        (Stab.planeDeriv (puncturedPiece c) e u.2) := hnew e he2 u.2
    have hrest : 0 ≤ ∑ k, (G (oldPiece c (ρ k)) (Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))
        (Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k)) + G (oldPiece c (ρ k))
          (Complex.I * Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))
          (Complex.I * Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))) :=
      Finset.sum_nonneg fun k _ => add_nonneg (hnn _ _) (hnn _ _)
    have hmax : ‖u‖ ^ 2 ≤ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_cases ‖u.1‖ ‖u.2‖ with ⟨hh, -⟩ | ⟨hh, -⟩ <;> rw [hh] <;>
        nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]
    have hu : μ * ‖u‖ ^ 2 ≤ 4 * factorArea g p v w := by
      have := mul_le_mul_of_nonneg_left hmax hμ.le
      have h₁ : μ * ‖u.1‖ ^ 2 ≤ G (oldPiece c ((neckAnnulus c₀ r).symm ζ))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ u.1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ u.1)) := hu₁
      linarith [hnn (puncturedPiece c e) (Stab.planeDeriv (puncturedPiece c) e cu.2),
        hnn (oldPiece c ((neckAnnulus c₀ r).symm ζ))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ cu.1))]
    calc ‖∑ k, T (p k) (v k) (w k)‖ ^ 2 ≤ (8 * η * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = 64 * η ^ 2 / μ * (μ * ‖u‖ ^ 2) := by field_simp; ring
      _ ≤ 64 * η ^ 2 / μ * (4 * factorArea g p v w) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 1 * 256 / μ * η ^ 2 * factorArea g p v w := by ring
      _ ≤ (m + 2) * 256 / μ * η ^ 2 * factorArea g p v w := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [h.stabPath_eq_base hV hJ hs hcore] at hw
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  -- where the path is `i`
  have hI : neckBasePath c χ J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      Complex.I • mkDeriv p v → ‖∑ k, T (p k) (v k) (w k)‖ ^ 2 ≤
        (m + 2) * 256 / μ * η ^ 2 * factorArea g p v w := by
    intro hI
    rw [hI, ← mkDeriv_smul_I] at hw
    obtain rfl := (bijective_mkDeriv hp).1 hw
    have hk : ∀ k, ‖T (p k) (v k) (Complex.I * v k)‖ ^ 2 ≤
        4 * η ^ 2 / μ * G (p k) (v k) (v k) := by
      intro k
      by_cases hann : ∃ a ∈ (oldMap c).source, oldMap c a = p k ∧ a ∈ (c₀.coord 0).source ∧
          r ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * r
      swap
      · rw [hTI (h.shrunk.eventually_mdifferentiableAt_pinchMap h.cutoff h.four_mul_le
          fun a ha hak ha₀ => ?_).self_of_nhds, norm_zero, zero_pow two_ne_zero]
        · exact mul_nonneg (by positivity) (hnn _ _)
        · by_contra hcon
          push Not at hcon
          exact hann ⟨a, ha, hak, ha₀, hcon⟩
      obtain ⟨a, ha, hak, ha₀, hra, har⟩ := hann
      have hid : ∀ z : ℂ, Stab.planeDeriv (oldMap c) a z = z := fun z => by
        rw [planeDeriv_oldMap c ha]; rfl
      have hcI : Stab.planeDeriv (c₀.coord 0) a (Complex.I * v k) =
          Complex.I * Stab.planeDeriv (c₀.coord 0) a (v k) :=
        mfderiv_mul_I (c₀.coord 0) (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)) ha₀ _
      have h2 := hTold ha ha₀ hra (v k) (Complex.I * v k)
      rw [hid, hid, hcI, norm_mul, Complex.norm_I, one_mul] at h2
      have h3 := hneck a ha ha₀ hra har (v k)
      rw [hid] at h3
      rw [← hak]
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
      field_simp
      ring
    have hsum : (∑ k, ‖T (p k) (v k) (Complex.I * v k)‖) ^ 2 ≤
        (m + 2) * (4 * η ^ 2 / μ * ∑ k, G (p k) (v k) (v k)) := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum (Finset.univ) _ (4 * η ^ 2 / μ)]
      push_cast
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    have harea' : ∑ k, G (p k) (v k) (v k) = factorArea g p v (Complex.I • v) :=
      Finset.sum_congr rfl fun k _ => (hg _ _ _).symm
    rw [← harea']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hsum.trans ?_)
    rw [← mul_assoc, show (m + 2 : ℝ) * 256 / μ * η ^ 2 = (m + 2) * (256 * η ^ 2 / μ) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by gcongr; norm_num) (by positivity)) (Finset.sum_nonneg fun k _ => hnn _ _)
  set Φ := splitChart (d := m + 1) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c)
  by_cases hy : SymmetricProductSpace.mk p ∈ Φ.target
  swap
  · exact hI (splitPath_apply_of_eq _ _ _ hf hf' (fun hy' => absurd hy' hy) _)
  obtain ⟨⟨x, b⟩, hxb, hxp⟩ :
      ∃ z ∈ Φ.source, Φ z = SymmetricProductSpace.mk p :=
    ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
  obtain ⟨ρ, rfl⟩ := mk_surjective x
  obtain ⟨hρs, hb⟩ := (mem_splitChart_source _ _ _).1 hxb
  have hρk : ∀ k, ρ k ∈ (oldPiece c).source := fun k => hρs _ (mem_points_mk.2 ⟨k, rfl⟩)
  set p' : Fin (m + 1 + 1) → ModelSurface c := Fin.cons b fun k => oldPiece c (ρ k) with hp'
  have hpp : SymmetricProductSpace.mk p' =
      (SymmetricProductSpace.mk p : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) := by
    rw [← hxp]
    show _ = appendPoint (SymmetricProductSpace.map (oldPiece c) (SymmetricProductSpace.mk ρ), b)
    rw [map_mk, appendPoint_mk]
    rfl
  by_cases hin : ∃ k, ρ k ∈ (c₀.coord 0).source
  · obtain ⟨k, hk⟩ := hin
    refine hI (neckBasePath_eq_I hJI hs (oldPiece_source_subset c (hρk k)) hk ?_
      (disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source (hρk k))) _)
    rw [← hpp]
    exact mem_points_mk.2 ⟨k.succ, rfl⟩
  push Not at hin
  -- the others are outside the disc: only the point of the torus counts
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  have hp'inj : Function.Injective p' := fun i j hij =>
    σ.symm.injective (hp (by simpa using hij))
  have hρinj : Function.Injective ρ := fun i j hij =>
    Fin.succ_injective _ (hp'inj (by simp [hp', hij]))
  have hperm : ∀ z : Fin (m + 1 + 1) → ℂ, mkDeriv (p' ∘ σ) z = mkDeriv p' (z ∘ σ.symm) :=
    fun z => by
      conv_lhs => rw [show z = (z ∘ σ.symm) ∘ σ from funext fun k => by simp]
      exact mkDeriv_comp_perm σ p' _
  obtain ⟨⟨a, τ⟩, haτ⟩ : ∃ u, splitDeriv (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) (SymmetricProductSpace.mk ρ, b) u =
        mkDeriv p' (v ∘ σ.symm) :=
    ⟨_, (splitDeriv_inverse _ _ _ hf hf' hxb).2 _⟩
  rw [hperm, hperm, ← haτ, ← hxp] at hw
  erw [splitPath_apply _ _ _ hf hf' s hxb a τ] at hw
  obtain ⟨a₀, rfl⟩ := (bijective_mkDeriv hρinj).2 a
  obtain ⟨a₁, ha₁⟩ := (bijective_mkDeriv hρinj).2 (Scaling.scaleToI (torusFunction c χ b)
    (Scaling.modelMap (J s (SymmetricProductSpace.mk ρ))) (mkDeriv ρ a₀))
  rw [← ha₁, ← mkDeriv_cons _ _ _ hf hf' hxb a₁ (Complex.I * τ)] at hw
  rw [← mkDeriv_cons _ _ _ hf hf' hxb a₀ τ] at haτ
  have hv0 := (bijective_mkDeriv hp'inj).1 haτ
  have hw0 := (bijective_mkDeriv hp'inj).1 hw
  have hzero : ∑ k, T ((p' ∘ σ) k) (v k) (w k) = 0 := by
    refine (Equiv.sum_comp σ.symm _).symm.trans (Finset.sum_eq_zero fun k _ => ?_)
    show T (p' (σ (σ.symm k))) ((v ∘ σ.symm) k) ((w ∘ σ.symm) k) = 0
    rw [σ.apply_symm_apply, ← hv0, ← hw0]
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hTI (mdifferentiableAt_pinchMap_of_mem _ (torusBand_subset_target hb)) τ
    · exact hT0 (oldPiece_source_subset c (hρk j)) (fun hj => absurd hj (hin j)) _ _
  rw [hzero, norm_zero, zero_pow two_ne_zero]
  exact mul_nonneg (by positivity) harea

end IsNeckZone

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
