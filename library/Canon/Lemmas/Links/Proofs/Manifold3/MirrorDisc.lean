import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Model
import Canon.Lemmas.Links.Proofs.Manifold3.MirrorSurface
import Canon.Lemmas.Manifold3.SliceComponents

/-!
# A mirror surface that is not a dual surface

The two sides of a mirror surface, `LowDimensionalTopology.Chambers.MirrorSurface`, may have the same label.
So the meridian disc of a solid torus is a mirror surface for the trivial action on an edge. It is
not dual to this action in the sense of `Published.Manifold3.IsDualSurface`, because it does not
separate the solid torus.

## Main results

* `Published.Links.MirrorSurface.exists_not_isDualSurface`: the example.
-/

open Set Complex
open scoped Manifold Real
open Canon (IsSmoothTwoSidedSurface)
open Path.Homotopic.Quotient renaming mk → qmk
open LowDimensionalTopology.Chambers
open BorderedFloer.SolidModel
open Published.Manifold3

noncomputable section

namespace Published.Links.MirrorSurface

/-- The meridian disc of the solid torus. -/
def meridianDisc : Set BorderedFloer.SolidModel := {y | (coe y).2 = 1}

/-- The point of the meridian disc with a given first coordinate. -/
theorem coe_point_one (w : Metric.closedBall (0 : ℂ) 1) : coe (point (w.1, 1)) = (w.1, 1) :=
  coe_point ⟨mem_closedBall_zero_iff.1 w.2, norm_one⟩

/-- The meridian disc is a disc. -/
def meridianDiscHomeomorph : meridianDisc ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun y := ⟨(coe y.1).1, mem_closedBall_zero_iff.2 (norm_fst y.1)⟩
  invFun w := ⟨point (w.1, 1), congrArg Prod.snd (coe_point_one w)⟩
  left_inv y := Subtype.ext <| by
    have h : (coe y.1).2 = 1 := y.2
    show point ((coe y.1).1, 1) = y.1
    rw [← h]
    exact point_coe y.1
  right_inv w := Subtype.ext (congrArg Prod.fst (coe_point_one w))
  continuous_toFun := Continuous.subtype_mk
    (continuous_fst.comp (continuous_coe.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuousOn_univ.1
    (continuousOn_point (by fun_prop) fun w _ =>
      ⟨mem_closedBall_zero_iff.1 w.2, norm_one⟩)) _

/-- The meridian disc is a smooth surface. -/
theorem isSmoothTwoSidedSurface_meridianDisc : IsSmoothTwoSidedSurface meridianDisc := by
  have hc2 : Continuous fun y : BorderedFloer.SolidModel => (coe y).2 :=
    continuous_snd.comp continuous_coe
  refine ⟨isClosed_eq hc2 continuous_const, {y | 0 < (coe y).2.re}, fun y => (coe y).2.im,
    isOpen_lt continuous_const (continuous_re.comp hc2), fun y _ => ?_, ?_, fun y hy => ?_⟩
  · exact ((imCLM.contDiff.comp contDiff_snd).contMDiff.contMDiffAt.comp y
      (hasMFDerivAt_coe y).2).contMDiffWithinAt
  · ext y
    have h := norm_snd y
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply] at h
    simp only [meridianDisc, mem_ofPred_eq, Complex.ext_iff, one_re, one_im]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 ▸ zero_lt_one, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, h2⟩
  · refine ⟨EuclideanSpace.single 2 1, fun _ => by simp, ?_⟩
    have h1 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (coe y).2.im) y
        ((imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp
          (fderiv ℝ (param (centre y)) (coord (centre y) (coe y)))) :=
      (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.hasMFDerivAt.comp y
        (hasMFDerivAt_coe y).1
    rw [h1.mfderiv]
    have h2 : (param (centre y) (coord (centre y) (coe y))).2 = 1 :=
      (congrArg Prod.snd (coord_spec y.2 (mem_dom_centre y)).2.2).trans hy
    show (fderiv ℝ (param (centre y)) (coord (centre y) (coe y))
      (EuclideanSpace.single 2 1)).2.im ≠ 0
    rw [fderiv_param]
    show (((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 2 : ℝ) : ℂ) * I *
      (param (centre y) (coord (centre y) (coe y))).2).im ≠ 0
    rw [h2]
    simp

/-- The meridian disc is simply connected. -/
theorem simplyConnectedSpace_meridianDisc : SimplyConnectedSpace meridianDisc :=
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have := meridianDiscHomeomorph.contractibleSpace
  inferInstance

/-- Two points off the meridian disc are joined by a path that avoids it. -/
theorem isPathConnected_compl_meridianDisc : IsPathConnected meridianDiscᶜ := by
  have hn : ∀ p ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-π) π,
      ‖p.1‖ ≤ 1 ∧ ‖-exp ((p.2 : ℂ) * I)‖ = 1 := fun p hp =>
    ⟨mem_closedBall_zero_iff.1 hp.1, by rw [norm_neg, norm_exp_ofReal_mul_I]⟩
  have h : (fun p : ℂ × ℝ => point (p.1, -exp ((p.2 : ℂ) * I))) ''
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Ioo (-π) π) = meridianDiscᶜ := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩ h
      have h1 : -exp ((p.2 : ℂ) * I) = 1 := (congrArg Prod.snd (coe_point (hn p hp))).symm.trans h
      have h2 := (polar_mem_slitPlane one_pos (abs_lt.2 hp.2)).1
      rw [ofReal_one, one_mul, neg_eq_iff_eq_neg.1 h1] at h2
      norm_num [mem_slitPlane_iff] at h2
    · intro hy
      have hv := norm_snd y
      have h1 : -(coe y).2 ∈ slitPlane := by
        by_contra hc
        rw [mem_slitPlane_iff, not_or, not_lt, not_not, neg_re, neg_im, neg_eq_zero] at hc
        refine hy (Complex.ext ?_ hc.2)
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply, hc.2] at hv
        show (coe y).2.re = 1
        nlinarith
      refine ⟨((coe y).1, (-(coe y).2).arg), ⟨mem_closedBall_zero_iff.2 (norm_fst y),
        neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne (mem_slitPlane_iff_arg.1 h1).1⟩, ?_⟩
      have h2 := norm_mul_exp_arg_mul_I (-(coe y).2)
      rw [norm_neg, hv, ofReal_one, one_mul] at h2
      show point ((coe y).1, -exp (((-(coe y).2).arg : ℂ) * I)) = y
      rw [h2, neg_neg]
      exact point_coe y
  rw [← h]
  exact (((convex_closedBall (0 : ℂ) 1).prod (convex_Ioo (-π) π)).isPathConnected
    ⟨(0, 0), by simp [Real.pi_pos]⟩).image' (continuousOn_point (by fun_prop) hn)

variable (x₀ : BorderedFloer.SolidModel)

/-- **A mirror surface that is not a dual surface.** In the solid torus, with an edge on which the
fundamental group acts trivially, some `LowDimensionalTopology.Chambers.MirrorSurface` is not dual to the
action in the sense of `Published.Manifold3.IsDualSurface`. -/
theorem exists_not_isDualSurface :
    ∃ (_ : MulAction (FundamentalGroup BorderedFloer.SolidModel x₀) Bool)
      (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup BorderedFloer.SolidModel x₀)
        (⊤ : SimpleGraph Bool)) (X : MirrorSurface ⊤ (allVertices x₀ Bool)),
      ¬ IsDualSurface ⊤ (actionHom hT) X.surface := by
  have := simplyConnectedSpace_meridianDisc
  let _ : MulAction (FundamentalGroup BorderedFloer.SolidModel x₀) Bool :=
    { smul := fun _ v => v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine ⟨inferInstance, fun _ _ _ h => h, {
    surface := meridianDisc
    isSurface := isSmoothTwoSidedSurface_meridianDisc
    isPi1Injective := fun x => Function.injective_of_subsingleton _
    noSphere := fun x hx => ?_
    label := ⟨fun _ _ _ => true, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    edge := ⟨fun _ _ _ => (true, false), fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    edge_adj := fun _ _ _ => by simp
    near := fun _ _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ _ => .inl rfl⟩
    label_mem := fun _ _ _ _ => mem_univ _
    edge_mem := fun _ _ _ _ => ⟨mem_univ _, mem_univ _⟩ }, fun h => ?_⟩
  · have h1 : IsPreconnected meridianDisc :=
      isPreconnected_iff_preconnectedSpace.2 inferInstance
    rw [h1.connectedComponentIn hx]
    exact not_nonempty_iff.1
      (Manifold3.not_nonempty_closedBall_homeomorph_sphere meridianDiscHomeomorph)
  · obtain ⟨hM, -, -, f, hf⟩ := isDualSurface_iff_exists_isDualLabelling.1 h
    let L := labelOfCover hM hf
    -- the labels off the disc are all the same
    have hconst : ∀ (x y : BorderedFloer.SolidModel) (hx : x ∈ meridianDiscᶜ)
        (hy : y ∈ meridianDiscᶜ) p q, L.toFun x hx p = L.toFun y hy q := fun x y hx hy p q => by
      obtain ⟨η, hη⟩ := isPathConnected_compl_meridianDisc.joinedIn x hx y hy
      obtain ⟨k, rfl⟩ := Canon.exists_loop_trans_eq (p.trans (qmk η)) q
      rw [L.map_loop]
      exact (L.map_path x y hx hy p η hη).symm
    have := hM.pathConnectedSpace
    have hx : point (0, 1) ∈ meridianDisc := congrArg Prod.snd (coe_point_one ⟨0, by simp⟩)
    obtain ⟨e, he, -, hfr⟩ := hf.exists_edge
      ⟨point (0, 1), qmk (PathConnectedSpace.somePath x₀ (point (0, 1)))⟩ hx
    induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨⟨x, p⟩, hx, rfl⟩ := (hfr v (Sym2.mem_mk_left v w)).exists
      obtain ⟨⟨y, q⟩, hy, rfl⟩ := (hfr w (Sym2.mem_mk_right _ w)).exists
      exact he (hconst x y hx hy p q)

end Published.Links.MirrorSurface

end
