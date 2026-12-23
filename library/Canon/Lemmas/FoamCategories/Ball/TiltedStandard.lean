/-
The tilted cylinder is the standard morphism of the track of the turned link.
-/
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.TiltedCylinder

/-!
# The tilted cylinder in standard coordinates

In the radial coordinates and the stereographic projection the tilted cylinder is the link
cobordism swept out by the turned link, with its orientation.

## Main results

* `FoamCat.BallCobordism.isStandard_tilted`: it is the track placed in the shell.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

namespace BallCobordism

open UnitBall PlaneTurn

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- Turning each level back, as a homeomorphism of `ℝ³ × ℝ`. -/
def unturn : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun q := (turn (m := 0) (-angle q.2) q.1, q.2)
  invFun q := (turn (m := 0) (angle q.2) q.1, q.2)
  left_inv _ := Prod.ext (turn_turn_neg _ _) rfl
  right_inv _ := Prod.ext (turn_neg_turn _ _) rfl
  continuous_toFun := ((contDiff_turn (m := 0)).continuous.comp
    (((contDiff_angle.continuous.comp continuous_snd).neg).prodMk continuous_fst)).prodMk
      continuous_snd
  continuous_invFun := ((contDiff_turn (m := 0)).continuous.comp
    ((contDiff_angle.continuous.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd

/-- It is smooth. -/
theorem contDiff_unturn : ContDiff ℝ ∞ unturn := by
  have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ((-angle q.2, q.1) : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (contDiff_angle.comp contDiff_snd).neg.prodMk contDiff_fst
  exact ((contDiff_turn (m := 0)).comp h).prodMk contDiff_snd

/-- Turned back, the track is the product cobordism. -/
theorem isPositiveChart_unturn {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : Knot.IsPositiveChart (track K).carrier (track K).coframe V φ) :
    Knot.IsPositiveChart (Knot.LinkCobordism.cylinder (family K 0)).carrier
      (Knot.LinkCobordism.cylinder (family K 0)).coframe V (unturn ∘ φ) := by
  have hs : unturn '' (track K).carrier = (Knot.LinkCobordism.cylinder (family K 0)).carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hy, e⟩
      obtain ⟨i, s, hs⟩ := (mem_family_iff K u y).1 hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact mem_iUnion.2 ⟨i, s, by
        rw [family_apply, angle_of_le (t := 0) (by norm_num), turn_zero]; exact hs⟩
    · intro hx
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
      refine ⟨(family K t i s, t), mem_iUnion.2 ⟨i, s, rfl⟩, Prod.ext ?_ rfl⟩
      rw [family_apply, angle_of_le (t := 0) (by norm_num), turn_zero] at hs
      show turn (m := 0) (-angle t) (turn (m := 0) (angle t) (K i s)) = x
      rw [turn_neg_turn, hs]
  rw [← hs]
  refine hφ.comp_homeomorph unturn contDiff_unturn fun q hq => ?_
  obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
  have hm : (φ q).1 ∈ (family K (φ q).2).carrier :=
    (hU ▸ mem_image_of_mem φ hq : φ q ∈ (track K).carrier ∩ U).1
  obtain ⟨i, s, hm⟩ := mem_iUnion.1 hm
  generalize fderiv ℝ φ q (1, 0) = u, fderiv ℝ φ q (0, 1) = w,
    hφ.2.2.2.2 q hq = hpos at *
  have hd : ∃ c, ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, fderiv ℝ unturn (φ q) z =
      (turn (m := 0) (-angle (φ q).2) z.1 + z.2 • c, z.2) := by
    obtain ⟨x, t⟩ := φ q
    have h2 := ((contDiff_turn (m := 0)).differentiable (by simp) (-angle t, x)).hasFDerivAt
    have hf : HasFDerivAt (Prod.fst : EuclideanSpace ℝ (Fin 3) × ℝ → _)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) (x, t) := hasFDerivAt_fst
    have hs' : HasFDerivAt (Prod.snd : EuclideanSpace ℝ (Fin 3) × ℝ → _)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) (x, t) := hasFDerivAt_snd
    have hg := (contDiff_angle.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    have ha := HasFDerivAt.comp (g := angle) (x, t) hg hs'
    simp only [Function.comp_def] at ha
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((-angle p.2, p.1) : ℝ × EuclideanSpace ℝ (Fin 3))) _ (x, t) :=
      ha.neg.prodMk hf
    have h3 : HasFDerivAt (unturn : EuclideanSpace ℝ (Fin 3) × ℝ → _) _ (x, t) :=
      ((h2.comp (x, t) h1)).prodMk hasFDerivAt_snd
    have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => turn (m := 0) (-angle t) y) _ x :=
      h2.comp x ((hasFDerivAt_const (-angle t) x).prodMk (hasFDerivAt_id x))
    have h5 := h4.unique (turn (m := 0) (-angle t)).hasFDerivAt
    refine ⟨fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => turn (m := 0) q.1 q.2)
      (-angle t, x) (-deriv angle t, 0), fun z => ?_⟩
    rw [h3.fderiv, ← h5]
    refine Prod.ext ?_ rfl
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, zero_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply]
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  obtain ⟨c, hd⟩ := hd
  have hv : (Knot.LinkCobordism.cylinder (family K 0)).coframe (unturn (φ q)) =
      Knot.collarCoframe (deriv (K i) s) := by
    show Knot.collarCoframe ((family K 0).velocityAt (turn (m := 0) (-angle (φ q).2) (φ q).1)) = _
    rw [← hm, family_apply, turn_neg_turn, show K i s = family K 0 i s by
      rw [family_apply, angle_of_le (t := 0) (by norm_num), turn_zero],
      (family K 0).velocityAt_apply, deriv_family, angle_of_le (t := 0) (by norm_num), turn_zero]
  have hv' : (track K).coframe (φ q) =
      Knot.collarCoframe (turn (m := 0) (angle (φ q).2) (deriv (K i) s)) := by
    show Knot.collarCoframe ((family K (φ q).2).velocityAt (φ q).1) = _
    rw [← hm, (family K (φ q).2).velocityAt_apply, deriv_family]
  have hi : ∀ y, ⟪deriv (K i) s, turn (m := 0) (-angle (φ q).2) y⟫ =
      ⟪turn (m := 0) (angle (φ q).2) (deriv (K i) s), y⟫ := fun y => by
    rw [← inner_turn (m := 0) (angle (φ q).2), turn_turn_neg]
  rw [hv'] at hpos
  rw [hv, hd u, hd w]
  convert hpos using 1
  simp [Knot.wedge, Knot.collarCoframe, inner_add_right, inner_smul_right, hi]
  ring

/-- The tilted cylinder is the track of the turned link placed in the shell. -/
theorem isStandard_tilted : (tilted K).IsStandard retract retract (track K) := by
  refine ⟨isBallParametrization_pt, isBallParametrization_pt,
    (isStandard_radial (family K 0)).2.2.1, ?_,
    ⟨Knot.spherePole, ⟨Knot.contMDiff_stereoInv, Knot.stereoInv_injective,
      Knot.range_stereoInv_eq_compl_pole, Knot.preserves_stereoInv⟩, fun t ht => ?_⟩,
    (isStandard_radial (family K 0)).2.2.2.2.2.1, fun i s => ?_, fun x t ht => ?_, ?_⟩
  · rw [← funext radialCollar_half]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shell_props
    refine ⟨h1, h2, h3, h4, h5, h6, 1 / 5, by norm_num, fun p t ht => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · rw [radialCollar_mem_tilted_iff K p ht, angle_of_le hl.le, neg_zero,
        show turnSphere 0 p = p from Subtype.ext (turn_zero _)]
      exact (radialCollar_mem_annuli_iff _ p ht).symm.trans (radial_mem_iff (family K 0) p ht).1
    · rw [radialCollar_mem_tilted_iff K p ht, angle_of_ge (by linarith)]
      constructor
      · rintro ⟨i, s, e⟩
        refine mem_iUnion.2 ⟨i, s, ?_⟩
        have hp : p = Knot.stereoInv (family K 1 i s) := by
          rw [family_apply, angle_of_ge (t := 1) (by norm_num), ← turnSphere_stereoInv,
            show K i s = family K 0 i s by
              rw [family_apply, angle_of_le (t := 0) (by norm_num), turn_zero], e]
          exact Subtype.ext (turn_turn_neg _ _).symm
        rw [hp, radialCollar_one_stereoInv]
      · intro hz
        obtain ⟨i, s, e⟩ := mem_iUnion.1 hz
        have hp := congrArg Prod.fst (h2 ⟨mem_univ _, zero_le_one, le_rfl⟩
          ⟨mem_univ _, zero_le_one, le_rfl⟩ ((radialCollar_one_stereoInv (family K 1) i s).trans e))
        refine ⟨i, s, ?_⟩
        have hp' : Knot.stereoInv (family K 1 i s) = p := hp
        rw [← hp', turnSphere_stereoInv, family_apply, family_apply,
          angle_of_ge (t := 1) (by norm_num), turn_neg_turn, angle_of_le (t := 0) (by norm_num),
          turn_zero]
  · beta_reduce
    rw [← radialCollar_half, radialCollar_mem_tilted_iff K _ ht]
    rintro ⟨i, s, e⟩
    have h : turnSphere (-angle t) Knot.spherePole = Knot.spherePole := Subtype.ext (by
      ext j
      show turn (m := 1) (-angle t) (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) j = _
      rw [turn_apply]
      split_ifs with h0 h2 <;> subst_vars <;> simp [Knot.spherePole])
    exact (Knot.range_stereoInv_eq_compl_pole.le ⟨family K 0 i s, rfl⟩) (e.trans h)
  · beta_reduce
    rw [← radialCollar_half]
    exact radialCollar_one_stereoInv (family K 1) i s
  · beta_reduce
    rw [← radialCollar_half]
    exact (stereoInv_mem_tilted_iff K x ht).symm
  · intro V φ hφ v hv ht F
    set F₀ : ℝ × ℝ → Pt := fun w => retract (((1 + (unturn (φ w)).2) / 2) •
      (Knot.stereoInv (unturn (φ w)).1 : EuclideanSpace ℝ (Fin 4)))
    refine ⟨_, mem_annuliFrames_coordinates (family K 0) (isPositiveChart_unturn K hφ) hv ht, ?_⟩
    set O : Set (ℝ × ℝ) := {w | w ∈ V ∧ (φ w).2 ∈ Ioo (0 : ℝ) 1}
    have hO : IsOpen O :=
      (continuous_snd.comp_continuousOn hφ.2.1.continuousOn).isOpen_inter_preimage hφ.1 isOpen_Ioo
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v := by
      have h1 : ContDiffOn ℝ ∞ (fun w => unturn (φ w)) O :=
        contDiff_unturn.comp_contDiffOn (hφ.2.1.mono fun w hw => hw.1)
      have h2 : ContDiffOn ℝ ∞ (fun w => ((1 + (unturn (φ w)).2) / 2) •
          (Knot.stereoInv (unturn (φ w)).1 : EuclideanSpace ℝ (Fin 4))) O :=
        ((contDiffOn_const.add (contDiff_snd.comp_contDiffOn h1)).div_const 2).smul
          (Knot.contDiff_coe_stereoInv.comp_contDiffOn (contDiff_fst.comp_contDiffOn h1))
      have h3 : MapsTo (fun w => ((1 + (unturn (φ w)).2) / 2) •
          (Knot.stereoInv (unturn (φ w)).1 : EuclideanSpace ℝ (Fin 4))) O (closedBall 0 1) := by
        rintro w ⟨-, hw⟩
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
          show (unturn (φ w)).2 = (φ w).2 from rfl, abs_of_pos (by linarith [hw.1])]
        linarith [hw.2]
      exact ((contMDiffOn_retract.comp h2.contMDiffOn h3) v ⟨hv, ht⟩ |>.contMDiffAt
        (hO.mem_nhds ⟨hv, ht⟩)).mdifferentiableAt (by simp)
    have hF : tilt ∘ F₀ =ᶠ[𝓝 v] F := by
      filter_upwards [hO.mem_nhds ⟨hv, ht⟩] with w hw
      have hI : (φ w).2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hw.2
      show tilt (retract _) = retract _
      rw [← radialCollar_half (_, _), ← radialCollar_half (_, _)]
      show tilt (radialCollar _ _ (Knot.stereoInv (turn (m := 0) (-angle (φ w).2) (φ w).1),
        (φ w).2)) = _
      rw [tilt_radialCollar _ hI, turnSphere_stereoInv]
      show radialCollar _ _ (Knot.stereoInv (turn (m := 0) _ (turn (m := 0) _ (φ w).1)), _) = _
      rw [turn_turn_neg]
    have key : ∀ z : ℝ × ℝ, tangentMap (𝓡∂ 4) (𝓡∂ 4) tilt
        ⟨F₀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v z⟩ = ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v z⟩ :=
      fun z => by
        rw [hF.mfderiv_eq.symm, mfderiv_comp v ((tilt.mdifferentiable (by simp)) _) hd,
          show F v = tilt (F₀ v) from hF.self_of_nhds.symm]
        rfl
    exact Prod.ext (key (0, 1)) (key (1, 0))

end BallCobordism

end FoamCat

end
