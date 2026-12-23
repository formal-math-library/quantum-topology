/-
The action of the skein algebra of the torus next to the core of a tube, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.Links2.Proofs.Skein.TorusOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.CollarActionLevel
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShadow

/-!
# The skein algebra of the torus next to the core of a tube

For an orientation-preserving embedding `τ` of the open solid torus `S¹ × ℂ` in an oriented
three-manifold, the skein algebra of the torus acts on the skein module of the complement of the
core: a skein of the torus is put next to the core.  The punctured tube is a collar of an end of
that complement, and the action is the one of this collar.

## Main results

* `Published2.Links.Skein.isCollarOfEnd_coreCollar`: the punctured tube is a collar of an end.
* `Published2.Links.Skein.skeinModuleEquiv_coreUnion`: the two actions agree over every ring.
* `Published2.Links.Skein.skeinModuleEquiv_coreAlgHom`: the algebra homomorphism
  `Canon.Skein.coreAlgHom` is the action `Skein.collarAction` of this collar.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.Skein

open Canon.SolidTorus (coreComplement coreShift coreMove coreUnion isRadialProfile_id
  isRadialProfile_tubeProfile)
open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : Canon.IsOrientationPreserving Canon.SolidTorus.orientation o τ)

/-- The punctured tube around the core, as a collar of the end of the complement of the core:
the point `((z, w), t)` goes to the point of the tube at the distance `exp (-t / 2)` from the core
point `z` in the direction `w`. -/
def coreCollar (p : (Circle × Circle) × ℝ) : coreComplement τ :=
  coreShift hτ hi isRadialProfile_id (toThickening p)

variable (o τ) in
/-- The official orientation of the complement of the core. -/
abbrev coreOrientation : Manifold.Orientation I (coreComplement τ) :=
  Manifold.Orientation.ofOther (o.restrict (coreComplement τ))

/-- The official orientation of the torus. -/
abbrev torusOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  Manifold.Orientation.ofOther Canon.Skein.Torus.orientation

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The collar is smooth. -/
theorem contMDiff_coreCollar :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (coreCollar hτ hi) :=
  (Canon.SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).comp contMDiff_toThickening

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The collar is injective. -/
theorem coreCollar_injective : Injective (coreCollar hτ hi) :=
  (Canon.SolidTorus.coreShift_injective hτ hi isRadialProfile_id).comp toThickening_injective

omit [I.Boundaryless] in
include ho in
/-- The collar preserves the orientation. -/
theorem preserves_coreCollar :
    (thickenedOrientation torusOrientation).Preserves (coreOrientation o τ) (coreCollar hτ hi) := by
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun p => ?_
  exact Canon.PreservesOrientationAt.comp (g := coreShift hτ hi isRadialProfile_id)
    (f := toThickening)
    (Canon.SolidTorus.isOrientationPreserving_coreShift hτ hi ho isRadialProfile_id _)
    (isOrientationPreserving_toThickening torusOrientation p)
    ((Canon.SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).mdifferentiableAt (by simp))
    (contMDiff_toThickening.mdifferentiableAt (by simp))

omit [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A shifted shell in the coordinates of the collar. -/
theorem radialShell_toThickening (ρ : ℝ → ℝ) (p : (Circle × Circle) × ℝ) :
    Canon.SolidTorus.radialShell τ ρ (toThickening p) =
      τ (p.1.1, ρ (Real.exp (-p.2 / 2)) • (p.1.2 : ℂ)) := by
  have hr : Canon.SolidTorus.shellRadius (unitHeight p.2) = Real.exp (-p.2 / 2) := by
    have h := congrArg (fun t => Real.exp (-t / 2)) (lineHeight_unitHeight p.2)
    rw [Canon.SolidTorus.shellRadius_eq_exp (unitHeight p.2).2, ← h]
    obtain ⟨h0, h1⟩ := (unitHeight p.2).2
    rw [lineHeight, Real.log_div h0.ne' (sub_pos.2 h1).ne', neg_sub]
  have hn : ‖(Canon.SolidTorus.shell (toThickening p)).2‖ = Real.exp (-p.2 / 2) :=
    (Canon.SolidTorus.norm_shell_snd _).trans hr
  refine congrArg τ (Prod.ext rfl ?_)
  show (ρ ‖(Canon.SolidTorus.shell (toThickening p)).2‖ /
    ‖(Canon.SolidTorus.shell (toThickening p)).2‖) •
      Canon.SolidTorus.shellRadius (unitHeight p.2) • (p.1.2 : ℂ) = _
  rw [hn, hr, smul_smul, div_mul_cancel₀ _ (Real.exp_pos _).ne']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The collar in coordinates. -/
theorem coreCollar_val (p : (Circle × Circle) × ℝ) :
    (coreCollar hτ hi p : M) = τ (p.1.1, Real.exp (-p.2 / 2) • (p.1.2 : ℂ)) :=
  radialShell_toThickening id p

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A point of the tube off the core is a point of the collar. -/
theorem exists_coreCollar_eq {z : Circle × ℂ} (hz : z.2 ≠ 0) :
    ∃ p, (coreCollar hτ hi p : M) = τ z ∧ ‖z.2‖ = Real.exp (-p.2 / 2) := by
  have h : Real.exp (-(-2 * Real.log ‖z.2‖) / 2) = ‖z.2‖ := by
    rw [show -(-2 * Real.log ‖z.2‖) / 2 = Real.log ‖z.2‖ by ring,
      Real.exp_log (norm_pos_iff.2 hz)]
  refine ⟨((z.1, Canon.LensGluing.phase z.2), -2 * Real.log ‖z.2‖), ?_, h.symm⟩
  rw [coreCollar_val, h, Complex.real_smul]
  exact congrArg τ (Prod.ext rfl ((mul_comm _ _).trans (Canon.LensGluing.phase_mul_norm z.2)))

omit [I.Boundaryless] in
include ho in
/-- The punctured tube is a collar of an end of the complement of the core. -/
theorem isCollarOfEnd_coreCollar :
    IsCollarOfEnd torusOrientation (coreOrientation o τ) (coreCollar hτ hi) := by
  refine ⟨fun p => ?_, coreCollar_injective hτ hi, preserves_coreCollar hτ hi ho, ?_⟩
  · obtain ⟨A, hA, -⟩ := preserves_coreCollar hτ hi ho p
    have hbij : Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I (coreCollar hτ hi) p) := by
      have : ⇑(mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I (coreCollar hτ hi) p) = ⇑A :=
        funext fun v => (hA v).symm
      rw [this]
      exact A.bijective
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (contMDiff_coreCollar hτ hi).contMDiffAt) hbij
  · have hK : IsClosed (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
    convert hK.preimage (continuous_subtype_val (p := (· ∈ coreComplement τ))) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨mem_univ _, ?_⟩, (coreCollar_val hτ hi p).symm⟩
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ p.2 := hp
      linarith
    · rintro ⟨z, ⟨-, hz⟩, hx⟩
      have h0 : z.2 ≠ 0 := fun h0 => (Canon.SolidTorus.mem_coreComplement hτ.continuous).1 x.2
        ⟨z.1, by rw [← hx, ← h0]⟩
      obtain ⟨p, hp, hn⟩ := exists_coreCollar_eq hτ hi h0
      refine ⟨p, ?_, Subtype.ext (hp.trans hx)⟩
      rw [mem_closedBall_zero_iff, hn, Real.exp_le_one_iff] at hz
      show 0 ≤ p.2
      linarith

/-- The profile of the tube in the heights of the collar. -/
theorem tubeProfile_exp (t : ℝ) :
    Canon.SolidTorus.tubeProfile (Real.exp (-t / 2)) = Real.exp (-halfUp t / 2) := by
  have h1 : 0 < 1 + 2 * Real.exp t := by positivity
  have h2 : Real.exp (-t / 2) ^ 2 * Real.exp t = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  have h3 : Real.exp (-t / 2) ^ 2 + 2 = Real.exp (-t / 2) ^ 2 * (1 + 2 * Real.exp t) := by
    linear_combination -2 * h2
  rw [Canon.SolidTorus.tubeProfile, h3, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le, div_mul_cancel_left₀ (Real.exp_pos _).ne', halfUp, neg_div,
    ← Real.log_sqrt h1.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 h1)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A thin shell around the core lies over the heights of the collar above a level. -/
theorem coreShift_toThickening {ε : ℝ} (hε : 0 < ε) (p : (Circle × Circle) × ℝ) :
    coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε) (toThickening p) =
      coreCollar hτ hi (p.1, halfUp p.2 + -2 * Real.log ε) := by
  refine Subtype.ext ?_
  rw [coreCollar_val]
  refine (radialShell_toThickening _ p).trans ?_
  rw [tubeProfile_exp, show -(halfUp p.2 + -2 * Real.log ε) / 2 = Real.log ε + -halfUp p.2 / 2 by
    ring, Real.exp_add, Real.exp_log hε]

omit [I.Boundaryless] [T2Space M] in
include ho in
/-- A manifold with a tube has dimension three. -/
theorem finrank_eq_three : Module.finrank ℝ E = 3 := by
  have h := (LinearEquiv.ofBijective
    (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (1, 0)).toLinearMap (ho (1, 0)).bijective).finrank_eq
  refine h.symm.trans ?_
  show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3
  simp

/-- The torus has dimension two. -/
theorem finrank_torus :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp

variable {R : Type*} [CommRing R] (A : Rˣ) [SecondCountableTopology M]

include ho in
/-- The two actions agree on the classes of links. -/
theorem skeinModuleEquiv_coreUnion_mk
    (K : Canon.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      ((Circle × Circle) × Canon.openUnitInterval))
    (L : Canon.FramedLink I (coreComplement τ)) :
    skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A
        (coreUnion hτ hi ho R A (Canon.SkeinAlgebra.mk Canon.Skein.Torus.orientation R A K)
          (Canon.SkeinModule.mk _ R A L)) =
      collarAction (isCollarOfEnd_coreCollar hτ hi ho) R A
        (skeinAlgebraEquiv R A torusOrientation finrank_torus
          (Canon.SkeinAlgebra.mk Canon.Skein.Torus.orientation R A K))
        (skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A
          (Canon.SkeinModule.mk _ R A L)) := by
  have hcol := isCollarOfEnd_coreCollar hτ hi ho
  -- a tube around the core off the link
  obtain ⟨T, hT'⟩ := Collar.exists_height_bound hcol.1.isOpenMap hcol.2.1 hcol.2.2.2
    L.isCompact_image
  obtain ⟨ε, hε, hεT⟩ := exists_between (Real.exp_pos (-T / 2))
  have hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' L.image := by
    rintro p hp ⟨x, hx, hxp⟩
    have h0 : p.2 ≠ 0 := fun h0 => (Canon.SolidTorus.mem_coreComplement hτ.continuous).1 x.2
      ⟨p.1, by rw [hxp, ← h0]⟩
    obtain ⟨q, hq, hn⟩ := exists_coreCollar_eq hτ hi h0
    have hq' : q.2 < T := hT' q (by rwa [Subtype.ext (hq.trans hxp.symm)])
    have h1 : Real.exp (-T / 2) < ‖p.2‖ := by
      rw [hn, Real.exp_lt_exp]
      linarith
    linarith
  -- the thin shell as an embedding of the thickened torus
  have hρ := isRadialProfile_tubeProfile.const_mul hε
  set j : (Circle × Circle) × ℝ → coreComplement τ := coreShift hτ hi hρ ∘ toThickening
  have hjs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j :=
    (Canon.SolidTorus.contMDiff_coreShift hτ hi hρ).comp contMDiff_toThickening
  have hji : Injective j :=
    (Canon.SolidTorus.coreShift_injective hτ hi hρ).comp toThickening_injective
  have hjo : Canon.IsOrientationPreserving (thickenedOrientation torusOrientation).toOther
      (coreOrientation o τ).toOther j := fun p =>
    Canon.PreservesOrientationAt.comp (g := coreShift hτ hi hρ) (f := toThickening)
      (Canon.SolidTorus.isOrientationPreserving_coreShift hτ hi ho hρ _)
      (isOrientationPreserving_toThickening torusOrientation p)
      ((Canon.SolidTorus.contMDiff_coreShift hτ hi hρ).mdifferentiableAt (by simp))
      (contMDiff_toThickening.mdifferentiableAt (by simp))
  set c := -2 * Real.log ε
  have hj : ∀ p, j p = coreCollar hτ hi (p.1, halfUp p.2 + c) := coreShift_toThickening hτ hi hε
  -- an open set that holds the link and misses the shell
  have hK : IsClosed (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ε)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  have hO : IsOpen (Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ε)) :
      Set (coreComplement τ))ᶜ := (hK.preimage continuous_subtype_val).isOpen_compl
  have hLO : L.image ⊆ (Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ε)) :
      Set (coreComplement τ))ᶜ := by
    rintro x hx ⟨z, ⟨-, hz⟩, hzx⟩
    exact hL z (mem_closedBall_zero_iff.1 hz) ⟨x, hx, hzx.symm⟩
  have hjO : Disjoint (range j) (Subtype.val ⁻¹' (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ε)) :
      Set (coreComplement τ))ᶜ := by
    refine disjoint_compl_right_iff_subset.2 ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨_, ⟨mem_univ _, ?_⟩, (radialShell_toThickening _ p).symm⟩
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hρ.pos (Real.exp_pos _))]
    exact mul_le_of_le_one_right hε.le (Canon.SolidTorus.tubeProfile_lt_one _).le
  have hLj : Disjoint L.image (range j) := (hjO.mono_right hLO).symm
  -- the value of the other part of the library as the union with the fixed link
  have h1 : coreUnion hτ hi ho R A (Canon.SkeinAlgebra.mk Canon.Skein.Torus.orientation R A K)
      (Canon.SkeinModule.mk _ R A L) =
      Canon.SkeinModule.unionMap R A hjs hji hjo L hLj (Canon.SkeinModule.mk _ R A
        (K.map contMDiff_fromThickening fromThickening_injective
          injective_mfderiv_fromThickening)) := by
    rw [Canon.SkeinModule.unionMap_mk]
    refine Canon.SolidTorus.coreUnion_mk hτ hi ho R A K hε (fun p hp => hL p hp.le) ?_
    rw [Canon.FramedLink.support_union, Canon.FramedLink.support_map,
      Canon.FramedLink.support_map, Canon.FramedLink.support_map, image_image]
    congr 1
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v (hjs.mdifferentiableAt (by simp))
      (contMDiff_fromThickening.mdifferentiableAt (by simp))]
    exact congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f v)
      (funext fun q => congrArg (coreShift hτ hi hρ) (toThickening_fromThickening q))
  -- one thickening of the fixed link
  set Ψ := skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A
  set Φ := skeinModuleEquiv (thickenedOrientation torusOrientation)
    (finrank_thickening finrank_torus) R A
  have hΦ := skeinModuleEquiv_mk (thickenedOrientation torusOrientation)
    (finrank_thickening finrank_torus) R A
  obtain ⟨U, hU, hΨ⟩ := exists_unionRight_eq_of_hom Φ.toLinearMap hΦ Ψ.toLinearMap
    (skeinModuleEquiv_mk (coreOrientation o τ) (finrank_eq_three ho) R A) hjs hji hjo L hLj hO hLO
    hjO
  have hjo' : (thickenedOrientation torusOrientation).Preserves (coreOrientation o τ) j :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hjo
  have hLU : Ψ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk (coreOrientation o τ) R A U := by
    have h := hΨ (Canon.SkeinModule.mk _ R A ((Canon.FramedLink.emptyLink
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((Circle × Circle) × Canon.openUnitInterval)).map
        contMDiff_fromThickening fromThickening_injective injective_mfderiv_fromThickening))
    rw [Canon.SkeinModule.unionMap_mk, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      hΦ _ ∅ thickeningClass_emptyLink,
      SkeinModule.unionRight_mk_of_coe_eq (K := U) hjs hji hjo' hU (by simp)] at h
    refine Eq.trans (congrArg Ψ ?_) h
    refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq ?_)
    rw [Canon.FramedLink.support_union, Canon.FramedLink.support_map, Canon.FramedLink.support_map]
    simp [Canon.FramedLink.support, Canon.FramedLink.emptyLink]
  -- the two unions differ by a change of the heights
  obtain ⟨V, hV⟩ := Quotient.exists_rep (thickeningClass K)
  have hlow : Disjoint (coreCollar hτ hi '' {p | p.2 ∈ Ioi c}) (U : Set (coreComplement τ)) := by
    refine hU.mono_left ?_
    rintro _ ⟨⟨q, u⟩, hu, rfl⟩
    have hu : 0 < u - c := sub_pos.2 hu
    have h2 : 0 < Real.exp (u - c) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hu)
    refine ⟨(q, Real.log ((Real.exp (u - c) - 1) / 2)), ?_⟩
    rw [hj]
    refine congrArg (fun t => coreCollar hτ hi (q, t)) ?_
    show Real.log (1 + 2 * Real.exp (Real.log ((Real.exp (u - c) - 1) / 2))) + c = u
    rw [Real.exp_log (half_pos h2), mul_div_cancel₀ _ two_ne_zero, add_sub_cancel, Real.log_exp,
      sub_add_cancel]
  obtain ⟨W, hW, hact⟩ := hcol.exists_collarAction_mk_level R A (le_max_left 1 (c + 1)) V
    (L₂ := U) (hlow.mono_left (image_mono fun p hp =>
      (lt_add_one c).trans_le ((le_max_right _ _).trans hp)))
  have h2 : skeinAlgebraEquiv R A torusOrientation finrank_torus
      (Canon.SkeinAlgebra.mk Canon.Skein.Torus.orientation R A K) = SkeinModule.mk _ R A V :=
    skeinAlgebraEquiv_mk R A torusOrientation finrank_torus K V hV.symm
  rw [h1]
  refine (hΨ _).trans ?_
  rw [LinearEquiv.coe_coe, hΦ _ V hV.symm, SkeinModule.unionRight_mk hjs hji hjo' hU, hLU, h2, hact]
  refine Collar.mk_eq_of_level_family R A hcol.1.contMDiff hcol.2.1 hcol.2.2.1
    (h₀ := fun t => halfUp t + c) (h₁ := fun t => Collar.lift t + max 1 (c + 1))
    (contDiff_halfUp.add contDiff_const) (Collar.contDiff_lift_add _) (fun t => ?_)
    (Collar.deriv_lift_add_pos _) (S := Ioi c) (fun u t => ?_) hlow V ?_ hW
  · rw [deriv_add_const]
    exact deriv_halfUp_pos t
  · have h3 := Height.lt_mix (h₀ := fun t => halfUp t + c)
      (h₁ := fun t => Collar.lift t + max 1 (c + 1)) (t := t) (a := c)
      (lt_add_of_pos_left _ (halfUp_pos t)) (b := c) ?_ u
    · show c < _
      linarith
    · have := Collar.one_lt_lift t
      have := le_max_right 1 (c + 1)
      linarith
  · rw [FramedLink.coe_map_union hjs hji hjo' V hU]
    exact congrArg (· ∪ _) (image_congr fun p _ => hj p)

include ho in
/-- **Skeins of the torus next to the core.**  The bilinear map `Canon.SolidTorus.coreUnion` is the
official action of the skein algebra of the torus along the punctured tube. -/
theorem skeinModuleEquiv_coreUnion
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A)
    (m : Canon.SkeinModule (o.restrict (coreComplement τ)) R A) :
    skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A
        (coreUnion hτ hi ho R A x m) =
      collarAction (isCollarOfEnd_coreCollar hτ hi ho) R A
        (skeinAlgebraEquiv R A torusOrientation finrank_torus x)
        (skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A m) := by
  let Ψ : Canon.SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R]
      SkeinModule (coreOrientation o τ) R A :=
    (skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) R A).toLinearMap
  let Φ : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A →ₗ[R]
      SkeinAlgebra torusOrientation R A :=
    (skeinAlgebraEquiv R A torusOrientation finrank_torus).toLinearMap
  suffices h : (coreUnion hτ hi ho R A).compr₂ Ψ =
      ((collarAction (isCollarOfEnd_coreCollar hτ hi ho) R A).toLinearMap.comp Φ).compl₂ Ψ from
    LinearMap.congr_fun (LinearMap.congr_fun h x) m
  exact Canon.SkeinModule.hom_ext
    (o := Canon.Skein.thickeningOrientation Canon.Skein.Torus.orientation) fun K =>
      Canon.SkeinModule.hom_ext fun L => skeinModuleEquiv_coreUnion_mk hτ hi ho A K L

/-- **The action of the skein algebra of the torus next to the core.**  For every tube `τ` in an
oriented three-manifold with a countable base, the algebra homomorphism `Canon.Skein.coreAlgHom`
and the official action `Skein.collarAction` of the punctured tube agree on all skeins. -/
theorem skeinModuleEquiv_coreAlgHom {A : ℂˣ}
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation ℂ A)
    (m : Canon.SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) ℂ A
        (Canon.Skein.coreAlgHom hτ hi ho x m) =
      collarAction (isCollarOfEnd_coreCollar hτ hi ho) ℂ A
        (skeinAlgebraEquiv ℂ A torusOrientation finrank_torus x)
        (skeinModuleEquiv (coreOrientation o τ) (finrank_eq_three ho) ℂ A m) :=
  skeinModuleEquiv_coreUnion hτ hi ho A x m

end Published2.Links.Skein
