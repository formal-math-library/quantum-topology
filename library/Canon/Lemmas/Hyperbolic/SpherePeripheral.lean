/-
The punctured discs that are closed in the sphere with three punctures.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FareySet.CuspSymmetry
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Hyperbolic.SphereCusp
import Canon.Lemmas.Surface.PuncturedDisc
import Mathlib.NumberTheory.Modular

/-!
# Punctured discs closed in the sphere with three punctures

A closed embedding of the punctured closed disc in the sphere with three punctures reaches into a
cusp: its image is not compact, while the sphere without small neighbourhoods of the cusps is.
Such a neighbourhood misses the image of the boundary circle and is connected, so, by invariance of
domain, it lies in the image of the disc, which therefore carries the parabolic loop around that
cusp.  As the subgroup carried by the disc is commutative, it is the stabiliser of the cusp.

* `Hyperbolic.Pleated.exists_height_bound`: over a compact set of the sphere the heights in all
  cusp coordinates are bounded.
* `Hyperbolic.Pleated.exists_cusp_subset_range`: the image of a closed embedding of the punctured
  closed disc contains a neighbourhood of a cusp.
* `Hyperbolic.Pleated.exists_cuspStabiliser_of_closedDisc`: a commutative subgroup carried by such
  a disc consists of the classes whose holonomy fixes one cusp.
-/

noncomputable section

namespace Hyperbolic

namespace Pleated

open Matrix UpperHalfPlane Surface Topology FundamentalGroup Set

open scoped MatrixGroups Real Modular

open FareySet.Modular (sanov mem_sanov translation translation_mem mem_sanov_or_neg_mem_sanov)

/-- The punctured closed unit disc of the complex plane. -/
abbrev PuncturedClosedDisc : Type := ↥(Metric.closedBall (0 : ℂ) 1 \ {0})

/-- The image of the punctured open disc under an embedding in the sphere with three punctures is
open. -/
theorem isOpen_image_openDisc {f : PuncturedClosedDisc → IdealRealization sphereSide}
    (hf : IsEmbedding f) : IsOpen (f '' {w | ‖(w : ℂ)‖ < 1}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w₀, hw₀, rfl⟩
  obtain ⟨x, hx⟩ := isQuotientMap_sphereProj.surjective (f w₀)
  obtain ⟨e, hxe, he⟩ := isCoveringMap_sphereProj.isLocalHomeomorph x
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.open_target.preimage hf.continuous)
  classical
  let F : ℂ → ℂ := fun u =>
    if h : u ∈ Metric.closedBall (0 : ℂ) 1 \ {0} then ((e.symm (f ⟨u, h⟩) : ℍ) : ℂ) else 0
  let U : Set ℂ := O ∩ (Metric.ball 0 1 \ {0})
  have hmem : ∀ u ∈ U, ∃ h : u ∈ Metric.closedBall (0 : ℂ) 1 \ {0}, f ⟨u, h⟩ ∈ e.target :=
    fun u hu => by
      refine ⟨⟨Metric.ball_subset_closedBall hu.2.1, hu.2.2⟩, ?_⟩
      exact (Set.ext_iff.1 hOe ⟨u, _⟩).1 hu.1
  have hU : IsOpen U := hO.inter (Metric.isOpen_ball.sdiff isClosed_singleton)
  have hFeq : ∀ (u : ℂ) (h : u ∈ Metric.closedBall (0 : ℂ) 1 \ {0}),
      F u = ((e.symm (f ⟨u, h⟩) : ℍ) : ℂ) := fun u h => dif_pos h
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun u : U =>
        ((e.symm (f ⟨u, (hmem u u.2).1⟩) : ℍ) : ℂ) :=
      UpperHalfPlane.continuous_coe.comp (e.continuousOn_symm.comp_continuous
        (hf.continuous.comp (continuous_subtype_val.subtype_mk _)) fun u => (hmem u u.2).2)
    exact h1.congr fun u => (hFeq u _).symm
  have hFi : InjOn F U := fun u hu u' hu' h => by
    obtain ⟨h1, h1'⟩ := hmem u hu
    obtain ⟨h2, h2'⟩ := hmem u' hu'
    rw [hFeq u h1, hFeq u' h2] at h
    have h3 := e.symm.injOn h1' h2' (UpperHalfPlane.ext h)
    exact congrArg Subtype.val (hf.injective h3)
  have hopen : IsOpen (F '' U) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hFc hFi
  refine Filter.mem_of_superset
    ((isCoveringMap_sphereProj.isOpenMap _ (hopen.preimage UpperHalfPlane.continuous_coe)).mem_nhds
      (?_ : f w₀ ∈ sphereProj '' ((fun z : ℍ => (z : ℂ)) ⁻¹' (F '' U)))) ?_
  · have hex : e x = f w₀ := by rw [← hx, he]
    have hw : (w₀ : ℂ) ∈ U := by
      refine ⟨(Set.ext_iff.1 hOe w₀).2 ?_, mem_ball_zero_iff.2 hw₀, w₀.2.2⟩
      show f w₀ ∈ e.target
      rw [← hex]
      exact e.map_source hxe
    refine ⟨e.symm (f w₀), ⟨w₀, hw, hFeq _ w₀.2⟩, ?_⟩
    rw [he, e.right_inv (by rw [← hex]; exact e.map_source hxe)]
  · rintro _ ⟨z, ⟨u, hu, huz⟩, rfl⟩
    obtain ⟨h1, h1'⟩ := hmem u hu
    rw [hFeq u h1] at huz
    refine ⟨⟨u, h1⟩, mem_ball_zero_iff.1 hu.2.1, ?_⟩
    rw [← UpperHalfPlane.ext huz, he, e.right_inv h1']

/-- The heights of the translates of a point by the modular group are bounded by its height and
the inverse of its height. -/
theorem im_smul_le (g : SL(2, ℤ)) (z : ℍ) : (g • z).im ≤ max z.im z.im⁻¹ := by
  have hpos := denom_pos g z
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ^ 2 = 1 := by
      have h := det_entries g
      rw [hc, mul_zero, sub_zero] at h
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm (g 0 0) (g 1 1) ▸ h) with h' | h' <;>
        simp [h']
    have hd' : (g 1 1 : ℝ) ^ 2 = 1 := by exact_mod_cast hd
    refine le_max_of_le_left ?_
    rw [im_smul, hc]
    simp [hd']
  · refine le_max_of_le_right ?_
    have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ g 1 0 ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (g 1 0)]
      exact_mod_cast h1
    rw [im_smul, div_le_iff₀ hpos]
    have h2 := z.im_pos
    field_simp
    nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + g 1 1),
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg z.im)]

/-- Over a compact subset of the sphere with three punctures the heights in all cusp coordinates
are bounded. -/
theorem exists_height_bound {K : Set (IdealRealization sphereSide)} (hK : IsCompact K) :
    ∃ N : ℝ, ∀ z : ℍ, sphereProj z ∈ K → ∀ g : SL(2, ℤ), (g • z).im ≤ N := by
  choose x hx using fun s => isQuotientMap_sphereProj.surjective s
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun s => sphereProj '' Metric.ball (x s) 1)
    (fun s => isCoveringMap_sphereProj.isOpenMap _ Metric.isOpen_ball) fun s _ =>
      mem_iUnion.2 ⟨s, x s, Metric.mem_ball_self one_pos, hx s⟩
  let L : Set ℍ := ⋃ s ∈ t, Metric.closedBall (x s) 1
  have hL : IsCompact L := t.isCompact_biUnion fun s _ => isCompact_closedBall _ _
  obtain ⟨N, hN⟩ := hL.bddAbove_image (f := fun z : ℍ => max z.im z.im⁻¹)
    ((continuous_im.max (continuous_im.inv₀ fun z => z.im_pos.ne')).continuousOn)
  refine ⟨N, fun z hz g => ?_⟩
  obtain ⟨s, hs, y, hy, hyz⟩ := mem_iUnion₂.1 (ht hz)
  obtain ⟨δ, rfl⟩ := sphereProj_eq_iff.1 hyz.symm
  have h := im_smul_le (g * δ) y
  rw [mul_smul] at h
  exact h.trans (hN ⟨y, mem_iUnion₂.2 ⟨s, hs, Metric.ball_subset_closedBall hy⟩, rfl⟩)

/-- The level two group has finite index in the modular group. -/
theorem finiteIndex_sanov : sanov.FiniteIndex := by
  refine Subgroup.finiteIndex_of_le (H := CongruenceSubgroup.Gamma 4) fun g hg => ?_
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨h00, h01, h10, h11⟩ := hg
  have key : ∀ n : ℤ, (n : ZMod 4) = 0 → (4 : ℤ) ∣ n := fun n h => by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 4).1 h
  exact mem_sanov.2 ⟨key _ (by push_cast; rw [h00, sub_self]),
    dvd_trans ⟨2, rfl⟩ (key _ h01), dvd_trans ⟨2, rfl⟩ (key _ h10),
    key _ (by push_cast; rw [h11, sub_self])⟩

/-- A closed subset of the sphere with three punctures in which all heights in the cusp
coordinates are bounded is compact. -/
theorem isCompact_of_height_bound {A : Set (IdealRealization sphereSide)} (hA : IsClosed A)
    {N : ℝ} (h : ∀ z : ℍ, sphereProj z ∈ A → ∀ g : SL(2, ℤ), (g • z).im ≤ N) : IsCompact A := by
  have := finiteIndex_sanov
  refine IsCompact.of_isClosed_subset (isCompact_iUnion fun q : SL(2, ℤ) ⧸ sanov =>
    ((ModularGroup.isCompact_truncatedFundamentalDomain N).image
      (continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
        (Quotient.out q)⁻¹))).image sphereProj.continuous) hA fun s hs => ?_
  obtain ⟨z, rfl⟩ := isQuotientMap_sphereProj.surjective s
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul sanov g
  refine mem_iUnion.2 ⟨QuotientGroup.mk g, _, ⟨g • z, ⟨hg, h z hs g⟩, rfl⟩, ?_⟩
  refine sphereProj_eq_iff.2 ⟨δ⁻¹, ?_⟩
  show ((δ⁻¹ : sanov) : SL(2, ℤ)) • z =
    (Quotient.out (QuotientGroup.mk g : SL(2, ℤ) ⧸ sanov))⁻¹ • g • z
  rw [hδ, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

/-- The points of height greater than `N` form a preconnected set. -/
theorem isPreconnected_lt_im (N : ℝ) : IsPreconnected {z : ℍ | N < z.im} := by
  rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
    show UpperHalfPlane.coe '' {z : ℍ | N < z.im} = {u : ℂ | max N 0 < u.im} from Set.ext fun u =>
      ⟨by rintro ⟨z, hz, rfl⟩; exact max_lt hz z.im_pos,
        fun hu => ⟨⟨u, lt_of_le_of_lt (le_max_right _ _) hu⟩,
          show N < u.im from lt_of_le_of_lt (le_max_left _ _) hu, rfl⟩⟩]
  exact (convex_halfSpace_im_gt _).isPreconnected

/-- The image of a closed embedding of the punctured closed disc in the sphere with three
punctures contains a neighbourhood of a cusp. -/
theorem exists_cusp_subset_range {f : PuncturedClosedDisc → IdealRealization sphereSide}
    (hf : IsClosedEmbedding f) :
    ∃ (g : SL(2, ℤ)) (N : ℝ) (z : ℍ), N < (g • z).im ∧
      ∀ w : ℍ, N < (g • w).im → sphereProj w ∈ range f := by
  have hcirc : IsCompact {w : PuncturedClosedDisc | ‖(w : ℂ)‖ = 1} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert isCompact_sphere (0 : ℂ) 1
    ext u
    refine ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hu => ?_⟩
    have hu' : ‖u‖ = 1 := by simpa using hu
    exact ⟨⟨u, by simp [hu'], fun h => by simp [Set.mem_singleton_iff.1 h] at hu'⟩, hu', rfl⟩
  obtain ⟨N, hN⟩ := exists_height_bound (hcirc.image hf.continuous)
  obtain ⟨z, g, hz, hg⟩ : ∃ (z : ℍ) (g : SL(2, ℤ)), sphereProj z ∈ range f ∧ N < (g • z).im := by
    by_contra h
    push Not at h
    have := isCompact_iff_compactSpace.1 (isCompact_of_height_bound hf.isClosed_range fun z hz g => h z g hz)
    exact PuncturedDisc.not_compactSpace hf.isEmbedding.toHomeomorph.symm.compactSpace
  refine ⟨g, N, z, hg, fun w hw => ?_⟩
  let C : Set (IdealRealization sphereSide) := sphereProj '' {v | N < (g • v).im}
  have hC : IsPreconnected C := by
    refine IsPreconnected.image ?_ _ sphereProj.continuous.continuousOn
    have e : {v : ℍ | N < (g • v).im} = (fun v : ℍ => g⁻¹ • v) '' {v | N < v.im} :=
      Set.ext fun v => ⟨fun hv => ⟨g • v, hv, inv_smul_smul g v⟩,
        by rintro ⟨u, hu, rfl⟩; show N < (g • g⁻¹ • u).im; rwa [smul_inv_smul]⟩
    rw [e]
    exact (isPreconnected_lt_im N).image _
      (continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g⁻¹)).continuousOn
  have hsplit : C ⊆ f '' {v | ‖(v : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases hr : sphereProj v ∈ range f
    · obtain ⟨d, hd⟩ := hr
      refine Or.inl ⟨d, ?_, hd⟩
      rcases (mem_closedBall_zero_iff.1 d.2.1).lt_or_eq with h | h
      · exact h
      · exact absurd (hN v ⟨d, h, hd⟩ g) (not_le.2 hv)
    · exact Or.inr hr
  by_contra hout
  obtain ⟨s, -, ⟨d, -, hd⟩, hs⟩ := hC _ _ (isOpen_image_openDisc hf.isEmbedding)
    hf.isClosed_range.isOpen_compl hsplit
    ⟨_, ⟨z, hg, rfl⟩, (hsplit ⟨z, hg, rfl⟩).resolve_right (not_not.2 hz)⟩
    ⟨_, ⟨w, hw, rfl⟩, hout⟩
  exact hs ⟨d, hd⟩

/-- The punctured closed disc is path connected. -/
theorem pathConnectedSpace_puncturedClosedDisc : PathConnectedSpace PuncturedClosedDisc := by
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  have e : Metric.closedBall (0 : ℂ) 1 \ {0} = Complex.exp '' {u | u.re ≤ 0} := by
    ext u
    constructor
    · rintro ⟨h1, h0⟩
      have h0' : u ≠ 0 := h0
      refine ⟨Complex.log u, ?_, Complex.exp_log h0'⟩
      rw [Set.mem_ofPred_eq, Complex.log_re]
      exact Real.log_nonpos (norm_nonneg u) (mem_closedBall_zero_iff.1 h1)
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero v⟩
      rw [mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_one_iff]
      exact hv
  rw [e]
  exact ((convex_halfSpace_re_le 0).isPathConnected ⟨0, by simp⟩).image Complex.continuous_exp

/-- A subgroup carried by a closed punctured disc can be read from the point over any given point
of the disc along the image of a path of the upper half-plane to `i`. -/
theorem exists_lift_base {f : PuncturedClosedDisc → IdealRealization sphereSide}
    (hf : IsClosedEmbedding f) (a : range f)
    (γ : Path (a : IdealRealization sphereSide) (sphereProj UpperHalfPlane.I)) {z : ℍ}
    (hz : sphereProj z ∈ range f) :
    ∃ (h : sanov) (σ : Path ((h : SL(2, ℤ)) • z) UpperHalfPlane.I)
      (hm : sphereProj ((h : SL(2, ℤ)) • z) ∈ range f),
      peripheralSubgroupB (range f) a γ =
        peripheralSubgroupB (range f) ⟨_, hm⟩ (σ.map sphereProj.continuous) := by
  have := pathConnectedSpace_puncturedClosedDisc
  have : PathConnectedSpace (range f) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range hf.continuous)
  let η : Path (⟨_, hz⟩ : range f) a := PathConnectedSpace.somePath _ _
  let P := (η.map continuous_subtype_val).trans γ
  let Γ := isCoveringMap_sphereProj.liftPath P z P.source
  have hΓ : ∀ t, sphereProj (Γ t) = P t := fun t =>
    congrFun (isCoveringMap_sphereProj.liftPath_lifts P z P.source) t
  have h0 : Γ 0 = z := isCoveringMap_sphereProj.liftPath_zero P z P.source
  obtain ⟨k, hk⟩ := sphereProj_eq_iff.1 ((hΓ 1).trans P.target)
  let σ : Path (((k⁻¹ : sanov) : SL(2, ℤ)) • z) UpperHalfPlane.I :=
    { toFun := fun t => (k⁻¹ : sanov) • Γ t
      continuous_toFun := (continuous_const_smul (k⁻¹ : sanov)).comp Γ.continuous
      source' := by rw [h0]; rfl
      target' := by rw [← hk, inv_smul_smul] }
  have hp : sphereProj (((k⁻¹ : sanov) : SL(2, ℤ)) • z) = sphereProj z :=
    sphereProjFun_smul k⁻¹ z
  refine ⟨k⁻¹, σ, hp ▸ hz, ?_⟩
  rw [← peripheralSubgroup_path_in (range f) η γ]
  have key : ∀ (b b' : range f) (p : Path (b : IdealRealization sphereSide)
      (sphereProj UpperHalfPlane.I)) (p' : Path (b' : IdealRealization sphereSide)
      (sphereProj UpperHalfPlane.I)), b = b' → (∀ t, p t = p' t) →
      peripheralSubgroupB (range f) b p = peripheralSubgroupB (range f) b' p' := by
    rintro b _ p p' rfl h
    rw [show p = p' from Path.ext (funext h)]
  exact key _ _ _ _ (Subtype.ext hp.symm) fun t =>
    ((sphereProjFun_smul k⁻¹ (Γ t)).trans (hΓ t)).symm

/-- A horizontal segment of the length `2` in the cusp coordinate `g`. -/
theorem exists_path_horizontal (g : SL(2, ℤ)) (z : ℍ) :
    ∃ p : Path z ((g⁻¹ * translation * g) • z), ∀ t, (g • p t).im = (g • z).im := by
  let q : unitInterval → ℍ := fun t => (2 * (t : ℝ)) +ᵥ (g • z)
  have hq : Continuous q := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    show Continuous fun t : unitInterval => (((2 * (t : ℝ)) +ᵥ (g • z) : ℍ) : ℂ)
    simp only [UpperHalfPlane.coe_vadd]
    fun_prop
  refine ⟨{ toFun := fun t => g⁻¹ • q t
            continuous_toFun := (continuous_const_smul
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g⁻¹)).comp hq
            source' := ?_
            target' := ?_ }, fun t => ?_⟩
  · simp [q]
  · rw [mul_smul, mul_smul]
    congr 1
    obtain ⟨h1, h2⟩ := translation_zpow_smul 1 (g • z)
    rw [zpow_one] at h1 h2
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · simpa [q, add_comm] using h1.symm
    · simpa [q] using h2.symm
  · show (g • g⁻¹ • q t).im = (g • z).im
    rw [smul_inv_smul]
    simp [q]

/-- The parabolic element of a cusp is, up to sign, an element of the level two group. -/
theorem exists_parabolic (g : SL(2, ℤ)) :
    ∃ δ : sanov, ((δ : SL(2, ℤ)) = g⁻¹ * translation * g) ∨
      ((δ : SL(2, ℤ)) = -(g⁻¹ * translation * g)) := by
  have hT : translation ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [translation]
    decide
  rcases mem_sanov_or_neg_mem_sanov
    ((CongruenceSubgroup.Gamma_normal 2).conj_mem' translation hT g) with h | h
  · exact ⟨⟨_, h⟩, Or.inl rfl⟩
  · exact ⟨⟨_, h⟩, Or.inr rfl⟩

/-- An element of the level two group commutes with the parabolic element of a cusp exactly when
it is upper triangular in the coordinate of that cusp. -/
theorem lowerLeft_eq_zero_of_commute {g γ : SL(2, ℤ)} {δ : SL(2, ℤ)}
    (hδ : δ = g⁻¹ * translation * g ∨ δ = -(g⁻¹ * translation * g)) (h : δ * γ = γ * δ) :
    (g * γ * g⁻¹) 1 0 = 0 := by
  have h' : g⁻¹ * translation * g * γ = γ * (g⁻¹ * translation * g) := by
    rcases hδ with rfl | rfl
    · exact h
    · simpa [neg_mul, mul_neg] using h
  have hM : translation * (g * γ * g⁻¹) = g * γ * g⁻¹ * translation := by
    calc translation * (g * γ * g⁻¹) = g * (g⁻¹ * translation * g * γ) * g⁻¹ := by group
      _ = g * (γ * (g⁻¹ * translation * g)) * g⁻¹ := by rw [h']
      _ = g * γ * g⁻¹ * translation := by group
  have h00 := congrFun (congrFun ((Matrix.SpecialLinearGroup.coe_mul _ _).symm.trans
    ((congrArg Subtype.val hM).trans (Matrix.SpecialLinearGroup.coe_mul _ _))) 0) 0
  generalize g * γ * g⁻¹ = M at h00 ⊢
  simp [translation, Matrix.mul_apply, Fin.sum_univ_two] at h00
  linarith

/-- An element of the level two group that is upper triangular in the coordinate of a cusp is a
power of the parabolic element of that cusp. -/
theorem exists_zpow_eq_of_lowerLeft {g : SL(2, ℤ)} {γ δ : sanov}
    (hδ : (δ : SL(2, ℤ)) = g⁻¹ * translation * g ∨ (δ : SL(2, ℤ)) = -(g⁻¹ * translation * g))
    (h : (g * (γ : SL(2, ℤ)) * g⁻¹) 1 0 = 0) : ∃ k : ℤ, γ = δ ^ k := by
  set M := g * (γ : SL(2, ℤ)) * g⁻¹ with hM
  have hγ2 : (γ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_sanov.1 γ.2
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h4 : (4 : ZMod 2) = 0 := by decide
    rw [CongruenceSubgroup.Gamma_mem, show (γ : SL(2, ℤ)) 0 0 = 1 + 4 * a by linarith,
      show (γ : SL(2, ℤ)) 1 1 = 1 + 4 * d by linarith, hb, hc]
    simp [h2, h4]
  have hM2 : M ∈ CongruenceSubgroup.Gamma 2 :=
    (CongruenceSubgroup.Gamma_normal 2).conj_mem _ hγ2 g
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ M 0 1 := by
    rw [CongruenceSubgroup.Gamma_mem] at hM2
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 1) 2).1 hM2.2.1
  have hdet := det_entries M
  rw [h, mul_zero, sub_zero] at hdet
  have hT : ∀ n : ℤ, (translation ^ n).1 = !![1, 2 * n; 0, 1] := fun n => by
    have e : translation = ModularGroup.T ^ (2 : ℤ) := by
      apply Subtype.ext
      rw [ModularGroup.coe_T_zpow]
      simp [translation]
    rw [e, ← _root_.zpow_mul, ModularGroup.coe_T_zpow]
  have key : ∀ w : ℍ, ∃ n : ℤ, (γ : SL(2, ℤ)) • w = (g⁻¹ * translation * g) ^ n • w := fun w => by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h00 | h00
    · refine ⟨k, ?_⟩
      have e : M = translation ^ k := by
        apply Subtype.ext
        rw [hT]
        have h11 : M 1 1 = 1 := by rw [h00, one_mul] at hdet; exact hdet
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, hk, h00, h11]
      rw [show g⁻¹ * translation * g = MulAut.conj g⁻¹ translation by simp, ← map_zpow, ← e, hM]
      simp [mul_assoc]
    · refine ⟨-k, ?_⟩
      have e : -M = translation ^ (-k) := by
        apply Subtype.ext
        rw [hT]
        have h11 : M 1 1 = -1 := by rw [h00] at hdet; linarith
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, hk, h00, h11]
      have e' : MulAut.conj g⁻¹ (-M) = -(γ : SL(2, ℤ)) := by simp [hM, mul_assoc]
      rw [show g⁻¹ * translation * g = MulAut.conj g⁻¹ translation by simp, ← map_zpow, ← e, e',
        ModularGroup.SL_neg_smul]
  have hperm : MulAction.toPermHom SL(2, ℤ) ℍ (δ : SL(2, ℤ)) =
      MulAction.toPermHom SL(2, ℤ) ℍ (g⁻¹ * translation * g) :=
    Equiv.ext fun w => by
      rcases hδ with e | e <;> rw [e]
      exact ModularGroup.SL_neg_smul _ w
  obtain ⟨n, hn⟩ := key UpperHalfPlane.I
  refine ⟨n, IsCancelSMul.right_cancel _ _ UpperHalfPlane.I ?_⟩
  show (γ : SL(2, ℤ)) • UpperHalfPlane.I = ((δ ^ n : sanov) : SL(2, ℤ)) • UpperHalfPlane.I
  rw [hn, Subgroup.coe_zpow]
  have := congrFun (congrArg DFunLike.coe (congrArg (fun e : Equiv.Perm ℍ => e ^ n) hperm))
    UpperHalfPlane.I
  simp only [← map_zpow] at this
  exact this.symm

/-- A commutative subgroup read along the image of a path of the upper half-plane from a point
`z` to `i`, in a set that contains the images of all points above the height of `z` in the
coordinate of a cusp, consists of the classes whose holonomy fixes that cusp. -/
theorem mem_iff_fixes_cusp {A : Set (IdealRealization sphereSide)} {g : SL(2, ℤ)} {N : ℝ}
    {z : ℍ} (σ : Path z UpperHalfPlane.I) (hm : sphereProj z ∈ A) (hgz : N < (g • z).im)
    (hsub' : ∀ w : ℍ, N < (g • w).im → sphereProj w ∈ A)
    (hcomm : ∀ c ∈ peripheralSubgroupB A ⟨_, hm⟩ (σ.map sphereProj.continuous),
      ∀ c' ∈ peripheralSubgroupB A ⟨_, hm⟩ (σ.map sphereProj.continuous), c * c' = c' * c)
    (c : FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I)) :
    c ∈ peripheralSubgroupB A ⟨_, hm⟩ (σ.map sphereProj.continuous) ↔
      ∃ ε : sanov, Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ε : SL(2, ℤ)) =
        sphereHolonomy c ∧ (g * (ε : SL(2, ℤ)) * g⁻¹) 1 0 = 0 := by
  obtain ⟨p, hp⟩ := exists_path_horizontal g z
  obtain ⟨δ, hδ⟩ := exists_parabolic g
  have hend' : (g⁻¹ * translation * g) • z = δ • z := by
    show _ = (δ : SL(2, ℤ)) • z
    rcases hδ with e | e <;> rw [e]
    exact (ModularGroup.SL_neg_smul _ z).symm
  let p' : Path z (δ • z) := p.cast rfl hend'.symm
  let L : Path (sphereProj z) (sphereProj z) :=
    (p'.map sphereProj.continuous).cast rfl (sphereProjFun_smul δ z).symm
  have hmem : ∀ t, L t ∈ A := fun t => hsub' _ (by rw [show p' t = p t from rfl, hp]; exact hgz)
  let ℓ : Path (⟨_, hm⟩ : A) ⟨_, hm⟩ :=
    { toFun := fun t => ⟨L t, hmem t⟩
      continuous_toFun := L.continuous.subtype_mk _
      source' := Subtype.ext L.source
      target' := Subtype.ext L.target }
  obtain ⟨c₀, hc₀, hv₀⟩ : ∃ c₀ ∈ peripheralSubgroupB (A) ⟨_, hm⟩
      (σ.map sphereProj.continuous), sphereHolonomy c₀ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ((δ⁻¹ : sanov) : SL(2, ℤ)) :=
    ⟨_, ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), rfl⟩, rfl⟩,
      sphereHolonomy_conj_path σ δ p' L fun _ => rfl⟩
  have hinj : Function.Injective (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) :
      SL(2, ℤ) → SL(2, ℂ)) := fun a b hab => by
    ext i j
    exact Int.cast_injective (α := ℂ) (congrArg (fun m : SL(2, ℂ) => m i j) hab)
  constructor
  · intro hc
    obtain ⟨ε, hε, hεc⟩ := exists_mem_sanov_eq_sphereHolonomy c
    refine ⟨⟨ε, hε⟩, hεc, lowerLeft_eq_zero_of_commute hδ ?_⟩
    have h := congrArg sphereHolonomy (hcomm c₀ hc₀ c hc)
    rw [map_mul, map_mul, hv₀, ← hεc, ← map_mul, ← map_mul] at h
    have h' := hinj h
    rw [Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at h'
    exact h'.symm
  · rintro ⟨ε, hεc, h0⟩
    obtain ⟨n, rfl⟩ := exists_zpow_eq_of_lowerLeft hδ h0
    rw [show c = c₀ ^ (-n) from sphereHolonomy_injective (by
      rw [map_zpow, hv₀, ← hεc, ← map_zpow, ← Subgroup.coe_zpow, _root_.zpow_neg, ← _root_.inv_zpow,
        inv_inv])]
    exact Subgroup.zpow_mem _ hc₀ _

/-- A commutative subgroup carried by a punctured disc that is closed in the sphere with three
punctures consists of the classes whose holonomy fixes one cusp `g⁻¹ ∞`. -/
theorem exists_cuspStabiliser_of_closedDisc
    {f : PuncturedClosedDisc → IdealRealization sphereSide} (hf : IsClosedEmbedding f)
    (a : range f) (γ : Path (a : IdealRealization sphereSide) (sphereProj UpperHalfPlane.I))
    (hcomm : ∀ c ∈ peripheralSubgroupB (range f) a γ, ∀ c' ∈ peripheralSubgroupB (range f) a γ,
      c * c' = c' * c) :
    ∃ g : SL(2, ℤ), ∀ c, c ∈ peripheralSubgroupB (range f) a γ ↔
      ∃ ε : sanov, Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ε : SL(2, ℤ)) =
        sphereHolonomy c ∧ (g * (ε : SL(2, ℤ)) * g⁻¹) 1 0 = 0 := by
  obtain ⟨g₁, N, z₁, hz₁, hsub⟩ := exists_cusp_subset_range hf
  obtain ⟨k, σ, hm, hπ⟩ := exists_lift_base hf a γ (hsub z₁ hz₁)
  refine ⟨g₁ * (k : SL(2, ℤ))⁻¹, ?_⟩
  rw [hπ] at hcomm ⊢
  refine mem_iff_fixes_cusp (N := N) σ hm ?_ (fun w hw => ?_) hcomm
  · rwa [mul_smul, inv_smul_smul]
  · rw [mul_smul] at hw
    have e : sphereProj ((k : SL(2, ℤ))⁻¹ • w) = sphereProj w := sphereProjFun_smul k⁻¹ w
    exact e ▸ hsub _ hw

end Pleated

end Hyperbolic
