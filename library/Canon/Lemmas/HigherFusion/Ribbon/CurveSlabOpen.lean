import Canon.Lemmas.HigherFusion.Ribbon.CurveSlab
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Curves over an open range of heights

A cut family of embedded curves lives only over an open range `c < h < d` of heights, over whose
compact parts it is proper.  Stretching this range to the whole line makes it a closed submanifold
of the ambient space, so its part in an inner slab consists of finitely many oriented arcs and
closed curves.

## Main results

* `HigherFusion.Ribbon.nonempty_slabCurves_of_subset_range`: the parametrisations exist.
-/

open Set Filter Topology Function Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

/-- The increasing map of `(c, d)` onto the line. -/
def stretch (c d z : ℝ) : ℝ :=
  Real.tan (Real.pi * ((z - c) / (d - c)) - Real.pi / 2)

/-- The inverse of `stretch c d`, with values in `(c, d)`. -/
def shrink (c d y : ℝ) : ℝ :=
  c + (d - c) * ((Real.arctan y + Real.pi / 2) / Real.pi)

variable {c d : ℝ}

/-- The inverse takes its values between `c` and `d`. -/
theorem shrink_mem (hcd : c < d) (y : ℝ) : shrink c d y ∈ Ioo c d := by
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  have hp : 0 < (Real.arctan y + Real.pi / 2) / Real.pi := div_pos (by linarith) Real.pi_pos
  have hq : (Real.arctan y + Real.pi / 2) / Real.pi < 1 :=
    (div_lt_one Real.pi_pos).2 (by linarith)
  have hdc : 0 < d - c := sub_pos.2 hcd
  constructor <;> unfold shrink <;> nlinarith

/-- Stretching a height keeps it in the range of the angle. -/
theorem angle_mem {z : ℝ} (hz : z ∈ Ioo c d) :
    Real.pi * ((z - c) / (d - c)) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hdc : 0 < d - c := by linarith [hz.1, hz.2]
  have h1 : 0 < (z - c) / (d - c) := div_pos (by linarith [hz.1]) hdc
  have h2 : (z - c) / (d - c) < 1 := (div_lt_one hdc).2 (by linarith [hz.2])
  constructor <;> nlinarith [Real.pi_pos]

/-- Shrinking after stretching gives the height back. -/
theorem shrink_stretch {z : ℝ} (hz : z ∈ Ioo c d) : shrink c d (stretch c d z) = z := by
  have hdc : d - c ≠ 0 := (sub_pos.2 (hz.1.trans hz.2)).ne'
  unfold shrink stretch
  rw [Real.arctan_tan (angle_mem hz).1 (angle_mem hz).2, sub_add_cancel,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, mul_div_cancel₀ _ hdc, add_sub_cancel]

/-- Stretching after shrinking gives the number back. -/
theorem stretch_shrink (hcd : c < d) (y : ℝ) : stretch c d (shrink c d y) = y := by
  unfold shrink stretch
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hcd).ne',
    mul_div_cancel₀ _ Real.pi_ne_zero, add_sub_cancel_right, Real.tan_arctan]

/-- The inverse is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ (shrink c d) :=
  contDiff_const.add (contDiff_const.mul ((Real.contDiff_arctan.add contDiff_const).div_const _))

/-- Stretching is smooth on the open interval. -/
theorem contDiffOn_stretch : ContDiffOn ℝ ∞ (stretch c d) (Ioo c d) := fun z hz =>
  ((Real.contDiffAt_tan.2
    (Real.cos_pos_of_mem_Ioo (angle_mem hz)).ne').comp z (by fun_prop)).contDiffWithinAt

/-- Stretching preserves the order on the open interval. -/
theorem stretch_strictMonoOn : StrictMonoOn (stretch c d) (Ioo c d) := fun z hz w hw hzw => by
  have hdc : 0 < d - c := sub_pos.2 (hz.1.trans hz.2)
  refine Real.strictMonoOn_tan (angle_mem hz) (angle_mem hw) ?_
  have : (z - c) / (d - c) < (w - c) / (d - c) := by gcongr
  nlinarith [Real.pi_pos]

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {h : E →L[ℝ] ℝ} {v : E → E} {a b : ℝ} {w : E}

/-- The stretching of the ambient space along a vector `w` of height one. -/
def stretchMap (h : E →L[ℝ] ℝ) (w : E) (c d : ℝ) (x : E) : E :=
  x + (stretch c d (h x) - h x) • w

/-- Its inverse. -/
def shrinkMap (h : E →L[ℝ] ℝ) (w : E) (c d : ℝ) (y : E) : E :=
  y + (shrink c d (h y) - h y) • w

/-- **Curves over an open range of heights.**  A one-dimensional submanifold over `c < h < d`
that is compact over closed subranges and regular for the height outside `a < h < b` consists,
between the heights `a` and `b`, of finitely many arcs and closed curves running along `v`. -/
theorem nonempty_slabCurves_of_subset_range
    (hS : HigherBord.IsSubmanifold 1 S) (hrange : S ⊆ h ⁻¹' Ioo c d) (hca : c < a) (hab : a < b)
    (hbd : b < d) (hpr : ∀ c' d', c < c' → d' < d → IsCompact (S ∩ h ⁻¹' Icc c' d'))
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hw : h w = 1) (hv : IsTangentField S v) : Nonempty (SlabCurves S h a b v) := by
  have hcd : c < d := hca.trans (hab.trans hbd)
  have ha : a ∈ Ioo c d := ⟨hca, hab.trans hbd⟩
  have hb : b ∈ Ioo c d := ⟨hca.trans hab, hbd⟩
  set Φ := stretchMap h w c d
  set Ψ := shrinkMap h w c d
  set O : Set E := h ⁻¹' Ioo c d
  have hO : IsOpen O := isOpen_Ioo.preimage h.continuous
  have hhΨ : ∀ y, h (Ψ y) = shrink c d (h y) := fun y => by simp [Ψ, shrinkMap, hw]
  have hhΦ : ∀ x, h (Φ x) = stretch c d (h x) := fun x => by simp [Φ, stretchMap, hw]
  have hΨO : ∀ y, Ψ y ∈ O := fun y => by
    show h (Ψ y) ∈ Ioo c d
    rw [hhΨ]; exact shrink_mem hcd _
  have hΨc : ContDiff ℝ ∞ Ψ :=
    contDiff_id.add (((contDiff_shrink.comp h.contDiff).sub h.contDiff).smul contDiff_const)
  have hΦc : ContDiffOn ℝ ∞ Φ O := contDiffOn_id.add (((contDiffOn_stretch.comp
    h.contDiff.contDiffOn fun _ hx => hx).sub h.contDiff.contDiffOn).smul contDiffOn_const)
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => by
    show Ψ y + (stretch c d (h (Ψ y)) - h (Ψ y)) • w = y
    rw [hhΨ, stretch_shrink hcd]
    show y + (shrink c d (h y) - h y) • w + (h y - shrink c d (h y)) • w = y
    module
  have hΨΦ : ∀ x ∈ O, Ψ (Φ x) = x := fun x hx => by
    show Φ x + (shrink c d (h (Φ x)) - h (Φ x)) • w = x
    rw [hhΦ, shrink_stretch hx]
    show x + (stretch c d (h x) - h x) • w + (h x - stretch c d (h x)) • w = x
    module
  have hΨd : ∀ y, DifferentiableAt ℝ Ψ y := hΨc.differentiable (by simp)
  have hΦd : ∀ x ∈ O, DifferentiableAt ℝ Φ x := fun x hx =>
    (hΦc.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  have hinv : ∀ y u, fderiv ℝ Φ (Ψ y) (fderiv ℝ Ψ y u) = u := fun y u => by
    have h1 := fderiv_comp y (hΦd _ (hΨO y)) (hΨd y)
    rw [show Φ ∘ Ψ = id from funext hΦΨ, fderiv_id] at h1
    simpa using (congrArg (fun L => L u) h1).symm
  have hinv' : ∀ y u, fderiv ℝ Ψ y (fderiv ℝ Φ (Ψ y) u) = u := fun y u => by
    have hev : Ψ ∘ Φ =ᶠ[𝓝 (Ψ y)] id := eventually_of_mem (hO.mem_nhds (hΨO y)) hΨΦ
    have h1 := fderiv_comp (Ψ y) (hΨd _) (hΦd _ (hΨO y))
    rw [hev.fderiv_eq, fderiv_id, hΦΨ] at h1
    simpa using (congrArg (fun L => L u) h1).symm
  set S' : Set E := Ψ ⁻¹' S
  set v' : E → E := fun y => fderiv ℝ Φ (Ψ y) (v (Ψ y))
  have hloc : ∀ y k (F : E → Fin k → ℝ), HigherBord.IsLocalEquation S (Ψ y) F →
      HigherBord.IsLocalEquation S' y (F ∘ Ψ) ∧
        fderiv ℝ (F ∘ Ψ) y = (fderiv ℝ F (Ψ y)).comp (fderiv ℝ Ψ y) := by
    intro y k F ⟨hF, hsurj, U, hU, hyU, hSU⟩
    have hd := fderiv_comp y (hF.differentiable (by simp) (Ψ y)) (hΨd y)
    refine ⟨⟨hF.comp hΨc, ?_, Ψ ⁻¹' U, hU.preimage hΨc.continuous, hyU, ?_⟩, hd⟩
    · rw [hd]
      exact hsurj.comp (LeftInverse.surjective (hinv' y))
    · show Ψ ⁻¹' S ∩ Ψ ⁻¹' U = (F ∘ Ψ) ⁻¹' {0} ∩ Ψ ⁻¹' U
      rw [← preimage_inter, hSU, preimage_inter, preimage_comp]
  have hS' : HigherBord.IsSubmanifold 1 S' := fun y hy => by
    obtain ⟨k, F, hk, hF⟩ := hS _ hy
    exact ⟨k, F ∘ Ψ, hk, (hloc y k F hF).1⟩
  have hpr' : ∀ p q, IsCompact (S' ∩ h ⁻¹' Icc p q) := fun p q => by
    have hmono : StrictMono (shrink c d) := fun x y hxy => by
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hlt | he
      · have := stretch_strictMonoOn (shrink_mem hcd y) (shrink_mem hcd x) hlt
        rw [stretch_shrink hcd, stretch_shrink hcd] at this
        linarith
      · have := congrArg (stretch c d) he
        rw [stretch_shrink hcd, stretch_shrink hcd] at this
        linarith
    have he : S' ∩ h ⁻¹' Icc p q = Φ '' (S ∩ h ⁻¹' Icc (shrink c d p) (shrink c d q)) := by
      ext y
      constructor
      · rintro ⟨hy, hpq⟩
        exact ⟨Ψ y, ⟨hy, by rw [mem_preimage, hhΨ]; exact ⟨hmono.monotone hpq.1,
          hmono.monotone hpq.2⟩⟩, hΦΨ y⟩
      · rintro ⟨x, ⟨hx, hx1, hx2⟩, rfl⟩
        refine ⟨by show Ψ (Φ x) ∈ S; rw [hΨΦ x (hrange hx)]; exact hx, ?_⟩
        rw [mem_preimage, hhΦ]
        constructor
        · refine hmono.le_iff_le.1 ?_
          rw [shrink_stretch (hrange hx)]; exact hx1
        · refine hmono.le_iff_le.1 ?_
          rw [shrink_stretch (hrange hx)]; exact hx2
    rw [he]
    exact (hpr _ _ (shrink_mem hcd p).1 (shrink_mem hcd q).2).image_of_continuousOn
      (hΦc.continuousOn.mono fun x hx => hrange hx.1)
  have hcl : IsClosed S' := isClosed_of_closure_subset fun y hy => by
    have hnb : y ∈ h ⁻¹' Ioo (h y - 1) (h y + 1) := by simp
    have := (isOpen_Ioo.preimage h.continuous).closure_inter ⟨hy, hnb⟩
    exact ((hpr' (h y - 1) (h y + 1)).isClosed.closure_subset
      (closure_mono (inter_subset_inter_right _ (preimage_mono Ioo_subset_Icc_self)) this)).1
  have hmem : ∀ y, h y ∉ Ioo (stretch c d a) (stretch c d b) → h (Ψ y) ∉ Ioo a b := fun y hy hh =>
    hy <| by
      have h1 := stretch_strictMonoOn ha (hΨO y) hh.1
      have h2 := stretch_strictMonoOn (hΨO y) hb hh.2
      rw [hhΨ, stretch_shrink hcd] at h1 h2
      exact ⟨h1, h2⟩
  have htr' : ∀ y ∈ S', h y ∉ Ioo (stretch c d a) (stretch c d b) →
      HigherBord.IsSubmersiveOnAt 1 S' h.toLinearMap ⊤ y := by
    intro y hy hyab
    obtain ⟨-, k, F, hk, hF, -, honto⟩ := htr _ hy (hmem y hyab)
    obtain ⟨hF', hd⟩ := hloc y k F hF
    refine ⟨hy, k, F ∘ Ψ, hk, hF', fun _ _ => trivial, ?_⟩
    obtain ⟨u, hu, hu1⟩ := honto 1 trivial
    have hne : h (fderiv ℝ Φ (Ψ y) u) ≠ 0 := by
      intro h0
      have hc : fderiv ℝ (fun z => h (Ψ z)) y =
          (h : E →L[ℝ] ℝ).comp (fderiv ℝ Ψ y) :=
        ((h : E →L[ℝ] ℝ).hasFDerivAt.comp y (hΨd y).hasFDerivAt).fderiv
      have hs : fderiv ℝ (fun z => h (Ψ z)) y = (fderiv ℝ (shrink c d) (h y)).comp h := by
        rw [show (fun z => h (Ψ z)) = shrink c d ∘ h from funext hhΨ]
        exact ((contDiff_shrink.differentiable (by simp) (h y)).hasFDerivAt.comp y
          h.hasFDerivAt).fderiv
      have h2 := congrArg (fun L => L (fderiv ℝ Φ (Ψ y) u)) (hc.symm.trans hs)
      simp [hinv', h0] at h2
      exact one_ne_zero (hu1.symm.trans h2)
    intro t _
    refine ⟨(t / h (fderiv ℝ Φ (Ψ y) u)) • fderiv ℝ Φ (Ψ y) u, ?_, by simp [hne]⟩
    rw [map_smul, hd]
    simp [hinv', hu]
  have hv' : IsTangentField S' v' := by
    refine ⟨?_, fun y hy => ?_⟩
    · exact (((hΦc.continuousOn_fderiv_of_isOpen hO (by simp)).comp hΨc.continuous.continuousOn
        fun y _ => hΨO y).clm_apply (hv.1.comp hΨc.continuous.continuousOn fun _ hy => hy))
    · obtain ⟨hv0, k, F, hk, hF, hFv⟩ := hv.2 _ hy
      obtain ⟨hF', hd⟩ := hloc y k F hF
      refine ⟨fun h0 => hv0 ?_, k, F ∘ Ψ, hk, hF', ?_⟩
      · rw [← hinv' y (v (Ψ y))]
        show fderiv ℝ Ψ y (v' y) = 0
        rw [h0, map_zero]
      · show fderiv ℝ (F ∘ Ψ) y (fderiv ℝ Φ (Ψ y) (v (Ψ y))) = 0
        simp [hd, hinv', hFv]
  obtain ⟨P⟩ := nonempty_slabCurves hS' hcl (stretch_strictMonoOn ha hb hab) (hpr' _ _) htr' hv'
  have hfwd : ∀ (γ : ℝ → E) (t : ℝ), ContDiff ℝ ∞ γ → (∀ᶠ u in 𝓝 t, γ u ∈ S') →
      0 < ⟪deriv γ t, v' (γ t)⟫ → 0 < ⟪deriv (Ψ ∘ γ) t, v (Ψ (γ t))⟫ := by
    intro γ t hγ hmemS hpos
    obtain ⟨hv0, k, F, hk, hF, hFv⟩ := hv'.2 _ hmemS.self_of_nhds
    obtain ⟨hFc, hsurj, U, hU, hyU, hSU⟩ := hF
    have hdt : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
    have hkill : fderiv ℝ F (γ t) (deriv γ t) = 0 := by
      refine ((hFc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hdt).unique
        ((hasDerivAt_const t (0 : Fin k → ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hmemS, hγ.continuous.continuousAt (hU.mem_nhds hyU)] with u hu huU
      exact ((Set.ext_iff.1 hSU (γ u)).1 ⟨hu, huU⟩).1
    have hdim : finrank ℝ (LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (γ t)).toLinearMap
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h1
      omega
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
      (x := (⟨v' (γ t), hFv⟩ : LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap))
      (fun h => hv0 (congrArg Subtype.val h)) ⟨deriv γ t, hkill⟩
    have hr' : r • v' (γ t) = deriv γ t := congrArg Subtype.val hr
    have hrpos : 0 < r := by
      rw [← hr', real_inner_smul_left] at hpos
      exact pos_of_mul_pos_left hpos real_inner_self_nonneg
    have hv0' : v (Ψ (γ t)) ≠ 0 := (hv.2 _ hmemS.self_of_nhds).1
    rw [((hΨd (γ t)).hasFDerivAt.comp_hasDerivAt t hdt).deriv, ← hr', map_smul]
    show 0 < ⟪r • fderiv ℝ Ψ (γ t) (fderiv ℝ Φ (Ψ (γ t)) (v (Ψ (γ t)))), v (Ψ (γ t))⟫
    rw [hinv', real_inner_smul_left]
    exact mul_pos hrpos (real_inner_self_pos.2 hv0')
  have hcirc : ∀ j t, P.circle j t ∈ S' := fun j t =>
    ((Set.ext_iff.1 P.isParam.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1
  have hΨinj : Injective Ψ := LeftInverse.injective hΦΨ
  have hshr : shrink c d (stretch c d a) = a ∧ shrink c d (stretch c d b) = b :=
    ⟨shrink_stretch ha, shrink_stretch hb⟩
  have hin : ∀ y, h y ∈ Ioo (stretch c d a) (stretch c d b) → h (Ψ y) ∈ Ioo a b := fun y hy => by
    constructor
    · refine (stretch_strictMonoOn.lt_iff_lt ha (hΨO y)).1 ?_
      rw [hhΨ, stretch_shrink hcd]; exact hy.1
    · refine (stretch_strictMonoOn.lt_iff_lt (hΨO y) hb).1 ?_
      rw [hhΨ, stretch_shrink hcd]; exact hy.2
  have hface : ∀ y, h y = stretch c d a ∨ h y = stretch c d b → h (Ψ y) = a ∨ h (Ψ y) = b :=
    fun y hy => hy.imp (fun e => by rw [hhΨ, e, hshr.1]) fun e => by rw [hhΨ, e, hshr.2]
  refine ⟨{
    numArcs := P.numArcs
    numCircles := P.numCircles
    arc := fun i => Ψ ∘ P.arc i
    circle := fun j => Ψ ∘ P.circle j
    isParam := {
    arc_contDiff := fun i => hΨc.comp (P.isParam.arc_contDiff i)
    circle_contDiff := fun j => hΨc.comp (P.isParam.circle_contDiff j)
    circle_periodic := fun j => (P.isParam.circle_periodic j).comp Ψ
    arc_forward := fun i t ht =>
      hfwd _ t (P.isParam.arc_contDiff i) (Eventually.of_forall (P.isParam.arc_mem i))
        (P.isParam.arc_forward i t ht)
    circle_forward := fun j t =>
      hfwd _ t (P.isParam.circle_contDiff j) (Eventually.of_forall (hcirc j))
        (P.isParam.circle_forward j t)
    arc_injective := fun i i' t ht t' ht' e => P.isParam.arc_injective i i' t ht t' ht' (hΨinj e)
    circle_injective := fun j j' t ht t' ht' e => P.isParam.circle_injective j j' t ht t' ht'
      (hΨinj e)
    arc_ne_circle := fun i j t ht t' e => P.isParam.arc_ne_circle i j t ht t' (hΨinj e)
    arc_inside := fun i t ht => hin _ (P.isParam.arc_inside i t ht)
    arc_zero := fun i => hface _ (P.isParam.arc_zero i)
    arc_one := fun i => hface _ (P.isParam.arc_one i)
    arc_mem := fun i t => P.isParam.arc_mem i t
    circle_inside := fun j t => hin _ (P.isParam.circle_inside j t)
    union_eq := ?_ } }⟩
  have himage : Ψ '' (S' ∩ h ⁻¹' Icc (stretch c d a) (stretch c d b)) = S ∩ h ⁻¹' Icc a b := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
      refine ⟨hy, ?_⟩
      rw [mem_preimage]
      constructor
      · refine (stretch_strictMonoOn.le_iff_le ha (hΨO y)).1 ?_
        rw [hhΨ, stretch_shrink hcd]; exact h1
      · refine (stretch_strictMonoOn.le_iff_le (hΨO y) hb).1 ?_
        rw [hhΨ, stretch_shrink hcd]; exact h2
    · rintro ⟨hx, h1, h2⟩
      refine ⟨Φ x, ⟨by show Ψ (Φ x) ∈ S; rw [hΨΦ x (hrange hx)]; exact hx, ?_⟩,
        hΨΦ x (hrange hx)⟩
      rw [mem_preimage, hhΦ]
      exact ⟨(stretch_strictMonoOn.le_iff_le ha (hrange hx)).2 h1,
        (stretch_strictMonoOn.le_iff_le (hrange hx) hb).2 h2⟩
  rw [← himage, ← P.isParam.union_eq, image_union, image_iUnion, image_iUnion]
  simp only [← image_comp, ← range_comp]

end Ambient

end HigherFusion.Ribbon
