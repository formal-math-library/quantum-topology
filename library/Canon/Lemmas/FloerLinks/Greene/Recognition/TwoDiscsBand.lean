/-
The band between two discs of the two-sphere.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.SphereSeparation
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.RadialExtension

/-!
# The band between two discs

The two-sphere outside two disjoint closed discs is an annulus, by the Schoenflies theorem.

## Main results

* `FloerLinks.Greene.exists_band_between_discs`: the annulus, with its parametrised ends.
-/

open Set Metric Topology Jordan Port
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- The closed unit disc. -/
private abbrev D : Type := closedBall (0 : ℂ) 1

/-- A point of the circle as a point of the disc. -/
def rimPoint (ζ : Circle) : D := ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩

/-- A point of the disc of norm one is on the rim. -/
theorem exists_rimPoint {z : D} (hz : ‖(z : ℂ)‖ = 1) : ∃ ζ, rimPoint ζ = z :=
  ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- **The band between two disjoint discs of the sphere.**  It is an annulus whose bottom is the
rim of the first disc, with its parameter, and whose top is the rim of the second, with the
parameter changed by a homeomorphism of the disc. -/
theorem exists_band_between_discs {q q' : D → Sphere2} (hq : Continuous q)
    (hqi : Function.Injective q) (hq' : Continuous q') (hqi' : Function.Injective q')
    (hd : Disjoint (range q) (range q')) :
    ∃ (ψ : D ≃ₜ D) (L : Circle × I → Sphere2), Continuous L ∧ Function.Injective L ∧
      (∀ ζ, L (ζ, 0) = q (rimPoint ζ)) ∧
      (∀ ζ, L (ζ, 1) = q' (ψ (rimPoint ζ))) ∧
      range L = (q '' {z | ‖(z : ℂ)‖ < 1} ∪ q' '' {z | ‖(z : ℂ)‖ < 1})ᶜ := by
  classical
  set o : D := ⟨0, mem_closedBall_self zero_le_one⟩ with ho
  set v : Sphere2 := q' o with hv
  set cht := Sphere2.complexChart v with hcht
  have hsrc : ∀ {y}, y ≠ v → y ∈ cht.source := fun {y} h => by
    rw [hcht, Sphere2.complexChart_source]
    exact h
  have hne : ∀ z, cht.symm z ≠ v := fun z => by
    have := cht.map_target (show z ∈ cht.target by rw [hcht, Sphere2.complexChart_target]; trivial)
    rw [hcht, Sphere2.complexChart_source] at this
    exact this
  have hchtc : Continuous cht.symm := continuousOn_univ.1
    ((Sphere2.complexChart_target v) ▸ cht.continuousOn_symm)
  have hright : ∀ z, cht (cht.symm z) = z := fun z =>
    cht.right_inv (by rw [hcht, Sphere2.complexChart_target]; trivial)
  have hleft : ∀ {y}, y ≠ v → cht.symm (cht y) = y := fun h => cht.left_inv (hsrc h)
  have hqv : ∀ x, q x ≠ v := fun x h => hd.le_bot ⟨mem_range_self x, h ▸ mem_range_self o⟩
  have hqv' : ∀ x : D, (x : ℂ) ≠ 0 → q' x ≠ v := fun x hx h => hx (congrArg Subtype.val (hqi' h))
  -- the discs read in the plane
  let P : ℂ → D := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else o
  have hP : ∀ x : D, P x = x := fun x => dif_pos x.2
  have hPc : ContinuousOn P (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun x => (hP x).symm
  let γ : ℂ → ℂ := fun z => cht (q (P z))
  let γ' : ℂ → ℂ := fun z => cht (q' (P z))
  have hγc : ContinuousOn γ (closedBall 0 1) :=
    cht.continuousOn.comp (hq.comp_continuousOn hPc) fun z _ => hsrc (hqv _)
  have hγi : InjOn γ (closedBall 0 1) := fun a ha b hb h => by
    have := hqi (cht.injOn (hsrc (hqv _)) (hsrc (hqv _)) h)
    rwa [show P a = ⟨a, ha⟩ from dif_pos ha, show P b = ⟨b, hb⟩ from dif_pos hb,
      Subtype.mk.injEq] at this
  have hP0 : ∀ a ∈ closedBall (0 : ℂ) 1 \ {0}, q' (P a) ≠ v := fun a ha =>
    hqv' _ (by rw [show P a = ⟨a, ha.1⟩ from dif_pos ha.1]; exact ha.2)
  have hγc' : ContinuousOn γ' (closedBall 0 1 \ {0}) :=
    cht.continuousOn.comp (hq'.comp_continuousOn (hPc.mono sdiff_subset))
      fun z hz => hsrc (hP0 z hz)
  have hγi' : InjOn γ' (closedBall 0 1 \ {0}) := fun a ha b hb h => by
    have := hqi' (cht.injOn (hsrc (hP0 a ha)) (hsrc (hP0 b hb)) h)
    rwa [show P a = ⟨a, ha.1⟩ from dif_pos ha.1, show P b = ⟨b, hb.1⟩ from dif_pos hb.1,
      Subtype.mk.injEq] at this
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨sphere_subset_closedBall hz, fun h => by simp [mem_singleton_iff.1 h] at hz⟩
  -- the outside of the second curve is the second disc without its centre
  set J' : Set ℂ := γ' '' sphere 0 1 with hJ'
  set W : Set ℂ := γ' '' (ball 0 1 \ {0}) with hW
  have hbs : ball (0 : ℂ) 1 \ {0} ⊆ closedBall 0 1 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  have hJ'c : IsCompact J' := (isCompact_sphere 0 1).image_of_continuousOn (hγc'.mono hsph)
  have hWo : IsOpen W := isOpen_image_of_continuousOn_injOn
    (isOpen_ball.sdiff isClosed_singleton) (hγc'.mono hbs) (hγi'.mono hbs)
  have hWJ : Disjoint W J' := disjoint_left.2 fun _ ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ => by
    obtain rfl := hγi' (hbs ha) (hsph hb) (hax.trans hbx.symm)
    exact sphere_disjoint_ball.le_bot ⟨hb, ha.1⟩
  have hWc : IsPreconnected W :=
    (Sphere2.isPreconnected_ball_diff 0 1).image _ (hγc'.mono hbs)
  obtain ⟨R, hR⟩ := hJ'c.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨w₀, hw₀W, hw₀⟩ : ∃ w ∈ W, w ∈ outside J' := by
    have hU : IsOpen (cht.symm '' closedBall 0 R)ᶜ :=
      ((isCompact_closedBall _ _).image hchtc).isClosed.isOpen_compl
    have hvU : q' o ∈ (cht.symm '' closedBall 0 R)ᶜ := fun ⟨z, _, hz⟩ => hne z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage hq') o hvU
    let a : ℂ := ((min (r / 2) (1 / 2) : ℝ) : ℂ)
    have han : ‖a‖ = min (r / 2) (1 / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_min (by linarith) (by norm_num))]
    have ha : a ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 (han.trans_lt
      ((min_le_right _ _).trans_lt (by norm_num))), fun h => by
        rw [mem_singleton_iff.1 h, norm_zero] at han
        linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
    refine ⟨γ' a, mem_image_of_mem _ ha, compl_closedBall_subset_outside hR fun h => ?_⟩
    refine hrU (show P a ∈ ball o r from ?_) ⟨_, h, hleft (hP0 a (hbs ha))⟩
    rw [show P a = ⟨a, (hbs ha).1⟩ from dif_pos _, mem_ball, Subtype.dist_eq, ho,
      dist_zero_right, han]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hout : outside J' = W := by
    refine Subset.antisymm ?_ (subset_outside_of_isPreconnected hWc hWJ hw₀W hw₀)
    refine (isPreconnected_outside hJ'c).subset_left_of_subset_union hWo
      ((isCompact_range hq').isClosed.isOpen_compl.preimage hchtc) ?_ ?_ ⟨w₀, hw₀, hw₀W⟩
    · rw [disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ h
      exact h (show cht.symm (γ' a) ∈ range q' by
        rw [hleft (hP0 a (hbs ha))]; exact mem_range_self _)
    · intro z hz
      by_cases h : cht.symm z ∈ range q'
      · obtain ⟨x, hx⟩ := h
        have hxv : (x : ℂ) ≠ 0 := fun h0 => hne z (by rw [← hx, hv, show x = o from Subtype.ext h0])
        have hzx : γ' x = z := by simp only [γ', hP, hx, hright]
        rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | heq
        · exact Or.inl ⟨x, ⟨mem_ball_zero_iff.2 hlt, hxv⟩, hzx⟩
        · exact absurd ⟨(x : ℂ), mem_sphere_zero_iff_norm.2 heq, hzx⟩ hz.1
      · exact Or.inr h
  have hcell' : inside J' ∪ J' = Wᶜ := by
    ext z
    rw [mem_compl_iff, ← hout]
    refine ⟨fun h h' => h.elim (fun hi => (disjoint_inside_outside J').le_bot ⟨hi, h'⟩)
      fun hJ => h'.1 hJ, fun h => ?_⟩
    by_cases hz : z ∈ J'
    · exact Or.inr hz
    · exact Or.inl ((mem_inside_or_mem_outside hz).resolve_right h)
  have hball : γ '' closedBall 0 1 ⊆ inside J' := by
    rintro _ ⟨a, -, rfl⟩
    have hrq : ∀ b ∈ closedBall (0 : ℂ) 1 \ {0}, γ' b ≠ γ a := fun b hb h => by
      have := cht.injOn (hsrc (hP0 b hb)) (hsrc (hqv _)) h
      exact hd.le_bot ⟨mem_range_self (P a), this ▸ mem_range_self (P b)⟩
    have hm : γ a ∈ Wᶜ := fun ⟨b, hb, h⟩ => hrq b (hbs hb) h
    exact ((hcell' ▸ hm : γ a ∈ inside J' ∪ J')).resolve_right fun ⟨b, hb, h⟩ =>
      hrq b (hsph hb) h
  -- the first curve is made round
  have hcurve : ∀ {f : ℂ → ℂ}, ContinuousOn f (sphere 0 1) → InjOn f (sphere 0 1) →
      IsJordanCurve (f '' sphere 0 1) := fun {f} hf hi => by
    refine ⟨fun ζ : Circle => f ζ, hf.comp_continuous continuous_subtype_val fun ζ => ζ.2,
      fun a b h => Circle.coe_injective (hi a.2 b.2 h), ?_⟩
    rw [range_comp' f]
    congr 1
    exact Subtype.range_coe
  obtain ⟨G, hG⟩ := exists_homeomorph_plane (isJordanCurve_sphere one_pos)
    (hcurve (hγc.mono sphere_subset_closedBall) (hγi.mono sphere_subset_closedBall))
    (hγc.mono sphere_subset_closedBall) (hγi.mono sphere_subset_closedBall) rfl
  have hGball : G '' ball 0 1 = γ '' ball 0 1 := by
    rw [← inside_sphere one_pos, ← inside_image, hG.image_eq, inside_sphere one_pos]
    exact inside_image_sphere hγc hγi
  have hGcl : G '' closedBall 0 1 = γ '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, image_union, hGball, hG.image_eq]
  let δ : Circle → ℂ := fun ζ => G.symm (γ' ζ)
  have hδc : Continuous δ := G.symm.continuous.comp
    (hγc'.comp_continuous continuous_subtype_val fun ζ => hsph ζ.2)
  have hδi : Function.Injective δ := fun a b h =>
    Circle.coe_injective (hγi' (hsph a.2) (hsph b.2) (G.symm.injective h))
  have hδr : range δ = G.symm '' J' := by
    rw [hJ', ← image_comp]
    ext x
    exact ⟨fun ⟨ζ, h⟩ => ⟨ζ, ζ.2, h⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩
  have hcb : closedBall (0 : ℂ) 1 ⊆ inside (range δ) := fun z hz => by
    rw [hδr, inside_image]
    exact ⟨G z, hball (hGcl ▸ mem_image_of_mem G hz), G.symm_apply_apply z⟩
  obtain ⟨A, hAc, hAi, hAim, hA0, hA1⟩ := exists_annulus_map_inner hδc hδi one_pos hcb
  set K : Set ℂ := (inside (range δ) ∪ range δ) \ ball 0 1 with hK
  have hKc : IsCompact K :=
    (IsJordanCurve.isCompact_cell ⟨δ, hδc, hδi, rfl⟩).diff isOpen_ball
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hmem : ∀ x ∈ K, (A x).2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    (hAim.subset (mem_image_of_mem A hx)).2
  let e₀ : K → Circle × I := fun x => ((A x).1, ⟨(A x).2, hmem x x.2⟩)
  have he₀c : Continuous e₀ :=
    (continuous_fst.comp (hAc.comp_continuous continuous_subtype_val fun x => x.2)).prodMk
      ((continuous_snd.comp
        (hAc.comp_continuous continuous_subtype_val fun x => x.2)).subtype_mk _)
  have he₀b : Function.Bijective e₀ := by
    refine ⟨fun a b h => Subtype.ext (hAi a.2 b.2 (Prod.ext
      (congrArg Prod.fst h : (e₀ a).1 = (e₀ b).1)
      (congrArg (fun p : Circle × I => (p.2 : ℝ)) h : ((e₀ a).2 : ℝ) = (e₀ b).2))), fun p => ?_⟩
    obtain ⟨x, hx, hxp⟩ := hAim.superset (mk_mem_prod (mem_univ p.1) p.2.2)
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [e₀, hxp]
  let e : K ≃ₜ Circle × I := he₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ he₀b)
  have he : ∀ (p : Circle × I) (x : ℂ) (hx : x ∈ K), A x = (p.1, (p.2 : ℝ)) → e.symm p = ⟨x, hx⟩ :=
    fun p x hx h => by
      rw [e.symm_apply_eq]
      have h' : e₀ ⟨x, hx⟩ = p := Prod.ext
        (congrArg Prod.fst h : (A x).1 = p.1) (Subtype.ext (congrArg Prod.snd h :))
      exact h'.symm
  have h1K : ∀ ζ : Circle, (ζ : ℂ) ∈ K := fun ζ =>
    ⟨Or.inl (hcb (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)),
      fun h => (Circle.norm_coe ζ).not_lt (mem_ball_zero_iff.1 h)⟩
  have hδK : ∀ η, δ η ∈ K := fun η => ⟨Or.inr (mem_range_self η),
    fun h => (disjoint_inside (range δ)).le_bot
      ⟨hcb (ball_subset_closedBall h), mem_range_self η⟩⟩
  let L : Circle × I → Sphere2 := fun p => cht.symm (G (e.symm p))
  have hLc : Continuous L :=
    hchtc.comp (G.continuous.comp (continuous_subtype_val.comp e.symm.continuous))
  have hLi : Function.Injective L := fun a b h => by
    have := congrArg cht h
    rw [hright, hright] at this
    exact e.symm.injective (Subtype.ext (G.injective this))
  -- the change of parameter on the second rim
  have hA1' : ∀ η, A (δ η) = ((A (δ η)).1, (1 : ℝ)) := fun η =>
    Prod.ext rfl (hA1.subset (mem_image_of_mem A (mem_range_self η))).2
  let τ : Circle → Circle := fun η => (A (δ η)).1
  have hτc : Continuous τ := continuous_fst.comp (hAc.comp_continuous hδc hδK)
  have hτb : Function.Bijective τ := by
    refine ⟨fun a b h => hδi (hAi (hδK a) (hδK b) ?_), fun ζ => ?_⟩
    · rw [hA1' a, hA1' b, show (A (δ a)).1 = (A (δ b)).1 from h]
    · obtain ⟨_, ⟨η, rfl⟩, hη⟩ := hA1.superset (mk_mem_prod (mem_univ ζ) rfl)
      exact ⟨η, congrArg Prod.fst hη⟩
  let T : Circle ≃ₜ Circle := hτc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective τ hτb)
  let ψ : D ≃ₜ D := Homeomorph.radialExtensionClosedBall
    (Homeomorph.circleSphereHomeomorph.symm.trans
      (T.symm.trans Homeomorph.circleSphereHomeomorph))
  have hψ : ∀ ζ, ψ (rimPoint ζ) = rimPoint (T.symm ζ) := fun ζ => Subtype.ext (by
    rw [Homeomorph.coe_radialExtensionClosedBall]
    exact Homeomorph.radialExtension_of_mem_sphere _ ⟨(ζ : ℂ), ζ.2⟩)
  have hL0 : ∀ ζ, L (ζ, 0) = q (rimPoint ζ) := fun ζ => by
    simp only [L]
    rw [he (ζ, 0) ζ (h1K ζ) (by simpa using hA0 ζ), hG ζ.2]
    simp only [γ]
    rw [show P (ζ : ℂ) = rimPoint ζ from hP (rimPoint ζ), hleft (hqv _)]
  have hL1 : ∀ ζ, L (ζ, 1) = q' (ψ (rimPoint ζ)) := fun ζ => by
    obtain ⟨η, rfl⟩ := T.surjective ζ
    rw [hψ, T.symm_apply_apply]
    simp only [L]
    rw [he (T η, 1) (δ η) (hδK η) (hA1' η)]
    simp only [δ, G.apply_symm_apply, γ']
    rw [show P (η : ℂ) = rimPoint η from hP (rimPoint η),
      hleft (hqv' _ (by simp [rimPoint]))]
  refine ⟨ψ, L, hLc, hLi, hL0, hL1, ?_⟩
  -- the image is the region outside the two open discs
  have hGK : G '' K = Wᶜ \ γ '' ball 0 1 := by
    rw [hK, image_sdiff G.injective, hGball, image_union, ← inside_image, hδr, ← image_comp,
      show (G : ℂ → ℂ) ∘ G.symm = id from funext G.apply_symm_apply, image_id, hcell']
  have hrange : range L = cht.symm '' (G '' K) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (e.symm p).2)
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e ⟨x, hx⟩, by simp only [L, e.symm_apply_apply]⟩
  rw [hrange, hGK]
  ext y
  constructor
  · rintro ⟨z, ⟨hzW, hzγ⟩, rfl⟩ (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · exact hzγ ⟨x, mem_ball_zero_iff.2 hx, by simp only [γ, hP, hxy, hright]⟩
    · by_cases hx0 : (x : ℂ) = 0
      · exact hne z (by rw [← hxy, hv, show x = o from Subtype.ext hx0])
      · exact hzW ⟨x, ⟨mem_ball_zero_iff.2 hx, hx0⟩, by simp only [γ', hP, hxy, hright]⟩
  · intro hy
    have hyv : y ≠ v := fun h => hy (Or.inr ⟨o, by simp [ho], h.symm⟩)
    refine ⟨cht y, ⟨?_, ?_⟩, hleft hyv⟩
    · rintro ⟨a, ha, h⟩
      refine hy (Or.inr ⟨P a, ?_, cht.injOn (hsrc (hP0 a (hbs ha))) (hsrc hyv) h⟩)
      show ‖(P a : ℂ)‖ < 1
      rw [show P a = ⟨a, (hbs ha).1⟩ from dif_pos _]
      exact mem_ball_zero_iff.1 ha.1
    · rintro ⟨a, ha, h⟩
      refine hy (Or.inl ⟨P a, ?_, cht.injOn (hsrc (hqv _)) (hsrc hyv) h⟩)
      show ‖(P a : ℂ)‖ < 1
      rw [show P a = ⟨a, ball_subset_closedBall ha⟩ from dif_pos _]
      exact mem_ball_zero_iff.1 ha

end FloerLinks.Greene

end
