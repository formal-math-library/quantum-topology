/-
Handle slides do not change the value of a Kirby tangle.
-/
import Canon.Lemmas.Kirby.DiskValue.BoxedLine
import Canon.Lemmas.Kirby.DiskValue.CabledRings
import Canon.Lemmas.Kirby.DiskValue.ExistsPosition
import Canon.Lemmas.Kirby.DiskValue.LoopComponent
import Canon.Lemmas.Kirby.DiskValue.PushValue
import Canon.Lemmas.Kirby.DiskValue.SlidPoints
import Canon.Lemmas.Kirby.DiskValue.TurnedContent
import Canon.Lemmas.Kirby.EmbeddedTangle.ThinSlide

/-!
# The value of slides

A component of a Kirby tangle slides over a closed one.  This component gets the colour of two
strands, and two strands take its place.  One of them is its parallel, which is joined to the
component that slides.

## Main results

* `Kirby.CubeTangle.IsSlide.exists_hasArrow`: a slide does not change the value.
-/

open CategoryTheory MonoidalCategory Set Filter TangleB
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyCable FurtherNotions.KirbyPlug
open FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyValue
open scoped ContDiff Topology

noncomputable section

namespace Kirby

open DiskValue

attribute [local instance] KirbyValue.rightRigidCategory

/-- **Slides** do not change the value. -/
theorem CubeTangle.IsSlide.exists_hasArrow {N : ℕ} {X Y : Finset ℝ} {K K' : CubeTangle X Y}
    (h : K.IsSlide K') : ∃ f, HasArrow (handles KirbyValue.isRibbon_twist kirbyRings N)
        K.toKirbyTangle.toFramedTangleB K.disks f ∧
      HasArrow (handles KirbyValue.isRibbon_twist kirbyRings N)
        K'.toKirbyTangle.toFramedTangleB K'.disks f := by
  obtain ⟨a, c, d, r, s, h, U, ha, ⟨hr, hs, hh⟩, hU, hUo, hUd, hKU, haU, haU', hd, hu⟩ := h
  obtain ⟨A, Θ, P, Q, D, m, n, Δ, Ω, Z, i, dir, y, μ, β₀, ψ, hAa, hΘ, hΘU, hP, hQ, h0, hD, hf, htan,
    hΔ, hw, hw₀, hdisj, hΩ₀, hZ₀, hi, hdir, hy, hμ, hrow, hpos₀⟩ :=
    exists_isInPosition (S := (strands 1 : KirbyFeet N)) rfl ha hr hs hh hU hUo hUd
      hKU haU haU'
  obtain ⟨β, hβ0, hpos⟩ := hpos₀.exists_pos
  -- the drawing
  have hG : ContDiff ℝ ∞ (toCube ∘ Θ 1) := contDiff_toCube.comp (hΘ.contDiff 1)
  have hGi : Function.Injective (toCube ∘ Θ 1) := injective_toCube.comp (hΘ.bijective 1).1
  have hGd : ∀ q, 0 < det3 (fderiv ℝ (toCube ∘ Θ 1) q (1, 0, 0))
      (fderiv ℝ (toCube ∘ Θ 1) q (0, 1, 0)) (fderiv ℝ (toCube ∘ Θ 1) q (0, 0, 1)) := fun q => by
    refine det3_comp_pos ((hΘ.contDiff 1).differentiable (by simp) q)
      (contDiff_toCube.differentiable (by simp) _) ?_ ?_
    · rw [det3_eq_det]
      exact hΘ.det_fderiv_pos 1 q
    · norm_num [fderiv_toCube, det3]
  have hGo : MapsTo (toCube ∘ Θ 1) (openBox 1 1) openCube := fun p hp =>
    toCube_mem_openCube_iff.2 (hΘ.mapsTo 1 hp)
  have himg : Prod.fst '' D.figure.1 = toCube ∘ Θ 1 '' K.undotted := by
    have h1 := congrArg (Prod.fst '' ·) hf
    simp only [image_image] at h1
    rw [h1, CubeTangle.undotted, ← CubeTangle.image_fst_halfPlanes, image_image]
    rfl
  have h0' := (Diagram.coupons_eq_zero_iff_figure D).1 h0
  -- the windows
  have hw' : ∀ l, IsWindow D.figure (Option.elim l (slideDisk c d r s h)
      fun k => toCube ∘ Θ 1 '' Δ k) (Ω l) (Z l) := by
    rintro (_ | k)
    exacts [hw₀, hw k]
  have hΩ : IsCubes Ω := ⟨fun l => (hw' l).contDiff, fun l => (hw' l).injOn,
    fun l => (hw' l).mem_openCube, fun l => (hw' l).det_pos, hdisj⟩
  -- the closed component
  have hA0 : (fun t => A (t, 0, 0)) = fun t => a (t, 0) :=
    funext fun t => (hAa t 0 ⟨le_rfl, zero_le_one⟩).1
  have hCK : (range fun t => A (t, 0, 0)) ∈ K.closedComponents := by
    rw [hA0]
    exact ha.2.2.1
  have hCK' : (range fun t => A (t, 0, 0)) ⊆ K.undotted := by
    rw [hA0]
    exact ha.2.2.2.1.ge.trans inter_subset_left
  obtain ⟨hC, hCo⟩ := isLoop_image hCK hG.continuous hGi hGo himg
  rw [← range_comp] at hC hCo
  have hmid : ∀ y ∈ Icc (0 : ℝ) 1, Ω none (1 / 2, y, 1 / 2) =
      toCube (Θ 1 (c - 15 / 4 * r + 11 / 2 * r * y, 0, d)) := fun y hy => by
    rw [hΩ₀, hΘU]
    · simp [slideWindow, toCube]
    · rw [abs_lt]
      constructor <;> simp only <;> nlinarith [hy.1, hy.2]
    · simpa using by positivity
    · simpa using by positivity
  have htime : ∀ t, ∃ t' ∈ Ico (-1 : ℝ) 3, ∀ p, A (t, p) = A (t', p) := fun t => by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 4) t (-1)
    refine ⟨t + k • 4, ⟨hk.1, hk.2.trans_eq (by norm_num)⟩, fun p => ?_⟩
    exact (Function.Periodic.zsmul (f := fun t => A (t, p)) (fun t => hpos.periodic t p) k t).symm
  -- the component of the colour of two strands
  obtain ⟨δ, hδ, hZδ⟩ := exists_margin Z
  have hW : (Z none).evalObj = strands 1 ⊗ strands 1 := by
    rw [Boundary.evalObj, ← (Z none).eq_pointList
      (l := [((1 / 2, 3 / 22), (1, 0), strands 1, false),
        ((1 / 2, 19 / 22), (1, 0), strands 1, false)])
      (List.pairwise_pair.2 (Or.inl (by norm_num))) fun c => by simp [hZ₀]]
    rfl
  obtain ⟨R₀, R, hR₀, hR, hv⟩ := exists_isRinged_insert hP hQ h0 hD hw' hdisj hδ hZδ hW
  have hC₀ : Ω none (1 / 2, 3 / 22, 1 / 2) ∈ range ((toCube ∘ Θ 1) ∘ fun t => A (t, 0, 0)) := by
    refine ⟨0, (hmid _ (by norm_num)).trans ?_ |>.symm⟩
    rw [Function.comp_apply, (hAa 0 0 (by norm_num)).1, haU 0 (by norm_num) 0 (by norm_num)]
    norm_num
    ring_nf
  have hC₁ : Ω none (1 / 2, 19 / 22, 1 / 2) ∉ range ((toCube ∘ Θ 1) ∘ fun t => A (t, 0, 0)) := by
    rintro ⟨t, ht⟩
    obtain ⟨t', ht', h1⟩ := htime t
    have h2 := hGi (ht.trans (hmid _ (by norm_num)))
    simp only [h1, (hAa t' 0 (by norm_num)).1] at h2
    rcases le_total t' 1 with h3 | h3
    · rw [haU t' ⟨ht'.1, h3⟩ 0 (by norm_num)] at h2
      have h4 := congrArg Prod.fst h2
      simp only at h4
      nlinarith
    · refine haU' t' ⟨h3, ht'.2.le⟩ 0 (by norm_num) (h2 ▸ hU ▸ ⟨?_, ?_, ?_⟩)
      · rw [abs_lt]
        constructor <;> simp only <;> nlinarith
      · simpa using hs
      · simpa using hh
  obtain ⟨Z', R', hw₂, hZ', hR', hv'⟩ := exists_doubled hP hQ (i₀ := none) h0 hD hw' hdisj hδ hZδ
    (by convert hR) hC hZ₀ (by norm_num) rfl hC₀ hC₁
  -- the width of the boxes
  have key : ∀ {p : ℝ → Prop}, (∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, p ε) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε :=
    fun ⟨_, h, H⟩ => mem_of_superset (Ioo_mem_nhdsGT h) H
  have e₁ := key (hpos.exists_isBoxed (by norm_num) hG hGi hGd hΩ (fun l => (hw' l).level)
    (fun s => hCo ⟨s, rfl⟩) (K.isClosed_undotted_diff hCK) fun s h => h.2 ⟨s, rfl⟩)
  choose ρ hρ hΔρ hZρ using fun l => (hw₂ l).disk
  have e₂ := fun l => key (exists_isCabledRow (s := {j | i j = l}) (dir := dir) (y := y) (μ := μ)
    (δ := δ) (ρ := ρ l) (hw₂ l).isCentred (fun a ha => ⟨by
      rw [hZ' l] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hZδ l b hb, hZρ l a ha⟩) (fun j _ => (hpos.isPassage j).pos.1) (hpos.injOn_place hGi l)
    (by
      rintro j rfl
      obtain ⟨b, hb, hb1, hb2⟩ := hrow j
      rw [hZ']
      refine ⟨b, hb, ?_⟩
      dsimp only
      rw [if_pos ⟨ψ j 0, by rw [hb1]; exact hpos.apply_eq j⟩, hb2, ← hb1]
      exact Prod.ext (Prod.ext ((hw' _).isCentred b hb).1 rfl)
        (Prod.ext ((hw' _).isCentred b hb).2 rfl)))
  have e₃ : ∀ l, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * β l ∈ Ioc (0 : ℝ) 1 := fun l => by
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.2 (hβ0 l))] with ε hε
    exact ⟨mul_pos hε.1 (hβ0 l), ((lt_div_iff₀ (hβ0 l)).1 hε.2).le⟩
  obtain ⟨ε, ⟨⟨θ, hb⟩, hrows, hβ⟩, hε⟩ := ((e₁.and ((eventually_all.2 e₂).and
    (eventually_all.2 e₃))).and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  choose W hWc hW' hWρ hWp using hrows
  -- the thin slide
  obtain ⟨K₁, hK₁, hd₁, hu₁⟩ :=
    CubeTangle.exists_thin_slide ha hr hs hh hU hUo hUd haU haU' hd hu hε
  -- the contents of the box
  obtain ⟨X₀, K₀, P₀, hP₀, F₀, hu₀, hp₀, h0₀, hc₀, hf₀, hv₀⟩ :=
    exists_turned_content (handles KirbyValue.isRibbon_twist kirbyRings N)
      (y₀ := 3 / 22) (y₁ := 3 / 22 + 4 / 11 * ε) (y₂ := 19 / 22) (by norm_num)
      (by linarith [hε.1]) (by linarith [hε.2]) (by norm_num)
  have hi₀ : {j | i j = none} = {0} := Set.ext hi
  obtain rfl : P₀ = W none := by
    refine (Boundary.mk.injEq ..).mpr ?_
    rw [hp₀, hWp none, hZ' none, hZ₀, hi₀, biUnion_singleton, image_pair, if_pos hC₀, if_neg hC₁,
      hy, hdir, hμ]
    have h1 : 3 / 22 - outward false * (ε * (4 / 11)) = 3 / 22 + 4 / 11 * ε := by
      simp only [outward, Bool.false_eq_true, if_false]
      ring
    rw [h1]
    ext b
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · refine Or.inl ⟨Or.inr rfl, ?_⟩
        rintro _ rfl
        norm_num [hy]
    · rintro (⟨rfl | rfl, h2⟩ | rfl | rfl)
      · exact absurd hy.symm (h2 0 rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hθ := isRibbon_twistIso (handles KirbyValue.isRibbon_twist kirbyRings N)
    KirbyValue.isRibbon_twist
  have hμ0 : ∀ j, 0 < μ j := fun j => (hpos.isPassage j).pos.1
  have hy0 : ∀ j, y j ∈ Ioo (0 : ℝ) 1 := fun j => (hpos.isPassage j).mem
  have hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1 := fun j =>
    ((hW' (i j)).range_subset j rfl).trans (Ioo_subset_Ioo hδ.1.le (by linarith [hδ.1]))
  have hWcol : ∀ k, ∀ b ∈ (W (some k)).pts, b.2.2.1 = strands 1 := fun k b hbW => by
    obtain ⟨h1, h2⟩ | h1 := (hWp (some k)).le hbW
    · obtain ⟨b, hbZ, rfl⟩ := (hZ' (some k)).le h1
      refine (if_neg ?_).trans ((hw' (some k)).colour_eq hD b hbZ)
      rintro ⟨t, ht⟩
      obtain ⟨j, hj, h3⟩ := hb.exists_place hμ0 hβ hrange hy0 (fun l => (hw' l).injOn) hdisj
        (Ioo_subset_Icc_self ((Z (some k)).mem_openSquare b hbZ).2) ht
      exact h2 j hj h3.symm
    · obtain ⟨j, hj, rfl | rfl⟩ := mem_iUnion₂.1 h1 <;> rfl
  -- the component in the boxes
  have hAd : ∀ p, DifferentiableAt ℝ A p := fun p => hpos.contDiff.differentiable (by simp) p
  have hGd' : ∀ p, DifferentiableAt ℝ (toCube ∘ Θ 1) p := fun p => hG.differentiable (by simp) p
  have hline : ∀ k, MeetsIn R'.figure ((toCube ∘ Θ 1) ∘ A ∘ tubeCoord (θ k) ε)
      (lineFigure (3 / 4) (strands 2 : KirbyFeet N) true (Icc 0 1)) := fun k => by
    rw [hR']
    refine hb.meetsIn_lineFigure hpos.contDiff hG hGi ?_ (fun t => ?_) (fun z hz t ht => ?_) hw' hμ0
      (fun l => ⟨hβ0 l, (hβ l).2⟩) hrange (fun j j' hj hne => (hW' (i j')).disjoint hj rfl hne) hδ k
    · rw [himg, sdiff_union_of_subset hCK']
    · obtain ⟨x, hx⟩ := (hAa t 0 (by norm_num)).2
      refine ⟨-x, ?_⟩
      rw [fderiv_comp _ (hGd' _) (hAd _), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← map_smul, ← map_add, hx, neg_smul, add_neg_cancel_right,
        hf]
      exact ⟨_, mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard (hCK' ⟨t, rfl⟩), rfl⟩
    · obtain ⟨x, hx, h1⟩ := htan z hz t (by rw [ht, ← congrFun hA0 t]; rfl)
      have h2 : HasDerivAt (fun t => toCube (Θ 1 (a (t, 0))))
          (fderiv ℝ ((toCube ∘ Θ 1) ∘ A) (t, 0, 0) (1, 0, 0)) t := by
        rw [show (fun t => toCube (Θ 1 (a (t, 0)))) = ((toCube ∘ Θ 1) ∘ A) ∘ fun t => (t, 0) from
          funext fun t => congrArg (toCube ∘ Θ 1) (congrFun hA0 t).symm]
        exact ((hGd' _).comp (t, (0 : ℝ × ℝ)) (hAd _)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ × ℝ)))
      exact ⟨x, hx, h2.deriv ▸ h1⟩
  -- two strands in place of the component
  obtain ⟨D₂, R₂, hring, hv₂, hD₂⟩ := exists_cabled_rings hP hQ h0 hD hw' hdisj hb hμ0 hβ hy0 hw₂
    hδ hR' (fun k => if_neg (Option.some_ne_none k)) hline hWc hW' hWcol
    (fun k => ⟨ρ (some k), hρ (some k), hΔρ (some k), hWρ (some k)⟩) h0₀ hc₀
    ((if_pos rfl).trans hv₀.symm)
  have hf₂ : framedPoints D₂.figure =
      pushPair (toCube ∘ Θ 1) '' halfPlanes K₁.toKirbyTangle.toFramedTangleB := by
    refine framedPoints_eq_of_slide hr hs hh hU hε hpos hCK'
      (fun t ht u hu => (hAa t u hu).1.trans (haU t ht u hu))
      (fun t ht u hu => (hAa t u hu).1 ▸ haU' t ht u hu) (fun t u hu => (hAa t u hu).2) hKU ?_ hG
      hGi hGd (fun q h1 h2 h3 => congrArg toCube (hΘU q h1 h2 h3)) hf hw' hΩ₀ hdisj hb
      (fun k => hWc (some k)) (fun k => ?_) hu₀ hf₀ hD₂
    · simp only [hu₁, fun t => (hAa t ε (Ioo_subset_Icc_self hε)).1]
    · rw [hWp, hZ', image_union]
      ext p
      constructor
      · rintro (⟨_, ⟨⟨b, hbZ, rfl⟩, -⟩, rfl⟩ | ⟨b, h1, rfl⟩)
        · exact Or.inl ⟨b, hbZ, rfl⟩
        · obtain ⟨j, hj, rfl | rfl⟩ := mem_iUnion₂.1 h1
          · obtain ⟨b, hbZ, h2, -⟩ := hrow j
            rw [mem_ofPred_eq] at hj
            rw [hj] at hbZ
            exact Or.inl ⟨b, hbZ, Prod.ext ((hw' _).isCentred b hbZ).1 h2⟩
          · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨b, hbZ, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases h1 : ∃ j, i j = some k ∧ b.1.2 = y j
          · obtain ⟨j, hj, h1⟩ := h1
            exact Or.inr ⟨_, mem_iUnion₂.2 ⟨j, hj, Or.inl rfl⟩,
              Prod.ext ((hw' _).isCentred b hbZ).1.symm h1.symm⟩
          · exact Or.inl ⟨_, ⟨⟨b, hbZ, rfl⟩, fun j hj h2 => h1 ⟨j, hj, h2⟩⟩, rfl⟩
        · exact Or.inr ⟨_, mem_iUnion₂.2 ⟨j, hj, Or.inr rfl⟩, rfl⟩
  refine ⟨Arrow.mk (R₀.presentedVal hθ hP hQ), ⟨Θ, P, Q, hP, hQ, D, R₀, hΘ, hf, ?_, rfl⟩,
    hK₁.hasArrow ⟨Θ, P, Q, hP, hQ, D₂, R₂, hΘ, hf₂, ?_, ?_⟩⟩
  · rw [hΔ, ← range_comp]
    exact hR₀
  · rw [hd₁, hΔ, ← range_comp]
    exact hring
  · exact congrArg Arrow.mk (hv₂.trans (hv'.trans hv))

end Kirby

end
