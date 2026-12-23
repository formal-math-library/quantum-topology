/-
The inner side of a long neck in the coordinate of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathSum

/-!
# The inner side of a long neck

The side of the torus of the circle `‖ζ‖ = 1` of a neck of size `l` is the torus off the closed
disc `‖η‖ ≤ l / 4` about the centre, a lift `η` of a point in the neck being `l / (4 ζ)`.  In
these terms the pinch is the weighted lift.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.exists_innerChart`: the identification.
* `FloerAnalysis.Stab.IsShrunkCoordinate.pinchMap_innerChart`: the pinch in it.
-/

open Set Metric Topology Filter HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open FloerAnalysis.PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ}

omit [RiemannSurface X] in
/-- The projection of the point with coordinate `w` at the puncture. -/
theorem torusCoord_symm_div (l : ℝ) (ζ : ℂ) :
    (torusCoordinates.coord 0).symm ((l : ℂ) / ζ) = centredProj (((l / 4 : ℝ) : ℂ) / ζ) := by
  rw [torusCoord_symm_eq]
  push_cast
  exact congrArg centredProj (by ring)

variable (hc : IsShrunkCoordinate c c₀ l)

include hc

/-- The point of the old piece with coordinate `ζ` in the neck. -/
theorem IsShrunkCoordinate.symm_mem_oldMap_source {ζ : ℂ} (h₁ : l < ‖ζ‖) (h₂ : ‖ζ‖ < 4) :
    (c₀.coord 0).symm ζ ∈ (oldMap c).source ∧ (c₀.coord 0).symm ζ ∈ (c₀.coord 0).source ∧
      c₀.coord 0 ((c₀.coord 0).symm ζ) = ζ := by
  have ht : ζ ∈ (c₀.coord 0).target := by rwa [hc.target₀, mem_ball_zero_iff]
  have hv := (c₀.coord 0).right_inv ht
  exact ⟨hc.mem_oldMap_source fun h => by rw [hv] at h; linarith [h.2, hc.pos],
    (c₀.coord 0).map_target ht, hv⟩

/-- The two pieces agree in the overlap. -/
theorem IsShrunkCoordinate.oldMap_symm_eq_newMap {w : ℂ} (h₁ : 1 / 4 < ‖w‖) (h₂ : ‖w‖ < 1) :
    oldMap c ((c₀.coord 0).symm ((l : ℂ) / w)) = newMap c ((torusCoordinates.coord 0).symm w) := by
  have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) h₁
  have hn : ‖(l : ℂ) / w‖ = l / ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.pos.le]
  have hlt : ‖(l : ℂ) / w‖ < 4 * l := by
    rw [hn, div_lt_iff₀ hw0]; nlinarith [hc.pos]
  obtain ⟨hs, h₀, hv⟩ := hc.symm_mem_oldMap_source (ζ := (l : ℂ) / w)
    (by rw [hn, lt_div_iff₀ hw0]; nlinarith [hc.pos]) (by linarith [hc.le_one])
  have hcs : (c₀.coord 0).symm ((l : ℂ) / w) ∈ (c.coord 0).source :=
    (hc.mem_source _).2 ⟨h₀, by rw [hv]; exact hlt⟩
  rw [oldMap_eq_newMap c hs hcs]
  congr 2
  have he := hc.coord_eq _ hcs
  rw [hv] at he
  rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.pos.ne') (he.symm.trans (div_eq_mul_inv _ _)),
    inv_inv]

/-- The neck in the coordinate at the puncture. -/
theorem IsShrunkCoordinate.exists_neckBranch :
    ∃ e : OpenPartialHomeomorph AngleTorus (ModelSurface c),
      e.source = {y | l / 4 < ‖centredLift y‖ ∧ ‖centredLift y‖ < 1 / 4} ∧
      e.target = oldMap c '' ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' {ζ | l < ‖ζ‖ ∧ ‖ζ‖ < 1}) ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target ∧
      ∀ y, e y = oldMap c ((c₀.coord 0).symm ((l : ℂ) / torusCoordinates.coord 0 y)) := by
  set T := torusCoordinates.coord 0 with hT
  set φ := c₀.coord 0 with hφ
  have hTn : ∀ y, ‖T y‖ = 4 * ‖centredLift y‖ := fun y => by
    rw [hT, coord_torusCoordinates, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.pos.ne'
  set U : Set AngleTorus := T.source ∩ T ⁻¹' {w | l < ‖w‖ ∧ ‖w‖ < 1} with hU
  set Z : Set X := φ.source ∩ φ ⁻¹' {ζ | l < ‖ζ‖ ∧ ‖ζ‖ < 1} with hZ
  have hann : IsOpen {w : ℂ | l < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUeq : U = {y | l / 4 < ‖centredLift y‖ ∧ ‖centredLift y‖ < 1 / 4} := by
    ext y
    rw [hU, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hT,
      mem_torusCoordinates_source, ← hT, hTn]
    exact ⟨fun h => ⟨by linarith [h.2.1], by linarith [h.2.2]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1], by linarith [h.2]⟩⟩
  have hinv : ∀ w : ℂ, l < ‖w‖ ∧ ‖w‖ < 1 → l < ‖(l : ℂ) / w‖ ∧ ‖(l : ℂ) / w‖ < 1 := by
    intro w hw
    have h0 : 0 < ‖w‖ := hc.pos.trans hw.1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.pos.le, lt_div_iff₀ h0,
      div_lt_one h0]
    exact ⟨by nlinarith [hc.pos, hw.2], hw.1⟩
  have hZs : ∀ a ∈ Z, a ∈ (oldMap c).source := fun a ha =>
    hc.mem_oldMap_source fun h => by linarith [h.2, ha.2.1, hc.pos]
  have hfwd : ∀ y ∈ U, φ.symm ((l : ℂ) / T y) ∈ Z ∧
      φ (φ.symm ((l : ℂ) / T y)) = (l : ℂ) / T y := fun y hy => by
    obtain ⟨-, h₀, hv⟩ := hc.symm_mem_oldMap_source (hinv _ hy.2).1
      ((hinv _ hy.2).2.trans (by norm_num))
    exact ⟨⟨h₀, by rw [mem_preimage, hv]; exact hinv _ hy.2⟩, hv⟩
  have hbwd : ∀ a ∈ Z, T.symm ((l : ℂ) / φ a) ∈ U ∧ T (T.symm ((l : ℂ) / φ a)) = (l : ℂ) / φ a :=
    fun a ha => by
      have ht : (l : ℂ) / φ a ∈ T.target := by
        rw [hT, torusCoordinates_target, mem_ball_zero_iff]
        linarith [(hinv _ ha.2).2]
      exact ⟨⟨T.map_target ht, by rw [mem_preimage, T.right_inv ht]; exact hinv _ ha.2⟩,
        T.right_inv ht⟩
  have hsm : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y => oldMap c (φ.symm ((l : ℂ) / T y))) y := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T y :=
      (contMDiffOn_of_mem_maximalAtlas (torusCoordinates.coord_mem 0)).contMDiffAt
        (T.open_source.mem_nhds hy.1)
    have hne : T y ≠ 0 := norm_pos_iff.1 (hc.pos.trans hy.2.1)
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => (l : ℂ) / w) (T y) :=
      (contDiffAt_const.div contDiffAt_id hne).contMDiffAt
    obtain ⟨hz, hv⟩ := hfwd y hy
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm ((l : ℂ) / T y) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0)).contMDiffAt
        (φ.open_target.mem_nhds (hv ▸ φ.map_source hz.1))
    exact ((contMDiffOn_oldMap c).1.contMDiffAt
      ((oldMap c).open_source.mem_nhds (hZs _ hz))).comp y ((h3.comp y (h2.comp y h1)))
  have hsm' : ∀ z ∈ oldMap c '' Z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun z => T.symm ((l : ℂ) / φ ((oldMap c).symm z))) z := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (oldMap c).symm (oldMap c a) :=
      (contMDiffOn_oldMap c).2.contMDiffAt
        ((oldMap c).open_target.mem_nhds ((oldMap c).map_source (hZs a ha)))
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ a :=
      (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)).contMDiffAt
        (φ.open_source.mem_nhds ha.1)
    have hne : φ a ≠ 0 := norm_pos_iff.1 (hc.pos.trans ha.2.1)
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => (l : ℂ) / w) (φ a) :=
      (contDiffAt_const.div contDiffAt_id hne).contMDiffAt
    obtain ⟨hu, hv⟩ := hbwd a ha
    have h4 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T.symm ((l : ℂ) / φ a) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (torusCoordinates.coord_mem 0)).contMDiffAt
        (T.open_target.mem_nhds (hv ▸ T.map_source hu.1))
    exact (h4.comp a (h3.comp a h2)).comp_of_eq h1 ((oldMap c).left_inv (hZs a ha))
  let e : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
    { toFun := fun y => oldMap c (φ.symm ((l : ℂ) / T y))
      invFun := fun z => T.symm ((l : ℂ) / φ ((oldMap c).symm z))
      source := U
      target := oldMap c '' Z
      map_source' := fun y hy => ⟨_, (hfwd y hy).1, rfl⟩
      map_target' := by
        rintro _ ⟨a, ha, rfl⟩
        rw [(oldMap c).left_inv (hZs a ha)]
        exact (hbwd a ha).1
      left_inv' := fun y hy => by
        rw [(oldMap c).left_inv (hZs _ (hfwd y hy).1), (hfwd y hy).2, div_div_cancel₀ hl0,
          T.left_inv hy.1]
      right_inv' := by
        rintro _ ⟨a, ha, rfl⟩
        rw [(oldMap c).left_inv (hZs a ha), (hbwd a ha).2, div_div_cancel₀ hl0,
          φ.left_inv ha.1]
      open_source := T.isOpen_inter_preimage hann
      open_target := (oldMap c).isOpen_image_of_subset_source (φ.isOpen_inter_preimage hann) hZs
      continuousOn_toFun := fun y hy => (hsm y hy).continuousAt.continuousWithinAt
      continuousOn_invFun := fun z hz => (hsm' z hz).continuousAt.continuousWithinAt }
  exact ⟨e, hUeq, rfl, fun y hy => (hsm y hy).contMDiffWithinAt,
    fun z hz => (hsm' z hz).contMDiffWithinAt, fun _ => rfl⟩

/-- **The inner side in the coordinate of the torus.** -/
theorem IsShrunkCoordinate.exists_innerChart (hl : 8 * l ≤ 1) :
    ∃ e : OpenPartialHomeomorph AngleTorus (ModelSurface c),
      e.source = {y | l / 4 < ‖centredLift y‖} ∧ e.target = innerSide c c₀ 1 ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target ∧
      EqOn e (newMap c) (newMap c).source ∧
      ∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
        e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ) := by
  obtain ⟨b, hbs, hbt, hb, hb', hbv⟩ := hc.exists_neckBranch
  set T := torusCoordinates.coord 0 with hT
  have : Nonempty AngleTorus := ⟨torusCenter⟩
  have hns : (newMap c).source = {y | (1 : ℝ) / 16 < ‖centredLift y‖} := by
    ext y
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le,
      mem_ofPred_eq]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨e, hes, het, heb, hen, he, he'⟩ := Manifold.exists_openPartialHomeomorph_union b
    (newMap c) hb hb' (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2
    (fun y hy hyn => by
      rw [hbs] at hy
      rw [hns] at hyn
      have hn : ‖T y‖ = 4 * ‖centredLift y‖ := by
        rw [hT, coord_torusCoordinates, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      rw [hbv, hc.oldMap_symm_eq_newMap (by rw [hn]; linarith [hyn.out]) (by linarith [hy.out.2]),
        T.left_inv ((mem_torusCoordinates_source y).2 (by linarith [hy.out.2]))])
    (fun z hz hzn => by
      have hy := b.map_target hz
      rw [hbs] at hy
      have hT' := hbv (b.symm z)
      rw [b.right_inv hz] at hT'
      rw [hbt] at hz
      obtain ⟨a, ⟨ha₀, ha⟩, rfl⟩ := hz
      have haS : a ∈ (oldMap c).source :=
        hc.mem_oldMap_source fun h => by linarith [h.2, ha.1, hc.pos]
      obtain ⟨-, hlt⟩ := hc.norm_lt_of_mem_newMap_target haS hzn
      set w := T (b.symm (oldMap c a)) with hw
      have hwn : ‖w‖ = 4 * ‖centredLift (b.symm (oldMap c a))‖ := by
        rw [hw, hT, coord_torusCoordinates, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have hw0 : 0 < ‖w‖ := by linarith [hy.out.1, hc.pos]
      obtain ⟨hs, h₀, hv⟩ := hc.symm_mem_oldMap_source (ζ := (l : ℂ) / w)
        (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.pos.le, lt_div_iff₀ hw0]
          nlinarith [hc.pos, hy.out.2])
        (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.pos.le, div_lt_iff₀ hw0]
          nlinarith [hy.out.1])
      rw [(oldMap c).injOn haS hs hT', hv, norm_div, Complex.norm_real, Real.norm_of_nonneg
        hc.pos.le, div_lt_iff₀ hw0] at hlt
      rw [hns]
      show (1 : ℝ) / 16 < _
      nlinarith [hc.pos])
  refine ⟨e, ?_, ?_, he, he', hen, fun ζ h₁ h₂ => ?_⟩
  · rw [hes, hbs, hns]
    ext y
    exact ⟨fun h => h.elim And.left fun h => lt_trans (by linarith) h.out,
      fun h => (lt_or_ge ‖centredLift y‖ (1 / 4)).imp (fun h' => ⟨h, h'⟩)
        fun h' => lt_of_lt_of_le (by norm_num) h'⟩
  · rw [het, hbt, innerSide, union_comm]
    ext z
    constructor
    · rintro (h | ⟨a, ⟨ha₀, ha⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, ⟨hc.mem_oldMap_source fun h => by linarith [h.2, ha.1, hc.pos], ha₀,
          mem_ball_zero_iff.2 ha.2⟩, rfl⟩
    · rintro (h | ⟨a, ⟨has, ha₀, ha⟩, rfl⟩)
      · exact Or.inl h
      · by_cases hal : l < ‖c₀.coord 0 a‖
        · exact Or.inr ⟨a, ⟨ha₀, hal, mem_ball_zero_iff.1 ha⟩, rfl⟩
        · exact Or.inl (hc.oldMap_mem_newMap_target has ha₀ (by linarith [hc.pos, not_lt.1 hal]))
  · have hn : ‖(l : ℂ) / ζ‖ = l / ‖ζ‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.pos.le]
    have hζ : 0 < ‖ζ‖ := hc.pos.trans h₁
    have hlt : ‖(l : ℂ) / ζ‖ < 1 := by rw [hn, div_lt_one hζ]; exact h₁
    have hgt : l < ‖(l : ℂ) / ζ‖ := by rw [hn, lt_div_iff₀ hζ]; nlinarith [hc.pos]
    have ht : (l : ℂ) / ζ ∈ T.target := by
      rw [hT, torusCoordinates_target, mem_ball_zero_iff]; linarith
    have hbm : T.symm ((l : ℂ) / ζ) ∈ b.source := by
      have hn' : ‖T (T.symm ((l : ℂ) / ζ))‖ = 4 * ‖centredLift (T.symm ((l : ℂ) / ζ))‖ := by
        rw [hT, coord_torusCoordinates, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      rw [T.right_inv ht] at hn'
      rw [hbs]
      exact ⟨by linarith, by linarith⟩
    rw [← torusCoord_symm_div, heb hbm, hbv, T.right_inv ht,
      div_div_cancel₀ (Complex.ofReal_ne_zero.2 hc.pos.ne')]

/-- **The pinch in the coordinate of the inner side** is the weighted lift. -/
theorem IsShrunkCoordinate.pinchMap_innerChart {B r : ℝ} {β : ℂ → ℝ} (hβ : IsNeckCutoff β B r)
    (hlr : 4 * l ≤ r) {e : OpenPartialHomeomorph AngleTorus (ModelSurface c)}
    (hes : e.source = {y | l / 4 < ‖centredLift y‖}) (hen : EqOn e (newMap c) (newMap c).source)
    (hed : ∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
      e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ))
    {y : AngleTorus} (hy : y ∈ e.source) :
    pinchMap c (neckFunction c₀ β l) (e y) = centredProj (squeezeLift (l / 4) β y) := by
  rw [hes] at hy
  have hl4 : 0 < l / 4 := by linarith [hc.pos]
  have hη : 0 < ‖centredLift y‖ := hl4.trans hy.out
  by_cases hyn : y ∈ (newMap c).source
  · rw [hen hyn, pinchMap_newMap c _ hyn, squeezeLift, hβ.eq_one, Complex.ofReal_one, one_mul,
      centredProj_centredLift]
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le] at hyn
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl4.le, div_le_iff₀ hη]
    nlinarith [hc.pos, hβ.pos]
  rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_not] at hyn
  set ζ : ℂ := ((l / 4 : ℝ) : ℂ) / centredLift y with hζ
  have hn : ‖ζ‖ = (l / 4) / ‖centredLift y‖ := by
    rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hl4.le]
  have h₁ : l < ‖ζ‖ := by rw [hn, lt_div_iff₀ hη]; nlinarith [hc.pos]
  have h₂ : ‖ζ‖ < 1 := by rw [hn, div_lt_one hη]; exact hy.out
  have hinv : ((l / 4 : ℝ) : ℂ) / ζ = centredLift y :=
    div_div_cancel₀ (Complex.ofReal_ne_zero.2 hl4.ne')
  obtain ⟨hs, h₀, hv⟩ := hc.symm_mem_oldMap_source h₁ (by linarith)
  have h := hed ζ h₁ h₂
  rw [hinv, centredProj_centredLift] at h
  rw [h, hc.pinchMap_eq_centredProj hβ hlr hs h₀, hv, hinv, squeezeLift, ← hζ]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
