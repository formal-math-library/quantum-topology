/-
The flat maps of a birth and of a death as tangle maps by a disc.
-/
import Canon.Lemmas.FloerLinks.Adapted.Fitting
import Canon.Lemmas.FloerLinks.FlatMap.Diamond
import Canon.Lemmas.FloerLinks.FlatMap.TangleMap
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Reidemeister.CurlPieceDiscs

/-!
# The sheets of births and deaths

A diamond born or dead in a disc that a diagram does not meet has a flat map whose piece is a
cylinder over the diamond closed by a cone, a disc.  The diagram may have quadrilaterals of
crossings on the rim of the disc: the step is made in a smaller disc and enlarged, which keeps the
shape of the piece.  So the maps of both are tangle maps by discs.

## Main results

* `FloerLinks.MorseFlat.agreeOutside_addDiamond_of_fitsDisc`: the two diagrams agree outside.
* `FloerLinks.MorseFlat.isMoveShape_zero`: the diagram has no arc in the disc.
* `FloerLinks.MorseFlat.exists_isTangleMap_birth`, `exists_isTangleMap_death`: the maps.
-/

open GlFoam FoamCat FoamCat.DrawnCurves FoamCat.RoundCircle
open Set

noncomputable section

namespace FloerLinks.MorseFlat

variable {c : ℝ × ℝ} {l R : ℝ} {D : DrawnDiagram} {ccw : Bool} {N : ℕ} (hl : 0 < l) (hlR : l < R)
  (hD : MissesDisc D (roundDisc c l))
  (hempty : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) (roundDisc c R))
  (hfit : FitsDisc D (roundDisc c R) D.numCrossings) (hu : D.IsUncoloured)

include hl hlR hempty hfit in
/-- A smaller disc is missed by the diagram. -/
theorem exists_missesDisc_between :
    ∃ r, l < r ∧ roundDisc c r ⊆ roundDisc c R ∧ MissesDisc D (roundDisc c r) := by
  have hsub : roundDisc c ((l + R) / 2) ⊆ interior (roundDisc c R) := fun p hp =>
    lt_mem_interior (lt_of_le_of_lt hp
      (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero))
  exact ⟨(l + R) / 2, by linarith, hsub.trans interior_subset, fun e =>
    (hempty e).mono_right (hsub.trans interior_subset), fun x =>
    (disjoint_iff_inter_eq_empty.2 (hfit.2.2.1 x x.2)).mono_right hsub⟩

include hl hlR hempty hfit hu in
/-- **The diagram and the one with the diamond agree outside the disc.** -/
theorem agreeOutside_addDiamond_of_fitsDisc :
    AgreeOutside D (addDiamond c l D ccw hl hD) (roundDisc c R) D.numCrossings := by
  obtain ⟨r, hlr, hsub, hDr⟩ := exists_missesDisc_between hl hlR hempty hfit
  exact Adapted.agreeOutside_of_subset (agreeOutside_addDiamond hl hlr.le hD hDr hu)
    (strictConvex_roundDisc c R) (isCompact_roundDisc c R) hfit hsub le_rfl

include hempty in
/-- The diagram has no segment in the disc. -/
theorem not_inDisc_of_disjoint (e : Fin D.numEdges) : ¬ InDisc D (roundDisc c R) e := fun h =>
  disjoint_left.1 (hempty e) (left_mem_segment ℝ _ _) h.1

include hempty in
/-- The diagram has no arc in the disc. -/
theorem isMoveShape_zero : IsMoveShape D (roundDisc c R) D.numCrossings 0 0 := by
  refine ⟨rfl, ?_, fun e h => absurd h (not_inDisc_of_disjoint hempty e),
    fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  rw [show {e | InDisc D (roundDisc c R) e ∧ ∀ e', D.head e' = D.tail e →
      ¬InDisc D (roundDisc c R) e'} = ∅ from eq_empty_iff_forall_notMem.2 fun e h =>
    not_inDisc_of_disjoint hempty e h.1, ncard_empty]

include hempty in
/-- The diagram does not touch the rim. -/
theorem touchesRimAtEnds_of_disjoint : TouchesRimAtEnds D (roundDisc c R) := fun e h =>
  absurd h (not_inDisc_of_disjoint hempty e)

include hlR hempty in
/-- The diamond does not touch the rim. -/
theorem touchesRimAtEnds_addDiamond :
    TouchesRimAtEnds (addDiamond c l D ccw hl hD) (roundDisc c R) := by
  intro e he
  change Fin (D.numEdges + 4) at e
  induction e using Fin.addCases with
  | left e =>
    refine absurd ?_ (not_inDisc_of_disjoint hempty e)
    simpa [InDisc, addDiamond, newTail, newHead] using he
  | right j =>
    have h : ∀ (b : Bool) i, place c l (corner (if b then i else -i)) ∈ interior (roundDisc c R) :=
      fun b i => diamondPolygon_mem_interior hl hlR b i
    refine ⟨.inl ?_, .inl ?_⟩ <;> cases ccw <;>
      simp only [addDiamond, newTail, newHead, Fin.addCases_right] <;>
      first
      | exact h true (j + 1)
      | exact h true j

/-- The plane diamond. -/
theorem convex_taxi_le_one : Convex ℝ {v : ℝ × ℝ | taxi v ≤ 1} := by
  have h := ((((convexOn_norm convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).add
    ((convexOn_norm convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ ℝ))).convex_le (1 : ℝ))
  simpa [taxi, Real.norm_eq_abs] using h

/-- It is compact. -/
theorem isCompact_taxi_le_one : IsCompact {v : ℝ × ℝ | taxi v ≤ 1} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_taxi continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun v hv => by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans hv)

include hl in
/-- A cylinder over the diamond between the heights `5 / 8` and `5 / 8 + σ`, closed by a cone at the
first: read from the plane diamond, it is a disc. -/
theorem isDisc_cap {σ s : ℝ} (hs : 0 < s) (hsσ : s < |σ|) {A : Set Space}
    (hA : A = {x | ∃ r ∈ Icc (0 : ℝ) 1, x.2 = 5 / 8 + σ * r ∧
      taxi (x.1 - c) = l * min 1 (|σ| * r / s)}) :
    IsPreconnected A ∧ Nonempty (A ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  set k := s / |σ|
  have hσ : (0 : ℝ) < |σ| := hs.trans hsσ
  have hk : 0 < k := div_pos hs hσ
  let f : ℝ × ℝ → Space := fun v => (c + (l / max (taxi v) k) • v, 5 / 8 + σ * taxi v)
  have hmax : ∀ v, 0 < max (taxi v) k := fun v => lt_max_of_lt_right hk
  have hf : Continuous f := by
    refine (continuous_const.add ((continuous_const.div (continuous_taxi.max continuous_const)
      fun v => (hmax v).ne').smul continuous_id)).prodMk ?_
    exact continuous_const.add (continuous_const.mul continuous_taxi)
  have hinj : InjOn f {v | taxi v ≤ 1} := by
    intro v _ w _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have ht : taxi v = taxi w := mul_left_cancel₀ (abs_pos.1 hσ) (add_left_cancel h₂)
    rw [ht] at h₁
    exact smul_right_injective _ (div_pos hl (hmax w)).ne' (add_left_cancel h₁)
  have hmin : ∀ r, 0 ≤ r → r / max r k = min 1 (|σ| * r / s) := fun r hr => by
    have e : |σ| * r / s = r / k := by
      simp only [k]
      field_simp
    rw [e]
    rcases le_total r k with h | h
    · rw [max_eq_right h, min_eq_right ((div_le_one hk).2 h)]
    · rw [max_eq_left h, div_self (hk.trans_le h).ne', min_eq_left ((one_le_div hk).2 h)]
  have himage : f '' {v | taxi v ≤ 1} = A := by
    rw [hA]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨taxi v, ⟨taxi_nonneg v, hv⟩, rfl, ?_⟩
      show taxi (c + (l / max (taxi v) k) • v - c) = _
      rw [add_sub_cancel_left, taxi_smul (div_pos hl (hmax v)).le, div_mul_eq_mul_div,
        mul_div_assoc, hmin _ (taxi_nonneg v)]
    · rintro ⟨r, ⟨hr₀, hr₁⟩, ht, hq⟩
      have hm : 0 < max r k := lt_max_of_lt_right hk
      have hv : taxi ((max r k / l) • (x.1 - c)) = r := by
        rw [taxi_smul (div_pos hm hl).le, hq, ← hmin r hr₀]
        field_simp
      refine ⟨(max r k / l) • (x.1 - c), hv.trans_le hr₁, ?_⟩
      refine Prod.ext ?_ ?_
      · show c + (l / max (taxi _) k) • _ = x.1
        rw [hv, smul_smul, show l / max r k * (max r k / l) = 1 by field_simp, one_smul,
          add_sub_cancel]
      · show 5 / 8 + σ * taxi _ = x.2
        rw [hv, ht]
  have hne : (interior {v : ℝ × ℝ | taxi v ≤ 1}).Nonempty :=
    ⟨0, interior_maximal (t := {v | taxi v < 1}) (fun v hv => le_of_lt (show taxi v < 1 from hv))
      (isOpen_lt continuous_taxi continuous_const) (by simp [taxi])⟩
  rw [← himage]
  exact ⟨convex_taxi_le_one.isPreconnected.image _ hf.continuousOn,
    nonempty_homeomorph_ball convex_taxi_le_one isCompact_taxi_le_one hne hf hinj⟩

include hl in
/-- **The piece of a birth is a disc.** -/
theorem isDisc_birthPiece {s : ℝ} (hs : 0 < s) (hs8 : s < 1 / 8) :
    IsPreconnected (birthPiece c l s) ∧
      Nonempty (birthPiece c l s ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  refine isDisc_cap (c := c) hl (σ := 3 / 8) hs (by rw [abs_of_pos] <;> linarith) ?_
  · ext x
    simp only [birthPiece, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, hq⟩
      refine ⟨(x.2 - 5 / 8) / (3 / 8), ⟨by linarith, by linarith⟩, by ring, ?_⟩
      rw [hq, abs_of_pos (by norm_num)]
      congr 2
      ring
    · rintro ⟨r, ⟨hr₀, hr₁⟩, ht, hq⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hq, abs_of_pos (by norm_num), ht]
      congr 2
      ring

include hl in
/-- **The piece of a death is a disc.** -/
theorem isDisc_deathPiece {s : ℝ} (hs : 0 < s) (hs8 : s < 1 / 8) :
    IsPreconnected (deathPiece c l s) ∧
      Nonempty (deathPiece c l s ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  have hσ : |(-(5 / 8) : ℝ)| = 5 / 8 := by norm_num
  refine isDisc_cap (c := c) hl (σ := -(5 / 8)) hs (by linarith) ?_
  · ext x
    simp only [deathPiece, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, hq⟩
      refine ⟨(5 / 8 - x.2) / (5 / 8), ⟨by linarith, by linarith⟩, by ring, ?_⟩
      rw [hq, hσ]
      congr 2
      ring
    · rintro ⟨r, ⟨hr₀, hr₁⟩, ht, hq⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hq, hσ, ht]
      congr 2
      ring

/-- A flat map in a larger disc, with the piece of a disc in the smaller, is one by discs. -/
theorem exists_isTangleMap_of_isLevelMap {E E' : DrawnDiagram} {U₀ : Set (ℝ × ℝ)}
    {P : Fin 4 → ℝ × ℝ} {C : ℝ × ℝ} (h : IsFlatStep E E' U₀ P C)
    (hA : AgreeOutside E E' (roundDisc c R) E.numCrossings) (hsub : U₀ ⊆ roundDisc c R)
    {d : ℤ} {F : GradedChainMap N E E' d} {T₀ : LocalTerm N} (hF : h.IsLevelMap T₀ F)
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow E (P (i - 1)) (P i))
      (edgeFlow E (P i) (P (i + 1))))
    (hnone : discSupport E (roundDisc c R) ∩ FlatMap.rimPoints E U₀ = ∅)
    (hdisc : IsPreconnected T₀.support ∧
      Nonempty (T₀.support ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) :
    ∃ (T : LocalTerm N) (G : GradedChainMap N E E' d), IsFlatMap (roundDisc c R) T G ∧
      T.IsDiscs False ∧ TangleMaps.IsTangleMap (roundDisc c R) E.numCrossings G := by
  obtain ⟨T, G, hG, -, φ, ψ, hφ⟩ := IsFlatStep.IsLevelMap.exists_enlarge h hA hsub hF hd
  refine ⟨T, G, hG.isMap, ?_, (h.enlarge hA hsub).isTangleMap hd hG.isMap hG.component_eq⟩
  obtain ⟨m, -, -, -, hcoeff, hdots, -⟩ := id hG.isMap
  rw [hnone, empty_prod, union_empty] at hφ
  let e : T.support ≃ₜ T₀.support :=
    { toFun := hφ.mapsTo.restrict _ _ _
      invFun := hφ.mapsTo'.restrict _ _ _
      left_inv := fun x => Subtype.ext (hφ.leftInvOn x.2)
      right_inv := fun x => Subtype.ext (hφ.rightInvOn x.2)
      continuous_toFun := hφ.continuousOn.mapsToRestrict hφ.mapsTo
      continuous_invFun := hφ.continuousOn'.mapsToRestrict hφ.mapsTo' }
  obtain ⟨hconn, ⟨b⟩⟩ := hdisc
  have hT : IsPreconnected T.support := by
    have := isPreconnected_iff_preconnectedSpace.1 hconn
    have h := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [e.symm.surjective.range_comp, Subtype.range_coe] at h
  refine ⟨hcoeff, hdots, fun x hx => ⟨?_, fun h => h.elim⟩⟩
  rw [hT.connectedComponentIn hx]
  exact ⟨e.trans b⟩

include hl hlR hempty hfit hu in
/-- **The flat map of a birth is a tangle map by a disc.** -/
theorem exists_isTangleMap_birth :
    ∃ (T : LocalTerm N) (F : GradedChainMap N D (addDiamond c l D ccw hl hD) (1 - (N : ℤ))),
      IsFlatMap (roundDisc c R) T F ∧ T.IsDiscs False ∧
        TangleMaps.IsTangleMap (roundDisc c R) D.numCrossings F := by
  obtain ⟨r, hlr, hsub, hDr⟩ := exists_missesDisc_between hl hlR hempty hfit
  obtain ⟨s, T, F, hs, hs8, -, -, hsupp, hlevel⟩ :=
    exists_isFlatMap_birth (N := N) (ccw := ccw) hl hlr hD hDr hu
  refine exists_isTangleMap_of_isLevelMap _
    (agreeOutside_addDiamond_of_fitsDisc hl hlR hD hempty hfit hu) hsub hlevel
    (degree_birth fun j => edgeFlow_diamond_eq_zero hl hlr hDr ccw j) ?_ ?_
  · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    simp only [discSupport, mem_inter_iff, mem_iUnion] at hq
    obtain ⟨⟨x, ⟨e, he, rfl⟩, -⟩, -⟩ := hq
    exact not_inDisc_of_disjoint hempty e he
  · rw [hsupp]
    exact isDisc_birthPiece hl hs hs8

include hl hlR hempty hfit hu in
/-- **The flat map of a death is a tangle map by a disc.** -/
theorem exists_isTangleMap_death :
    ∃ (T : LocalTerm N) (F : GradedChainMap N (addDiamond c l D ccw hl hD) D (1 - (N : ℤ))),
      IsFlatMap (roundDisc c R) T F ∧ T.IsDiscs False ∧
        TangleMaps.IsTangleMap (roundDisc c R) D.numCrossings F := by
  obtain ⟨r, hlr, hsub, hDr⟩ := exists_missesDisc_between hl hlR hempty hfit
  obtain ⟨s, T, F, hs, hs8, -, -, hsupp, hlevel⟩ :=
    exists_isFlatMap_death (N := N) (ccw := ccw) hl hlr hD hDr hu
  have hflow : ∀ j, edgeFlow (addDiamond c l D ccw hl hD) (diamondPolygon c l (!ccw) j)
      (diamondPolygon c l (!ccw) (j + 1)) = -1 := fun j => by
    have e := (isFlatStep_removeDiamond (ccw := ccw) hl hlr hD hDr hu).step
      (diamondPolygon c l (!ccw) j) (diamondPolygon c l (!ccw) (j + 1))
    rw [polygonTurns_side hl, edgeFlow_diamond_eq_zero hl hlr hDr] at e
    linarith
  refine exists_isTangleMap_of_isLevelMap _
    (agreeOutside_addDiamond_of_fitsDisc hl hlR hD hempty hfit hu).symm hsub hlevel
    (degree_death hflow) ?_ ?_
  · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨hq, hrim⟩ := hq
    simp only [discSupport, mem_iUnion] at hq
    obtain ⟨x, ⟨e, he, rfl⟩, hqe⟩ := hq
    change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e =>
      refine absurd ?_ (not_inDisc_of_disjoint hempty e)
      simpa [InDisc, addDiamond, newTail, newHead] using he
    | right j =>
      exact FlatMap.rimPoints_subset hrim (lt_mem_interior (lt_of_le_of_lt
        (segment_new_subset hl le_rfl j hqe) (pow_lt_pow_left₀ hlr hl.le two_ne_zero)))
  · rw [hsupp]
    exact isDisc_deathPiece hl hs hs8

end FloerLinks.MorseFlat

end
