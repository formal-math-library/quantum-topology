/-
Haag duality of a vacuum sector across both ends of its upper half.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Haag duality across both ends of the upper half

On a vacuum sector an operator that commutes with the closed complement of the middle third around
one defect point belongs to the algebra of that middle third. It is duality across the black end,
followed, after the black end has been moved back, by duality across the white one.

## Main definitions

* `FurtherNotions.ConformalNets.middleThird`: the middle third of the half circle around a point.

## Main results

* `FurtherNotions.ConformalNets.map_surjective_of_cover`: a criterion for surjectivity.
* `FurtherNotions.ConformalNets.exists_lower_of_commute_upper`,
  `FurtherNotions.ConformalNets.exists_upper_of_commute_lower`: the duality around the two points.
* `FurtherNotions.ConformalNets.linear_lower_iff`, `FurtherNotions.ConformalNets.linear_upper_iff`: the
  maps between vacuum sectors that are linear away from a point.
-/

open Set VonNeumannAlgebra ConformalNet
open FieldTheoryResults.ConformalNets
open scoped ContDiff

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D : BicolouredNet A B}

/-- The middle third `[-1/3, 1/3]` of the half circle around a defect point. -/
def middleThird : BiInterval :=
  ⟨⟨-(1 / 3), 1 / 3, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- It is an interval around the upper defect point. -/
theorem isUpper_middleThird : middleThird.IsUpper :=
  ⟨rfl, show (-2 : ℝ) < -(1 / 3) by norm_num, show (1 / 3 : ℝ) < 2 by norm_num⟩

/-- Reversed, it is an interval around the lower defect point. -/
theorem isLower_middleThird_reverse : middleThird.reverse.IsLower :=
  ⟨rfl, show (-2 : ℝ) < -(1 / 3) by norm_num, show (1 / 3 : ℝ) < 2 by norm_num⟩

/-- The closed complement `[-5/3, 5/3]` of the middle third around the other defect point. -/
abbrev outerPart : BiInterval := toBlackEnd (toWhiteEnd standard)

/-- It is an interval around the upper defect point. -/
theorem isUpper_outerPart : outerPart.IsUpper :=
  ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩

/-- An embedding that covers an interval together with one whose elements it reaches induces a
surjection. -/
theorem map_surjective_of_cover (hD : D.IsDefect) {I J K : BiInterval} (f : Emb I K) (g : Emb J K)
    (hf : f.IsPreserving) (hfg : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier)
    (h : ∀ y, ∃ x, D.map f x = D.map g y) : Function.Surjective (D.map f) := by
  intro z
  let φ := (D.map_oriented f).toNormalStarAlgHom hf
  have hz : (z : (D.alg K).space →L[ℂ] (D.alg K).space) ∈
      IsNormalMap.range φ.rep φ.isNormalMap_rep := by
    refine generated_le ?_ ((hD.additivity f g hfg).2 (subset_generated _) z.2)
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact IsNormalMap.mem_range.2 ⟨x, rfl⟩
    · obtain ⟨x, hx⟩ := h y
      exact IsNormalMap.mem_range.2 ⟨x, congrArg Subtype.val hx⟩
  obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 hz
  exact ⟨x, Subtype.ext hx⟩

/-- A vacuum sector is faithful on the intervals around the lower defect point. -/
theorem injective_lower {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) {I : BiInterval} (hI : I.IsUpper) :
    Function.Injective (H.lower I.reverse hI.isLower_reverse) := by
  obtain ⟨j, hj⟩ := exists_conjugation (H := H.space)
  intro y y' h
  obtain ⟨x, rfl⟩ := BicolouredNet.map_flip_surjective (D := D) I y
  obtain ⟨x', rfl⟩ := BicolouredNet.map_flip_surjective (D := D) I y'
  exact congrArg (D.map I.flip) (injective_upper_of_both (hH.turned hj) hA hB hD hI
    ((Sector.turned_upper _ hj I hI x).trans
      ((congrArg (transpose j) h).trans (Sector.turned_upper _ hj I hI x').symm)))

/-- **Haag duality around the lower defect point.** An operator of a vacuum sector that commutes
with the closed complement of the middle third around the lower point belongs to that third. -/
theorem exists_lower_of_commute_upper {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) (T : H.space →L[ℂ] H.space)
    (hT : ∀ z, Commute T (H.upper _ isUpper_outerPart z)) :
    ∃ y, T = H.lower _ isLower_middleThird_reverse y := by
  have hblack : (toBlackEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  have hwhite : (toWhiteEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  have hbA : outerPart.lo ≤ (toBlackEnd standard).lo := show -(5 / 3 : ℝ) ≤ -1 by norm_num
  obtain ⟨x, rfl⟩ := exists_lower_of_commute_blackEnd hH hB hD hblack T fun z => by
    rw [← H.upper_incl hblack isUpper_outerPart hbA (le_refl (5 / 3 : ℝ))]
    exact hT _
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun
    (a := 1 / 6) (b := 11 / 6) (p := 1 / 3) (q := 1) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hlow : ∀ t, t ≤ 1 / 6 → G t = t := fun t ht => hfix t (.inl (by linarith))
  have hm : ∀ t ∈ standard.reverse.leftPart.toInterval.carrier,
      G t ∈ standard.reverse.toInterval.carrier := fun t ht =>
    ⟨(hlow (-1) (by norm_num)).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq hGp⟩
  have hm₀ : ∀ t ∈ middleThird.reverse.toInterval.carrier,
      G t ∈ standard.reverse.rightPart.toInterval.carrier := fun t ht =>
    ⟨(hlow (-(1 / 3)) (by norm_num)).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq hGp⟩
  let f : Emb standard.reverse.leftPart standard.reverse :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm, 1 / 6, by norm_num,
      fun x hx => hlow _ (abs_lt.1 hx).2.le⟩
  let f₀ : Emb middleThird.reverse standard.reverse.rightPart :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm₀, 1 / 6, by norm_num,
      fun x hx => hlow _ (abs_lt.1 hx).2.le⟩
  let i₀ : Emb standard.reverse.rightPart standard.reverse :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))
  let k : Emb middleThird.reverse standard.reverse.leftPart :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 / 3 : ℝ))
  -- the white interval `[-5/3, -1]` commutes with the operator
  let L : Interval := ⟨-(5 / 3), -1, by norm_num⟩
  have hL : L.IsWhite := ⟨show (-2 : ℝ) < -(5 / 3) by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  have hLM : (-1 : ℝ) ≤ -2 - L.hi := show (-1 : ℝ) ≤ -2 - -1 by norm_num
  let l : WhiteEmb L standard.reverse.leftPart := WhiteEmb.below hL.1 hLM
  let l' : WhiteEmb L standard.reverse := WhiteEmb.below hL.1 hLM
  have hl' : f.compWhite l = l' := WhiteEmb.ext <| funext fun t => Subtype.ext <| hlow _ <| by
    show (-2 : ℝ) - t ≤ 1 / 6
    linarith [show -(5 / 3 : ℝ) ≤ t from t.2.1]
  have hxl : ∀ a, x * D.white l a = D.white l a * x := fun a => by
    refine injective_lower hH hA hB hD isUpper_leftPart ?_
    show H.lower _ isLower_leftPart _ = H.lower _ isLower_leftPart _
    rw [map_mul, map_mul, H.lower_white hL isLower_leftPart hLM,
      ← H.upper_white hL isUpper_outerPart (le_refl (-(5 / 3) : ℝ))]
    exact hT _
  -- after the black end has been moved back it commutes with `[-5/3, 1]`
  let i : Emb standard (toWhiteEnd standard) :=
    Emb.incl (show -(5 / 3 : ℝ) ≤ -1 by norm_num) (le_refl (1 : ℝ))
  let l₂ : WhiteEmb L (toWhiteEnd standard) := WhiteEmb.incl (le_refl (-(5 / 3) : ℝ)) hL.2
  have hgen := hD.additivity_white i l₂ <| by
    rw [show i.toEmb.range = Icc (-1 : ℝ) 1 from Subtype.range_coe,
      show l₂.toEmb.range = Icc (-(5 / 3) : ℝ) (-1) from Subtype.range_coe, union_comm]
    exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  obtain ⟨w, hw⟩ := exists_lower_of_commute_whiteEnd hH hA hD hwhite
    (H.lower _ isLower_standard_reverse (D.map f x)) <| Sector.comp_eq_of_generated
      (f₁ := D.map i) (f₂ := D.white l₂) (H.upper_normal _ _) (H.upper_normal _ _)
      (D.map_oriented i).map_star (D.white_oriented l₂).map_star hgen _
      (fun y => by
        rw [show H.upper _ hwhite (D.map i y) = H.upper _ isUpper_standard y from
          H.upper_incl isUpper_standard hwhite _ _ y]
        exact (H.upper_lower_comm isUpper_standard isLower_standard_reverse
          (show (1 : ℝ) + 1 ≤ 2 by norm_num) (show (-2 : ℝ) ≤ -1 + -1 by norm_num) y _).symm)
      fun a => by
        rw [show H.upper _ hwhite (D.white l₂ a) = H.lower _ isLower_standard_reverse
            (D.map f (D.white l a)) from (H.upper_white hL hwhite _ a).trans <|
          (H.lower_white hL isLower_standard_reverse hLM a).symm.trans <| by
            rw [← D.map_white, hl']]
        refine (map_mul (H.lower _ _) _ _).symm.trans
          ((congrArg (H.lower _ _) ?_).trans (map_mul (H.lower _ _) _ _))
        rw [← (D.map_oriented f).map_mul rfl, hxl, (D.map_oriented f).map_mul rfl]
  -- so it comes from the middle third
  have hz : D.map f x = D.map i₀ w := injective_lower hH hA hB hD isUpper_standard <|
    hw.trans (H.lower_incl isLower_rightPart isLower_standard_reverse _ _ w).symm
  have hr₀ : f₀.toEmb.range = standard.reverse.rightPart.toInterval.carrier := by
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (f₀.toFun t).2) fun t ht => ?_
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (show -(1 / 3 : ℝ) ≤ 1 / 3 by norm_num)
      hG.continuous.continuousOn (show t ∈ Icc (G (-(1 / 3))) (G (1 / 3)) by
        rw [hlow _ (by norm_num), hGp]; exact ht)
    exact ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨y, rfl⟩ := map_surjective_of_cover hD f₀ f₀ rfl (by rw [union_self, hr₀])
    (fun y => ⟨y, rfl⟩) w
  have hx : x = D.map k y := D.map_injective f <| hz.trans <| by
    rw [← D.map_comp, ← D.map_comp]
    rfl
  exact ⟨y, hx ▸ H.lower_incl isLower_middleThird_reverse isLower_leftPart _ _ y⟩

/-- **Haag duality around the upper defect point.** An operator of a vacuum sector that commutes
with the closed complement of the middle third around the upper point belongs to that third. -/
theorem exists_upper_of_commute_lower {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) (T : H.space →L[ℂ] H.space)
    (hT : ∀ z, Commute T (H.lower _ isUpper_outerPart.isLower_reverse z)) :
    ∃ y, T = H.upper _ isUpper_middleThird y := by
  obtain ⟨j, hj⟩ := exists_conjugation (H := H.space)
  obtain ⟨y, hy⟩ := exists_lower_of_commute_upper (hH.turned hj) hA hB hD (transpose j T)
    fun z => by
      show transpose j T * transpose j (H.lower _ isUpper_outerPart.isLower_reverse (D.map _ z)) =
        transpose j (H.lower _ isUpper_outerPart.isLower_reverse (D.map _ z)) * transpose j T
      rw [← transpose_mul hj, ← transpose_mul hj]
      exact congrArg (transpose j) (hT _).symm
  refine ⟨D.map middleThird.reverse.flip y,
    (transpose_transpose hj T).symm.trans ((congrArg (transpose j) hy).trans ?_)⟩
  rw [Sector.turned_lower, transpose_transpose hj]
  rfl

section Intertwiners

variable {A' B' : Net} {D' : BicolouredNet A' B'} {α : NetIso A A'} {β : NetIso B B'}
  (ε : DefectIsoOver α β D D') {H : Sector D D} {H' : Sector D' D'} (hH' : H'.IsVacuum)
  (hA' : A'.IsConformal) (hB' : B'.IsConformal) (hD' : D'.IsDefect)
  {U : H.space →L[ℂ] H'.space} {U' : H'.space →L[ℂ] H.space} (hU : U ∘L U' = .id ℂ _)
  (hU' : U' ∘L U = .id ℂ _) (T : H.space →L[ℂ] H'.space)

include hH' hA' hB' hD' hU hU'

/-- **The maps between vacuum sectors that are linear away from the upper point** are those of an
isomorphism followed by an element of the middle third around the upper point. -/
theorem linear_lower_iff (hl : ∀ x, U ∘L H.lower _ isUpper_outerPart.isLower_reverse x =
      H'.lower _ isUpper_outerPart.isLower_reverse (ε.hom _ x) ∘L U) :
    (∀ x, T ∘L H.lower _ isUpper_outerPart.isLower_reverse x =
        H'.lower _ isUpper_outerPart.isLower_reverse (ε.hom _ x) ∘L T) ↔
      ∃! b, T = H'.upper _ isUpper_middleThird b ∘L U := by
  have hv : ∀ v, U (U' v) = v := DFunLike.congr_fun hU
  have hw : ∀ w, U' (U w) = w := DFunLike.congr_fun hU'
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_upper_of_commute_lower hH' hA' hB' hD' (T ∘L U') fun z => by
      obtain ⟨x, rfl⟩ := (ε.bijective _).2 z
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ : ∃ w, U w = v := ⟨U' v, hv v⟩
      refine (congrArg (fun u => T (U' u)) (DFunLike.congr_fun (hl x) w).symm).trans ?_
      refine (congrArg T (hw (H.lower _ _ x w))).trans ((DFunLike.congr_fun (h x) w).trans ?_)
      exact congrArg (fun u => H'.lower _ _ (ε.hom _ x) (T u)) (hw w).symm
    refine ⟨b, ContinuousLinearMap.ext fun w => ?_, fun b' hb' => ?_⟩
    · exact (congrArg T (hw w)).symm.trans (DFunLike.congr_fun hb (U w))
    · refine injective_upper_of_both hH' hA' hB' hD' isUpper_middleThird ?_
      rw [← hb, hb']
      exact ContinuousLinearMap.ext fun v => (congrArg (H'.upper _ isUpper_middleThird b') (hv v)).symm
  · rintro ⟨b, rfl, -⟩ x
    rw [ContinuousLinearMap.comp_assoc, hl, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L U) (H'.upper_lower_comm isUpper_middleThird
      isUpper_outerPart.isLower_reverse (show (1 / 3 : ℝ) + 5 / 3 ≤ 2 by norm_num)
      (show (-2 : ℝ) ≤ -(1 / 3) + -(5 / 3) by norm_num) b _)

/-- **The maps between vacuum sectors that are linear away from the lower point** are those of an
isomorphism followed by an element of the middle third around the lower point. -/
theorem linear_upper_iff (hu : ∀ x, U ∘L H.upper _ isUpper_outerPart x =
      H'.upper _ isUpper_outerPart (ε.hom _ x) ∘L U) :
    (∀ x, T ∘L H.upper _ isUpper_outerPart x =
        H'.upper _ isUpper_outerPart (ε.hom _ x) ∘L T) ↔
      ∃! b, T = H'.lower _ isLower_middleThird_reverse b ∘L U := by
  have hv : ∀ v, U (U' v) = v := DFunLike.congr_fun hU
  have hw : ∀ w, U' (U w) = w := DFunLike.congr_fun hU'
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_lower_of_commute_upper hH' hA' hB' hD' (T ∘L U') fun z => by
      obtain ⟨x, rfl⟩ := (ε.bijective _).2 z
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ : ∃ w, U w = v := ⟨U' v, hv v⟩
      refine (congrArg (fun u => T (U' u)) (DFunLike.congr_fun (hu x) w).symm).trans ?_
      refine (congrArg T (hw (H.upper _ _ x w))).trans ((DFunLike.congr_fun (h x) w).trans ?_)
      exact congrArg (fun u => H'.upper _ _ (ε.hom _ x) (T u)) (hw w).symm
    refine ⟨b, ContinuousLinearMap.ext fun w => ?_, fun b' hb' => ?_⟩
    · exact (congrArg T (hw w)).symm.trans (DFunLike.congr_fun hb (U w))
    · refine injective_lower hH' hA' hB' hD' isUpper_middleThird ?_
      rw [← hb, hb']
      exact ContinuousLinearMap.ext fun v =>
        (congrArg (H'.lower _ isLower_middleThird_reverse b') (hv v)).symm
  · rintro ⟨b, rfl, -⟩ x
    rw [ContinuousLinearMap.comp_assoc, hu, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L U) (H'.upper_lower_comm isUpper_outerPart isLower_middleThird_reverse
      (show (5 / 3 : ℝ) + 1 / 3 ≤ 2 by norm_num)
      (show (-2 : ℝ) ≤ -(5 / 3) + -(1 / 3) by norm_num) _ b).symm

end Intertwiners

end FurtherNotions.ConformalNets

end
