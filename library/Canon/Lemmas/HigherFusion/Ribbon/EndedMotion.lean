import Canon.Lemmas.HigherFusion.Ribbon.FamilyMotions
import Canon.Lemmas.HigherFusion.Ribbon.LineEnds
import Canon.Lemmas.HigherFusion.Ribbon.TangleFields
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# Families with one class are joined by motions with fixed ends

Two families between configurations on the line that do not depend on the parameter and have one
class are joined by three motions that keep the vertical lines below and above the box: the
normal field becomes the framing of a tangle, an ambient isotopy inside the box with a deformation
of the framing carries it to a tangle of the other, and that framing becomes the other normal
field.

## Main definitions

* `HigherFusion.Ribbon.FixedEndsMotion`: a family between two members with the same fixed ends.

## Main results

* `HigherFusion.Ribbon.exists_fixedEndsMotion`: families with one class are so joined.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ} {P₀ : PointConfig m} {P₁ : PointConfig n}
  {M M' : Set (EuclideanThree × ℝ)} {v ν v' ν' : EuclideanThree × ℝ → EuclideanThree}

/-- A family whose members at `0` and `1` are two given ones and that is the vertical lines over
the two configurations below and above the box. -/
def FixedEndsMotion (P₀ : PointConfig m) (P₁ : PointConfig n) (M : Set (EuclideanThree × ℝ))
    (v ν : EuclideanThree × ℝ → EuclideanThree) (M' : Set (EuclideanThree × ℝ))
    (v' ν' : EuclideanThree × ℝ → EuclideanThree) : Prop :=
  ∃ (G : Set (EuclideanThree × ℝ)) (s o : EuclideanThree × ℝ → EuclideanThree),
    IsRawFamily G s o ∧ P₀.IsAlong (Ioo (-1) 0) G s o ∧ P₁.IsAlong (Ioo 1 2) G s o ∧
      SlicesMatch G s o 0 M v ν 0 ∧ SlicesMatch G s o 1 M' v' ν' 0

/-- Lines over configurations stay lines over smaller sets of heights, with equal fields there. -/
theorem PointConfig.IsAlong.congr_fields {J J' : Set ℝ} (hP : P₀.IsAlong J M v ν) (hJ : J' ⊆ J)
    (he : ∀ y ∈ M, height y.1 ∈ J' → v' y = v y ∧ ν' y = ν y) : P₀.IsAlong J' M v' ν' :=
  ⟨fun y hy => hP.1 y (hJ hy), fun y hy hh i hi => by
    rw [(he y hy hh).1, (he y hy hh).2]
    exact hP.2 y hy (hJ hh) i hi⟩

namespace IsEnded

variable (hM : IsEnded M v ν P₀ P₁)
include hM

/-- The members are upright near the faces when the configurations are on the line. -/
theorem isUprightNearFaces (h₀ : P₀.IsLine) (h₁ : P₁.IsLine) (u : ℝ) :
    IsUprightNearFaces (slice M u) (fun x => v (x, u)) (fun x => ν (x, u)) where
  tangent := hM.family.isTangentField_slice hM.tangent u
  continuous := hM.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx => hx
  normal x hx := hM.normal (x, u) hx
  ends x hx hh := by
    obtain ⟨hl, hu⟩ := hM.family.mem_range _ hx
    rcases not_and_or.1 hh with hh | hh
    · have hJ : height (x, u).1 ∈ Ioo (-1 : ℝ) (1 / 4) := ⟨hl, not_le.1 hh⟩
      obtain ⟨i, hi⟩ := (hM.along₀.1 (x, u) hJ).1 hx
      obtain ⟨e, e'⟩ := hM.along₀.2 (x, u) hx hJ i hi
      exact ⟨by simp only [e', (h₀ i).2]; rfl, _, P₀.speed_ne i, e⟩
    · have hJ : height (x, u).1 ∈ Ioo (3 / 4 : ℝ) 2 := ⟨not_le.1 hh, hu⟩
      obtain ⟨i, hi⟩ := (hM.along₁.1 (x, u) hJ).1 hx
      obtain ⟨e, e'⟩ := hM.along₁.2 (x, u) hx hJ i hi
      exact ⟨by simp only [e', (h₁ i).2]; rfl, _, P₁.speed_ne i, e⟩

/-- Two families between the same configurations agree near the faces. -/
theorem agree_near_faces (hM' : IsEnded M' v' ν' P₀ P₁) {y : EuclideanThree × ℝ}
    (hy : height y.1 ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    (y ∈ M ↔ y ∈ M') ∧ (y ∈ M → v' y = v y ∧ ν' y = ν y) := by
  by_cases hr : height y.1 ∈ Ioo (-1 : ℝ) 2
  · rcases not_and_or.1 hy with hh | hh
    · have hJ : height y.1 ∈ Ioo (-1 : ℝ) (1 / 4) := ⟨hr.1, not_le.1 hh⟩
      have e := (hM.along₀.1 y hJ).trans (hM'.along₀.1 y hJ).symm
      refine ⟨e, fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hM.along₀.1 y hJ).1 hm
      obtain ⟨a, b⟩ := hM.along₀.2 y hm hJ i hi
      obtain ⟨a', b'⟩ := hM'.along₀.2 y (e.1 hm) hJ i hi
      exact ⟨a'.trans a.symm, b'.trans b.symm⟩
    · have hJ : height y.1 ∈ Ioo (3 / 4 : ℝ) 2 := ⟨not_le.1 hh, hr.2⟩
      have e := (hM.along₁.1 y hJ).trans (hM'.along₁.1 y hJ).symm
      refine ⟨e, fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hM.along₁.1 y hJ).1 hm
      obtain ⟨a, b⟩ := hM.along₁.2 y hm hJ i hi
      obtain ⟨a', b'⟩ := hM'.along₁.2 y (e.1 hm) hJ i hi
      exact ⟨a'.trans a.symm, b'.trans b.symm⟩
  · exact ⟨⟨fun h => absurd (hM.family.mem_range y h) hr,
      fun h => absurd (hM'.family.mem_range y h) hr⟩,
      fun h => absurd (hM.family.mem_range y h) hr⟩

/-- **Changing the normal field.**  A motion to another normal field joined to the first one. -/
theorem fixedEndsMotion_framing (hst : IsStill M v ν) {μ : EuclideanThree → EuclideanThree}
    (hμ : ContinuousOn μ (slice M 0))
    (hn : ∀ x ∈ slice M 0, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (1 - b) • ν (x, 0) + b • μ x ≠ t • v (x, 0))
    (hend : ∀ x ∈ slice M 0, height x ∉ Ioo (0 : ℝ) 1 → μ x = ν (x, 0)) :
    FixedEndsMotion P₀ P₁ M v ν M v fun y => μ y.1 := by
  set σ := Real.smoothTransition
  set o : EuclideanThree × ℝ → EuclideanThree := fun y => (1 - σ y.2) • ν y + σ y.2 • μ y.1
  have hmem : ∀ y ∈ M, y.1 ∈ slice M 0 := fun y hy => (hst.mem_iff y.1 y.2 0).1 hy
  have hfix : ∀ y ∈ M, height y.1 ∉ Ioo (0 : ℝ) 1 → o y = ν y := fun y hy hh => by
    simp only [o, hend _ (hmem y hy) hh, ← hst.framing_eq y.1 y.2 0 hy, Prod.mk.eta, ← add_smul,
      sub_add_cancel, one_smul]
  have hσ : Continuous fun y : EuclideanThree × ℝ => σ y.2 :=
    Real.smoothTransition.continuous.comp continuous_snd
  refine ⟨M, v, o, hM.toIsRawFamily.withFraming ?_ fun y hy t => ?_,
    hM.along₀.congr_fields (Ioo_subset_Ioo le_rfl (by norm_num)) fun y hy hh =>
      ⟨rfl, hfix y hy fun h => by linarith [h.1, hh.2]⟩,
    hM.along₁.congr_fields (Ioo_subset_Ioo (by norm_num) le_rfl) fun y hy hh =>
      ⟨rfl, hfix y hy fun h => by linarith [h.2, hh.1]⟩,
    .of_eq (fun _ => Iff.rfl) fun x _ => ⟨rfl, by simp [o, σ]⟩,
    .of_eq (fun x => hst.mem_iff x 1 0) fun x hx =>
      ⟨(hst.tangent_eq x 1 0 hx).symm, by simp [o, σ]⟩⟩
  · exact ((continuousOn_const.sub hσ.continuousOn).smul hM.continuous).add
      (hσ.continuousOn.smul (hμ.comp continuousOn_fst hmem))
  · obtain ⟨x, u⟩ := y
    simp only [o, hst.framing_eq x u 0 hy, hst.tangent_eq x u 0 hy]
    exact hn _ (hmem _ hy) _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ t

end IsEnded

/-- **Carrying one member to the other.**  An isotopy of two presentations inside a smaller box
gives a motion between the curves with the framings of the presentations. -/
theorem fixedEndsMotion_of_isInnerIsotopic {a c : ℕ} {T T' : FramedTangleB a c}
    (hM : IsEnded M v ν P₀ P₁) (hM' : IsEnded M' v' ν' P₀ P₁)
    (h₀ : P₀.IsLine) (h₁ : P₁.IsLine) (hst : IsStill M v ν)
    (hT : IsPresentation T (slice M 0) 1 1 (fun x => v (x, 0)) fun x => ν (x, 0))
    (hT' : IsPresentation T' (slice M' 0) 1 1 (fun x => v' (x, 0)) fun x => ν' (x, 0))
    (hi : T.IsInnerIsotopic T') {μ μ' : EuclideanThree → EuclideanThree}
    (hμ : ContinuousOn μ (slice M 0))
    (hn : ∀ x ∈ slice M 0, ∀ t : ℝ, μ x ≠ t • v (x, 0))
    (hq : ∀ q ∈ T.framing, toBox (μ (toBox.symm q.1)) = q.2)
    (hend : ∀ x ∈ slice M 0, height x ∉ Ioo (0 : ℝ) 1 → μ x = ν (x, 0))
    (hq' : ∀ q ∈ T'.framing, toBox (μ' (toBox.symm q.1)) = q.2)
    (hend' : ∀ x ∈ slice M' 0, height x ∉ Ioo (0 : ℝ) 1 → μ' x = ν' (x, 0)) :
    FixedEndsMotion P₀ P₁ M v (fun y => μ y.1) M' v' fun y => μ' y.1 := by
  obtain ⟨-, -, H, V, ρ, hρ, hH, hV, hoff, himg, hnt, hV0, hV1⟩ := hi
  rw [hT.width_eq, hT.height_eq] at hoff
  have hS := hM.isUprightNearFaces h₀ h₁ 0
  have hS' := hM'.isUprightNearFaces h₀ h₁ 0
  have hoc := hT.orientedCarrier_eq hS.tangent
  have hoc' := hT'.orientedCarrier_eq hS'.tangent
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  set α : ℝ → ℝ := fun u => σ (2 * u)
  set γ : ℝ → ℝ := fun u => σ (2 * u - 1)
  set Φ : ℝ → EuclideanThree → EuclideanThree := fun u x => toBox.symm (H (α u) (toBox x))
  have hHs : ∀ r, ContDiff ℝ ∞ (H r) := fun r => hH.1.comp (contDiff_prodMk_right r)
  have hout : ∀ (r : ℝ) (x : EuclideanThree), height x ∉ Ioo ρ (1 - ρ) →
      H r (toBox x) = toBox x ∧ V (r, toBox x) = 0 := fun r x hx =>
    hoff r _ fun h => hx (by rw [← toBox_snd_snd]; exact h.2.2)
  have hinj : ∀ r, Injective (H r) := fun r => by
    obtain ⟨⟨K, -, hl, -⟩, -⟩ := hH.2.2 r
    exact hl.injective
  have hdinj : ∀ r p, Injective (fderiv ℝ (H r) p) := fun r p => by
    obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hH.2.2 r
    refine LeftInverse.injective (g := fderiv ℝ K (H r p)) fun w => ?_
    have h := (fderiv_comp p (hK.differentiable (by simp) (H r p))
      ((hHs r).differentiable (by simp) p)).symm.trans (by rw [show K ∘ H r = id from funext hl,
        fderiv_id])
    exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L w) h
  have hdΦ : ∀ u x, fderiv ℝ (Φ u) x =
      (toBox.symm.toContinuousLinearMap.comp (fderiv ℝ (H (α u)) (toBox x))).comp
        toBox.toContinuousLinearMap := fun u x =>
    ((toBox.symm.hasFDerivAt.comp (toBox x)
      ((hHs _).differentiable (by simp) _).hasFDerivAt).comp x toBox.hasFDerivAt).fderiv
  have hΦ : IsBoxMotion Φ := by
    refine ⟨toBox.symm.contDiff.comp (hH.1.comp
        ((hσ.comp (contDiff_const.mul contDiff_snd)).prodMk (toBox.contDiff.comp contDiff_fst))),
      fun u => toBox.symm.injective.comp ((hinj _).comp toBox.injective), fun u x => ?_,
      fun u x hx hy => ?_,
      ⟨ρ, hρ, fun u x hx => by
        simp only [Φ, (hout (α u) x fun h => hx (Ioo_subset_Icc_self h)).1,
          toBox.symm_apply_apply]⟩⟩
    · rw [hdΦ]
      exact toBox.symm.injective.comp ((hdinj _ _).comp toBox.injective)
    · simp only [Φ, toBox.apply_symm_apply]
      by_contra hc
      have hfix : H (α u) (H (α u) (toBox x)) = H (α u) (toBox x) :=
        (hoff _ _ fun h => hc ⟨⟨hρ.trans h.1.1, by linarith [h.1.2]⟩,
          ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩⟩).1
      rw [hinj _ hfix] at hc
      exact hc ⟨hx, hy⟩
  have hP := hM.toIsRawFamily.withFraming (μ := fun y => μ y.1)
    (hμ.comp continuousOn_fst fun y hy => (hst.mem_iff y.1 y.2 0).1 hy) fun y hy t => by
      rw [← Prod.mk.eta (p := y), hst.tangent_eq y.1 y.2 0 hy]
      exact hn _ ((hst.mem_iff y.1 y.2 0).1 hy) t
  set W : EuclideanThree × ℝ → EuclideanThree := fun z =>
    toBox.symm (V (γ z.2, toBox z.1) - V (0, toBox z.1))
  have hW : Continuous W := toBox.symm.continuous.comp
    ((hV.continuous.comp (((hσ.continuous.comp ((continuous_const.mul continuous_snd).sub
      continuous_const))).prodMk (toBox.continuous.comp continuous_fst))).sub
      (hV.continuous.comp (continuous_const.prodMk (toBox.continuous.comp continuous_fst))))
  have hWout : ∀ z : EuclideanThree × ℝ, height z.1 ∉ Ioo ρ (1 - ρ) → W z = 0 := fun z hz => by
    simp only [W, (hout _ z.1 hz).2, sub_zero, map_zero]
  set G := pushMap Φ '' M
  set s := pushField Φ v
  set p := pushField Φ fun y => μ y.1
  have hfull : ∀ {y : EuclideanThree × ℝ}, 1 / 2 ≤ y.2 →
      toBox (pushMap Φ y).1 = H 1 (toBox y.1) ∧
        ∀ w : EuclideanThree × ℝ → EuclideanThree, toBox (pushField Φ w (pushMap Φ y)) =
          fderiv ℝ (H 1) (toBox y.1) (toBox (w y)) := fun {y} hy => by
    have ha : α y.2 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    refine ⟨?_, fun w => ?_⟩
    · simp [pushMap, Φ, ha]
    · simp [hΦ.pushField_pushMap, hdΦ, ha]
  have hbox : ∀ {y : EuclideanThree × ℝ}, y ∈ M → height y.1 ∈ Icc (0 : ℝ) 1 →
      (toBox y.1, toBox (μ y.1)) ∈ T.framing ∧
        (toBox y.1, toBox (v y)) ∈ T.orientedCarrier := fun {y} hy hh => by
    have hy0 := (hst.mem_iff y.1 y.2 0).1 hy
    constructor
    · obtain ⟨q, hqm, e⟩ : ∃ q ∈ T.framing, q.1 = toBox y.1 := by
        rcases hT.mem_carrier_iff.2 ⟨hy0, hh⟩ with h | h
        · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
          exact ⟨_, T.mem_framing_arc i ht, e⟩
        · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
          exact ⟨_, T.mem_framing_circle j t, e⟩
      rw [← toBox.symm_apply_apply y.1, ← e, toBox.apply_symm_apply, hq q hqm]
      exact hqm
    · rw [hoc]
      refine ⟨y.1, ⟨hy0, hh⟩, 1, one_pos, ?_⟩
      simp only [one_smul, ← hst.tangent_eq y.1 y.2 0 hy, Prod.mk.eta]
  have hG : IsRawFamily G s fun z => p z + W z := by
    refine (hP.push hΦ).withFraming ((hP.push hΦ).continuous.add hW.continuousOn) ?_
    rintro _ ⟨y, hy, rfl⟩ t e
    have hnorm := (hP.push hΦ).normal _ (mem_image_of_mem _ hy) t
    rcases le_total y.2 (1 / 2) with hu | hu
    · have hg : γ y.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hnorm (by simpa [W, pushMap, hg] using e)
    by_cases hh : height y.1 ∈ Icc (0 : ℝ) 1
    · obtain ⟨e1, e2⟩ := hfull hu
      obtain ⟨hF, hC⟩ := hbox hy hh
      have hC' : pushPair (H 1) (toBox y.1, toBox (v y)) ∈ T'.orientedCarrier :=
        himg ▸ mem_image_of_mem _ hC
      refine hnt (γ y.2) _ hC' _ (mem_image_of_mem _ hF) rfl t ?_
      have e' := congrArg toBox e
      have hz : V (0, (pushPair (H 1) (toBox y.1, toBox (μ y.1))).1) = 0 :=
        hV0 _ (mem_image_of_mem _ hF)
      simp only [map_add, map_smul, e2, W, toBox.apply_symm_apply, e1, p] at e'
      simp only [pushPair] at hz ⊢
      rwa [hz, sub_zero] at e'
    · have hz : height (pushMap Φ y).1 ∉ Ioo ρ (1 - ρ) := by
        have hy1 : height y.1 ∉ Ioo ρ (1 - ρ) := fun h =>
          hh ⟨by linarith [h.1], by linarith [h.2]⟩
        simpa [pushMap, Φ, (hout (α y.2) y.1 hy1).1] using hy1
      rw [hWout _ hz, add_zero] at e
      exact hnorm e
  have hstill : ∀ (u : ℝ) (x : EuclideanThree), height x ∉ Ioo ρ (1 - ρ) →
      ∀ w : EuclideanThree × ℝ → EuclideanThree, pushMap Φ (x, u) = (x, u) ∧
        (height x ∉ Icc ρ (1 - ρ) → pushField Φ w (x, u) = w (x, u)) := fun u x hx w => by
    have e : pushMap Φ (x, u) = (x, u) := by simp [pushMap, Φ, (hout (α u) x hx).1]
    refine ⟨e, fun hx' => ?_⟩
    conv_lhs => rw [← e]
    rw [hΦ.pushField_pushMap]
    exact IsBoxMotion.fderiv_fixed (Φ := Φ) (δ := ρ) (fun r z hz => by
      simp only [Φ, (hout (α r) z fun h => hz (Ioo_subset_Icc_self h)).1,
        toBox.symm_apply_apply]) hx' _
  have halong : ∀ {k : ℕ} {P : PointConfig k} {J : Set ℝ}, P.IsAlong J M v ν →
      Disjoint J (Ioo 0 1) → P.IsAlong J G s fun z => p z + W z := by
    intro k P J hPJ hJ
    refine (hΦ.isAlong_push (ν := fun y => μ y.1) (hPJ.congr_fields subset_rfl fun y hy hh =>
      ⟨rfl, ?_⟩) hJ).congr_fields subset_rfl fun z _ hh => ⟨rfl, ?_⟩
    · rw [hend _ ((hst.mem_iff y.1 y.2 0).1 hy) (hJ.notMem_of_mem_left hh),
        ← hst.framing_eq y.1 y.2 0 hy]
    · rw [hWout z fun h => hJ.notMem_of_mem_left hh ⟨hρ.trans h.1, by linarith [h.2]⟩, add_zero]
  refine ⟨G, s, fun z => p z + W z, hG, ?_, ?_, ?_, ?_⟩
  · exact halong (hM.along₀.congr_fields (Ioo_subset_Ioo le_rfl (by norm_num))
      fun _ _ _ => ⟨rfl, rfl⟩) (disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1])
  · exact halong (hM.along₁.congr_fields (Ioo_subset_Ioo (by norm_num) le_rfl)
      fun _ _ _ => ⟨rfl, rfl⟩) (disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2])
  · have ha : α 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hg : γ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hH0 : H 0 = id := funext hH.2.1
    have e : ∀ x, pushMap Φ (x, (0 : ℝ)) = (x, 0) := fun x => by simp [pushMap, Φ, ha, hH0]
    have hw : ∀ (w : EuclideanThree × ℝ → EuclideanThree) x,
        pushField Φ w (x, (0 : ℝ)) = w (x, 0) := fun w x => by
      conv_lhs => rw [← e x]
      rw [hΦ.pushField_pushMap, hdΦ]
      simp [ha, hH0]
    refine .of_eq (fun x => ?_) fun x _ => ⟨(hw v x).symm, ?_⟩
    · conv_lhs => rw [← e x]
      exact hΦ.injective_pushMap.mem_set_image
    · simp [p, hw, W, hg]
  · have hg : γ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hmem : ∀ x, (x, (1 : ℝ)) ∈ G ↔ (x, (0 : ℝ)) ∈ M' := fun x => by
      by_cases hh : height x ∈ Icc (0 : ℝ) 1
      · constructor
        · rintro ⟨⟨x₀, u₀⟩, hy, e⟩
          obtain rfl : u₀ = 1 := congrArg Prod.snd e
          have hx₀ : height x₀ ∈ Icc (0 : ℝ) 1 := by
            by_contra hn
            have hn' : height x₀ ∉ Ioo ρ (1 - ρ) := fun h =>
              hn ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [(hstill 1 x₀ hn' v).1] at e
            have ex : x₀ = x := congrArg Prod.fst e
            exact hn (ex ▸ hh)
          obtain ⟨e1, -⟩ := hfull (y := (x₀, (1 : ℝ))) (by norm_num)
          have hm : pushPair (H 1) (toBox x₀, toBox (v (x₀, 1))) ∈ T'.orientedCarrier :=
            himg ▸ mem_image_of_mem _ (hbox hy hx₀).2
          rw [hoc'] at hm
          obtain ⟨x', ⟨hx', -⟩, r, -, eq⟩ := hm
          have ex : x' = x := toBox.injective ((congrArg Prod.fst eq).symm.trans
            (e1.symm.trans (congrArg (fun z => toBox z.1) e)))
          exact ex ▸ hx'
        · intro hx
          have hm : (toBox x, toBox (v' (x, 0))) ∈ T'.orientedCarrier := by
            rw [hoc']
            exact ⟨x, ⟨hx, hh⟩, 1, one_pos, by simp⟩
          rw [← himg, hoc] at hm
          obtain ⟨_, ⟨x₀, ⟨hx₀, -⟩, r, -, rfl⟩, eq⟩ := hm
          obtain ⟨e1, -⟩ := hfull (y := (x₀, (1 : ℝ))) (by norm_num)
          exact ⟨(x₀, 1), (hst.mem_iff _ 1 0).2 hx₀,
            Prod.ext (toBox.injective (e1.trans (congrArg Prod.fst eq))) rfl⟩
      · have hx : height x ∉ Ioo ρ (1 - ρ) := fun h => hh ⟨by linarith [h.1], by linarith [h.2]⟩
        conv_lhs => rw [← (hstill 1 x hx v).1]
        exact (hΦ.injective_pushMap.mem_set_image).trans ((hst.mem_iff x 1 0).trans
          (hM.agree_near_faces hM' (y := (x, 0)) fun h => hh
            ⟨by linarith [h.1], by linarith [h.2]⟩).1)
    refine ⟨hmem, fun x hx => ?_, fun x hx => ⟨0, ?_⟩⟩ <;> obtain ⟨⟨x₀, u₀⟩, hy, e⟩ := id hx <;>
      obtain rfl : u₀ = 1 := congrArg Prod.snd e
    · by_cases hh : height x₀ ∈ Icc (0 : ℝ) 1
      · obtain ⟨e1, e2⟩ := hfull (y := (x₀, (1 : ℝ))) (by norm_num)
        have hm : pushPair (H 1) (toBox x₀, toBox (v (x₀, 1))) ∈ T'.orientedCarrier :=
          himg ▸ mem_image_of_mem _ (hbox hy hh).2
        rw [hoc'] at hm
        obtain ⟨x', -, k, hk, eq⟩ := hm
        have ex : x' = x := toBox.injective ((congrArg Prod.fst eq).symm.trans
          (e1.symm.trans (congrArg (fun z => toBox z.1) e)))
        have ek := congrArg Prod.snd eq
        rw [ex] at ek
        refine ⟨k⁻¹, inv_pos.2 hk, toBox.injective ?_⟩
        rw [map_smul, ← e, e2 v]
        exact (eq_inv_smul_iff₀ hk.ne').2 ek.symm
      · have hn : height x₀ ∉ Ioo ρ (1 - ρ) := fun h => hh ⟨by linarith [h.1], by linarith [h.2]⟩
        obtain rfl : x₀ = x := congrArg Prod.fst ((hstill 1 x₀ hn v).1.symm.trans e)
        refine ⟨1, one_pos, ?_⟩
        rw [one_smul, show s (x₀, 1) = v (x₀, 1) from (hstill 1 x₀ hn v).2 fun h =>
          hh ⟨by linarith [h.1], by linarith [h.2]⟩, hst.tangent_eq x₀ 1 0 hy]
        exact ((hM.agree_near_faces hM' (y := (x₀, 0)) fun h =>
          hh ⟨by linarith [h.1], by linarith [h.2]⟩).2 ((hst.mem_iff x₀ 1 0).1 hy)).1
    · rw [zero_smul, add_zero]
      by_cases hh : height x₀ ∈ Icc (0 : ℝ) 1
      · obtain ⟨e1, e2⟩ := hfull (y := (x₀, (1 : ℝ))) (by norm_num)
        have hF := mem_image_of_mem (pushPair (H 1)) (hbox hy hh).1
        have hz : V (0, H 1 (toBox x₀)) = 0 := hV0 _ hF
        have hm : ((pushPair (H 1) (toBox x₀, toBox (μ x₀))).1,
            (pushPair (H 1) (toBox x₀, toBox (μ x₀))).2 + V (1, H 1 (toBox x₀))) ∈ T'.framing :=
          hV1 ▸ ⟨_, hF, rfl⟩
        have hm' := hq' _ hm
        simp only [pushPair] at hm'
        have hx₁ : toBox x = H 1 (toBox x₀) :=
          (congrArg (fun z => toBox z.1) e).symm.trans e1
        rw [← hx₁, toBox.symm_apply_apply] at hm'
        refine toBox.injective ?_
        simp only [← e, map_add, p, W, e2, e1, toBox.apply_symm_apply, hz, sub_zero]
        simp only [e, hg, hm', hx₁]
      · have hn : height x₀ ∉ Ioo ρ (1 - ρ) := fun h => hh ⟨by linarith [h.1], by linarith [h.2]⟩
        obtain rfl : x₀ = x := congrArg Prod.fst ((hstill 1 x₀ hn v).1.symm.trans e)
        have hy0 := (hst.mem_iff x₀ 1 0).1 hy
        have hf := hM.agree_near_faces hM' (y := (x₀, 0)) fun h =>
          hh ⟨by linarith [h.1], by linarith [h.2]⟩
        simp only [hWout (x₀, 1) hn, add_zero, p, (hstill 1 x₀ hn (fun y => μ y.1)).2 fun h =>
          hh ⟨by linarith [h.1], by linarith [h.2]⟩]
        rw [hend' x₀ (hf.1.1 hy0) fun h => hh (Ioo_subset_Icc_self h),
          hend x₀ hy0 fun h => hh (Ioo_subset_Icc_self h)]
        exact (hf.2 hy0).2

/-- **Families with one class are joined by motions with fixed ends.** -/
theorem exists_fixedEndsMotion (h₀ : P₀.IsLine) (h₁ : P₁.IsLine) (hst : IsStill M v ν)
    (hst' : IsStill M' v' ν') {f : FramedHom h₀.straightening.word h₁.straightening.word}
    (hf : IsEndsClass M v ν h₀.straightening h₁.straightening 0 f)
    (hf' : IsEndsClass M' v' ν' h₀.straightening h₁.straightening 0 f) :
    ∃ μ μ' : EuclideanThree × ℝ → EuclideanThree, FixedEndsMotion P₀ P₁ M v ν M v μ ∧
      FixedEndsMotion P₀ P₁ M v μ M' v' μ' ∧ FixedEndsMotion P₀ P₁ M' v' ν' M' v' μ' := by
  obtain ⟨hM, -⟩ := id hf
  obtain ⟨hM', -⟩ := id hf'
  have hS := hM.isUprightNearFaces h₀ h₁ 0
  have hS' := hM'.isUprightNearFaces h₀ h₁ 0
  obtain ⟨a, c, T, hT, hfT⟩ := hf.of_line h₀ h₁
  obtain ⟨a', c', T', hT', hfT'⟩ := hf'.of_line h₀ h₁
  obtain ⟨rfl, rfl⟩ := hfT.components hfT'
  obtain ⟨U, μ, hU, hfU, hUv, hUb, hμ, hμn, hμq, hμe⟩ := hT.exists_straight hS hfT
  obtain ⟨U', μ', hU', hfU', hUv', hUb', hμ', hμn', hμq', hμe'⟩ := hT'.exists_straight hS' hfT'
  have hface : ∀ {N N' : Set (EuclideanThree × ℝ)} {w ξ w' ξ' : EuclideanThree × ℝ → EuclideanThree}
      {A B : FramedTangleB a c}, IsEnded N w ξ P₀ P₁ → IsEnded N' w' ξ' P₀ P₁ →
      IsPresentation A (slice N 0) 1 1 (fun x => w (x, 0)) (fun x => ξ (x, 0)) →
      IsPresentation B (slice N' 0) 1 1 (fun x => w' (x, 0)) (fun x => ξ' (x, 0)) →
      range A.toTangleB.endPoint ⊆ range B.toTangleB.endPoint := by
    rintro N N' w ξ w' ξ' A B hN hN' hA hB _ ⟨e, rfl⟩
    obtain ⟨hm, hh⟩ := hA.endPoint_mem e
    obtain ⟨e', he'⟩ := hB.exists_endPoint_eq ((hN.agree_near_faces hN'
      (y := (toBox.symm (A.endPoint e), 0))
      (by rcases hh with hh | hh <;> norm_num [hh])).1.1 hm) hh
    exact ⟨e', he'.trans (toBox.apply_symm_apply _)⟩
  have hiso := (hfU.freeEndIsotopic hfU').fixedEndIsotopic_of_endPoints_eq
    (hU.width_eq.trans hU'.width_eq.symm) (hU.height_eq.trans hU'.height_eq.symm)
    ((hface hM hM' hU hU').antisymm (hface hM' hM hU' hU))
  exact ⟨_, _, hM.fixedEndsMotion_framing hst hμ hμn hμe,
    fixedEndsMotion_of_isInnerIsotopic hM hM' h₀ h₁ hst hU hU'
      (.of_fixedEndIsotopic hiso hUv hUv' hUb hUb') hμ
      (fun x hx t => by simpa using hμn x hx 1 (right_mem_Icc.2 zero_le_one) t)
      hμq hμe hμq' hμe',
    hM'.fixedEndsMotion_framing hst' hμ' hμn' hμe'⟩

end HigherFusion.Ribbon

end
