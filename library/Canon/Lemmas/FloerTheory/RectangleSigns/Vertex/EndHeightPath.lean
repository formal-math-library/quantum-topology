/-
Gluings at an infinite end along moves of the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndValues

/-!
# Gluings along moves of the height

Read at one height, the operators of potentials at two heights are joined by a segment of
operators of potentials at the heights between, and orientations that moves respect orient it.
So configurations glued at an infinite end at two heights, read at one, have one value.

## Main results

* `FloerTheory.RectangleSigns.exists_pathSign_heights`: the orientation of the segment.
* `FloerTheory.RectangleSigns.exists_value_heights`: one value at both heights.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H : ℝ} {g : ℝ → ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}
  {φ : Fin 4 → Fin d → ℝ} {B₀ B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A combination of operators at two heights is the operator of a potential between.** -/
theorem moveOperator_combination_term (hg : IsHeightMove h H g)
    (hB₀ : IsRectanglePotential h φ B₀) (hB : IsRectanglePotential H φ B) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) {k : ℝ → ℝ} (hk : IsHeightMove h (a * h + b * H) k)
    (hkg : ∀ t, k t = a * t + b * g t) (hK : 1 / 5 ≤ a * h + b * H) :
    IsRectanglePotential (a * h + b * H) φ
        (moveTerm (Function.invFun k) (a • B₀ + b • moveTerm g B)) ∧
      moveOperator hk hh hK
          (rectangleModelMap hK (moveTerm (Function.invFun k) (a • B₀ + b • moveTerm g B))) =
        a • rectangleModelMap hh B₀ + b • moveOperator hg hh hH (rectangleModelMap hH B) := by
  obtain rfl : k = fun t => a * t + b * g t := funext hkg
  set Q := a • B₀ + b • moveTerm g B
  have hQ : IsRectanglePotential h φ Q :=
    convex_isRectanglePotential h φ hB₀ (isRectanglePotential_moveTerm hg hh hH hB) ha hb hab
  have hC := isRectanglePotential_moveTerm hk.inverse hK hh hQ
  refine ⟨hC, ContinuousLinearMap.ext fun ξ => Lp.ext ?_⟩
  rw [add_apply, smul_apply, smul_apply]
  have hid := coeFn_moveOperator_modelMap (IsHeightMove.refl h) hh hh hB₀ ξ
  rw [moveOperator_eq_self (IsHeightMove.refl h) fun t => rfl] at hid
  filter_upwards [coeFn_moveOperator_modelMap hk hh hK hC ξ, hid,
    coeFn_moveOperator_modelMap hg hh hH hB ξ,
    coeFn_smul_add (rectangleModelMap hh B₀ ξ)
      (moveOperator hg hh hH (rectangleModelMap hH B) ξ) a b] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃, moveTerm_invFun hk,
    show deriv (fun t => a * t + b * g t) x.2 = a + b * deriv g x.2 from
      ((((hasDerivAt_id x.2).const_mul a).fun_add ((hg.hasDerivAt x.2).const_mul b)).deriv.trans
        (by ring))]
  simp only [Q, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, moveTerm, deriv_id', one_smul,
    movePoint, id_eq]
  obtain rfl : b = 1 - a := by linarith
  module

variable {sgn : ∀ K : ℝ, ∀ hK : 1 / 5 ≤ K,
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hK → ℤ}

/-- **Orientations that moves respect orient the segment between two heights.** -/
theorem exists_pathSign_heights (hs : IsRectangleSignSystem φ sgn) (hφ : IsGenericEnds φ)
    (hg : IsHeightMove h H g) (hB₀ : IsRectanglePotential h φ B₀)
    (hB : IsRectanglePotential H φ B) :
    ∃ o : ℝ → RectangleBorder d hh → ℤ,
      (∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm ((1 - τ) • rectangleModelMap hh B₀ +
        τ • moveOperator hg hh hH (rectangleModelMap hH B))) ∧
      IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh))
        (fun τ : ℝ => ⇑((1 - τ) • rectangleModelMap hh B₀ +
          τ • moveOperator hg hh hH (rectangleModelMap hH B))) o ∧
      o 0 = sgn h hh B₀ ∧ o 1 = fun b => sgn H hH B (moveBorder hg.inverse hH hh b) := by
  classical
  let K : ℝ → ℝ := fun τ => (1 - τ) * h + τ * H
  let k : ℝ → ℝ → ℝ := fun τ t => (1 - τ) * t + τ * g t
  let C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ =>
    moveTerm (Function.invFun (k τ)) ((1 - τ) • B₀ + τ • moveTerm g B)
  let D : ℝ → RectangleW d hh →L[ℝ] RectangleE d h := fun τ =>
    (1 - τ) • rectangleModelMap hh B₀ + τ • moveOperator hg hh hH (rectangleModelMap hH B)
  have hk : ∀ τ ∈ Icc (0 : ℝ) 1, IsHeightMove h (K τ) (k τ) := fun τ hτ =>
    (IsHeightMove.refl h).combination hg (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hK : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ K τ := fun τ hτ => by
    simp only [K]
    nlinarith [hτ.1, hτ.2]
  have hC : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), IsRectanglePotential (K τ) φ (C τ) ∧
      moveOperator (hk τ hτ) hh (hK τ hτ) (rectangleModelMap (hK τ hτ) (C τ)) = D τ := fun τ hτ =>
    moveOperator_combination_term hg hB₀ hB (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
      (hk τ hτ) (fun t => rfl) (hK τ hτ)
  have hDF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (D τ) := fun τ hτ => by
    rw [← (hC τ hτ).2]
    exact isFredholm_moveOperator _ _ _ ((hC τ hτ).1.isFredholm_index hφ _).1
  have hDc : Continuous D :=
    (((continuous_const (y := (1 : ℝ))).sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let o : ℝ → RectangleBorder d hh → ℤ := fun τ b =>
    if hτ : τ ∈ Icc (0 : ℝ) 1 then
      sgn (K τ) (hK τ hτ) (C τ) (moveBorder (hk τ hτ).inverse (hK τ hτ) hh b)
    else 0
  have ho : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) b, o τ b =
      sgn (K τ) (hK τ hτ) (C τ) (moveBorder (hk τ hτ).inverse (hK τ hτ) hh b) := fun τ hτ b =>
    dif_pos hτ
  have hfr : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) b, IsRectangleFraming b (D τ) →
      IsRectangleFraming (moveBorder (hk τ hτ).inverse (hK τ hτ) hh b)
        (rectangleModelMap (hK τ hτ) (C τ)) := fun τ hτ b hb =>
    (isRectangleFraming_moveBorder (hk τ hτ) hh (hK τ hτ)).1 (by
      rw [(moveBorder_inverse (hk τ hτ)).1, (hC τ hτ).2]; exact hb)
  have hpath : IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)) (fun τ => ⇑(D τ)) o := by
    refine IsPathSign.mono_forms (Q := boundedForms (RectangleW d hh))
      ⟨fun τ hτ b hb => ?_, fun τ hτ b b' hb hb' => ?_, fun u hu v hv b b' σ hb hb' hσ => ?_⟩
      (banachRealisation _ _) (fun τ hτ => ⟨banachRealisation_realises _, hDF τ hτ⟩)
      hDc.continuousOn (pointForms_subset two_lt_four four_ne_top)
    · rw [ho τ hτ]
      exact (hs.model _ (hK τ hτ)).eq_one_or _ _ (hC τ hτ).1 (hfr τ hτ b hb)
    · rw [ho τ hτ, ho τ hτ, (hs.model _ (hK τ hτ)).mul_relSign _ _ _ (hC τ hτ).1 (hfr τ hτ b hb)
        (hfr τ hτ b' hb')]
      congr 1
      rw [← relSign_moveBorder (hk τ hτ) hh (hK τ hτ), (hC τ hτ).2,
        (moveBorder_inverse (hk τ hτ)).1, (moveBorder_inverse (hk τ hτ)).1]
    · have hγ := mapsTo_affine_Icc hu hv
      have hc : ∀ w w' (hw : w ∈ Icc (0 : ℝ) 1) (hw' : w' ∈ Icc (0 : ℝ) 1) x, w = w' →
          sgn (K w) (hK w hw) (C w) (moveBorder (hk w hw).inverse (hK w hw) hh x) = o w' x := by
        rintro w _ hw hw' x rfl
        exact (ho w hw x).symm
      have i0 : u + 0 * (v - u) ∈ Icc (0 : ℝ) 1 := by simpa using hu
      have i1 : u + 1 * (v - u) ∈ Icc (0 : ℝ) 1 := by simpa using hv
      have key := hs.moved hh (H := fun t => K (u + t * (v - u))) (fun t ht => hK _ (hγ ht))
        (g := fun t => k (u + t * (v - u))) (fun t ht => hk _ (hγ ht))
        (B := fun t => C (u + t * (v - u))) (D := fun t => D (u + t * (v - u)))
        (fun t ht => (hC _ (hγ ht)).1) (fun t ht => (hC _ (hγ ht)).2.symm)
        (hDc.comp (by fun_prop)).continuousOn (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)
        (b := moveBorder (hk _ i0).inverse (hK _ i0) hh b)
        (b' := moveBorder (hk _ i1).inverse (hK _ i1) hh b') (σ := σ)
        (hfr _ i0 b (by rw [show u + 0 * (v - u) = u by ring]; exact hb))
        (hfr _ i1 b' (by rw [show u + 1 * (v - u) = v by ring]; exact hb'))
        (by rw [(moveBorder_inverse (hk _ i0)).1, (moveBorder_inverse (hk _ i1)).1]; exact hσ)
      rwa [hc _ u i0 hu b (by ring), hc _ v i1 hv b' (by ring)] at key
  refine ⟨o, hDF, hpath, funext fun b => ?_, funext fun b => ?_⟩
  · have key : ∀ (K' : ℝ) (hK' : 1 / 5 ≤ K') (k' : ℝ → ℝ) (hk' : IsHeightMove h K' k')
        (C' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), K' = h → (∀ t, k' t = t) → C' = B₀ →
        sgn K' hK' C' (moveBorder hk'.inverse hK' hh b) = sgn h hh B₀ b := by
      rintro _ hK' k' hk' _ rfl hid rfl
      rw [moveBorder_eq_self _ fun t => by simpa [hid] using hk'.invFun_apply t]
    have hid : k 0 = id := funext fun t => by simp [k]
    rw [ho 0 (left_mem_Icc.2 zero_le_one)]
    refine key (K 0) (hK 0 (left_mem_Icc.2 zero_le_one)) (k 0) (hk 0 (left_mem_Icc.2 zero_le_one))
      (C 0) (by simp [K]) (fun t => congrFun hid t) ?_
    have e : (1 - (0 : ℝ)) • B₀ + (0 : ℝ) • moveTerm g B = B₀ := by funext x; ext v : 1; simp
    simp only [C, e, hid]
    funext x
    simp [moveTerm, movePoint,
      show Function.invFun (id : ℝ → ℝ) = id from funext (IsHeightMove.refl h).invFun_apply]
  · have key : ∀ (K' : ℝ) (hK' : 1 / 5 ≤ K') (k' : ℝ → ℝ) (hk' : IsHeightMove h K' k')
        (C' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), K' = H → k' = g → C' = B →
        sgn K' hK' C' (moveBorder hk'.inverse hK' hh b) =
          sgn H hH B (moveBorder hg.inverse hH hh b) := by
      rintro _ hK' _ hk' _ rfl rfl rfl
      rfl
    have hid : k 1 = g := funext fun t => by simp [k]
    rw [ho 1 (right_mem_Icc.2 zero_le_one)]
    refine key (K 1) (hK 1 (right_mem_Icc.2 zero_le_one)) (k 1)
      (hk 1 (right_mem_Icc.2 zero_le_one)) (C 1) (by simp [K]) hid ?_
    have e : (1 - (1 : ℝ)) • B₀ + (1 : ℝ) • moveTerm g B = moveTerm g B := by
      funext x; ext v : 1; simp
    funext x
    simp only [C, hid, e]
    rw [moveTerm_comp hg.inverse hg]
    simp [moveTerm, movePoint, hg.apply_invFun]

variable {φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ} {σ : ℤˣ}
  {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgn' : ∀ K : ℝ, ∀ hK : 1 / 5 ≤ K,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hK → ℤ}
  {B₁ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

-- The patchings of function spaces make the instance searches long.
set_option maxHeartbeats 400000 in
/-- **Configurations at two heights, read at one, have one value.** -/
theorem exists_value_heights (hs : IsModelSign e e' s) (hr : IsRectangleSignSystem φ sgn)
    (hr' : IsRectangleSignSystem φ' sgn') (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
    (he : IsGeneric e) (he' : IsGeneric e') (hg : IsHeightMove h H g)
    (hB₀ : IsRectanglePotential h φ B₀) (hB₁ : IsRectanglePotential H φ B₁)
    (hS : IsPotential e e' S) {L : ℝ} {G₀ G₁ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG₀ : ∀ T ≥ L, IsRectanglePotential h φ' (G₀ T))
    (hG₁ : ∀ T ≥ L, IsRectanglePotential H φ' (G₁ T)) {c : ℝ}
    (hP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh (G₀ T))
        (rectangleModelMap hh B₀) (spacedStripMap S) c ε ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched
        (moveOperator hg hh hH (rectangleModelMap hH (G₁ T)))
        (moveOperator hg hh hH (rectangleModelMap hH B₁)) (spacedStripMap S) c ε)
    {f₀ f₁ : RectangleBorder d hh} {g₀ : StripBorder d}
    (hf₀ : f₀.IsFraming (rectangleModelMap hh B₀) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hf₁ : f₁.IsFraming (moveOperator hg hh hH (rectangleModelMap hH B₁)) ⊤ ⊤
      (pointForms d 4 (isSpaced_pair hh)))
    (hg₀ : IsModelFraming g₀ S) {ℓ₀ : Fin f₀.n → RectangleW d hh →L[ℝ] ℝ}
    {ℓ₁ : Fin f₁.n → RectangleW d hh →L[ℝ] ℝ} {ℓ' : Fin g₀.n → FarFloer.Signs.StripW d →L[ℝ] ℝ}
    (hℓ₀ : ∀ i u, f₀.Q u i = ℓ₀ i u) (hℓ₁ : ∀ i u, f₁.Q u i = ℓ₁ i u)
    (hℓ' : ∀ i, ∀ u : sectionSubmodule d, g₀.Q u i = ℓ' i ((stripSpaces d).emb u)) :
    ∃ η > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T), ∃ z : ℤ,
      HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' h hh (G₀ T)) (sgn h hh B₀) (s S) f₀ g₀ ℓ₀ ℓ' η z ∧
      HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (fun b => sgn' H hH (G₁ T) (moveBorder hg.inverse hH hh b))
          (fun b => sgn H hH B₁ (moveBorder hg.inverse hH hh b)) (s S) f₁ g₀ ℓ₁ ℓ' η z := by
  obtain ⟨o₁, hF₁, ho₁, o₁0, o₁1⟩ := exists_pathSign_heights (hh := hh) (hH := hH) hr hφ hg hB₀ hB₁
  let ι := {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T ∧ L ≤ T}
  let W : ι → ℝ := fun k => k.1
  have hlim : Tendsto W (comap W atTop) atTop := tendsto_comap
  choose o hF ho o0 o1 using fun k : ι =>
    exists_pathSign_heights (hh := hh) (hH := hH) hr' hφ' hg (hG₀ k.1 k.2.2.2) (hG₁ k.1 k.2.2.2)
  let P : ι → ℝ → _ := fun k (_ : ℝ) =>
    endPatching d 4 σ (isSpaced_pair hh) (le_refl (W k)) k.2.1 k.2.2.1
  let R := pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top
  have hW : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) :=
    instCompleteRectangleW (hh := hh)
  have hWι : ∀ _ : ι, CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) := fun _ => hW
  have hlin : ∀ A A' : RectangleW d hh →L[ℝ] RectangleE d h,
      ContinuousOn (fun τ : ℝ => (1 - τ) • A + τ • A') (Icc 0 1) := fun A A' =>
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hR₂ := realises_stripModelMap he he' hS
  obtain ⟨η, hη, key⟩ := exists_value_eq (P := P) (l := comap W atTop) (c := c) (R₁ := R)
    (R₂ := stripSpaces d) (Rv := fun _ => R) (o := o)
    (D₁ := fun τ : ℝ => ⇑((1 - τ) • rectangleModelMap hh B₀ +
      τ • moveOperator hg hh hH (rectangleModelMap hH B₁)))
    (L₁ := fun τ : ℝ => (1 - τ) • rectangleModelMap hh B₀ +
      τ • moveOperator hg hh hH (rectangleModelMap hH B₁))
    (D₂ := fun _ : ℝ => modelOperator S) (L₂ := fun _ : ℝ => spacedStripMap (p := 4) S)
    (D := fun k (τ : ℝ) => ⇑((1 - τ) • rectangleModelMap hh (G₀ k.1) +
      τ • moveOperator hg hh hH (rectangleModelMap hH (G₁ k.1))))
    (L := fun k (τ : ℝ) => (1 - τ) • rectangleModelMap hh (G₀ k.1) +
      τ • moveOperator hg hh hH (rectangleModelMap hH (G₁ k.1)))
    (o₁ := o₁) (o₂ := fun _ : ℝ => s S)
    (fun τ hτ => ⟨pointRealisation_realises _ _ _, hF₁ τ hτ⟩) (hlin _ _) (fun _ _ => hR₂)
    continuousOn_const
    (Eventually.of_forall fun k =>
      ⟨fun τ hτ => ⟨pointRealisation_realises _ _ _, hF k τ hτ⟩, hlin _ _, ho k⟩)
    (fun ε hε => (hlim.eventually (hP ε hε)).mono fun k hk τ hτ => by
      have h2 := isPatched_combination (hk k.2.1 k.2.2.1).1 (hk k.2.1 k.2.2.1).2
        (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
      rwa [← add_smul, sub_add_cancel, one_smul] at h2)
    (fun _ => zero_mem_pointForms) zero_mem_pointForms zero_mem_stripForms ho₁
    (isPathSign_strip hs (fun _ _ => hS) fun τ _ ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (hasBlocks_main (fun k => le_refl (W k)) (fun k => k.2.1) (fun k => k.2.2.1) hlim two_lt_four
      four_ne_top R fun q hq => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top hq)
    (hasBlocks_strip (fun k => le_refl (W k)) (fun k => k.2.1) (fun k => k.2.2.1) hlim two_lt_four
      four_ne_top (stripSpaces d)
      fun q hq => exists_eval_of_stripForms two_lt_four four_ne_top hq)
    (f := f₀) (b := f₁) (f' := g₀) (b' := g₀) (by simpa using hf₀) (by simpa using hf₁) hg₀ hg₀
    (fun i u => hℓ₀ i u) (fun i u => hℓ₁ i u) hℓ' hℓ'
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_comap.1 key, eventually_ge_atTop L] with T hk hTL hT hF'
  obtain ⟨z, z₀, z₁⟩ := hk ⟨T, hT, hF', hTL⟩ rfl
  rw [o0, o₁0] at z₀
  rw [o1, o₁1] at z₁
  exact ⟨z, z₀, z₁⟩

end FloerTheory.RectangleSigns

end
