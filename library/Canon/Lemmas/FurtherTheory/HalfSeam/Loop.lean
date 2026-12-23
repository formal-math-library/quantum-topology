/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.SideChart
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The loop of a half seam

The loop leaves the crossing on the upper side of the seam, passes over the seam beyond the next
end, and comes back on the lower side.
-/

open Filter Set Topology
open scoped unitInterval

noncomputable section

namespace Teichmuller.FurtherTheory

/-- The closed half-plane of sign `ε` without `0` and `1`. -/
def sidePart (ε : ℝ) : Set ℂ :=
  {w | 0 ≤ ε * w.im ∧ w ≠ 0 ∧ w ≠ 1}

/-- It is contractible. -/
theorem contractibleSpace_sidePart {ε : ℝ} (hε : ε ≠ 0) : ContractibleSpace (sidePart ε) := by
  have him : ε * (((ε⁻¹ : ℝ) : ℂ) * Complex.I).im = 1 := by simp [hε]
  have hstar : StarConvex ℝ (((ε⁻¹ : ℝ) : ℂ) * Complex.I) (sidePart ε) := by
    intro w hw a b ha hb hab
    have h1 : ε * (a • (((ε⁻¹ : ℝ) : ℂ) * Complex.I) + b • w).im = a + b * (ε * w.im) := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mul_add]
      rw [mul_left_comm, him, mul_one]
      ring
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hw
    · have h2 : 0 < ε * (a • (((ε⁻¹ : ℝ) : ℂ) * Complex.I) + b • w).im := by
        rw [h1]
        exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb hw.1)
      refine ⟨h2.le, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h2 <;> simp at h2
  exact hstar.contractibleSpace ⟨2, by simp [sidePart]⟩

/-- It is locally path connected. -/
theorem locallyPathConnectedSpace_sidePart (ε : ℝ) : LocallyPathConnectedSpace (sidePart ε) := by
  have hconv : Convex ℝ {w : ℂ | 0 ≤ ε * w.im} :=
    (convex_Ici (0 : ℝ)).linear_preimage (ε • Complex.imLm)
  have := hconv.locallyPathConnectedSpace
  have hsub : sidePart ε ⊆ {w : ℂ | 0 ≤ ε * w.im} := fun w hw => hw.1
  have hO : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
  refine IsOpenEmbedding.locallyPathConnectedSpace (e := inclusion hsub)
    ⟨IsEmbedding.inclusion hsub, ?_⟩
  rw [range_inclusion]
  convert hO.preimage (continuous_subtype_val (p := (· ∈ {w : ℂ | 0 ≤ ε * w.im}))) using 1
  ext w
  simp only [sidePart, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or]
  exact ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩

variable {S : Type*} [TopologicalSpace S] {A P : Set S} {χ : OpenPartialHomeomorph S ℂ}
  {φ : ℝ × ℝ → S}

/-- The segment from a point of a half-plane to `3 / 2`. -/
def segmentTo {ε : ℝ} {w : ℂ} (hw : 0 < ε * w.im) : C(I, sidePart ε) where
  toFun t := ⟨(1 - t : ℝ) * w + (t : ℝ) * (3 / 2 : ℂ), by
    have him : ε * ((1 - t : ℝ) * w + (t : ℝ) * (3 / 2 : ℂ)).im = (1 - t) * (ε * w.im) := by
      simp
      ring
    rcases t.2.2.eq_or_lt with h | h
    · simp only [sidePart, mem_ofPred_eq, him]
      simp only [h]
      norm_num
    · have h2 : 0 < ε * ((1 - t : ℝ) * w + (t : ℝ) * (3 / 2 : ℂ)).im := by
        rw [him]
        exact mul_pos (by linarith) hw
      refine ⟨h2.le, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h2 <;> simp at h2⟩
  continuous_toFun := by fun_prop

/-- The segment is real only at its end. -/
theorem segmentTo_im {ε : ℝ} {w : ℂ} (hw : 0 < ε * w.im) (t : I) :
    (segmentTo hw t : ℂ).im = 0 ↔ t = 1 := by
  have h : (segmentTo hw t : ℂ).im = (1 - t) * w.im := by simp [segmentTo]
  have hw0 : w.im ≠ 0 := fun e => by simp [e] at hw
  rw [h, mul_eq_zero, or_iff_left hw0, sub_eq_zero, eq_comm, Subtype.ext_iff]
  rfl

/-- A closed path that stays in `P` and meets `A` once, off its base point, as a closed curve. -/
theorem exists_closedCurve_of_path {x : S} (γ : Path x x) {t₀ : I} (h0 : t₀ ≠ 0) (h1 : t₀ ≠ 1)
    (hγ : ∀ t : I, t ≠ 0 → t ≠ 1 → γ t ∈ P ∧ (γ t ∈ A ↔ t = t₀)) :
    ∃ a : C(Circle, S), (∀ t : I, a (Circle.exp (2 * Real.pi * t)) = γ t) ∧ a 1 = x ∧
      (∀ z ≠ 1, a z ∈ P) ∧ ∃! z, z ≠ 1 ∧ a z ∈ A := by
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_circleMap γ
  have hpar : ∀ z : Circle, z ≠ 1 →
      ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ Circle.exp (2 * Real.pi * t) = z := fun z hz => by
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    exact ⟨t, fun e => hz (by simp [e]), fun e => hz (by simp [e]), rfl⟩
  refine ⟨a, ha, by simpa using ha 0, fun z hz => ?_,
    ⟨Circle.exp (2 * Real.pi * t₀), ⟨fun e => ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨t, ht0, ht1, rfl⟩ := hpar z hz
    rw [ha]
    exact (hγ t ht0 ht1).1
  · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e
    have hn' : (t₀ : ℝ) = n := by
      have := Real.pi_pos
      nlinarith
    have h2 : (0 : ℝ) < n := hn' ▸ lt_of_le_of_ne t₀.2.1 fun e => h0 (Subtype.ext e.symm)
    have h3 : (n : ℝ) < 1 := hn' ▸ lt_of_le_of_ne t₀.2.2 fun e => h1 (Subtype.ext e)
    have h2' : 0 < n := by exact_mod_cast h2
    have h3' : n < 1 := by exact_mod_cast h3
    omega
  · rw [ha]
    exact (hγ t₀ h0 h1).2.2 rfl
  · rintro z ⟨hz, hzA⟩
    obtain ⟨t, ht0, ht1, rfl⟩ := hpar z hz
    rw [ha] at hzA
    rw [(hγ t ht0 ht1).2.1 hzA]

/-- Along one side of the seam from the crossing to the point `3 / 2`, with the lifts. -/
theorem IsSideChart.exists_arm (h : IsSideChart A P φ χ) (hφ : IsOpenEmbedding φ)
    (hA : φ ⁻¹' A = {p | p.2 = 0}) (hP : ∀ t s, 0 < t → φ (t, s) ∈ P) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ γ : Path (φ (0, 0)) (χ.symm (3 / 2)),
      (∀ t ≠ 0, γ t ∈ P ∧ (γ t ∈ A ↔ t = 1)) ∧
      ∀ (X : Type) [TopologicalSpace X] (p : C(X, S)) (u : C(ℝ × ℝ, X)) (F : C(sidePart ε, X)),
        (∀ x, p (u x) = φ x) → (∀ w, p (F w) = χ.symm w) →
        (∀ w : sidePart ε, (w : ℂ) = χ (φ (1, ε)) → F w = u (1, ε)) →
        ∃ L : C(I, X), L 0 = u (0, 0) ∧ (∀ w : sidePart ε, (w : ℂ) = 3 / 2 → L 1 = F w) ∧
          ∀ t, p (L t) = γ t := by
  have hw : 0 < ε * (χ (φ (1, ε))).im := by
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact h.im_pos 1 1 one_pos one_pos
    · rw [neg_one_mul, neg_pos]
      exact h.im_neg 1 (-1) one_pos (by norm_num)
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hw
  have hs : ∀ t s, 0 < t → φ (t, s) ∈ χ.source := fun t s ht => h.source_eq ▸ hP t s ht
  have ht : ∀ w ∈ sidePart ε, w ∈ χ.target := fun w hw => by
    rw [h.target_eq]
    simpa using hw.2
  have h0 : (segmentTo hw 0 : ℂ) = χ (φ (1, ε)) := by simp [segmentTo]
  have h1 : (segmentTo hw 1 : ℂ) = 3 / 2 := by simp [segmentTo]
  let γ₁ : Path (φ (0, 0)) (φ (1, ε)) :=
    { toFun := fun t => φ (t, ε * t)
      continuous_toFun := hφ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let γ₂ : Path (φ (1, ε)) (χ.symm (3 / 2)) :=
    { toFun := fun t => χ.symm (segmentTo hw t)
      continuous_toFun := χ.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp (segmentTo hw).continuous) fun t => ht _ (segmentTo hw t).2
      source' := by rw [h0, χ.left_inv (hs 1 ε one_pos)]
      target' := by rw [h1] }
  refine ⟨γ₁.trans γ₂, fun t ht0 => ?_, fun X _ p u F hu hF hFu => ?_⟩
  · have ht0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm)
    rw [Path.trans_apply]
    split_ifs with hle
    · have h2 : (0 : ℝ) < 2 * t := by linarith
      refine ⟨hP _ _ h2, fun hmem => ?_, fun e => ?_⟩
      · exact absurd (hA.subset hmem : ε * (2 * (t : ℝ)) = 0) (mul_ne_zero hε0 h2.ne')
      · rw [e] at hle
        norm_num at hle
    · have hmem := ht _ (segmentTo hw ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 hle).le, t.2.2⟩⟩).2
      refine ⟨h.source_eq ▸ χ.map_target hmem, ?_⟩
      show χ.symm _ ∈ A ↔ _
      rw [h.mem_iff _ (χ.map_target hmem), χ.right_inv hmem, segmentTo_im, Subtype.ext_iff,
        Subtype.ext_iff]
      simp only [Icc.coe_one]
      constructor <;> intro e <;> linarith
  · let L₁ : Path (u (0, 0)) (u (1, ε)) :=
      { toFun := fun t => u (t, ε * t)
        continuous_toFun := u.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    let L₂ : Path (u (1, ε)) (F (segmentTo hw 1)) :=
      { toFun := fun t => F (segmentTo hw t)
        continuous_toFun := F.continuous.comp (segmentTo hw).continuous
        source' := hFu _ h0
        target' := rfl }
    refine ⟨(L₁.trans L₂).toContinuousMap, (L₁.trans L₂).source, fun w hw' =>
      (L₁.trans L₂).target.trans (congrArg F (Subtype.ext (h1.trans hw'.symm))), fun t => ?_⟩
    show p ((L₁.trans L₂) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hu _
    · exact hF _

/-- **The loop of a half seam**, with its lifts. -/
theorem IsSideChart.exists_loop (h : IsSideChart A P φ χ) (hφ : IsOpenEmbedding φ)
    (hA : φ ⁻¹' A = {p | p.2 = 0}) (hP : ∀ t s, 0 < t → φ (t, s) ∈ P) :
    ∃ a : C(Circle, S), a 1 = φ (0, 0) ∧ (∀ z ≠ 1, a z ∈ P) ∧ (∃! z, z ≠ 1 ∧ a z ∈ A) ∧
      ∀ (X : Type) [TopologicalSpace X] (p : C(X, S)) (u : C(ℝ × ℝ, X)) (F : C(sidePart 1, X))
        (F' : C(sidePart (-1), X)) (K : C(X, X)), (∀ x, p (K x) = p x) → (∀ x, p (u x) = φ x) →
        (∀ w, p (F w) = χ.symm w) → (∀ w, p (F' w) = χ.symm w) →
        (∀ w : sidePart 1, (w : ℂ) = χ (φ (1, 1)) → F w = u (1, 1)) →
        (∀ w : sidePart (-1), (w : ℂ) = χ (φ (1, -1)) → F' w = u (1, -1)) →
        (∀ (w : sidePart 1) (w' : sidePart (-1)), (w : ℂ) = 3 / 2 → (w' : ℂ) = 3 / 2 →
          F w = K (F' w')) →
        ∃ L : C(I, X), L 0 = u (0, 0) ∧ L 1 = K (u (0, 0)) ∧
          ∀ t : I, p (L t) = a (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨γ, hγ, hγL⟩ := h.exists_arm hφ hA hP (Or.inl rfl)
  obtain ⟨γ', hγ', hγL'⟩ := h.exists_arm hφ hA hP (Or.inr rfl)
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun e => by have := congrArg Subtype.val e; norm_num [m] at this
  have hm1 : m ≠ 1 := fun e => by have := congrArg Subtype.val e; norm_num [m] at this
  obtain ⟨a, ha, ha1, haP, haA⟩ := exists_closedCurve_of_path (P := P) (A := A) (γ.trans γ'.symm)
    hm0 hm1 fun t ht0 ht1 => by
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)
    have hm : t = m ↔ (t : ℝ) = 1 / 2 := Subtype.ext_iff
    rw [Path.trans_apply, hm]
    split_ifs with hle
    · obtain ⟨e1, e2⟩ := hγ ⟨2 * t, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.2.1, hle⟩⟩
        (fun e => ht0 (Subtype.ext (by simpa using congrArg Subtype.val e)))
      refine ⟨e1, e2.trans ?_⟩
      rw [Subtype.ext_iff]
      simp only [Icc.coe_one]
      constructor <;> intro e <;> linarith
    · rw [Path.symm_apply]
      obtain ⟨e1, e2⟩ := hγ' (unitInterval.symm ⟨2 * t - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hle).le, t.2.2⟩⟩) (fun e => by
          have := congrArg Subtype.val e
          simp at this
          linarith)
      refine ⟨e1, e2.trans ?_⟩
      rw [Subtype.ext_iff]
      simp only [Icc.coe_one, unitInterval.coe_symm_eq]
      constructor <;> intro e <;> linarith
  refine ⟨a, ha1, haP, haA, fun X _ p u F F' K hK hu hF hF' hFu hFu' hKF => ?_⟩
  obtain ⟨L₁, e0, e1, e2⟩ := hγL X p u F hu hF hFu
  obtain ⟨L₂, e0', e1', e2'⟩ := hγL' X p u F' hu hF' hFu'
  have hmem : ∀ ε : ℝ, (3 / 2 : ℂ) ∈ sidePart ε := fun ε => ⟨by simp, by norm_num, by norm_num⟩
  let M₁ : Path (u (0, 0)) (F ⟨3 / 2, hmem 1⟩) := ⟨L₁, e0, e1 _ rfl⟩
  let M₂ : Path (K (u (0, 0))) (F ⟨3 / 2, hmem 1⟩) :=
    ⟨K.comp L₂, congrArg K e0', (congrArg K (e1' ⟨3 / 2, hmem (-1)⟩ rfl)).trans
      (hKF _ _ rfl rfl).symm⟩
  refine ⟨(M₁.trans M₂.symm).toContinuousMap, (M₁.trans M₂.symm).source,
    (M₁.trans M₂.symm).target, fun t => ?_⟩
  show p ((M₁.trans M₂.symm) t) = _
  rw [ha, Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact e2 _
  · exact (hK _).trans (e2' _)

/-- A lift of a closed curve along one turn goes on along the line. -/
theorem exists_line_lift {X : Type*} [TopologicalSpace X] {p : X → S} (hp : IsCoveringMap p)
    {a : C(Circle, S)} {L : C(I, X)} (hL : ∀ t : I, p (L t) = a (Circle.exp (2 * Real.pi * t))) :
    ∃ M : C(ℝ, X), M 0 = L 0 ∧ M 1 = L 1 ∧
      ∀ s : ℝ, p (M s) = a (Circle.exp (2 * Real.pi * s)) := by
  obtain ⟨M, ⟨hM0, hM⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => a (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 (L 0) (by simp [hL])
  have h := congrFun (hp.eq_of_comp_eq (M.continuous.comp continuous_subtype_val) L.continuous
    (funext fun t : I => (congrFun hM t).trans (hL t).symm) 0 hM0)
  exact ⟨M, hM0, h 1, congrFun hM⟩

end Teichmuller.FurtherTheory
