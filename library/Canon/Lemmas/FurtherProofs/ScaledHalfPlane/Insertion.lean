/-
Multiplication of sections and right-hand sides for operators on marked half planes.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Border
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierMap

/-!
# Insertions

A piece is put into a glued half plane, and the glued half plane is restricted to a piece, by a
field of linear maps that multiplies sections and right-hand sides.  Where the field is near the
identity it respects the border up to a small error.

## Main definitions

* `ScaledHalfPlane.BorderedOperator.Insertion P R m c ε`: the multiplication by `m`.

## Main results

* `ScaledHalfPlane.BorderedOperator.Insertion.sum_onSections`,
  `ScaledHalfPlane.BorderedOperator.Insertion.sum_onValues`: partitions of unity.
* `ScaledHalfPlane.BorderedOperator.Insertion.norm_onValues_sub_le`,
  `ScaledHalfPlane.BorderedOperator.Insertion.abs_form_sub_le`: the border.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

theorem norm_apply_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : V →L[ℝ] V}
    {η : ℝ} (h : ‖S - .id ℝ V‖ ≤ η) (x : V) : ‖S x - x‖ ≤ η * ‖x‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ h x

namespace BorderedOperator

variable {d : ℕ} {U Q U' Q' : Type*}

/-- The multiplication of sections and right-hand sides for `P` by the field `m`, with values in
those for `R`; it is bounded by `c` and commutes with the operators up to `ε`. -/
structure Insertion (P : BorderedOperator d U Q) (R : BorderedOperator d U' Q')
    (m : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (c ε : ℝ) where
  /-- The sections. -/
  onSections : sections P.marks P.weight P.boundary →L[ℝ] sections R.marks R.weight R.boundary
  /-- The right-hand sides. -/
  onValues : Lp (Fin d → ℂ) 4 (area P.marks P.weight) →L[ℝ]
    Lp (Fin d → ℂ) 4 (area R.marks R.weight)
  norm_onSections_le : ‖onSections‖ ≤ c
  norm_onValues_le : ‖onValues‖ ≤ c
  contDiffOn : ContDiffOn ℝ ∞ m (upperHalf \ P.marks)
  isTest : ∀ v, IsTest P.marks P.boundary v → IsTest R.marks R.boundary fun z => m z (v z)
  coeFn_onSections : ∀ ξ, ((onSections ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
    productRule P.marks R.marks m z (ξ.1 z)
  coeFn_onValues : ∀ f, (onValues f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
    (scale R.marks z / scale P.marks z) • m z (f z)
  norm_operator_sub_le : ∀ ξ, ‖operator R.marks R.weight R.boundary R.term (onSections ξ) -
    onValues (operator P.marks P.weight P.boundary P.term ξ)‖ ≤ ε * ‖ξ‖

namespace Insertion

section Sum

variable {ι : Type*} [Fintype ι] {V S : ι → Type*} {P : ∀ k, BorderedOperator d (V k) (S k)}
  {R : BorderedOperator d U Q} {m m' : ι → ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {c c' ε ε' C : ℝ}
  (ins : ∀ k, (P k).Insertion R (m' k) c ε) (res : ∀ k, R.Insertion (P k) (m k) c' ε')

/-- Near almost every point the products of the fields have the sum one. -/
private theorem ae_eventually_sum_eq
    (h : ∀ z ∈ upperHalf, z ∉ R.marks → (∀ k, z ∉ (P k).marks) →
      ∑ k, (m' k z).comp (m k z) = .id ℝ _) :
    ∀ᵐ z ∂volume.restrict upperHalf, (z ∈ upperHalf \ R.marks ∧ ∀ k, z ∈ upperHalf \ (P k).marks) ∧
      (fun z => ∑ k, (m' k z).comp (m k z)) =ᶠ[𝓝[upperHalf] z] fun _ => .id ℝ _ := by
  filter_upwards [ae_restrict_mem_diff R.marks, eventually_all.2 fun k =>
    ae_restrict_mem_diff (P k).marks] with z hz hzP
  refine ⟨⟨hz, hzP⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (R.marks.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2), eventually_all.2 fun k =>
    nhdsWithin_le_nhds ((P k).marks.finite_toSet.isClosed.isOpen_compl.mem_nhds (hzP k).2)]
    with y h₁ h₂ h₃
  exact h y h₁ h₂ h₃

include ins res in
/-- **Sections are the sums of their parts.** -/
theorem sum_onSections (hP : ∀ k, IsMarking (P k).marks) (hR : IsMarking R.marks)
    (hw : IsWeight R.marks C R.weight) (h : ∀ z ∈ upperHalf, z ∉ R.marks →
      (∀ k, z ∉ (P k).marks) → ∑ k, (m' k z).comp (m k z) = .id ℝ _)
    (ξ : sections R.marks R.weight R.boundary) :
    ∑ k, (ins k).onSections ((res k).onSections ξ) = ξ := by
  refine Subtype.ext (Lp.ext ((ae_area_iff hR hw).2 ?_))
  rw [Submodule.coe_sum]
  filter_upwards [ae_eventually_sum_eq h, (ae_area_iff hR hw).1 (Lp.coeFn_finsetSum Finset.univ
      fun k => ((ins k).onSections ((res k).onSections ξ)).1),
    eventually_all.2 fun k => (ins k).coeFn_onSections ((res k).onSections ξ),
    eventually_all.2 fun k => (res k).coeFn_onSections ξ] with z ⟨hz, hz'⟩ h₁ h₂ h₃
  have hm (k) :=
    (contDiffWithinAt_of_sdiff (res k).contDiffOn hz.1).differentiableWithinAt (by simp)
  have hm' (k) :=
    (contDiffWithinAt_of_sdiff (ins k).contDiffOn (hz.2 k)).differentiableWithinAt (by simp)
  rw [h₁, Finset.sum_apply]
  simp only [h₂, h₃, productRule_productRule (hP _).1 (hz.2 _) (hm _) (hm' _)]
  rw [← productRule_sum _ hz.1.1 fun k _ => (hm' k).clm_comp (hm k)]
  have hs := (scale_pos hR.1 hz.1.2).ne'
  simp only [productRule, hz'.fderivWithin_eq (hz'.self_of_nhdsWithin hz.1.1),
    hz'.self_of_nhdsWithin hz.1.1]
  simp [hs]

include ins res in
/-- **Right-hand sides are the sums of their parts.** -/
theorem sum_onValues (hP : ∀ k, IsMarking (P k).marks) (hR : IsMarking R.marks)
    (hw : IsWeight R.marks C R.weight) (h : ∀ z ∈ upperHalf, z ∉ R.marks →
      (∀ k, z ∉ (P k).marks) → ∑ k, (m' k z).comp (m k z) = .id ℝ _)
    (f : Lp (Fin d → ℂ) 4 (area R.marks R.weight)) :
    ∑ k, (ins k).onValues ((res k).onValues f) = f := by
  refine Lp.ext ((ae_area_iff hR hw).2 ?_)
  filter_upwards [ae_eventually_sum_eq h, (ae_area_iff hR hw).1 (Lp.coeFn_finsetSum Finset.univ
      fun k => (ins k).onValues ((res k).onValues f)),
    eventually_all.2 fun k => (ins k).coeFn_onValues ((res k).onValues f),
    eventually_all.2 fun k => (res k).coeFn_onValues f] with z ⟨hz, hz'⟩ h₁ h₂ h₃
  have hs := (scale_pos hR.1 hz.1.2).ne'
  have hs' (k) := (scale_pos (hP k).1 (hz.2 k).2).ne'
  have h₄ := congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => T (f z))
    (hz'.self_of_nhdsWithin hz.1.1)
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₄
  rw [h₁, Finset.sum_apply]
  simp only [h₂, h₃, map_smul, smul_smul, div_mul_div_cancel₀ (hs' _), div_self hs, one_smul, h₄]

end Sum

variable {P : BorderedOperator d U Q} {R : BorderedOperator d U' Q'}
  {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {c c' ε C C' κ η : ℝ} (I : P.Insertion R m c ε)

/-- An added right-hand side that the field takes to zero. -/
theorem onValues_eq_zero (hP : IsMarking P.marks) (hR : IsMarking R.marks)
    (hwP : IsWeight P.marks C P.weight) (hwR : IsWeight R.marks C' R.weight)
    {f : Lp (Fin d → ℂ) 4 (area P.marks P.weight)} {v : ℂ → Fin d → ℂ}
    (hf : f =ᵐ[area P.marks P.weight] fun z => scale P.marks z • v z)
    (h : ∀ z ∈ upperHalf, m z (v z) = 0) : I.onValues f = 0 := by
  refine Lp.ext ((ae_area_iff hR hwR).2 ?_)
  filter_upwards [I.coeFn_onValues f, (ae_area_iff hP hwP).1 hf, ae_restrict_mem_diff P.marks,
    (ae_area_iff hR hwR).1 (Lp.coeFn_zero (Fin d → ℂ) 4 _)] with z h₁ h₂ hz h₃
  rw [h₁, h₂, map_smul, h z hz.1, smul_zero, smul_zero, h₃, Pi.zero_apply]

/-- **An added right-hand side** that lives where the field is near the identity. -/
theorem norm_onValues_sub_le (hP : IsMarking P.marks) (hR : IsMarking R.marks)
    (hwP : IsWeight P.marks C P.weight) (hwR : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ)
    (hη : 0 ≤ η) {f : Lp (Fin d → ℂ) 4 (area P.marks P.weight)}
    {g : Lp (Fin d → ℂ) 4 (area R.marks R.weight)} {v : ℂ → Fin d → ℂ}
    (hf : f =ᵐ[area P.marks P.weight] fun z => scale P.marks z • v z)
    (hg : g =ᵐ[area R.marks R.weight] fun z => scale R.marks z • v z)
    (h : ∀ z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ), v z = 0 ∨ (‖m z - .id ℝ _‖ ≤ η ∧
      scale P.marks z ≤ κ * scale R.marks z ∧ scale R.marks z ≤ κ * scale P.marks z ∧
      R.weight z ≤ κ * P.weight z)) : ‖I.onValues f - g‖ ≤ κ ^ 3 * η * ‖f‖ := by
  refine (norm_le_of_ae hP hR hwP hwR f (I.onValues f - g) (a := κ ^ 2 * η) (by positivity) hκ
    ?_).trans_eq (by ring)
  filter_upwards [I.coeFn_onValues f, (ae_area_iff hP hwP).1 hf, (ae_area_iff hR hwR).1 hg,
    (ae_area_iff hR hwR).1 (Lp.coeFn_sub (I.onValues f) g),
    ae_restrict_mem_diff (P.marks ∪ R.marks)] with z h₁ h₂ h₃ h₄ hz
  obtain ⟨hzP, hzR⟩ : z ∉ P.marks ∧ z ∉ R.marks := by simpa [not_or] using hz.2
  have hs := scale_pos hP.1 hzP
  have hs' := scale_pos hR.1 hzR
  have h₅ : (I.onValues f - g) z = scale R.marks z • (m z (v z) - v z) := by
    rw [h₄, Pi.sub_apply, h₁, h₂, h₃, map_smul, smul_smul, div_mul_cancel₀ _ hs.ne', smul_sub]
  rw [h₅]
  refine (h z hz).imp (fun h => by simp [h]) fun ⟨h₆, h₇, h₈, h₉⟩ => ⟨?_, h₇⟩
  have h₆' := norm_apply_sub_le h₆ (v z)
  rw [h₂, norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hs'.le]
  have hw := (hwP.pos z ⟨hz.1, hzP⟩).le
  calc R.weight z * (scale R.marks z * ‖m z (v z) - v z‖)
      ≤ κ * P.weight z * (κ * scale P.marks z * (η * ‖v z‖)) := by gcongr
    _ = κ ^ 2 * η * (P.weight z * (scale P.marks z * ‖v z‖)) := by ring

section Form

variable {f : ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)} {l : sections P.marks P.weight P.boundary →L[ℝ] ℝ}
  {l' : sections R.marks R.weight R.boundary →L[ℝ] ℝ}

/-- The jet of a product. -/
private theorem onSections_jet (hP : IsMarking P.marks) (hR : IsMarking R.marks)
    (hwP : IsWeight P.marks C P.weight) (hwR : IsWeight R.marks C' R.weight)
    {v : ℂ → Fin d → ℂ} (hv : IsTest P.marks P.boundary v)
    {ξ : sections P.marks P.weight P.boundary} (hξ : ξ =ᵐ[area P.marks P.weight] jet P.marks v) :
    I.onSections ξ =ᵐ[area R.marks R.weight] jet R.marks fun z => m z (v z) := by
  refine (ae_area_iff hR hwR).2 ?_
  filter_upwards [I.coeFn_onSections ξ, (ae_area_iff hP hwP).1 hξ, ae_restrict_mem_diff P.marks]
    with z h₁ h₂ hz
  rw [h₁, h₂, jet_clm_apply hP.1 hz ((contDiffWithinAt_of_sdiff I.contDiffOn
    hz).differentiableWithinAt (by simp)) (hv.contDiffOn.differentiableOn (by simp) z hz.1)]

/-- An added equation that reads values where the field is zero. -/
theorem form_eq_zero (hP : IsMarking P.marks) (hR : IsMarking R.marks)
    (hwP : IsWeight P.marks C P.weight) (hwR : IsWeight R.marks C' R.weight)
    (hl' : ∀ v, IsTest R.marks R.boundary v → ∀ ξ : sections R.marks R.weight R.boundary,
      ξ =ᵐ[area R.marks R.weight] jet R.marks v → l' ξ = f.sum fun z ℓ => ℓ (v z))
    (h : ∀ z ∈ f.support, m z = 0) (ξ : sections P.marks P.weight P.boundary) :
    l' (I.onSections ξ) = 0 := by
  refine forall_sections (p := fun ξ => l' (I.onSections ξ) = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun ξ v hv hξ => ?_) ξ
  rw [hl' _ (I.isTest v hv) _ (I.onSections_jet hP hR hwP hwR hv hξ)]
  exact Finset.sum_eq_zero fun z hz => by simp [h z hz]

/-- **An added equation** that reads values where the field is near the identity. -/
theorem abs_form_sub_le (hP : IsMarking P.marks) (hR : IsMarking R.marks)
    (hwP : IsWeight P.marks C P.weight) (hwR : IsWeight R.marks C' R.weight) (hη : 0 ≤ η)
    (hc : 0 ≤ c')
    (hv : ∀ v, IsTest P.marks P.boundary v → ∀ ξ : sections P.marks P.weight P.boundary,
      ξ =ᵐ[area P.marks P.weight] jet P.marks v →
        ∀ z ∈ upperHalf \ P.marks, P.weight z * ‖v z‖ ≤ c' * ‖ξ‖)
    (hl : ∀ v, IsTest P.marks P.boundary v → ∀ ξ : sections P.marks P.weight P.boundary,
      ξ =ᵐ[area P.marks P.weight] jet P.marks v → l ξ = f.sum fun z ℓ => ℓ (v z))
    (hl' : ∀ v, IsTest R.marks R.boundary v → ∀ ξ : sections R.marks R.weight R.boundary,
      ξ =ᵐ[area R.marks R.weight] jet R.marks v → l' ξ = f.sum fun z ℓ => ℓ (v z))
    (hf : (f.sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ κ)
    (h : ∀ z ∈ f.support, z ∈ upperHalf \ P.marks ∧ ‖m z - .id ℝ _‖ ≤ η)
    (ξ : sections P.marks P.weight P.boundary) :
    |l' (I.onSections ξ) - l ξ| ≤ κ * c' * η * ‖ξ‖ := by
  refine forall_sections (p := fun ξ => |l' (I.onSections ξ) - l ξ| ≤ κ * c' * η * ‖ξ‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun ξ v hvt hξ => ?_) ξ
  rw [hl' _ (I.isTest v hvt) _ (I.onSections_jet hP hR hwP hwR hvt hξ), hl v hvt ξ hξ, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_sub_distrib]
  have h₁ : ∀ z ∈ f.support, |f z (m z (v z)) - f z (v z)| ≤
      ‖f z‖ / P.weight z * (c' * η * ‖ξ‖) := fun z hz => by
    obtain ⟨hzP, hm⟩ := h z hz
    have hw := hwP.pos z hzP
    have h₂ := norm_apply_sub_le hm (v z)
    have h₃ : ‖v z‖ ≤ c' * ‖ξ‖ / P.weight z := by
      rw [le_div_iff₀ hw, mul_comm]
      exact hv v hvt ξ hξ z hzP
    rw [← map_sub, ← Real.norm_eq_abs]
    calc ‖f z (m z (v z) - v z)‖ ≤ ‖f z‖ * (η * (c' * ‖ξ‖ / P.weight z)) :=
          ((f z).le_opNorm _).trans (by gcongr; exact h₂.trans (by gcongr))
      _ = ‖f z‖ / P.weight z * (c' * η * ‖ξ‖) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₁).trans ?_)
  rw [← Finset.sum_mul]
  calc _ ≤ κ * (c' * η * ‖ξ‖) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = κ * c' * η * ‖ξ‖ := by ring

end Form

end Insertion

end BorderedOperator

end ScaledHalfPlane

end
