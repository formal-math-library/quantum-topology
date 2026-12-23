/-
The velocities of discs near the levels of a building along motions of the domain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Levels
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearMotions

/-!
# Motions near the levels of a building

Near a level of a building the velocities of discs along motions of the domain that are cut off away
from the punctures have right-hand sides near those of the disc of the level.

## Main results

* `KnotContact.FramedTarget.TendstoLevel.tendstoUniformlyOn_translationField`
* `KnotContact.FramedTarget.TendstoLevel.eventually_isNearImage`

Role: lemma.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness
open ScaledHalfPlane (scale)

/-- **Near velocities have near right-hand sides.**  Let the velocities of discs along translations
converge on a compact set `A`, in affine coordinates.  Then so do the right-hand sides of those
along convergent fields that are cut off there. -/
theorem eventually_isNearImage_of_tendstoUniformlyOn {F G : FramedTarget} {L L' : Set Phase}
    {K k : ℕ} {x : ℕ → Fin K → ℝ} {u top' : ℕ → ℂ → Phase} {ends' : ℕ → Fin K → ℂ → Phase}
    {b : Fin k → ℝ} {w top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {α β : ℕ → ℝ}
    (hF : F.IsComplex) (hG : G.IsComplex) (hα : ∀ n, 0 < α n)
    (hu : ∀ n, IsDisc L F.acs (x n) (u n) (top' n) (ends' n)) (hw : IsDisc L' G.acs b w top ends)
    (hw0 : G.translationField b w ≠ 0) {A : Set ℂ} (hA : IsCompact A) (hAb : ∀ i, (b i : ℂ) ∉ A)
    (hV : TendstoUniformlyOn (fun n z => α n • F.translationField (x n) (u n) (β n + α n * z))
      (G.translationField b w) atTop (A ∩ upperHalf))
    (hAx : ∀ᶠ n in atTop, ∀ z ∈ A ∩ upperHalf, ∀ j, (β n + α n * z : ℂ) ≠ x n j)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχA : ∀ z ∉ A, fderiv ℝ χ z = 0) {c : ℂ → ℂ}
    (hc : Differentiable ℂ c) (hc0 : ∀ z ∈ A, c z ≠ 0) {c' : ℕ → ℂ → ℂ}
    (hc' : ∀ n, Differentiable ℂ (c' n)) (hcc : TendstoUniformlyOn c' c atTop A) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, IsNearImage η
      (dbarOperator b (G.potential w) (G.motionField b w fun z => χ z • c z))
      fun z => dbarOperator (x n) (F.potential (u n)) (F.motionField (x n) (u n) fun y =>
        χ ((y - β n) / α n) • c' n ((y - β n) / α n)) (β n + α n * z) := by
  have hχd := hχ.differentiable (by simp)
  have hA' : IsCompact (A ∩ upperHalf) := hA.inter_right isClosed_upperHalf
  have hpt : A ∩ upperHalf ⊆ puncturedHalf b := fun z hz => ⟨hz.2, fun i hi => hAb i (hi ▸ hz.1)⟩
  set g : ℂ → ℂ := fun z => fderiv ℝ χ z 1 + Complex.I * fderiv ℝ χ z Complex.I with hg
  have hg0 : Continuous g := by
    have h1 := hχ.continuous_fderiv (by simp)
    fun_prop
  have key : TendstoUniformlyOn
      (fun n z => (g z * c' n z) • α n • F.translationField (x n) (u n) (β n + α n * z))
      (fun z => (g z * c z) • G.translationField b w z) atTop (A ∩ upperHalf) := by
    have h1 : TendstoLocallyUniformlyOn (fun _ : ℕ => g) g atTop (A ∩ upperHalf) := fun v hv z _ =>
      ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hv⟩
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA').1
      ((h1.mul₀ (hcc.mono inter_subset_left).tendstoLocallyUniformlyOn hg0.continuousOn
        hc.continuous.continuousOn).smul₀ hV.tendstoLocallyUniformlyOn
          (hg0.mul hc.continuous).continuousOn
            ((hw.contDiffOn_translationField hG).continuousOn.mono hpt))
  have hz0 : ∀ z, z ∉ A ∩ upperHalf → z ∈ upperHalf → g z = 0 := fun z hz hz' => by
    simp [hg, hχA z fun h => hz ⟨h, hz'⟩]
  filter_upwards [tendstoUniformlyOn_iff.1 key η hη, hAx] with n hn hn'
  have hα0 : (α n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hα n).ne'
  have himg : ∀ z, (β n + α n * z : ℂ) ∈ puncturedHalf (x n) →
      (α n ^ 2) • dbarOperator (x n) (F.potential (u n)) (F.motionField (x n) (u n) fun y =>
        χ ((y - β n) / α n) • c' n ((y - β n) / α n)) (β n + α n * z) =
      (g z * c' n z) • α n • F.translationField (x n) (u n) (β n + α n * z) := fun z hz => by
    have h1 : ((β n + α n * z - β n) / α n : ℂ) = z := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hα0]
    have h2 : HasFDerivAt (fun y : ℂ => (y - β n) / α n) ((α n)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
        (β n + α n * z) := by
      refine ((((hasDerivAt_id _).sub_const _).div_const _).hasFDerivAt.restrictScalars
        ℝ).congr_fderiv ?_
      ext v
      simp [div_eq_mul_inv, mul_comm]
    have h3 : HasFDerivAt (fun y : ℂ => χ ((y - β n) / α n))
        ((fderiv ℝ χ z).comp ((α n)⁻¹ • ContinuousLinearMap.id ℝ ℂ)) (β n + α n * z) :=
      HasFDerivAt.comp (g := χ) _ (by rw [h1]; exact (hχd z).hasFDerivAt) h2
    rw [(hu n).dbarOperator_cut_eq hF hz (χ := fun y => χ ((y - β n) / α n))
      (c := fun y => c' n ((y - β n) / α n)) h3.differentiableAt ((hc' n _).comp _ (by fun_prop)),
      h3.fderiv, h1, ← Complex.coe_smul, ← Complex.coe_smul (α n), smul_smul, smul_smul]
    congr 1
    simp [hg]
    field_simp
  have hα2 : α n ^ 2 ≠ 0 := (pow_pos (hα n) 2).ne'
  have hup : ∀ z : ℂ, (β n + α n * z : ℂ) ∈ upperHalf ↔ z ∈ upperHalf := fun z => by
    simp [upperHalf, mul_nonneg_iff_of_pos_left (hα n)]
  have himg0 : ∀ z, z ∉ A ∩ upperHalf ∨ g z = 0 →
      dbarOperator (x n) (F.potential (u n)) (F.motionField (x n) (u n) fun y =>
        χ ((y - β n) / α n) • c' n ((y - β n) / α n)) (β n + α n * z) = 0 := fun z hz => by
    by_cases hzx : (β n + α n * z : ℂ) ∈ puncturedHalf (x n)
    · refine (smul_eq_zero_iff_right hα2).1 ((himg z hzx).trans ?_)
      rw [hz.elim (hz0 z · ((hup z).1 hzx.1)) id, zero_mul, zero_smul]
    · exact if_neg hzx
  refine ⟨α n ^ 2, pow_pos (hα n) 2, fun z => ⟨?_, fun hψ => himg0 z ?_⟩⟩
  · beta_reduce
    by_cases hz : z ∈ A ∩ upperHalf
    · rw [himg z ⟨(hup z).2 hz.2, hn' z hz⟩, hw.dbarOperator_cut_eq hG (hpt hz) (hχd z) (hc z),
        ← dist_eq_norm, dist_comm]
      exact (hn z hz).le
    · have h1 : dbarOperator b (G.potential w) (G.motionField b w fun z => χ z • c z) z = 0 := by
        by_cases hzb : z ∈ puncturedHalf b
        · rw [hw.dbarOperator_cut_eq hG hzb (hχd z) (hc z)]
          exact smul_eq_zero_of_left (mul_eq_zero_of_left (hz0 z hz hzb.1) _) _
        · exact if_neg hzb
      rw [himg0 z (.inl hz), h1, smul_zero, sub_zero, norm_zero]
      exact hη.le
  · by_contra! hz
    obtain ⟨hz, hgz⟩ := hz
    have h1 : ∀ᶠ y in 𝓝 z, dbarOperator b (G.potential w) (G.motionField b w fun z => χ z • c z) y =
        0 ∧ g y ≠ 0 ∧ c y ≠ 0 :=
      hψ.and ((hg0.continuousAt.eventually_ne hgz).and
        (hc.continuous.continuousAt.eventually_ne (hc0 z hz.1)))
    obtain ⟨O', hO', hO'o, hzO'⟩ := _root_.eventually_nhds_iff.1 h1
    obtain ⟨y, hy, hy0⟩ := hw.exists_translationField_ne_zero hG hw0 hO'o ⟨z, hzO', hz.2⟩
    obtain ⟨h2, h3, h4⟩ := hO' y hy.1
    rw [hw.dbarOperator_cut_eq hG hy.2 (hχd y) (hc y)] at h2
    exact hy0 ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero h3 h4))

namespace FramedTarget.TendstoLevel

variable {F G : FramedTarget} {L : Set Phase} {R C : ℝ} {K k : ℕ} {x : ℕ → Fin K → ℝ}
  {u : ℕ → ℂ → Phase} {α β σ : ℕ → ℝ} {O : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ} {b : Fin k → ℝ}
  {w : ℂ → Phase} {𝒯 : Set Target} {S T : Target} {v : Vec} {X : Finset ℂ} {A : Set ℂ}

/-- The punctures of the discs leave compact sets off the punctures of the level. -/
theorem eventually_ne (h : F.TendstoLevel G L x u α β σ O a b w) (hA : IsCompact A)
    (hAb : ∀ i, (b i : ℂ) ∉ A) (hAO : ∀ᶠ n in atTop, A ⊆ O n) :
    ∀ᶠ n in atTop, ∀ z ∈ A ∩ upperHalf, ∀ j, (β n + α n * z : ℂ) ≠ x n j := by
  obtain ⟨D, h1, -⟩ := h.exists_tendstoDisc
  have h2 : ∀ᶠ n in atTop, ∀ i, (a n i : ℂ) ∉ A := eventually_all.2 fun i =>
    ((Complex.continuous_ofReal.tendsto _).comp (h1.tendsto_point i)).eventually
      (hA.isClosed.isOpen_compl.mem_nhds (hAb i))
  filter_upwards [h.eventually_room, hAO, h2] with n h3 h4 h5 z hz
  obtain ⟨ε, hε, h6⟩ := h3 z ⟨h4 hz.1, hz.2⟩ fun i hi => h5 i (hi ▸ hz.1)
  exact (h6 z ⟨mem_ball_self hε, hz.2⟩).1

/-- Away from the punctures the velocities of translation converge. -/
theorem tendstoUniformlyOn_translationField (h : F.TendstoLevel G L x u α β σ O a b w)
    (hF : F.IsComplex) (hG : G.IsTame L) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : EqOn S.acs F.acs punctured)
    (hu : ∀ n, IsBoundedCurve S L R upperHalf {z | ∀ j, z ≠ x n j} (u n)) (hT : T ∈ 𝒯)
    (hTG : EqOn T.acs G.acs punctured) (hb : Function.Injective b)
    (hw : IsBoundedCurve T L R upperHalf {z | ∀ i, z ≠ b i} w)
    (hX : (G.problem b w v).IsMarkedBy X) (hwX : IsBoundedMap L X C w) (hA : IsCompact A)
    (hAb : ∀ i, (b i : ℂ) ∉ A) (hAO : ∀ᶠ n in atTop, A ⊆ O n) :
    TendstoUniformlyOn (fun n z => α n • F.translationField (x n) (u n) (β n + α n * z))
      (G.translationField b w) atTop (A ∩ upperHalf) := by
  obtain ⟨⟨hne, him⟩, hXb⟩ := id hX
  have hAc : IsCompact (A ∩ upperHalf) := hA.inter_right isClosed_upperHalf
  have hXA : Disjoint (A ∩ upperHalf) X := disjoint_left.2 fun z hz hzX => by
    have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl ((him z hzX).antisymm hz.2).symm
    obtain ⟨(i : Fin k), (hi : z.re = b i)⟩ := (hXb z.re).1 (h1 ▸ hzX)
    exact hAb i (hi ▸ h1 ▸ hz.1)
  obtain ⟨l, hl, hlX⟩ := exists_pos_forall_lt_edist hAc X.finite_toSet.isClosed hXA
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  replace hlX : ∀ z ∈ A ∩ upperHalf, ∀ x ∈ X, l ≤ ‖z - x‖ := fun z hz x hx => by
    have h1 := hlX z hz x hx
    rw [edist_nndist, ENNReal.coe_lt_coe] at h1
    rw [← dist_eq_norm, ← coe_nndist]
    exact_mod_cast h1.le
  obtain ⟨m, hm, hmX⟩ := Gluing.exists_mul_le_scale hne one_pos
  obtain ⟨t₀, ht₀, h1⟩ := h.eventually_isNearOn hF hG h𝒯 hL hS hu hT hTG hb hw hX hwX
  refine tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [h1 (min (t₀ / 2) l) ⟨lt_min (half_pos ht₀) hl',
    (min_le_left _ _).trans_lt (half_lt_self ht₀)⟩ (m * l * (ε / 2)) (by positivity), hAO]
    with n hn hn' z hz
  have h2 := hn.2 z ⟨hn' hz.1, hz.2⟩ fun i =>
    (min_le_right _ _).trans (hlX z hz _ ((hXb _).2 ⟨i, rfl⟩))
  have h3 := hmX z l (fun h => disjoint_left.1 hXA hz h) fun x hx => by
    rw [one_mul]
    exact hlX z hz x hx
  rw [dist_comm, dist_eq_norm]
  exact (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h2)
    (mul_pos hm hl')).trans_lt (half_lt_self hε)

end FramedTarget.TendstoLevel

end KnotContact

end
