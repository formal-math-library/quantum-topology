/-
The velocities of near discs along motions of the domain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CutMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearProblems

/-!
# Motions of near discs

Discs move on every open set.  When discs converge, so do their velocities along motions of the
domain that are cut off away from the punctures, and the right-hand sides of these.

## Main results

* `KnotContact.IsDisc.exists_translationField_ne_zero`: velocities vanish on no open set.
* `KnotContact.Compactness.TendstoDisc.eventually_isNearImage`: near discs have near right-hand
  sides.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness
open ScaledHalfPlane (scale)

variable {T : FramedTarget} {L : Set Phase} {k : ℕ}

section Disc

variable {x : Fin k → ℝ} {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
  (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include hu hT

/-- **Discs move** on every open set, unless they are constant. -/
theorem IsDisc.exists_translationField_ne_zero (h : T.translationField x u ≠ 0) {O : Set ℂ}
    (hO : IsOpen O) (hne : (O ∩ upperHalf).Nonempty) :
    ∃ z ∈ O ∩ puncturedHalf x, T.translationField x u z ≠ 0 := by
  by_contra! h0
  refine h (funext fun z => ?_)
  by_cases hz : z ∈ puncturedHalf x
  · refine eqOn_zero_of_dbarOperator_eq_zero
      (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero) (hu.contDiffOn_translationField hT)
      (funext fun w => ?_) hO hne h0 hz
    by_cases hw : w ∈ puncturedHalf x
    · exact hu.dbarOperator_velocity hT hw (hasDerivAt_const w (1 : ℂ))
    · exact if_neg hw
  · exact if_neg hz

/-- The linearised equation of the velocity along a holomorphic field that is cut off. -/
theorem IsDisc.dbarOperator_cut_eq {χ : ℂ → ℝ} {c : ℂ → ℂ} {z : ℂ} (hz : z ∈ puncturedHalf x)
    (hχ : DifferentiableAt ℝ χ z) (hc : DifferentiableAt ℂ c z) :
    dbarOperator x (T.potential u) (T.motionField x u fun w => χ w • c w) z =
      ((fderiv ℝ χ z 1 + Complex.I * fderiv ℝ χ z Complex.I) * c z) •
        T.translationField x u z := by
  rw [hu.dbarOperator_cut hT hz hχ hc, FramedTarget.translationField, FramedTarget.field, if_pos hz,
    eq_neg_of_add_eq_zero_left (hu.holomorphic z hz), map_neg,
    hT.inverse_acs (hu.fibre_ne_zero z hz), ← neg_smul, smul_smul]
  congr 1
  linear_combination (c z * fderiv ℝ χ z Complex.I) * Complex.I_mul_I

end Disc

variable {𝒯 : Set Target} {T' : Target} {R C : ℝ}

/-- **Near discs have near right-hand sides.**  When discs converge to a disc on parts of the half
plane, the velocities along convergent fields that are cut off on a compact set `S` in these parts
have near right-hand sides. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.eventually_isNearImage (hT : T.IsTame L)
    (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT' : T' ∈ 𝒯) (hJ : EqOn T'.acs T.acs punctured)
    {b : Fin k → ℝ} {w : ℂ → Phase} {r : Vec} {X : Finset ℂ} (hX : (T.problem b w r).IsMarkedBy X)
    (hb : Function.Injective b) (hw : IsBoundedCurve T' L R upperHalf {z | ∀ i, z ≠ b i} w)
    (hwX : IsBoundedMap L X C w) {D O : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase}
    (h : TendstoDisc D a u b w) {t : ℝ} (ht : 0 < t)
    (hD : ∀ᶠ n in atTop, ∀ z ∈ O n ∩ upperHalf, ∀ ρ, 0 < ρ → ρ ≤ 1 + ‖z‖ → (∀ i, ρ ≤ ‖z - a n i‖) →
      ball z (t * ρ) ∩ upperHalf ⊆ D n ∧ IsBoundedCurve T' L R upperHalf (ball z (t * ρ)) (u n))
    {top : ℂ → Phase} {ends : Fin k → ℂ → Phase} (hwd : IsDisc L T.acs b w top ends)
    (hw0 : T.translationField b w ≠ 0) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → ℝ} {top' : ℕ → ℂ → Phase}
    {ends' : ∀ n, Fin (K n) → ℂ → Phase}
    (hud : ∀ n, IsDisc L T.acs (x n) (u n) (top' n) (ends' n)) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {S : Set ℂ} (hS : IsCompact S) (hSb : ∀ i, (b i : ℂ) ∉ S)
    (hSx : ∀ᶠ n in atTop, ∀ i, (x n i : ℂ) ∉ S) (hSO : ∀ᶠ n in atTop, S ⊆ O n)
    (hχS : ∀ z ∉ S, fderiv ℝ χ z = 0) {c : ℂ → ℂ} (hc : Differentiable ℂ c)
    (hc0 : ∀ z ∈ S, c z ≠ 0) {c' : ℕ → ℂ → ℂ} (hc' : ∀ n, Differentiable ℂ (c' n))
    (hcc : TendstoUniformlyOn c' c atTop S) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, IsNearImage η
      (dbarOperator b (T.potential w) (T.motionField b w fun z => χ z • c z))
      (dbarOperator (x n) (T.potential (u n))
        (T.motionField (x n) (u n) fun z => χ z • c' n z)) := by
  have hTc := hT.toIsComplex
  have hχd := hχ.differentiable (by simp)
  set S' := S ∩ upperHalf with hS'
  have hS'c : IsCompact S' := hS.inter_right isClosed_upperHalf
  set g : ℂ → ℂ := fun z => fderiv ℝ χ z 1 + Complex.I * fderiv ℝ χ z Complex.I with hg
  obtain ⟨⟨hne, him⟩, hXb⟩ := id hX
  have hXS : Disjoint S' X := disjoint_left.2 fun z hz hzX => by
    have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl ((him z hzX).antisymm hz.2).symm
    obtain ⟨(i : Fin k), (hi : z.re = b i)⟩ := (hXb z.re).1 (h1 ▸ hzX)
    exact hSb i (hi ▸ h1 ▸ hz.1)
  obtain ⟨l, hl, hlX⟩ := exists_pos_forall_lt_edist hS'c X.finite_toSet.isClosed hXS
  replace hlX : ∀ z ∈ S', ∀ x ∈ X, l ≤ ‖z - x‖ := fun z hz x hx => by
    have h1 := hlX z hz x hx
    rw [edist_nndist, ENNReal.coe_lt_coe] at h1
    rw [← dist_eq_norm, ← coe_nndist]
    exact_mod_cast h1.le
  have hbX (i : Fin k) : (b i : ℂ) ∈ X := (hXb _).2 ⟨i, rfl⟩
  have hpt : ∀ᶠ n in atTop, S' ⊆ puncturedHalf (x n) :=
    hSx.mono fun n hn z hz => ⟨hz.2, fun i hi => hn i (hi ▸ hz.1)⟩
  have hpt' : S' ⊆ puncturedHalf b := fun z hz => ⟨hz.2, fun i hi => hSb i (hi ▸ hz.1)⟩
  have hV : TendstoUniformlyOn (fun n => T.translationField (x n) (u n)) (T.translationField b w)
      atTop S' := by
    obtain ⟨m, hm, hmX⟩ := Gluing.exists_mul_le_scale hne one_pos
    obtain ⟨t₀, ht₀, h1⟩ := h.eventually_isNearOn hT h𝒯 hL hT' hJ hX hb hw hwX ht hD
    refine tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    filter_upwards [h1 (min (t₀ / 2) l) ⟨lt_min (half_pos ht₀) hl',
      (min_le_left _ _).trans_lt (half_lt_self ht₀)⟩ (m * l * (ε / 2)) (by positivity), hSO, hpt]
      with n hn hn' hn'' z hz
    have h2 := hn.2 z ⟨hn' hz.1, hz.2⟩ fun i => (min_le_right _ _).trans (hlX z hz _ (hbX i))
    have h3 := hmX z l (fun h => disjoint_left.1 hXS hz h) fun x hx => by
      rw [one_mul]
      exact hlX z hz x hx
    rw [dist_comm, dist_eq_norm, FramedTarget.translationField, FramedTarget.translationField,
      FramedTarget.field, FramedTarget.field, if_pos (hn'' hz), if_pos (hpt' hz)]
    have h4 := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h2)
      (mul_pos hm hl')
    exact h4.trans_lt (half_lt_self hε)
  have hg0 : Continuous g := by
    have h1 := hχ.continuous_fderiv (by simp)
    fun_prop
  have key : TendstoUniformlyOn (fun n z => (g z * c' n z) • T.translationField (x n) (u n) z)
      (fun z => (g z * c z) • T.translationField b w z) atTop S' := by
    have h1 : TendstoLocallyUniformlyOn (fun _ : ℕ => g) g atTop S' := fun v hv z _ =>
      ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hv⟩
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS'c).1
      ((h1.mul₀ (hcc.mono inter_subset_left).tendstoLocallyUniformlyOn hg0.continuousOn
        hc.continuous.continuousOn).smul₀ hV.tendstoLocallyUniformlyOn
          (hg0.mul hc.continuous).continuousOn
            ((hwd.contDiffOn_translationField hTc).continuousOn.mono hpt'))
  filter_upwards [tendstoUniformlyOn_iff.1 key η hη, hpt] with n hn hn'
  have h0 {k : ℕ} {x : Fin k → ℝ} {v top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
      (hv : IsDisc L T.acs x v top ends) {d : ℂ → ℂ} (hd : Differentiable ℂ d) {z : ℂ}
      (hz : z ∉ S' ∨ g z = 0) :
      dbarOperator x (T.potential v) (T.motionField x v fun z => χ z • d z) z = 0 := by
    by_cases hzx : z ∈ puncturedHalf x
    · rw [hv.dbarOperator_cut_eq hTc hzx (hχd z) (hd z)]
      have h1 : g z = 0 := hz.elim (fun h => by
        simp [hg, hχS z fun h' => h ⟨h', hzx.1⟩]) id
      rw [show _ + _ = g z from rfl, h1, zero_mul, zero_smul]
    · exact if_neg hzx
  refine ⟨1, one_pos, fun z => ⟨?_, fun hψ =>
    h0 (hud n) (hc' n) (or_iff_not_imp_left.2 fun hz => ?_)⟩⟩
  · rw [one_smul]
    by_cases hz : z ∈ S'
    · rw [(hud n).dbarOperator_cut_eq hTc (hn' hz) (hχd z) (hc' n z),
        hwd.dbarOperator_cut_eq hTc (hpt' hz) (hχd z) (hc z), ← dist_eq_norm, dist_comm]
      exact (hn z hz).le
    · rw [h0 (hud n) (hc' n) (.inl hz), h0 hwd hc (.inl hz), sub_zero, norm_zero]
      exact hη.le
  · by_contra hgz
    rw [not_not] at hz
    have h1 : ∀ᶠ y in 𝓝 z, dbarOperator b (T.potential w) (T.motionField b w fun z => χ z • c z) y =
        0 ∧ g y ≠ 0 ∧ c y ≠ 0 :=
      hψ.and ((hg0.continuousAt.eventually_ne hgz).and
        (hc.continuous.continuousAt.eventually_ne (hc0 z hz.1)))
    obtain ⟨O', hO', hO'o, hzO'⟩ := _root_.eventually_nhds_iff.1 h1
    obtain ⟨y, hy, hy0⟩ := hwd.exists_translationField_ne_zero hTc hw0 hO'o ⟨z, hzO', hz.2⟩
    obtain ⟨h2, h3, h4⟩ := hO' y hy.1
    rw [hwd.dbarOperator_cut_eq hTc hy.2 (hχd y) (hc y)] at h2
    exact hy0 ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero h3 h4))

end KnotContact

end
