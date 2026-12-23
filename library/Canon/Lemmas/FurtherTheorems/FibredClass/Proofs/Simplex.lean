/-
Real classes over a fibred face as combinations of integral ones.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.OpenCone
import Canon.Lemmas.TwistedAlexander.SurjectivePower

/-!
# Classes over a fibred face as combinations of integral classes

Let `φ` be an integral class over a face `F`, positive along a field.  Every real class over `F` is
the sum of a positive multiple of `φ` and of a combination, without negative coefficients, of
finitely many integral classes over `F`.  The differences of a large multiple of `φ` with these
classes are positive along the same field and lie over `F`, where the norm is additive.

## Main results

* `FurtherTheorems.FibredClass.isPositiveAlong_of_forward`: classes of maps forward along a field.
* `FurtherTheorems.FibredClass.thurstonNormOfHom_mul`: the norm is additive over a face.
* `FurtherTheorems.FibredClass.exists_eq_smul_add_sum`: the combination.
-/

open Set Manifold3 Checks.FibredForm
open scoped Manifold ContDiff Real

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {X : (x : N) → TangentSpace (𝓡∂ 3) x}

/-- The class of a map to the circle that turns forward along a field is positive along it. -/
theorem isPositiveAlong_of_forward {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (X x))
    (hφ : ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    IsPositiveAlong X (realClass φ) := by
  obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hg fun y => Circle.norm_coe _
  refine ⟨_, ⟨h1, h2, fun c γ hc hγ =>
    ((isIntegral_angularForm hg).windingNumber_eq_iff hc hγ _).1 (hφ _)⟩, fun x => ?_⟩
  have h := (isIntegral_angularForm hg).angularSpeed_eq x (X x)
  exact pos_of_mul_pos_right (h ▸ hpos x) Real.two_pi_pos.le

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {p : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
  {v : RealFirstCohomology N x₀}

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- The norm is not zero on the integral classes over a top-dimensional face, and it is additive. -/
theorem thurstonNormOfHom_mul (hp : IsThurstonSeminorm p) (hF : p.IsTopDimensionalFace F)
    {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : realClass φ ∈ Seminorm.openConeOver F)
    (hψ : realClass ψ ∈ Seminorm.openConeOver F) : thurstonNormOfHom φ ≠ 0 ∧
      thurstonNormOfHom (φ * ψ) = thurstonNormOfHom φ + thurstonNormOfHom ψ := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, -⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨ℓ, -, hlin, hcomb, -, -⟩ := hF.exists_linear_on_openConeOver
  have hsum : realClass (φ * ψ) = realClass φ + realClass ψ :=
    AddMonoidHom.ext fun γ => by simp [realClass]
  have hmem : realClass (φ * ψ) ∈ Seminorm.openConeOver F := by
    rw [hsum, ← one_smul ℝ (realClass φ), ← one_smul ℝ (realClass ψ)]
    exact hcomb _ hφ _ hψ 1 1 one_pos one_pos
  obtain ⟨a, ha, hpa⟩ := hp φ
  obtain ⟨c, hc, hpc⟩ := hp ψ
  obtain ⟨e, he, hpe⟩ := hp (φ * ψ)
  have h1 := hlin _ hφ
  have h2 := hlin _ hψ
  have h3 := hlin _ hmem
  rw [hpe, hsum, map_add, ← h1.1, ← h2.1, hpa, hpc] at h3
  rw [ha, hc, he]
  refine ⟨fun h => ?_, by exact_mod_cast h3.1⟩
  have h4 := h1.1 ▸ h1.2
  rw [hpa] at h4
  have h5 : a = 0 := by exact_mod_cast h
  simp [h5] at h4

/-- **A real class over a fibred face as a combination of integral ones.**  One primitive class `φ`,
positive along a field `X`, occurs with a positive coefficient, and its `m`-th power stays positive
along `X` and over the face when one of the other classes is taken away. -/
theorem exists_eq_smul_add_sum (hF : IsFibredFace p F) (hv : v ∈ Seminorm.openConeOver F) :
    ∃ (X : (x : N) → TangentSpace (𝓡∂ 3) x) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
      (ι : Type) (_ : Fintype ι) (β : ι → FundamentalGroup N x₀ →* Multiplicative ℤ) (m : ℕ)
      (ε : ℝ) (c : ι → ℝ),
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0) ∧
      Function.Surjective φ ∧ realClass φ ∈ Seminorm.openConeOver F ∧
      IsPositiveAlong X (realClass φ) ∧ 0 < m ∧ 0 < ε ∧ (∀ i, 0 ≤ c i) ∧
      v = ε • realClass φ + ∑ i, c i • realClass (β i) ∧
      ∀ i, realClass (β i) ∈ Seminorm.openConeOver F ∧
        realClass (φ ^ m * (β i)⁻¹) ∈ Seminorm.openConeOver F ∧
        IsPositiveAlong X (realClass (φ ^ m * (β i)⁻¹)) := by
  classical
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨-, -, hface, φ₀, hfib, hφ₀⟩ := hF
  obtain ⟨ℓ, -, hlin, -, hsmul, hopen⟩ := hface.exists_linear_on_openConeOver
  obtain ⟨g, hg, X, hX, htan, hpos, hgw⟩ := exists_forward_of_isSmoothlyFibred hfib
  -- the primitive class under it
  obtain ⟨k, φ, hk, hφs, rfl⟩ := TwistedAlexanderB.exists_surjective_pow_eq (φ := φ₀) fun h => by
    have h1 := (hlin _ hφ₀).2
    rw [h, show realClass (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) = 0 from
      AddMonoidHom.ext fun γ => by simp [realClass], map_zero] at h1
    exact lt_irrefl _ h1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hpow : ∀ n : ℕ, realClass (φ ^ n) = (n : ℝ) • realClass φ := fun n =>
    AddMonoidHom.ext fun γ => by simp [realClass]
  have hφk : realClass φ = (k : ℝ)⁻¹ • realClass (φ ^ k) := by
    rw [hpow, inv_smul_smul₀ hk0.ne']
  have hφ : realClass φ ∈ Seminorm.openConeOver F := hφk ▸ hsmul _ hφ₀ _ (inv_pos.2 hk0)
  have hφpos : IsPositiveAlong X (realClass φ) :=
    hφk ▸ (isPositiveAlong_of_forward hg hpos hgw).smul (inv_pos.2 hk0)
  -- the rest of `v` is near integral classes
  obtain ⟨ε, hε, hεv⟩ := hopen _ hv (-realClass φ)
  set w := v + ε • -realClass φ with hw
  obtain ⟨δ, hδ, hδw⟩ := hface.exists_forall_add_mem Finset.univ b (hεv ε (abs_of_pos hε).le)
  obtain ⟨M, hM⟩ := exists_nat_gt ((d + 1) / δ)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  obtain ⟨u, s, hs, hu⟩ := exists_realClass_eq_add hb ((M : ℝ) • w)
  let e : Fin d → ℤ := fun i => if 0 ≤ s i then -d else d
  have hse : ∀ i, |s i| * e i = -(d * s i) := fun i => by
    by_cases h : 0 ≤ s i
    · simp [e, h, abs_of_nonneg h, mul_comm]
    · simp [e, h, abs_of_neg (not_le.1 h), mul_comm]
  have hθ : ∀ i, ∃ θ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      realClass θ = (e i : ℝ) • b i := fun i => by
    obtain ⟨θ, hθ⟩ := hb.symm.subset (zsmul_mem (Submodule.subset_span (mem_range_self i)) (e i))
    exact ⟨θ, by rw [hθ, Int.cast_smul_eq_zsmul]⟩
  choose θ hθ using hθ
  have hmul : ∀ χ χ' : FundamentalGroup N x₀ →* Multiplicative ℤ,
      realClass (χ * χ') = realClass χ + realClass χ' := fun χ χ' =>
    AddMonoidHom.ext fun γ => by simp [realClass]
  have hinv : ∀ χ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      realClass χ⁻¹ = -realClass χ := fun χ =>
    AddMonoidHom.ext fun γ => by simp [realClass]
  let β : Option (Fin d) → FundamentalGroup N x₀ →* Multiplicative ℤ := fun o => o.elim u (u * θ ·)
  have hβ : ∀ o, realClass (β o) ∈ Seminorm.openConeOver F := by
    suffices h : ∀ o, ∃ r : Fin d → ℝ, (∀ i, |r i| ≤ d + 1) ∧
        realClass (β o) = (M : ℝ) • (w + ∑ i, ((M : ℝ)⁻¹ * r i) • b i) by
      intro o
      obtain ⟨r, hr, h⟩ := h o
      refine h ▸ hsmul _ (hδw _ fun i _ => ?_) _ hM0
      rw [abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0]
      exact (hr i).trans ((div_lt_iff₀ hδ).1 hM).le
    have hM' : ∀ r : Fin d → ℝ, (M : ℝ) • (w + ∑ i, ((M : ℝ)⁻¹ * r i) • b i) =
        (M : ℝ) • w + ∑ i, r i • b i := fun r => by
      simp_rw [smul_add, Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hM0.ne']
    rintro (_ | j)
    · exact ⟨s, fun i => (hs i).trans (by simp), by rw [hM', ← hu]; rfl⟩
    · refine ⟨fun i => s i + if i = j then (e j : ℝ) else 0, fun i => ?_, ?_⟩
      · have he : |(e j : ℝ)| = d := by
          by_cases h : 0 ≤ s j <;> simp [e, h]
        refine (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ (hs i)))
        split_ifs
        · exact he.le
        · simp
      · rw [hM']
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        rw [← add_assoc, ← hu, ← hθ]
        exact hmul _ _
  -- a large multiple of `φ`
  obtain ⟨t, ht⟩ := hφpos.exists_forall_ge hX (fun o => realClass (β o)) 1
  obtain ⟨δ', hδ', hδφ⟩ := hface.exists_forall_add_mem Finset.univ (fun o => realClass (β o)) hφ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max t 0) (1 / δ'))
  have hm0 : (0 : ℝ) < m := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
  have hsingle : ∀ (o : Option (Fin d)) (r : ℝ),
      ∑ i, (if i = o then r else 0) • realClass (β i) = r • realClass (β o) := fun o r => by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hd : ∑ i, |s i| / d ≤ 1 := by
    rw [← Finset.sum_div]
    refine div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ => hs i).trans (by simp)) (by positivity)
  refine ⟨X, φ, Option (Fin d), inferInstance, β, m, ε,
    fun o => o.elim ((1 - ∑ i, |s i| / d) / M) fun i => |s i| / d / M, hX, htan, hφs, hφ, hφpos,
    Nat.cast_pos.1 hm0, hε, ?_, ?_, fun o => ⟨hβ o, ?_, ?_⟩⟩
  · rintro (_ | i)
    · exact div_nonneg (sub_nonneg.2 hd) hM0.le
    · exact div_nonneg (div_nonneg (abs_nonneg _) (by positivity)) hM0.le
  · have hterm : ∀ i, (|s i| / d / M) • realClass (β (some i)) =
        (|s i| / d / M) • realClass u - (M : ℝ)⁻¹ • s i • b i := fun i => by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
      have h1 : |s i| / d / M * e i = -((M : ℝ)⁻¹ * s i) := by
        have := hse i
        field_simp
        linarith
      rw [show realClass (β (some i)) = realClass u + (e i : ℝ) • b i from hθ i ▸ hmul _ _,
        smul_add, smul_smul, h1, neg_smul, ← smul_smul, sub_eq_add_neg]
    have hsum : w = ∑ o : Option (Fin d),
        (o.elim ((1 - ∑ i, |s i| / d) / M) fun i => |s i| / d / M : ℝ) • realClass (β o) := by
      rw [Fintype.sum_option]
      simp only [Option.elim, hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
        ← Finset.sum_div]
      rw [show β none = u from rfl, ← add_sub_assoc, ← add_smul, ← add_div, sub_add_cancel,
        one_div, ← smul_sub, hu, add_sub_cancel_right, inv_smul_smul₀ hM0.ne']
    rw [← hsum, hw]
    module
  · have h := hsmul _ (hδφ (fun i => if i = o then -(m : ℝ)⁻¹ else 0) fun i _ => by
      split_ifs
      · rw [abs_neg, abs_of_pos (inv_pos.2 hm0), inv_le_comm₀ hm0 hδ', ← one_div]
        exact (le_max_right _ _).trans hm.le
      · simpa using hδ'.le) m hm0
    rwa [hsingle, smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hm0.ne', neg_one_smul, ← hpow,
      ← hinv, ← hmul] at h
  · have h := ht m ((le_max_left _ _).trans ((le_max_left _ _).trans hm.le))
      (fun i => if i = o then -1 else 0) fun i => by split_ifs <;> simp
    rwa [hsingle, neg_one_smul, ← hpow, ← hinv, ← hmul] at h

end FurtherTheorems.FibredClass
