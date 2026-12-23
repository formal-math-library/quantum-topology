/-
Conical charts of the moduli space of genus two from charts of quadruples of quaternions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep

/-!
# Charts of quadruples

A conical chart of the quadruples of unit quaternions with vanishing sum of the vector products,
near a commuting quadruple, gives a conical chart of the moduli space of flat `SU(2)`-connections on
a surface of genus two.

## Main definitions

* `FurtherTheory.Faithful.Tip.IsSymmetry`: symmetries of the representations.
* `FurtherTheory.Faithful.Tip.IsQuadChart`: conical charts of quadruples.

## Main results

* `FurtherTheory.Faithful.Tip.IsQuadChart.exists_isConeChart`: the chart of the moduli space.
-/

open Quaternion Filter Topology Matrix FlatConnection QuantumRep.SUn Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- A linear symmetry of the quadruples of representations. -/
structure IsSymmetry (τ : Quadruple ≃L[ℝ] Quadruple) : Prop where
  isUnitary_iff : ∀ a, IsUnitary (τ a) ↔ IsUnitary a
  relator_iff : ∀ a, IsUnitary a → (relator (τ a) = 1 ↔ relator a = 1)
  conjQuad : ∀ k a, τ (conjQuad k a) = conjQuad k (τ a)
  isCommuting_iff : ∀ a, IsCommuting (τ a) ↔ IsCommuting a

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A conical chart of the quadruples of unit quaternions with vanishing sum of the vector products,
near a commuting one. -/
structure IsQuadChart (a₀ : Quadruple) (K : Set W) (r : ℝ) (A : W → Quadruple) : Prop where
  smoothCone : SmoothCone K
  nonempty : K.Nonempty
  pos : 0 < r
  contDiffAt : ∀ y ∈ ball (0 : W) r, ContDiffAt ℝ ∞ A y
  isUnitary : ∀ y ∈ closure K ∩ ball (0 : W) r, IsUnitary (A y)
  altSum_eq : ∀ y ∈ closure K ∩ ball (0 : W) r, altSum (A y) = 0
  isCommuting_iff : ∀ y ∈ closure K ∩ ball (0 : W) r, IsCommuting (A y) ↔ y ∉ K
  apply_zero : A 0 = a₀
  exists_eq : ∀ N ∈ 𝓝 (0 : W), ∀ᶠ b in 𝓝 a₀, IsUnitary b → altSum b = 0 → ¬ IsCommuting b →
    ∃ y ∈ N ∩ K, ∃ k, ‖k‖ = 1 ∧ conjQuad k (A y) = b
  homogeneous : ∀ y ∈ K ∩ ball (0 : W) r, ∀ z ∈ K ∩ ball (0 : W) r, ∀ k, ‖k‖ = 1 →
    conjQuad k (A y) = A z → ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k', ‖k'‖ = 1 ∧
      conjQuad k' (A (s • y)) = A (s • z)

/-- A chart of quadruples gives a conical chart of the moduli space whose values are known. -/
theorem IsQuadChart.exists_isConeChart {a₀ : Quadruple} {K : Set W} {r : ℝ} {A : W → Quadruple}
    (h : IsQuadChart a₀ K r A) (hs : IsSlit a₀) (hc : IsCommuting a₀)
    {τ : Quadruple ≃L[ℝ] Quadruple} (hτ : IsSymmetry τ) {ρ₀ : Rep} (h₀ : quad ρ₀ = τ a₀) :
    ∃ r' ≤ r, ∃ G : W → Rep, IsConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0)
      IsSmoothCurve (irreducibleModuli 2 2 0) (Quotient.mk'' ρ₀) K r' G ∧
        (∀ y ∈ ball (0 : W) r', IsSlit (A y)) ∧
          ∀ y ∈ closure K ∩ ball (0 : W) r', quad (G y) = τ (toRep (A y)) := by
  have hmk : Continuous (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) :=
    isOpenQuotientMap_mk.continuous
  have hA0 : ContinuousAt A 0 := (h.contDiffAt 0 (mem_ball_self h.pos)).continuousAt
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (hA0.eventually (h.apply_zero.symm ▸ eventually_isSlit hs))
  set r' := min ε r
  have hr' : ball (0 : W) r' ⊆ ball (0 : W) r := ball_subset_ball (min_le_right _ _)
  have hslit : ∀ y ∈ ball (0 : W) r', IsSlit (A y) := fun y hy =>
    hεs y (ball_subset_ball (min_le_left _ _) hy)
  have : Nonempty Rep := ⟨ρ₀⟩
  let B : W → Quadruple := fun y => τ (toRep (A y))
  let G : W → Rep := fun y => Function.invFun quad (B y)
  have hG : ∀ y ∈ closure K ∩ ball (0 : W) r', quad (G y) = B y := fun y hy => by
    have hy' : y ∈ closure K ∩ ball (0 : W) r := ⟨hy.1, hr' hy.2⟩
    have h1 := (h.isUnitary y hy').toRep (hslit y hy.2)
    exact Function.invFun_eq (exists_quad_eq ((hτ.isUnitary_iff _).2 h1) ((hτ.relator_iff _ h1).2
      ((relator_toRep_eq_one_iff (h.isUnitary y hy') (hslit y hy.2)).2 (h.altSum_eq y hy'))))
  have hB : ∀ y ∈ ball (0 : W) r', ContDiffAt ℝ ∞ B y := fun y hy =>
    τ.contDiff.contDiffAt.comp y ((contDiffAt_toRep (hslit y hy)).comp y (h.contDiffAt y (hr' hy)))
  have hconj : ∀ y ∈ closure K ∩ ball (0 : W) r', ∀ k, ‖k‖ = 1 →
      conjQuad k (quad (G y)) = τ (toRep (conjQuad k (A y))) := fun y hy k hk => by
    rw [hG y hy, toRep_conjQuad hk, hτ.conjQuad]
  have h0cl : (0 : W) ∈ closure K := h.smoothCone.zero_mem_closure h.nonempty
  have hr0 : 0 < r' := lt_min hε h.pos
  refine ⟨r', min_le_right _ _, G, ⟨h.smoothCone, h.nonempty, hr0,
    fun w hw hwK => isSmoothCurve_of_quad ?_, fun y hy => ?_, fun y hy => ?_, ?_,
    fun U hU => ?_, fun y hy z hz hyz s hs => ?_⟩, hslit, hG⟩
  · have h1 : (fun t => quad (G (w t))) = fun t => B (w t) := funext fun t => hG _
      ⟨(hwK t).2.elim (fun h0 => h0 ▸ h0cl) fun h0 => subset_closure h0, (hwK t).1⟩
    rw [h1]
    exact contDiff_iff_contDiffAt.2 fun t => (hB _ (hwK t).1).comp t hw.contDiffAt
  · refine hmk.continuousAt.comp_continuousWithinAt ?_
    rw [ContinuousWithinAt, isInducing_quad.tendsto_nhds_iff, hG y hy]
    exact ((hB y hy.2).continuousAt.continuousWithinAt.tendsto).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (hG z hz).symm)
  · rw [mk_mem_irreducibleModuli, hG y hy, hτ.isCommuting_iff, isCommuting_toRep_iff (hslit y hy.2),
      h.isCommuting_iff y ⟨hy.1, hr' hy.2⟩, not_not]
  · refine congrArg Quotient.mk'' (quad_injective ?_)
    rw [hG 0 ⟨h0cl, mem_ball_self hr0⟩, h₀]
    show τ (toRep (A 0)) = τ a₀
    rw [h.apply_zero, hc.toRep_eq hs]
  · obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hU)
    -- the coordinates of a representation
    have h1 : Tendsto (fun ρ => τ.symm (quad ρ)) (𝓝 ρ₀) (𝓝 a₀) := by
      have h2 := (τ.symm.continuous.comp continuous_quad).tendsto ρ₀
      rwa [Function.comp_apply, h₀, τ.symm_apply_apply] at h2
    have h2 : Tendsto (fun ρ => toCone (τ.symm (quad ρ))) (𝓝 ρ₀) (𝓝 a₀) := by
      have h3 := (contDiffAt_toCone hs).continuousAt.tendsto.comp h1
      rwa [hc.toCone_eq hs] at h3
    have h3 := h2.eventually (h.exists_eq _ (inter_mem hN (ball_mem_nhds 0 hr0)))
    have h4 : ∀ᶠ ρ in 𝓝 ρ₀, (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∈
        irreducibleModuli 2 2 0 → (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∈ U := by
      filter_upwards [h3, h1.eventually (eventually_isSlit hs)] with ρ h5 h6 hρ
      have h7 : IsUnitary (τ.symm (quad ρ)) := (hτ.isUnitary_iff _).1 (by
        rw [τ.apply_symm_apply]; exact isUnitary_quad ρ)
      have h8 : relator (τ.symm (quad ρ)) = 1 := (hτ.relator_iff _ h7).1 (by
        rw [τ.apply_symm_apply]; exact relator_quad ρ)
      obtain ⟨y, hy, k, hk, hyk⟩ := h5 (h7.toCone h6) ((relator_toRep_eq_one_iff (h7.toCone h6)
        h6.toCone).1 (by rwa [toRep_toCone h6])) (by
          rw [← isCommuting_toRep_iff h6.toCone, toRep_toCone h6, ← hτ.isCommuting_iff,
            τ.apply_symm_apply]
          exact mk_mem_irreducibleModuli.1 hρ)
      have h9 : (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' ρ :=
        mk_eq_iff.2 ⟨k, hk, by rw [hconj y ⟨subset_closure hy.2, hy.1.2⟩ k hk, hyk,
          toRep_toCone h6, τ.apply_symm_apply]⟩
      exact h9 ▸ hNU ⟨hy.1.1, hy.2⟩
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [isOpenQuotientMap_mk.isOpenMap.image_mem_nhds h4]
    rintro _ ⟨ρ, hρ, rfl⟩ hm
    exact hρ hm
  · have hy' : y ∈ closure K ∩ ball (0 : W) r' := ⟨subset_closure hy.1, hy.2⟩
    have hz' : z ∈ closure K ∩ ball (0 : W) r' := ⟨subset_closure hz.1, hz.2⟩
    have hsm : ∀ x ∈ K ∩ ball (0 : W) r', s • x ∈ closure K ∩ ball (0 : W) r' := fun x hx =>
      ⟨subset_closure (h.smoothCone.smul_mem s hs.1 x hx.1), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt (mem_ball_zero_iff.1 hx.2)⟩
    obtain ⟨k, hk, hyk⟩ := mk_eq_iff.1 hyz
    rw [hconj y hy' k hk, hG z hz'] at hyk
    have h1 := congrArg toCone (τ.injective hyk)
    rw [toCone_toRep ((isSlit_conjQuad_iff hk).2 (hslit y hy.2)), toCone_toRep (hslit z hz.2)] at h1
    obtain ⟨k', hk', h2⟩ := h.homogeneous y ⟨hy.1, hr' hy.2⟩ z ⟨hz.1, hr' hz.2⟩ k hk h1 s hs
    exact mk_eq_iff.2 ⟨k', hk', by rw [hconj _ (hsm y hy) k' hk', h2, hG _ (hsm z hz)]⟩

/-- **A chart of quadruples gives a conical chart of the moduli space.** -/
theorem IsQuadChart.hasConeChart [FiniteDimensional ℝ W] {a₀ : Quadruple} {K : Set W} {r : ℝ}
    {A : W → Quadruple} (h : IsQuadChart a₀ K r A) (hs : IsSlit a₀) (hc : IsCommuting a₀)
    {τ : Quadruple ≃L[ℝ] Quadruple} (hτ : IsSymmetry τ) {ρ₀ : Rep} (h₀ : quad ρ₀ = τ a₀) :
    HasConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) IsSmoothCurve
      (irreducibleModuli 2 2 0) (Quotient.mk'' ρ₀) := by
  obtain ⟨r', -, G, hG, -⟩ := h.exists_isConeChart hs hc hτ h₀
  exact ⟨W, _, _, inferInstance, K, r', G, hG⟩

end FurtherTheory.Faithful.Tip

end
