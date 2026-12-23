/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.Lie.Split.SmallModel

/-!
# The simply connected compact form is unique

Two simply connected compact forms of one complex semisimple Lie algebra are isomorphic topological
groups.  The Cartan subalgebras of two frames are conjugate, so Chevalley generators of the second
frame are carried to generators that a rescaling makes a frame of the first group; the isomorphism
theorem gives an automorphism that carries the one frame to the other, hence the one conjugation to
the other and the one real form to the other.  It integrates to the groups, as does its inverse.

## Main results

* `FurtherNotions.CompactForm.exists_lieEquiv_conj`: an automorphism between the real forms.
* `FurtherNotions.CompactForm.exists_continuousMulEquiv`: the isomorphism of the groups.
-/

open Module LieAlgebra LieAlgebra.IsKilling NormedSpace QuantumGroup
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions.CompactForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

section Generators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H K : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H) (c : LieAlgebra.Basis κ K)

omit [FiniteDimensional ℂ L] in
/-- Chevalley generators generate: what holds for them and is kept by the operations holds for all
elements. -/
theorem induction_generators {p : L → Prop} (he : ∀ i, p (b.e i)) (hf : ∀ i, p (b.f i))
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (t : ℂ) x, p x → p (t • x))
    (hlie : ∀ x y, p x → p y → p ⁅x, y⁆) (y : L) : p y := by
  have hy : y ∈ LieSubalgebra.lieSpan ℂ L (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    exact LieSubalgebra.mem_top _
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact he i
    · exact hf i
  | zero => exact h0
  | add u v _ _ hu hv => exact hadd u v hu hv
  | smul t u _ hu => exact hsmul t u hu
  | lie u v _ _ hu hv => exact hlie u v hu hv

/-- In a semisimple Lie algebra an element that commutes with Chevalley generators is zero. -/
theorem eq_zero_of_lie_generators [IsKilling ℂ L] {z : L} (he : ∀ i, ⁅z, b.e i⁆ = 0)
    (hf : ∀ i, ⁅z, b.f i⁆ = 0) : z = 0 := by
  have h : ∀ y : L, ⁅z, y⁆ = 0 := induction_generators b he hf (lie_zero z)
    (fun u v hu hv => by rw [lie_add, hu, hv, add_zero])
    (fun t u hu => by rw [lie_smul, hu, smul_zero])
    (fun u v hu hv => by rw [leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero])
  have hz : z ∈ LieAlgebra.center ℂ L := fun y => by rw [← lie_skew, h, neg_zero]
  rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hz

/-- A conjugation that exchanges the `e i` and `-f i` of Chevalley generators negates the `h k` of
any others in the same Cartan subalgebra. -/
theorem conj_h_of_mem [IsKilling ℂ L] {τ : L →ₛₗ[starRingEnd ℂ] L}
    (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆) (he : ∀ i, τ (b.e i) = -b.f i)
    (hf : ∀ i, τ (b.f i) = -b.e i) (hc : ∀ k, c.h k ∈ H) (k : κ) : τ (c.h k) = -c.h k := by
  have hμ : ∀ i, ∃ m : ℤ, ⁅c.h k, b.e i⁆ = (m : ℂ) • b.e i ∧
      ⁅c.h k, b.f i⁆ = -((m : ℂ) • b.f i) := fun i => by
    obtain ⟨θ, -, hθ⟩ := c.exists_mem_weightSpace_of_lie_h (b.sl2 i).e_ne_zero
      (μ := fun j => b.baseSupp i ⟨c.h j, hc j⟩) fun j =>
        (b.baseSupp_apply_smul_e i ⟨c.h j, hc j⟩).symm
    refine ⟨∑ l, θ l * c.A l k, ?_, ?_⟩
    · rw [← hθ k]
      exact (b.baseSupp_apply_smul_e i ⟨c.h k, hc k⟩).symm
    · rw [← hθ k]
      exact (neg_eq_iff_eq_neg.2 (b.baseSupp_apply_smul_f i ⟨c.h k, hc k⟩)).symm
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_lie_generators b (fun i => ?_) fun i => ?_)
  · obtain ⟨m, h1, h2⟩ := hμ i
    have h3 : ⁅τ (c.h k), b.e i⁆ = -((m : ℂ) • b.e i) := by
      rw [← neg_neg (b.e i), ← hf, lie_neg, ← hlie, h2, map_neg, LinearMap.map_smulₛₗ, hf]
      simp
    rw [add_lie, h3, h1, neg_add_cancel]
  · obtain ⟨m, h1, h2⟩ := hμ i
    have h3 : ⁅τ (c.h k), b.f i⁆ = (m : ℂ) • b.f i := by
      rw [← neg_neg (b.f i), ← he, lie_neg, ← hlie, h1, LinearMap.map_smulₛₗ, he]
      simp
    rw [add_lie, h3, h2, add_neg_cancel]

end Generators

section Forms

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {ψ : L →ₗ[ℂ] Matrix m m ℂ} {G : Submonoid (Matrix n n ℂ)}
  {G' : Submonoid (Matrix m m ℂ)}

omit [FiniteDimensional ℂ L] in
/-- An isomorphism that carries the generators of one frame to those of another carries the
conjugation of the one to that of the other. -/
theorem map_conj_of_frames {ι : Type*} [Fintype ι] {H H' : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis ι H} {b' : LieAlgebra.Basis ι H'} {τ τ' : L →ₛₗ[starRingEnd ℂ] L}
    (hF : LieStrata.IsCompactFrame G φ b τ) (hF' : LieStrata.IsCompactFrame G' ψ b' τ')
    {θ : L ≃ₗ⁅ℂ⁆ L} (he : ∀ i, θ (b.e i) = b'.e i) (hf : ∀ i, θ (b.f i) = b'.f i) (x : L) :
    θ (τ x) = τ' (θ x) := by
  have hneg : ∀ y, θ (-y) = -θ y := map_neg θ.toLinearEquiv
  have hsm : ∀ (t : ℂ) y, θ (t • y) = t • θ y := map_smul θ.toLinearEquiv
  have hadd : ∀ y z, θ (y + z) = θ y + θ z := map_add θ.toLinearEquiv
  have h0 : θ 0 = 0 := map_zero θ.toLinearEquiv
  refine induction_generators b (p := fun y => θ (τ y) = τ' (θ y)) (fun i => ?_) (fun i => ?_) ?_
    (fun y z hy hz => ?_) (fun t y hy => ?_) (fun y z hy hz => ?_) x
  · rw [hF.conj_e, hneg, hf, he, hF'.conj_e]
  · rw [hF.conj_f, hneg, hf, he, hF'.conj_f]
  · rw [map_zero, h0, map_zero]
  · rw [map_add, hadd, hadd, map_add, hy, hz]
  · rw [LinearMap.map_smulₛₗ, hsm, hsm, LinearMap.map_smulₛₗ, hy]
  · rw [hF.conj_lie, LieEquiv.map_lie, LieEquiv.map_lie, hF'.conj_lie, hy, hz]

/-- **The real forms of two simply connected compact forms are conjugate**: an automorphism of the
complex Lie algebra carries the one to the other. -/
theorem exists_lieEquiv_conj [IsKilling ℂ L] (hG : IsSimplyConnectedCompactForm G φ)
    (hG' : IsSimplyConnectedCompactForm G' ψ) :
    ∃ θ : L ≃ₗ⁅ℂ⁆ L, ∀ x, ψ (θ x) ∈ Gauge.lieAlgebra G' ↔ φ x ∈ Gauge.lieAlgebra G := by
  obtain ⟨H, hH, b₀, b, τ, -, -, hF⟩ := LieStrata.exists_isCompactFrame hG
  obtain ⟨H', hH', b₀', b', τ', -, -, hF'⟩ := LieStrata.exists_isCompactFrame hG'
  obtain ⟨α, hα⟩ := exists_lieEquiv_map_cartan_eq H H'
  obtain ⟨K, c, hcA, hch, -, -⟩ := b'.exists_basis_of_lieEquiv α.symm
  have hc : ∀ i, c.h i ∈ H := fun i => by
    rw [← hα]
    refine ⟨b'.h i, (b'.h' i).2, ?_⟩
    rw [← hch]
    exact α.apply_symm_apply _
  obtain ⟨d, hdA, -, hd⟩ := LieStrata.exists_isCompactFrame_of_conj_h hG c τ hF.conj_lie
    hF.conj_conj hF.mem_lieAlgebra (fun x hx => hF.killingForm_conj_eq_neg hx)
    (conj_h_of_mem b c hF.conj_lie hF.conj_e hF.conj_f hc)
  obtain ⟨C, hC, hfin⟩ := d.exists_cartanDatum
  obtain ⟨θ, he, hf, -⟩ := LieAlgebra.Basis.exists_lieEquiv d b' C hC
    (fun i j => by rw [← hcA, ← hdA, hC]) hfin
  have hθ := map_conj_of_frames hd hF' he hf
  refine ⟨θ, fun x => ?_⟩
  rw [hF'.mem_lieAlgebra, hF.mem_lieAlgebra]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain rfl := hG'.injective hyx
    exact ⟨x, θ.injective ((hθ x).trans hy), rfl⟩
  · rintro ⟨y, hy, hyx⟩
    obtain rfl := hG.injective hyx
    exact ⟨θ y, by rw [← hθ, hy], rfl⟩

omit [FiniteDimensional ℂ L] in
/-- A simply connected compact form is generated by the exponentials of its real form. -/
theorem induction_exp (hG : IsSimplyConnectedCompactForm G φ) {p : G → Prop}
    (hexp : ∀ x, φ x ∈ Gauge.lieAlgebra G → ∀ g : G, (g : Matrix n n ℂ) = exp (φ x) → p g)
    (h1 : p 1) (hmul : ∀ g h, p g → p h → p (g * h)) (g : G) : p g := by
  have := hG.simplyConnectedSpace
  have hg : (g : Matrix n n ℂ) ∈ Submonoid.closure (exp '' Gauge.lieAlgebra G) := by
    rw [Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv]
    exact g.2
  suffices h : ∀ X ∈ Submonoid.closure (exp '' Gauge.lieAlgebra G), ∃ h : X ∈ G, p ⟨X, h⟩ from
    (h _ hg).2
  intro X hX
  induction hX using Submonoid.closure_induction with
  | mem X hX =>
    obtain ⟨Y, hY, rfl⟩ := hX
    obtain ⟨x, rfl⟩ := (hG.range_eq ▸ Submodule.subset_span hY : Y ∈ LinearMap.range φ)
    exact ⟨by simpa using hY 1, hexp x hY _ rfl⟩
  | one => exact ⟨one_mem G, h1⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨hX, hpX⟩ := hX
    obtain ⟨hY, hpY⟩ := hY
    exact ⟨mul_mem hX hY, hmul _ _ hpX hpY⟩

omit [FiniteDimensional ℂ L] in
/-- An endomorphism of the complex Lie algebra that carries the real form of one simply connected
compact form into that of another integrates to the groups. -/
theorem exists_monoidHom (hG : IsSimplyConnectedCompactForm G φ)
    (hG' : IsSimplyConnectedCompactForm G' ψ) (θ : L →ₗ⁅ℂ⁆ L)
    (hθ : ∀ x, φ x ∈ Gauge.lieAlgebra G → ψ (θ x) ∈ Gauge.lieAlgebra G') :
    ∃ π : G →* G', Continuous π ∧ ∀ x, φ x ∈ Gauge.lieAlgebra G → ∀ g : G,
      (g : Matrix n n ℂ) = exp (φ x) → (π g : Matrix m m ℂ) = exp (ψ (θ x)) := by
  have := hG.simplyConnectedSpace
  obtain ⟨l, hl⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hG.injective)
  let T : Matrix n n ℂ →L[ℝ] Matrix m m ℂ := LinearMap.toContinuousLinearMap
    ((ψ ∘ₗ (θ : L →ₗ[ℂ] L) ∘ₗ l).restrictScalars ℝ)
  have hT : ∀ x, T (φ x) = ψ (θ x) := fun x =>
    congrArg (fun y => ψ (θ y)) (LinearMap.congr_fun hl x)
  have hrange : ∀ X ∈ Gauge.lieAlgebra G, ∃ x, φ x = X := fun X hX =>
    (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv T
    fun X hX Y hY => by
      obtain ⟨x, rfl⟩ := hrange X hX
      obtain ⟨y, rfl⟩ := hrange Y hY
      rw [← hG.map_lie, hT, hT, hT, LieHom.map_lie, hG'.map_lie]
  have hexp1 : ∀ x, φ x ∈ Gauge.lieAlgebra G → ∀ g : G, (g : Matrix n n ℂ) = exp (φ x) →
      π g = exp (ψ (θ x)) := fun x hx g hg => by
    have h := hexp _ hx 1
    rw [one_smul ℝ (T _), hT] at h
    rw [← h]
    exact congrArg π (Subtype.ext (hg.trans (congrArg exp (one_smul ℝ (φ x)).symm)))
  have hmem : ∀ g : G, π g ∈ G' := induction_exp hG (fun x hx g hg => by
      rw [hexp1 x hx g hg]
      simpa using hθ x hx 1) (by rw [map_one]; exact one_mem G') fun g h hg hh => by
      rw [map_mul]
      exact mul_mem hg hh
  exact ⟨π.codRestrict G' hmem, hπ.subtype_mk _, hexp1⟩

/-- **The simply connected compact form of a complex semisimple Lie algebra is unique**: two such
groups are isomorphic topological groups, by an isomorphism whose differential is the restriction of
an automorphism of the Lie algebra. -/
theorem exists_continuousMulEquiv [IsKilling ℂ L] (hG : IsSimplyConnectedCompactForm G φ)
    (hG' : IsSimplyConnectedCompactForm G' ψ) :
    ∃ (θ : L ≃ₗ⁅ℂ⁆ L) (e : G ≃ₜ* G'), ∀ x, φ x ∈ Gauge.lieAlgebra G → ∀ g : G,
      (g : Matrix n n ℂ) = exp (φ x) → (e g : Matrix m m ℂ) = exp (ψ (θ x)) := by
  obtain ⟨θ, hθ⟩ := exists_lieEquiv_conj hG hG'
  obtain ⟨π, hπ, hexp⟩ := exists_monoidHom hG hG' θ.toLieHom fun x => (hθ x).2
  have hθ' : ∀ x, ψ x ∈ Gauge.lieAlgebra G' → φ (θ.symm x) ∈ Gauge.lieAlgebra G := fun x hx =>
    (hθ _).1 (by rwa [θ.apply_symm_apply])
  obtain ⟨π', hπ', hexp'⟩ := exists_monoidHom hG' hG θ.symm.toLieHom hθ'
  refine ⟨θ, { toFun := π
               invFun := π'
               left_inv := ?_
               right_inv := ?_
               map_mul' := π.map_mul
               continuous_toFun := hπ
               continuous_invFun := hπ' }, hexp⟩
  · refine induction_exp hG (fun x hx g hg => Subtype.ext ?_) (by rw [map_one, map_one])
      fun g h hg hh => by rw [map_mul, map_mul, hg, hh]
    rw [hexp' (θ x) ((hθ x).2 hx) _ (hexp x hx g hg), hg]
    exact congrArg (fun y => exp (φ y)) (θ.symm_apply_apply x)
  · refine induction_exp hG' (fun x hx g hg => Subtype.ext ?_) (by rw [map_one, map_one])
      fun g h hg hh => by rw [map_mul, map_mul, hg, hh]
    rw [hexp (θ.symm x) (hθ' x hx) _ (hexp' x hx g hg), hg]
    exact congrArg (fun y => exp (ψ y)) (θ.apply_symm_apply x)

end Forms

end FurtherNotions.CompactForm
