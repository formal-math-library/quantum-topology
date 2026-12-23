/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Gauge.FlatHolonomy.Transport
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Flat bundles are isomorphic when their transports are gauge equivalent

An isomorphism of two principal bundles with connections is an equivariant diffeomorphism over the
identity that carries one connection to the other.  Over chosen points it has a coordinate `k`
with values in the group, and `k` carries one transport to the other.  Conversely every such `k`
comes from exactly one isomorphism, so the bundles are isomorphic exactly when their holonomies
are conjugate.

## Main results

* `PrincipalBundle.exists_diffeomorph_of_gauge_eq`
* `PrincipalBundle.exists_diffeomorph_iff`
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {P₁ : PrincipalBundle.{u} G M} [ChartedSpace H₁ P₁.E]
  {Θ₁ : ∀ p : P₁.E, TangentSpace I₁ p →L[ℝ] GroupLieAlgebra I G}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {P₂ : PrincipalBundle.{u} G M} [ChartedSpace H₂ P₂.E]
  {Θ₂ : ∀ p : P₂.E, TangentSpace I₂ p →L[ℝ] GroupLieAlgebra I G}
  {q₁ : M → P₁.E} {q₂ : M → P₂.E} {τ₁ τ₂ : PathTransport M G}

omit [ChartedSpace H G] [ChartedSpace HM M] [ChartedSpace H₁ P₁.E] in
/-- The coordinate of a chosen point is one. -/
theorem coordinate_self (hq : ∀ x, P₁.proj (q₁ x) = x) {c : P₁.E → G}
    (hc : ∀ p, op (c p) • q₁ (P₁.proj p) = p) (y : M) : c (q₁ y) = 1 :=
  P₁.smul_left_injective (q₁ y) (by
    have := hc (q₁ y)
    rw [hq] at this
    simpa using this)

variable [LocallyPathConnectedSpace M] [LieGroup I ∞ G] [IsManifold IM ∞ M]
  [IsManifold I₁ ∞ P₁.E] [IsManifold I₂ ∞ P₂.E]
  {hP₁ : P₁.IsSmooth IM I I₁} {hP₂ : P₂.IsSmooth IM I I₂}

/-- The map with coordinate `k` is smooth and preserves the connections when `k` carries one
transport to the other. -/
theorem contMDiff_coordMap (hΘ₁ : P₁.IsConnection I I₁ hP₁ Θ₁) (hΘ₂ : P₂.IsConnection I I₂ hP₂ Θ₂)
    (hq₁ : ∀ x, P₁.proj (q₁ x) = x) (hq₂ : ∀ x, P₂.proj (q₂ x) = x) {c : P₁.E → G}
    (hc : ∀ p, op (c p) • q₁ (P₁.proj p) = p) {k : M → G}
    (hτ₁ : IsFlatTransport IM I₁ Θ₁ q₁ τ₁) (hτ₂ : IsFlatTransport IM I₂ Θ₂ q₂ τ₂)
    (hloc₁ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₁ Θ₁ U s)
    (hloc₂ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₂ Θ₂ U s) (hk : τ₂.gauge k = τ₁) :
    let F : P₁.E → P₂.E := fun p => op (k (P₁.proj p) * c p) • q₂ (P₁.proj p)
    ContMDiff I₁ I₂ ∞ F ∧ ∀ p v, Θ₂ (F p) (mfderiv I₁ I₂ F p v) = Θ₁ p v := by
  intro F
  suffices h : ∀ p, ContMDiffAt I₁ I₂ ∞ F p ∧
      ∀ v, Θ₂ (F p) (mfderiv I₁ I₂ F p v) = Θ₁ p v from
    ⟨fun p => (h p).1, fun p => (h p).2⟩
  intro p
  obtain ⟨U, s, hyU, hs⟩ := hloc₂ (P₁.proj p)
  obtain ⟨U', s', hyU', hs'⟩ := hloc₁ (P₁.proj p)
  obtain ⟨g, hg⟩ := exists_coord hq₂ hs.2.2.1
  obtain ⟨g', hg'⟩ := exists_coord hq₁ hs'.2.2.1
  obtain ⟨κ, hκs, hκ⟩ := hs'.exists_coordinate hP₁
  set W := pathComponentIn (U ∩ U') (P₁.proj p) with hW
  have hWo : IsOpen W := (hs.1.inter hs'.1).pathComponentIn _
  have hyW : P₁.proj p ∈ W := mem_pathComponentIn_self ⟨hyU, hyU'⟩
  have hWU : W ⊆ U ∩ U' := pathComponentIn_subset
  have hpot : τ₁.IsPotentialOn W fun y => (g y)⁻¹ * k y := fun a b γ hγ => by
    rw [← hk, PathTransport.gauge_toFun, hτ₂ hs g hg γ fun t => (hWU (hγ t)).1]
    group
  obtain ⟨d, hd⟩ := hpot.exists_const_mul ((hτ₁ hs' g' hg').mono fun y hy => (hWU hy).2)
    (isPathConnected_pathComponentIn ⟨hyU, hyU'⟩)
  have hπ : ContMDiff I₁ IM ∞ P₁.proj := hP₁.contMDiff_proj
  have hV : P₁.proj ⁻¹' W ∈ 𝓝 p := (hWo.preimage hπ.continuous).mem_nhds hyW
  have hF : ∀ x ∈ P₁.proj ⁻¹' W, F x = op (d⁻¹ * κ x) • s (P₁.proj x) := by
    intro x hx
    have hc' : c x = g' (P₁.proj x) * κ x := P₁.smul_left_injective (q₁ (P₁.proj x)) (by
      show op (c x) • q₁ (P₁.proj x) = op (g' (P₁.proj x) * κ x) • q₁ (P₁.proj x)
      rw [hc, op_mul, mul_smul, hg' _ (hWU hx).2, hκ x (hWU hx).2])
    have e : k (P₁.proj x) * g' (P₁.proj x) = g (P₁.proj x) * d⁻¹ := by
      have h1 := congrArg (·⁻¹) (hd _ hx)
      simp only [inv_inv, mul_inv_rev] at h1
      rw [h1]
      group
    show op (k (P₁.proj x) * c x) • q₂ (P₁.proj x) = _
    rw [hc', ← mul_assoc, e, mul_assoc, op_mul, mul_smul, hg _ (hWU hx).1]
  have hκd : ContMDiffAt I₁ I ∞ κ p :=
    hκs.contMDiffAt ((hs'.1.preimage hπ.continuous).mem_nhds hyU')
  have hdκ : ContMDiffAt I₁ I ∞ (fun x => d⁻¹ * κ x) p := contMDiffAt_const.mul hκd
  have hev : F =ᶠ[𝓝 p] fun x => op (d⁻¹ * κ x) • s (P₁.proj x) := eventually_of_mem hV hF
  refine ⟨ContMDiffAt.congr_of_eventuallyEq ?_ hev, fun v => ?_⟩
  · exact hP₂.contMDiff_smul.contMDiffAt.comp p (f := fun x => (s (P₁.proj x), d⁻¹ * κ x))
      (((hs.2.1.contMDiffAt (hs.1.mem_nhds hyU)).comp p hπ.contMDiffAt).prodMk hdκ)
  · have e1 := hs.apply_mfderiv hΘ₂ (J := I₁) (f := P₁.proj) (hdκ.mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)) hyU hev v
    have e2 := hs'.apply_mfderiv hΘ₁ (J := I₁) (Φ := id) (f := P₁.proj)
      (hκd.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp)) hyU'
      (eventually_of_mem hV fun x hx => (hκ x (hWU hx).2).symm) v
    rw [mfderiv_id] at e2
    rw [show (fun m => (d⁻¹ * κ p)⁻¹ * (d⁻¹ * κ m)) = fun m => (κ p)⁻¹ * κ m from
      funext fun m => by group] at e1
    exact e1.trans e2.symm

/-- A function that carries one transport to the other is the coordinate of an isomorphism of the
bundles with connections. -/
theorem exists_diffeomorph_of_gauge_eq (hΘ₁ : P₁.IsConnection I I₁ hP₁ Θ₁)
    (hΘ₂ : P₂.IsConnection I I₂ hP₂ Θ₂) (hq₁ : ∀ x, P₁.proj (q₁ x) = x)
    (hq₂ : ∀ x, P₂.proj (q₂ x) = x) {k : M → G}
    (hτ₁ : IsFlatTransport IM I₁ Θ₁ q₁ τ₁) (hτ₂ : IsFlatTransport IM I₂ Θ₂ q₂ τ₂)
    (hloc₁ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₁ Θ₁ U s)
    (hloc₂ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₂ Θ₂ U s) (hk : τ₂.gauge k = τ₁) :
    ∃ F : P₁.E ≃ₘ⟮I₁, I₂⟯ P₂.E, (∀ p, P₂.proj (F p) = P₁.proj p) ∧
      (∀ (g : G) p, F (op g • p) = op g • F p) ∧
      (∀ p v, Θ₂ (F p) (mfderiv I₁ I₂ F p v) = Θ₁ p v) ∧ ∀ y, F (q₁ y) = op (k y) • q₂ y := by
  obtain ⟨c₁, hc₁, hcg₁⟩ := exists_fibreCoordinate hq₁
  obtain ⟨c₂, hc₂, hcg₂⟩ := exists_fibreCoordinate hq₂
  have hk' : τ₁.gauge (fun y => (k y)⁻¹) = τ₂ := by
    rw [← hk, PathTransport.gauge_gauge, show (fun y => k y * (k y)⁻¹) = fun _ => (1 : G) from
      funext fun y => mul_inv_cancel _, PathTransport.gauge_one]
  have h1 := contMDiff_coordMap hΘ₁ hΘ₂ hq₁ hq₂ hc₁ hτ₁ hτ₂ hloc₁ hloc₂ hk
  have h2 := contMDiff_coordMap hΘ₂ hΘ₁ hq₂ hq₁ hc₂ hτ₂ hτ₁ hloc₂ hloc₁ hk'
  have hF : ∀ p, op ((k (P₁.proj p))⁻¹ * c₂ (op (k (P₁.proj p) * c₁ p) • q₂ (P₁.proj p))) •
      q₁ (P₁.proj p) = p := fun p => by
    rw [hcg₂, coordinate_self hq₂ hc₂, one_mul, inv_mul_cancel_left, hc₁]
  have hF' : ∀ p, op (k (P₂.proj p) * c₁ (op ((k (P₂.proj p))⁻¹ * c₂ p) • q₁ (P₂.proj p))) •
      q₂ (P₂.proj p) = p := fun p => by
    rw [hcg₁, coordinate_self hq₁ hc₁, one_mul, mul_inv_cancel_left, hc₂]
  let d : P₁.E ≃ₘ⟮I₁, I₂⟯ P₂.E :=
    { toFun := fun p => op (k (P₁.proj p) * c₁ p) • q₂ (P₁.proj p)
      invFun := fun p => op ((k (P₂.proj p))⁻¹ * c₂ p) • q₁ (P₂.proj p)
      left_inv := fun p => by
        dsimp only
        rw [P₂.proj_smul, hq₂]
        exact hF p
      right_inv := fun p => by
        dsimp only
        rw [P₁.proj_smul, hq₁]
        exact hF' p
      contMDiff_toFun := h1.1
      contMDiff_invFun := h2.1 }
  refine ⟨d, fun p => (P₂.proj_smul _ _).trans (hq₂ _), fun g p => ?_, h1.2, fun y => ?_⟩
  · show op (k (P₁.proj (op g • p)) * c₁ (op g • p)) • q₂ (P₁.proj (op g • p)) = _
    rw [hcg₁, P₁.proj_smul, ← mul_assoc, op_mul, mul_smul]
    rfl
  · show op (k (P₁.proj (q₁ y)) * c₁ (q₁ y)) • q₂ (P₁.proj (q₁ y)) = _
    rw [coordinate_self hq₁ hc₁, hq₁, mul_one]

/-- Two bundles with connections are isomorphic exactly when their transports are gauge
equivalent. -/
theorem exists_diffeomorph_iff (hΘ₁ : P₁.IsConnection I I₁ hP₁ Θ₁)
    (hΘ₂ : P₂.IsConnection I I₂ hP₂ Θ₂) (hq₁ : ∀ x, P₁.proj (q₁ x) = x)
    (hq₂ : ∀ x, P₂.proj (q₂ x) = x)
    (hτ₁ : IsFlatTransport IM I₁ Θ₁ q₁ τ₁) (hτ₂ : IsFlatTransport IM I₂ Θ₂ q₂ τ₂)
    (hloc₁ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₁ Θ₁ U s)
    (hloc₂ : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I₂ Θ₂ U s) :
    (∃ F : P₁.E ≃ₘ⟮I₁, I₂⟯ P₂.E, (∀ p, P₂.proj (F p) = P₁.proj p) ∧
      (∀ (g : G) p, F (op g • p) = op g • F p) ∧
      ∀ p v, Θ₂ (F p) (mfderiv I₁ I₂ F p v) = Θ₁ p v) ↔ ∃ k, τ₂.gauge k = τ₁ := by
  refine ⟨fun ⟨F, hFp, hFs, hF⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · choose k hk using fun y => P₂.exists_smul_eq (p := q₂ y) (q := F (q₁ y))
      (by rw [hFp, hq₁, hq₂])
    exact ⟨k, (hτ₂.pullback F.contMDiff hFp hFs hF fun y => (hk y).symm).unique hτ₁ hq₁ hloc₁⟩
  · obtain ⟨F, hFp, hFs, hF, -⟩ :=
      exists_diffeomorph_of_gauge_eq hΘ₁ hΘ₂ hq₁ hq₂ hτ₁ hτ₂ hloc₁ hloc₂ hk
    exact ⟨F, hFp, hFs, hF⟩

end PrincipalBundle
