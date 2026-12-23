/-
Existence, uniqueness and twists of the prefundamental representations of O*.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Transfer.GradingTwist
import Canon.Lemmas.FurtherNotions.DualCategoryO.FiniteDual

/-!
# The prefundamental representations of `O*`

The module `R^±_{i,a}` exists, its weights lie in `Q⁺`, and it is the twist of `R^±_{i,1}` by the
grading automorphism `τ_a`; so it is unique up to isomorphism.

## Main statements

* `FurtherNotions.GradedDual.exists_isDualPrefundamental`.
* `FurtherNotions.GradedDual.isGradingTwist_of_isGradedDual`: twists pass from the graded duals.
* `FurtherNotions.GradedDual.isGradingTwist_prefundamental`.
* `FurtherNotions.GradedDual.exists_weightCharacter_eq`: the weights.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The modules `R^±_{i,a}` exist.** -/
theorem exists_isDualPrefundamental (i : I) (a : ℂˣ) (s : ℤˣ) :
    ∃ V : ModuleCat.{0} (borel C q), IsDualPrefundamental C q i a s V := by
  obtain ⟨D, hD, hO⟩ := GarsideBaxter.Prefundamental.exists_prefundamental hC hind hq i a (-s)
  obtain ⟨V, hV⟩ := exists_isGradedDual_eq hC hind hq D hO
  exact ⟨V, (isCategoryODual_iff hV).2 hO, D, hV, hD⟩

/-- **A twist of graded duals gives a twist of the modules.** -/
theorem isGradingTwist_of_isGradedDual {V V' D D' : ModuleCat.{0} (borel C q)} {a : ℂˣ}
    (hD : IsGradedDual C q V D) (hD' : IsGradedDual C q V' D')
    [∀ ω, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V ω)]
    [∀ ω, Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V' ω)]
    (h : QuantumAffine.Borel.IsGradingTwist C q a D D') :
    QuantumAffine.Borel.IsGradingTwist C q a V V' := by
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  obtain ⟨φ, hφ, hrange, hr, hadj⟩ := exists_pairing hD
  obtain ⟨φ', hφ', hrange', hr', hadj'⟩ := exists_pairing hD'
  have hadj := hadj S hSk hSe hS0
  have hadj' := hadj' S hSk hSe hS0
  obtain ⟨ψ, hψ⟩ := h
  have hws : ∀ (ω : I → ℂˣ) (u : D), ψ u ∈ QuantumAffine.Borel.weightSpace C q D' ω ↔
      u ∈ QuantumAffine.Borel.weightSpace C q D ω := fun ω u => by
    simp only [GarsideBaxter.Borel.mem_weightSpace_iff, ← (hψ u).1, ← map_smul, ψ.injective.eq_iff]
  have hind1 := iSupIndep_weightSpace C q V
  have hind2 := iSupIndep_weightSpace C q V'
  let f : V →ₗ[ℂ] Dual ℂ D := φ.flip
  let g : V' →ₗ[ℂ] Dual ℂ D := ψ.toLinearMap.dualMap ∘ₗ φ'.flip
  have hf : Function.Injective f := FiniteForms.flip_injective hind1 hD.1 hrange hr
  have hg : Function.Injective g := (LinearMap.dualMap_injective_of_surjective ψ.surjective).comp
    (FiniteForms.flip_injective hind2 hD'.1 hrange' hr')
  have hfg : LinearMap.range f = LinearMap.range g := by
    ext l
    rw [FiniteForms.mem_range_flip_iff hind1 hD.1 hφ hrange hr, LinearMap.range_comp,
      Submodule.mem_map]
    constructor
    · intro hl
      refine ⟨l ∘ₗ ψ.symm.toLinearMap, ?_, LinearMap.ext fun u => by simp⟩
      rw [FiniteForms.mem_range_flip_iff hind2 hD'.1 hφ' hrange' hr']
      refine hl.subset fun ω ⟨u, hu, hne⟩ => ⟨ψ.symm u, ?_, hne⟩
      rwa [← hws, ψ.apply_symm_apply]
    · rintro ⟨m, hm, rfl⟩
      rw [FiniteForms.mem_range_flip_iff hind2 hD'.1 hφ' hrange' hr'] at hm
      exact hm.subset fun ω ⟨u, hu, hne⟩ => ⟨ψ u, (hws _ _).2 hu, hne⟩
  let χ : V ≃ₗ[ℂ] V' := (LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hfg).trans (LinearEquiv.ofInjective g hg).symm)
  have hχ : ∀ u v, φ' (ψ u) (χ v) = φ u v := fun u v => by
    have h : g (χ v) = f v := congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply
      (LinearEquiv.ofEq _ _ hfg (LinearEquiv.ofInjective f hf v)))
    exact LinearMap.congr_fun h u
  have hext : ∀ w w' : V', (∀ u, φ' (ψ u) w = φ' (ψ u) w') → w = w' := fun w w' h =>
    hg (LinearMap.ext h)
  refine ⟨χ, fun v => ⟨fun s i => hext _ _ fun u => ?_, fun i => hext _ _ fun u => ?_,
    fun l j h => hext _ _ fun u => ?_⟩⟩
  · rw [hχ, ← hadj, ← hadj', hSk, unop_op, ← (hψ u).1, hχ]
  · rw [hχ, ← hadj, ← hadj', hSe, unop_op, neg_smul, neg_smul, mul_smul, mul_smul, ← (hψ u).2.1,
      ← (hψ _).1, ← map_neg, hχ]
  · have hk0 : ∀ u, ψ (QuantumAffine.Borel.kZero C q (-1) • u) =
        QuantumAffine.Borel.kZero C q (-1) • ψ u :=
      kZero_induction (P := fun x _ => ∀ u, ψ (x • u) = x • ψ u) (by simp)
        (fun s i u => (hψ u).1 s i) (fun h h' u => by rw [mul_smul, h, h', mul_smul]) (-1)
    have h0 := (hψ u).2.2 l j h
    change φ' (ψ u) ((a : ℂ) • χ (eNought C q ⟨(l, j), h⟩ • v)) =
      φ' (ψ u) (eNought C q ⟨(l, j), h⟩ • χ v)
    change (a : ℂ) • ψ (eNought C q ⟨(l, j), h⟩ • u) = eNought C q ⟨(l, j), h⟩ • ψ u at h0
    have h1 : QuantumAffine.Borel.kZero C q (-1) • eNought C q ⟨(l, j), h⟩ • ψ u =
        (a : ℂ) • ψ (QuantumAffine.Borel.kZero C q (-1) • eNought C q ⟨(l, j), h⟩ • u) := by
      rw [← h0, hk0, smul_comm (a : ℂ)]
    rw [map_smul (φ' (ψ u)), hχ, ← hadj, ← hadj', hS0, unop_op, neg_smul, neg_smul, mul_smul,
      mul_smul, h1, map_neg, map_neg, map_smul φ' (a : ℂ), LinearMap.neg_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, hχ, smul_neg]

/-- **`R^±_{i,a}` is the twist of `R^±_{i,1}` by `τ_a`.** -/
theorem isGradingTwist_prefundamental {V V' : ModuleCat.{0} (borel C q)} {i : I} {a b : ℂˣ}
    {s : ℤˣ} (hV : IsDualPrefundamental C q i b s V)
    (hV' : IsDualPrefundamental C q i (b * a) s V') :
    QuantumAffine.Borel.IsGradingTwist C q a V V' := by
  obtain ⟨hO, D, hD, hs⟩ := hV
  obtain ⟨hO', D', hD', hs'⟩ := hV'
  have hfin := ((isCategoryO_iff hD).1 ((isCategoryODual_iff hD).1 hO)).1
  have hfin' := ((isCategoryO_iff hD').1 ((isCategoryODual_iff hD').1 hO')).1
  refine isGradingTwist_of_isGradedDual hC hind hq hD hD'
    (GarsideBaxter.Transfer.isGradingTwist_of_isSimpleOfLWeight hC hind hq hs ?_)
  have h : (fun j => PowerSeries.rescale (a : ℂ)
      (QuantumAffine.Borel.prefundamentalLWeight i b (-s) j)) =
        QuantumAffine.Borel.prefundamentalLWeight i (b * a) (-s) := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · obtain rfl | rfl := Int.units_eq_one_or s
      · ext n
        simp [QuantumAffine.Borel.prefundamentalLWeight, mul_pow, mul_comm]
      · ext n
        rw [PowerSeries.coeff_rescale]
        rcases n with _ | _ | n <;> simp [QuantumAffine.Borel.prefundamentalLWeight,
          PowerSeries.coeff_one, PowerSeries.coeff_X, mul_comm]
    · simp [QuantumAffine.Borel.prefundamentalLWeight, hj]
  rwa [h]

/-- **The weights of `R^±_{i,a}` lie in `Q⁺`.** -/
theorem exists_weightCharacter_eq {V : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ} {s : ℤˣ}
    (hV : IsDualPrefundamental C q i a s V) {ω : I → ℂˣ}
    (hω : QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥) :
    ∃ n : I →₀ ℕ, ω = QuantumAffine.Borel.weightCharacter C q fun j =>
      ∑ i, C.cartan j i * (n i : ℤ) := by
  obtain ⟨-, D, hD, hs⟩ := hV
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hs
  obtain ⟨μ, v, hv0, -, hμ, hv, -, -, htop⟩ := exists_highestVector hC hind hq hs.2
  have h1 : μ = 1 := funext fun j => Units.ext (by
    rw [hμ, Pi.one_apply, Units.val_one]
    obtain rfl | hj := eq_or_ne j i
    · obtain rfl | rfl := Int.units_eq_one_or s <;> simp [QuantumAffine.Borel.prefundamentalLWeight]
    · simp [QuantumAffine.Borel.prefundamentalLWeight, hj])
  obtain ⟨e⟩ := nonempty_weightSpace_equiv hD ω
  have hne : QuantumAffine.Borel.weightSpace C q D ω⁻¹ ≠ ⊥ := fun h => hω (by
    rw [← Submodule.subsingleton_iff_eq_bot] at h ⊢
    rwa [← Module.subsingleton_dual_iff ℂ, ← e.toEquiv.subsingleton_congr])
  obtain ⟨n, hn⟩ := below_of_weightSpace_ne_bot hv htop hne
  rw [h1, eq_inv_mul_iff_mul_eq, mul_one] at hn
  exact ⟨Finsupp.equivFunOnFinite.symm n, hn.trans
    (congrArg (QuantumAffine.Borel.weightCharacter C q) (funext fun j =>
      (C.toWeight_apply _ j).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)))⟩

end FurtherNotions.GradedDual
