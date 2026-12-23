/-
The columns of a strictly equivariant Koszul matrix along the unipotent radicals.
-/
import Canon.Lemmas.OblomkovRozansky.LieDifferential
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation

/-!
# The columns of a Koszul matrix are invariant

The differential of a strictly equivariant Koszul factorization is invariant under the unipotent
radicals.  If these change the generators with functions as coefficients, they change the two
columns accordingly.

## Main results

* `FurtherTheory.KoszulPresentation.lie_left`: the derivatives of the first column.
* `FurtherTheory.KoszulPresentation.lie_right`: the derivatives of the second column.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι]

/-- The derivation takes out each generator and puts its change in front. -/
theorem generatorDerivation_apply (c : ι → ι → ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    generatorDerivation c v = ∑ k, ExteriorAlgebra.ι ℂ (c k) *
      CliffordAlgebra.contractLeft (LinearMap.proj k) v := by
  simp [generatorDerivation]

variable {a b : ι → S.Point → ℂ} {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F} {c : ι → ι → ℂ}

omit [Fintype ι] in
/-- The unipotent radicals fix generators with weights. -/
theorem weightAction_rootSubgroup (q : Root n ℓ) (t : ℂ) :
    weightAction χ (rootSubgroup q t : EquivGroup G n ℓ) = weightAction χ 1 := by
  rw [weightAction, weightAction, strongProj_rootSubgroup, map_one]

/-- **The differential is invariant** under the unipotent radicals: if these fix the generators up
to the change with functions as coefficients, then the derivative of the differential is its
commutator with this change. -/
theorem KoszulPresentation.lie_diff (P : KoszulPresentation a b ρ X)
    (hρ : ∀ q t, ρ (rootSubgroup q t) = ρ 1) {r : Root n ℓ} {z : S.Point}
    (hc : ∀ v, X.diff {r} z (P.gens v) = P.gens (generatorDerivation c v))
    (π : ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r
        (fun y => π (koszulMap (fun k => a k y) (fun k => b k y) v)) z =
      π (koszulMap (fun k => a k z) (fun k => b k z) (generatorDerivation c v) -
        generatorDerivation c (koszulMap (fun k => a k z) (fun k => b k z) v)) := by
  have hD : ∀ y v, X.diff ∅ y (P.gens v) =
      P.gens (koszulMap (fun k => a k y) (fun k => b k y) v) := P.diff_gens
  have hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v := fun q t v => by
    obtain ⟨v, rfl⟩ := P.gens.surjective v
    rw [P.rep_gens, hρ, ← P.rep_gens, map_one, Module.End.one_apply]
  have h1 := X.map_lie hfix (π ∘ₗ P.gens.symm.toLinearMap)
    (X.homogeneous.regular ∅ (P.gens v)) r z
  have h2 := congrArg (fun w => π (P.gens.symm w)) (X.lie_diff_add hfix r z (P.gens v))
  simp only [hD, hc, P.sign_gens, involute_koszulMap, CliffordAlgebra.involute_involute, map_add,
    map_neg, map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at h1 h2
  rw [← h1, map_sub]
  linear_combination h2

/-- **The first column** of a strictly equivariant Koszul matrix along the unipotent radicals. -/
theorem KoszulPresentation.lie_left (P : KoszulPresentation a b ρ X)
    (hρ : ∀ q t, ρ (rootSubgroup q t) = ρ 1) {r : Root n ℓ} {z : S.Point}
    (hc : ∀ v, X.diff {r} z (P.gens v) = P.gens (generatorDerivation c v)) (j : ι) :
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a j) z = -∑ k, c k j * a k z := by
  have h := P.lie_diff hρ hc (LinearMap.proj j ∘ₗ ExteriorAlgebra.ιInv) 1
  have h1 : ∀ a b : ι → ℂ, koszulMap a b 1 = ExteriorAlgebra.ι ℂ a := fun a b => by
    simp [koszulMap, CliffordAlgebra.contractLeft_one]
  have h2 : generatorDerivation c 1 = 0 := by
    simp [generatorDerivation_apply, CliffordAlgebra.contractLeft_one]
  simp only [h1, h2, generatorDerivation_ι, map_zero, zero_sub, map_neg, LinearMap.comp_apply,
    ExteriorAlgebra.ι_leftInverse _, LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [h]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)

/-- **The second column** of a strictly equivariant Koszul matrix along the unipotent radicals. -/
theorem KoszulPresentation.lie_right (P : KoszulPresentation a b ρ X)
    (hρ : ∀ q t, ρ (rootSubgroup q t) = ρ 1) {r : Root n ℓ} {z : S.Point}
    (hc : ∀ v, X.diff {r} z (P.gens v) = P.gens (generatorDerivation c v)) (k : ι) :
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (b k) z = ∑ j, c k j * b j z := by
  classical
  have h := P.lie_diff hρ hc ExteriorAlgebra.algebraMapInv.toLinearMap
    (ExteriorAlgebra.ι ℂ (Pi.single k 1))
  have h0 : ∀ v : ι → ℂ, ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ v) = 0 := fun v => by
    simp [ExteriorAlgebra.algebraMapInv]
  have h1 : ∀ a b v : ι → ℂ, ExteriorAlgebra.algebraMapInv (koszulMap a b (ExteriorAlgebra.ι ℂ v)) =
      ∑ j, v j * b j := fun a b v => by
    rw [koszulMap, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, map_mul, h0, zero_mul,
      zero_add, show ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι _ v from rfl,
      CliffordAlgebra.contractLeft_ι]
    simp [ExteriorAlgebra.algebraMap_leftInverse _ _, mul_comm]
  have h2 : ∀ v, ExteriorAlgebra.algebraMapInv (generatorDerivation c v) = 0 := fun v => by
    rw [generatorDerivation_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h0, zero_mul]
  have h3 : ∑ i, (Pi.single k 1 : ι → ℂ) i • c i = c k := by simp [Pi.single_apply]
  have h4 : ∀ y, ∑ i, (Pi.single k 1 : ι → ℂ) i * b i y = b k y := fun y => by
    simp [Pi.single_apply]
  simpa only [AlgHom.toLinearMap_apply, map_sub, generatorDerivation_ι, h1, h2, h3, h4, sub_zero]
    using h

end FurtherTheory
