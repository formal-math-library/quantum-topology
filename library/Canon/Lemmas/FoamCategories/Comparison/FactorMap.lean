/-
Factors over another ring.
-/
import Canon.Lemmas.FoamCategories.Comparison.TotalTransport

/-!
# Factors carried along a homomorphism

* `FoamCat.ColouredKR.Factor.map`: a factor with the coefficients of its differentials mapped.
* `FoamCat.ColouredKR.totalMap`: the map of tensor products, semilinear, homogeneous and
  commuting with both differentials.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ τ υ : Type} [CommRing k]

/-- A factor with the coefficients of its differentials mapped. -/
noncomputable def Factor.map (F : Factor k σ) (ψ : MvPolynomial σ k →+* MvPolynomial τ k) :
    Factor k τ :=
  ⟨F.Gen, fun g => ((F.2 g).1, (F.d g).mapRange ψ (map_zero ψ), (F.δ g).mapRange ψ (map_zero ψ))⟩

/-- Mapping along a composite. -/
theorem Factor.map_map (F : Factor k σ) (ψ : MvPolynomial σ k →+* MvPolynomial τ k)
    (φ : MvPolynomial τ k →+* MvPolynomial υ k) : (F.map ψ).map φ = F.map (φ.comp ψ) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun g => ?_))
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> exact Finsupp.ext fun h => rfl

variable {m : ℕ} (F : Fin m → Factor k σ) (ψ : MvPolynomial σ k →+* MvPolynomial τ k)

/-- The map of tensor products along a homomorphism. -/
noncomputable def totalMap : Total F →ₛₗ[ψ] Total fun i => (F i).map ψ :=
  Finsupp.mapRange.linearMap (σ₁₂ := ψ)
    { toFun := ψ, map_add' := map_add ψ, map_smul' := map_mul ψ }

/-- The map commutes with both differentials. -/
theorem totalMap_totalD (x : Total F) :
    totalMap F ψ (totalD F x) = totalD (fun i => (F i).map ψ) (totalMap F ψ x) ∧
      totalMap F ψ (totalDelta F x) = totalDelta (fun i => (F i).map ψ) (totalMap F ψ x) := by
  have hupd : ∀ (g : ∀ i, (F i).Gen) (i : Fin m) (y : (F i).Gen →₀ MvPolynomial σ k),
      totalMap F ψ (y.mapDomain (Function.update g i)) =
        (y.mapRange ψ (map_zero ψ)).mapDomain
          (Function.update (β := fun i => ((F i).map ψ).Gen) g i) := fun g i y =>
    (Finsupp.mapDomain_mapRange (Function.update g i) y ψ (map_zero ψ) (map_add ψ)).symm
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, and_self]
  | single g c =>
    have e : totalMap F ψ (Finsupp.single g c) =
        Finsupp.single (α := ∀ i, ((F i).map ψ).Gen) g (ψ c) :=
      Finsupp.mapRange_single (hf := map_zero ψ)
    rw [e]
    constructor <;> refine Eq.trans ?_ (Finsupp.linearCombination_single _ _ _).symm <;>
      simp only [totalD, totalDelta, Finsupp.linearCombination_single, map_smulₛₗ, map_sum] <;>
      refine congrArg (ψ c • ·) (Finset.sum_congr rfl fun i _ => ?_) <;>
      rw [map_zsmul, hupd] <;> rfl

/-- The map keeps homogeneous elements homogeneous if the homomorphism does. -/
theorem totalMap_mem_totalPiece {wt : σ → ℤ} {wt' : τ → ℤ}
    (hψ : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j)
    {ε : ZMod 2} {i j : ℤ} {x : Total F} (hx : x ∈ totalPiece F wt ε i j) :
    totalMap F ψ x ∈ totalPiece (fun i => (F i).map ψ) wt' ε i j := fun g =>
  ⟨fun h => (congrArg ψ ((hx g).1 h)).trans (map_zero ψ), hψ _ _ (hx g).2⟩

end FoamCat.ColouredKR
