import Canon.MatrixFactorization.Equivariant.Cochain

/-!
# The derivative along a root

The translates of a regular map to a representation along the one-parameter subgroup of a root are,
at each point, a polynomial in the parameter. So at each point they have exactly one derivative at
`0`, and this is the value of the infinitesimal action.

## Main results

* `FurtherTheory.existsUnique_hasDerivAt_translates`: the derivative exists and is unique.
* `FurtherTheory.lie_apply_eq_iff`: the infinitesimal action is this derivative.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- The translates of a regular map along a root subgroup, at one point, are a polynomial curve. -/
theorem translates_mem_regularMaps (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) (z : S.Point) :
    (fun t => ρ (rootSubgroup a t) (f ((rootSubgroup (G := G) a t)⁻¹ • z))) ∈
      regularMaps polyRing W :=
  linearMap_comp_mem_regularMaps (LinearMap.proj z) (curve_mem hρ a hf)

theorem lie_apply (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) (z : S.Point) :
    S.lie ρ a f z =
      curveDeriv fun t => ρ (rootSubgroup a t) (f ((rootSubgroup (G := G) a t)⁻¹ • z)) :=
  (curveDeriv_linearMap (LinearMap.proj z) (curve_mem hρ a hf)).symm

/-- **At each point the translates of a regular map along a root subgroup have exactly one
derivative.** -/
theorem existsUnique_hasDerivAt_translates (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) (z : S.Point) :
    ∃! w : W, ∀ φ : Module.Dual ℂ W, HasDerivAt
      (fun t => φ (ρ (rootSubgroup a t) (f ((rootSubgroup (G := G) a t)⁻¹ • z)))) (φ w) 0 :=
  ⟨_, hasDerivAt_curveDeriv (translates_mem_regularMaps hρ a hf z),
    fun _ h => (curveDeriv_eq h).symm⟩

/-- The infinitesimal action of a root is the derivative of the translates. -/
theorem lie_apply_eq_iff (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) (z : S.Point) (w : W) :
    S.lie ρ a f z = w ↔ ∀ φ : Module.Dual ℂ W, HasDerivAt
      (fun t => φ (ρ (rootSubgroup a t) (f ((rootSubgroup (G := G) a t)⁻¹ • z)))) (φ w) 0 := by
  rw [lie_apply hρ a hf]
  exact ⟨fun h => h ▸ hasDerivAt_curveDeriv (translates_mem_regularMaps hρ a hf z), curveDeriv_eq⟩

end FurtherTheory
