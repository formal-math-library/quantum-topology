/-
Line bundles whose inverse image has a generator that is constant on the fibres.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.Lemmas.FurtherProofs.TwistedPicard.FibreFunctions
import Canon.Lemmas.Unicity.Density

/-!
# Descent of generators of line bundles

Let a morphism of integral complex schemes be onto on complex points, with a normal target.  If the
inverse image of a line bundle has a generator that is constant on the fibres over the points of a
nonempty open set, then the line bundle is trivial.

## Main results

* `TwistedPicard.exists_isGenerator`
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules Scheme.ValuedPoints StatementNotions
open StatementNotions.SchemePoints FurtherTheory QuantumRep.AnalyticSections

noncomputable section

namespace TwistedPicard

attribute [local instance] constAlgebra

/-- A regular function on an affine open set without zeros at the complex points is invertible. -/
theorem isUnit_of_evalOrZero_ne_zero {X : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType X.hom] {W : X.left.Opens} (hW : IsAffineOpen W) {a : Γ(X.left, W)}
    (ha : ∀ p ∈ pointsIn W, evalOrZero a p ≠ 0) : IsUnit a := by
  have := finiteType_constAlgebra hW
  by_contra h
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits h
  obtain ⟨f, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  have h1 := pointOfHom_mem hW f.toRingHom f.comp_algebraMap
  refine ha _ h1 ?_
  rw [evalOrZero_of_mem _ h1, evalHom_pointOfHom hW f.toRingHom f.comp_algebraMap h1]
  exact ham

variable {X Y : Over (Spec (CommRingCat.of ℂ))} (φ : Y ⟶ X)

/-- The values of the inverse image of a function. -/
theorem evalOrZero_app {W : X.left.Opens} (a : Γ(X.left, W)) {y : analyticPoints Y}
    (hy : AnalyticPoints.map φ y ∈ pointsIn W) :
    evalOrZero (φ.left.app W a) y = evalOrZero a (AnalyticPoints.map φ y) := by
  have hy' : y ∈ pointsIn (φ.left ⁻¹ᵁ W) := AnalyticPoints.map_mem_pointsIn.1 hy
  rw [evalOrZero_of_mem _ hy, evalOrZero_of_mem _ hy', AnalyticPoints.evalHom_map φ y hy]

variable [LocallyOfFiniteType X.hom] [IsIntegral X.left]

variable {φ} in
/-- Functions embed along a morphism that is onto on complex points. -/
theorem injective_app (hφ : Function.Surjective (AnalyticPoints.map φ)) (W : X.left.Opens) :
    Function.Injective (φ.left.app W) := fun a b h => eq_of_evalOrZero_eq fun p hp => by
  obtain ⟨y, rfl⟩ := hφ p
  rw [← evalOrZero_app φ a hp, h, evalOrZero_app φ b hp]

variable [LocallyOfFiniteType Y.hom] [IsIntegral Y.left]

/-- **Descent of generators.**  A line bundle on a normal variety is trivial if its inverse image
along a surjective morphism has a generator whose values at two points of one fibre over a fixed
open set agree. -/
theorem exists_isGenerator (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    (hφ : Function.Surjective (AnalyticPoints.map φ)) {A : X.left.Modules} (hA : A.IsInvertible)
    {U₀ : X.left.Opens} (hU₀ : (U₀ : Set X.left).Nonempty)
    {s : Γ((Scheme.Modules.pullback φ.left).obj A, ⊤)} (hs : IsGenerator _ s)
    (hc : ∀ {W : X.left.Opens}, IsAffineOpen W → ∀ {e : Γ(A, W)}, IsGenerator A e →
      ∀ {g : Γ(Y.left, φ.left ⁻¹ᵁ W)}, g • pullbackSectionHom φ.left A le_rfl e =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s → ∀ y y' : analyticPoints Y,
          AnalyticPoints.map φ y = AnalyticPoints.map φ y' →
            AnalyticPoints.map φ y ∈ pointsIn (W ⊓ U₀) → evalOrZero g y = evalOrZero g y') :
    ∃ t : Γ(A, ⊤), IsGenerator A t := by
  have hq := hA.isQuasicoherent
  have h1 (x : X.left) : ∃ (V : X.left.Opens) (e : Γ(A, V)), x ∈ V ∧ IsGenerator A e ∧
      pullbackSectionHom φ.left A (le_refl (φ.left ⁻¹ᵁ V)) e =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s := by
    obtain ⟨V₀, hxV₀, e₀, he₀⟩ := hA.exists_isGenerator x
    obtain ⟨V, hV, hxV, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hxV₀
    have he := he₀.res hVV₀
    obtain ⟨g, hgu, hg⟩ := (he.pullbackSection φ.left hq).exists_isUnit_smul (hs.res le_top)
    obtain ⟨a, rfl⟩ := exists_app_eq hX φ hφ hU₀ hV ⟨x, hxV⟩ g (hc hV he hg)
    refine ⟨V, a • A.res hVV₀ e₀, hxV,
      he.smul (isUnit_of_evalOrZero_ne_zero hV fun p hp h => ?_), ?_⟩
    · obtain ⟨y, rfl⟩ := hφ p
      have hy : y ∈ pointsIn (φ.left ⁻¹ᵁ V) := AnalyticPoints.map_mem_pointsIn.1 hp
      have h2 := hgu.map (evalHom y hy)
      rw [← evalOrZero_of_mem _ hy, evalOrZero_app φ a hp, h] at h2
      exact h2.ne_zero rfl
    · rw [pullbackSection_smul, Scheme.Hom.appLE_eq_app]
      exact hg
  choose V e hxV he hse using h1
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨A.presheaf, A.isSheaf⟩ :
    TopCat.Sheaf Ab X.left) V ⊤ (fun x => homOfLE le_top)
      (fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩) e fun x y => by
    change A.res inf_le_left (e x) = A.res inf_le_right (e y)
    obtain ⟨u, hu⟩ := (he x (V x ⊓ V y) inf_le_left).2 (A.res inf_le_right (e y))
    dsimp only at hu
    have h2 (z) (h : V x ⊓ V y ≤ V z) : pullbackSectionHom φ.left A le_rfl (A.res h (e z)) =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s := by
      rw [pullbackSection_res, ← res_pullbackSection A le_rfl (φ.left.preimage_mono h), hse,
        res_res]
    have h3 : u = 1 := injective_app hφ _ ((((he x).res inf_le_left).pullbackSection φ.left hq
      _ le_rfl).1 (by
        dsimp only
        rw [res_self, map_one, one_smul, ← Scheme.Hom.appLE_eq_app, ← pullbackSection_smul, hu, h2,
          h2]))
    rw [← hu, h3, one_smul]
  exact ⟨t, isGenerator_of_locally fun x => ⟨V x, hxV x, by
    rw [show A.res le_top t = e x from ht x]
    exact he x⟩⟩

end TwistedPicard
