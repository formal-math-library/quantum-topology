import Canon.Lemmas.GeometricCanonicalBasis.CartesianTriangle
import Canon.Lemmas.GeometricCanonicalBasis.ConstantClasses
import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal

/-!
# The Mayer-Vietoris triangle of the constant sheaf

Let `X` be the union of two quasi-compact open subschemes `U` and `V` with the intersection `W`. The
constant sheaf on `X` and the direct images of the constant sheaves on `U`, `V` and `W` form an
exact triangle. So do their direct images under a morphism from `X` to another scheme.

## Main results

* `AdicComplex.exists_triangle_constantUnit`: the triangle on `X`.
* `AdicComplex.triangle_directMap`: its direct image.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U V W : Scheme.{u}} {a : W ⟶ U} {b : W ⟶ V} {i : U ⟶ X}
  {j : V ⟶ X} [IsOpenImmersion j]

/-- On an open subscheme the unit of the constant sheaf is invertible. -/
theorem isIso_map_constantUnit : IsIso ((pullback ℓ j).map (constantUnit ℓ j)) := by
  rw [constantUnit, Adjunction.homEquiv_unit, Functor.map_comp]
  infer_instance

variable [QuasiCompact j]

/-- On the open subscheme `V` the restriction from `U` to the intersection of `U` and `V` is
invertible. -/
theorem isIso_map_directMap (sq : IsPullback a b i j) {k : W ⟶ X} (h : a ≫ i = k) :
    IsIso ((pullback ℓ j).map (directMap (ℓ := ℓ) a h)) := by
  have : IsOpenImmersion a := MorphismProperty.of_isPullback sq.flip ‹_›
  have h₁ := isIso_baseChange_of_isOpenImmersion sq (constant ℓ U)
  have h₂ := isIso_baseChange_of_isOpenImmersion sq ((pushforward ℓ a).obj (constant ℓ W))
  have h₃ := isIso_map_constantUnit (ℓ := ℓ) (j := a)
  have h₄ : (pullback ℓ j).map ((pushforward ℓ i).map (constantUnit ℓ a)) ≫
      (baseChange sq.w).app ((pushforward ℓ a).obj (constant ℓ W)) =
        (baseChange sq.w).app (constant ℓ U) ≫ (pushforward ℓ b).map
          ((pullback ℓ a).map (constantUnit ℓ a)) := (baseChange sq.w).naturality (constantUnit ℓ a)
  have h₅ : IsIso ((pullback ℓ j).map ((pushforward ℓ i).map (constantUnit ℓ a))) := by
    rw [← isIso_comp_right_iff _ ((baseChange sq.w).app ((pushforward ℓ a).obj (constant ℓ W))), h₄]
    infer_instance
  rw [directMap, Functor.map_comp]
  infer_instance

/-- **The Mayer-Vietoris triangle** of the constant sheaf. -/
theorem exists_triangle_constantUnit [IsOpenImmersion i] [QuasiCompact i] (sq : IsPullback a b i j)
    (hX : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) {k : W ⟶ X} (ha : a ≫ i = k) (hb : b ≫ j = k) :
    ∃ δ, Triangle.mk (biprod.lift (constantUnit ℓ i) (constantUnit ℓ j))
      (biprod.desc (directMap a ha) (-directMap b hb)) δ ∈ distTriang (AdicComplex ℓ X) := by
  refine exists_triangle_of_square (P₁ := pullback ℓ i) (P₂ := pullback ℓ j)
    (fun f h₁ h₂ ↦ isIso_of_forall_exists f fun x ↦ ?_) ?_ isIso_map_constantUnit
    (isIso_map_directMap sq.flip hb) isIso_map_constantUnit (isIso_map_directMap sq ha)
  · obtain hx | hx := hX x
    exacts [⟨U, i, inferInstance, hx, h₁⟩, ⟨V, j, inferInstance, hx, h₂⟩]
  · rw [constantUnit_directMap, constantUnit_directMap]

section DirectMap

variable {B : Scheme.{u}} {j : V ⟶ X} {k : W ⟶ X}

/-- The direct image of a restriction is a restriction. -/
theorem map_directMap_comp (ha : a ≫ i = k) {q : X ⟶ B} {qi : U ⟶ B} {qk : W ⟶ B} (wi : i ≫ q = qi)
    (wk : k ≫ q = qk) (wa : a ≫ qi = qk) :
    (pushforward ℓ q).map (directMap a ha) ≫ (pushforwardComp' wk).hom.app (constant ℓ W) =
      (pushforwardComp' wi).hom.app (constant ℓ U) ≫ directMap a wa := by
  have h₁ := pushforwardComp'_assoc ha wi wk wa (constant ℓ W)
  have h₂ := (pushforwardComp' (ℓ := ℓ) wi).hom.naturality (constantUnit ℓ a)
  simp only [Functor.comp_map] at h₂
  rw [directMap, Functor.map_comp, Category.assoc, h₁, directMap, reassoc_of% h₂]

/-- The direct image of the Mayer-Vietoris triangle. -/
theorem triangle_directMap {ha : a ≫ i = k} {hb : b ≫ j = k}
    {δ : ShiftedHom (direct ℓ k) (constant ℓ X) (1 : ℤ)}
    (hδ : Triangle.mk (biprod.lift (constantUnit ℓ i) (constantUnit ℓ j))
      (biprod.desc (directMap a ha) (-directMap b hb)) δ ∈ distTriang (AdicComplex ℓ X))
    {q : X ⟶ B} {qi : U ⟶ B} {qj : V ⟶ B} {qk : W ⟶ B} (wi : i ≫ q = qi) (wj : j ≫ q = qj)
    (wk : k ≫ q = qk) (wa : a ≫ qi = qk) (wb : b ≫ qj = qk) :
    Triangle.mk (biprod.lift (directMap (ℓ := ℓ) i wi) (directMap j wj))
      (biprod.desc (directMap a wa) (-directMap b wb))
      ((pushforwardComp' wk).inv.app _ ≫ δ.map (pushforward ℓ q)) ∈ distTriang (AdicComplex ℓ B) :=
  map_triangle_of_square hδ ((pushforwardComp' wi).app _) ((pushforwardComp' wj).app _)
    ((pushforwardComp' wk).app _) (map_directMap_comp ha wi wk wa) (map_directMap_comp hb wj wk wb)

end DirectMap

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
