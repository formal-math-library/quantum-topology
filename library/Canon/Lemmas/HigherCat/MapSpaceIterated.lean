import Canon.HigherCat.SegalSpace

/-!
# The space of arrows as an iterated homotopy fibre product

A path in a product is a pair of paths. So the homotopy fibre of `X_1 ⟶ X_0 × X_0` over `(x, y)`,
the space of arrows from `x` to `y` in a simplicial space `X`, is the iterated homotopy fibre
product `{x} ×^h_{X_0} X_1 ×^h_{X_0} {y}`.

## Main results

* `HigherCat.nonempty_mapSpace_iso_hoPullback`

See more: Calaque–Scheimbauer, *A note on the (∞, n)-category of cobordisms*, p. 5.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {K X Z Z' : SSet.{u}}

/-- Paths in a product agree when their two components do. -/
theorem pathSpace.prod_hom_ext {p q : K ⟶ pathSpace (Z ⊗ Z')}
    (h : p ≫ (ihom Δ[1]).map (fst Z Z') = q ≫ (ihom Δ[1]).map (fst Z Z'))
    (h' : p ≫ (ihom Δ[1]).map (snd Z Z') = q ≫ (ihom Δ[1]).map (snd Z Z')) : p = q := by
  refine MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_natural_right]
  · rw [← MonoidalClosed.uncurry_natural_right, h', MonoidalClosed.uncurry_natural_right]

/-- Two paths make a path in the product. -/
theorem pathSpace.exists_pair (p : K ⟶ pathSpace Z) (q : K ⟶ pathSpace Z') :
    ∃ r : K ⟶ pathSpace (Z ⊗ Z'),
      r ≫ (ihom Δ[1]).map (fst Z Z') = p ∧ r ≫ (ihom Δ[1]).map (snd Z Z') = q := by
  refine ⟨MonoidalClosed.curry (lift (MonoidalClosed.uncurry p) (MonoidalClosed.uncurry q)), ?_, ?_⟩
  · rw [← MonoidalClosed.curry_natural_right, lift_fst, MonoidalClosed.curry_uncurry]
  · rw [← MonoidalClosed.curry_natural_right, lift_snd, MonoidalClosed.curry_uncurry]

/-- The homotopy fibre of a map into a product, taken in one step or in two. -/
theorem nonempty_hoPullback_lift_iso {Y : SSet.{u}} (f : X ⟶ Z) (g : X ⟶ Z') (a : Y ⟶ Z)
    (b : Y ⟶ Z') (hY : Limits.IsTerminal Y) :
    Nonempty (hoPullback (lift f g) (lift a b) ≅ hoPullback (hoPullback.fst f a ≫ g) b) := by
  let P := hoPullback.path (lift f g) (lift a b)
  let Q := hoPullback.path (hoPullback.fst f a ≫ g) b
  have h₀ := hoPullback.condition₀ (lift f g) (lift a b)
  have h₁ := hoPullback.condition₁ (lift f g) (lift a b)
  have k₀ := hoPullback.condition₀ (hoPullback.fst f a ≫ g) b
  have k₁ := hoPullback.condition₁ (hoPullback.fst f a ≫ g) b
  obtain ⟨r, hr, hr'⟩ := pathSpace.exists_pair
    (hoPullback.fst (hoPullback.fst f a ≫ g) b ≫ hoPullback.path f a) Q
  let s := hoPullback.mk (f := f) (g := a) (hoPullback.fst (lift f g) (lift a b))
    (hoPullback.snd (lift f g) (lift a b)) (P ≫ (ihom Δ[1]).map (fst Z Z'))
    (by simpa [pathSpace.map_ev] using congrArg (· ≫ fst Z Z') h₀)
    (by simpa [pathSpace.map_ev] using congrArg (· ≫ fst Z Z') h₁)
  let φ := hoPullback.mk (f := hoPullback.fst f a ≫ g) (g := b) s
    (hoPullback.snd (lift f g) (lift a b)) (P ≫ (ihom Δ[1]).map (snd Z Z'))
    (by simpa [s, pathSpace.map_ev] using congrArg (· ≫ snd Z Z') h₀)
    (by simpa [pathSpace.map_ev] using congrArg (· ≫ snd Z Z') h₁)
  let ψ := hoPullback.mk (f := lift f g) (g := lift a b)
    (hoPullback.fst (hoPullback.fst f a ≫ g) b ≫ hoPullback.fst f a)
    (hoPullback.snd (hoPullback.fst f a ≫ g) b) r
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, ← pathSpace.map_ev,
          reassoc_of% hr, hoPullback.condition₀]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, ← pathSpace.map_ev,
          reassoc_of% hr', ← k₀])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, lift_fst, ← pathSpace.map_ev, reassoc_of% hr,
          ← hoPullback.condition₁, ← Category.assoc, hY.hom_ext (hoPullback.snd _ b) _]
      · rw [Category.assoc, Category.assoc, lift_snd, ← pathSpace.map_ev, reassoc_of% hr', ← k₁])
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · refine hoPullback.hom_ext ?_ (hY.hom_ext _ _) (pathSpace.prod_hom_ext ?_ ?_)
    · simp [φ, ψ, s]
    · simp [φ, ψ, s, hr, P]
    · simp [φ, ψ, s, hr', P, Q]
  · refine hoPullback.hom_ext (hoPullback.hom_ext ?_ (hY.hom_ext _ _) ?_) (hY.hom_ext _ _) ?_
    · simp [φ, ψ, s]
    · simp [φ, ψ, s, hr, P]
    · simp [φ, ψ, s, hr', P, Q]

/-- **The space of arrows** from `x` to `y` is the iterated homotopy fibre product
`{x} ×^h_{X_0} X_1 ×^h_{X_0} {y}`, formed along the source and the target. -/
theorem nonempty_mapSpace_iso_hoPullback (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    Nonempty (mapSpace X x y ≅
      hoPullback (hoPullback.fst (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (SSet.const x : Δ[0] ⟶ X _⦋0⦌) ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (SSet.const y : Δ[0] ⟶ X _⦋0⦌)) :=
  nonempty_hoPullback_lift_iso _ _ _ _ SSet.stdSimplex.isTerminalObj₀

end HigherCat
