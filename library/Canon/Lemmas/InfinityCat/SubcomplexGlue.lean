import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Gluing and extending maps out of simplicial subsets

* `InfinityCat.exists_glue`: maps on two simplicial subsets that agree on their intersection
  glue to every simplicial subset contained in their union.
* `InfinityCat.exists_inner_extension`: maps into a quasicategory extend along inner anodyne
  inclusions.
* `InfinityCat.mapOfPair`: the map `Δ[a] ⊗ Δ[b] ⟶ Δ[c]` of a monotone map of vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

namespace InfinityCat

variable {X W : SSet.{u}}

/-- Maps on two simplicial subsets that agree on the intersection glue. -/
theorem exists_glue (A B T : X.Subcomplex) (hT : T ≤ A ⊔ B) (f : (A : SSet.{u}) ⟶ W)
    (g : (B : SSet.{u}) ⟶ W)
    (h : ∀ d x (hA : x ∈ A.obj d) (hB : x ∈ B.obj d), f.app d ⟨x, hA⟩ = g.app d ⟨x, hB⟩) :
    ∃ F : (T : SSet.{u}) ⟶ W,
      (∀ d x (hx : x ∈ T.obj d) (hA : x ∈ A.obj d), F.app d ⟨x, hx⟩ = f.app d ⟨x, hA⟩) ∧
      ∀ d x (hx : x ∈ T.obj d) (hB : x ∈ B.obj d), F.app d ⟨x, hx⟩ = g.app d ⟨x, hB⟩ := by
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have hw : Subcomplex.homOfLE sq.le₁₂ ≫ f = Subcomplex.homOfLE sq.le₁₃ ≫ g := by
    ext d x
    exact h d x.1 x.2.1 x.2.2
  exact ⟨Subcomplex.homOfLE hT ≫ sq.isPushout.desc f g hw,
    fun d x _ hA ↦ congrArg (fun φ ↦ φ.app d ⟨x, hA⟩) (sq.isPushout.inl_desc f g hw),
    fun d x _ hB ↦ congrArg (fun φ ↦ φ.app d ⟨x, hB⟩) (sq.isPushout.inr_desc f g hw)⟩

/-- A map into a quasicategory extends along an inner anodyne inclusion. -/
theorem exists_inner_extension [Quasicategory W] {A : X.Subcomplex}
    (hA : innerAnodyneExtensions A.ι) (f : (A : SSet.{u}) ⟶ W) :
    ∃ F : X ⟶ W, A.ι ≫ F = f := by
  have := hA _ (mem_innerFibrations (terminal.from W))
  have sq : CommSq f A.ι (terminal.from W) (terminal.from X) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The map `Δ[a] ⊗ Δ[b] ⟶ Δ[c]` which applies a monotone map to the vertices of a simplex. -/
def mapOfPair {a b c : ℕ} (f : Fin (a + 1) × Fin (b + 1) →o Fin (c + 1)) :
    (Δ[a] ⊗ Δ[b] : SSet.{u}) ⟶ Δ[c] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (f.comp ((stdSimplex.objEquiv x.1).toOrderHom.prod (stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

end InfinityCat
