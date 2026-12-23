/-
Classes of degree one more than the lowest.
-/
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamily

/-!
# Classes one degree above the lowest

Let `X` be in degrees at least zero. A map from a module `L` to `X⟦1⟧` comes from the lowest
cohomology as soon as every map from `L` to the cohomology of `X` in degree one is zero. For a
family restricted to a fibre this holds when `L` has no quotient on the fibre.

## Main results

* `LanglandsSatake.surjective_comp_shift_of_lowest`
-/

universe u v t

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]

/-- A map from a module to an object in degrees at least zero is zero when every map of the module
to the cohomology in degree zero is. -/
theorem eq_zero_of_forall_homology {L : A} {Y : DerivedCategory A} [Y.IsGE 0]
    (h : ∀ g : L ⟶ (homologyFunctor A 0).obj Y, g = 0)
    (f : (singleFunctor A 0).obj L ⟶ Y) : f = 0 := by
  obtain ⟨φ, hφ⟩ := exists_single_homology_hom Y
  obtain ⟨Q, π, δ, hT⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ π δ
  have : T.obj₁.IsGE 0 :=
    inferInstanceAs (((singleFunctor A 0).obj ((homologyFunctor A 0).obj Y)).IsGE 0)
  have : T.obj₁.IsLE 0 :=
    inferInstanceAs (((singleFunctor A 0).obj ((homologyFunctor A 0).obj Y)).IsLE 0)
  have : T.obj₂.IsGE 0 := ‹Y.IsGE 0›
  have hQ : Q.IsGE (0 + 1) := (isGE_cone_of_isIso_homology (T := T) hT 0 hφ).1
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ T hT f
    (TStructure.t.zero (f ≫ π) 0 (0 + 1) (by omega))
  obtain ⟨g, hg⟩ := (singleFunctor A 0).map_surjective x
  rw [hx, ← hg, h g, Functor.map_zero]
  exact zero_comp

/-- **Lifting to the lowest cohomology.** For `u : N ⟶ X` from the lowest cohomology, every map
`L ⟶ X⟦1⟧` comes from `N⟦1⟧` when `L` has no map to the cohomology of `X` in degree one. -/
theorem surjective_comp_shift_of_lowest {L N : A} {X : DerivedCategory A} [X.IsGE 0]
    (u : (singleFunctor A 0).obj N ⟶ X) (hu : IsIso ((homologyFunctor A 0).map u))
    (hL : ∀ g : L ⟶ (homologyFunctor A 1).obj X, g = 0) :
    Function.Surjective fun y : (singleFunctor A 0).obj L ⟶ ((singleFunctor A 0).obj N)⟦(1 : ℤ)⟧ =>
      y ≫ u⟦(1 : ℤ)⟧' := by
  intro φ
  obtain ⟨Q, π, δ, hT⟩ := distinguished_cocone_triangle u
  let T := Triangle.mk u π δ
  have : T.obj₁.IsGE 0 := inferInstanceAs (((singleFunctor A 0).obj N).IsGE 0)
  have : T.obj₁.IsLE 0 := inferInstanceAs (((singleFunctor A 0).obj N).IsLE 0)
  have : T.obj₂.IsGE 0 := ‹X.IsGE 0›
  obtain ⟨hQ, hiso⟩ := isGE_cone_of_isIso_homology (T := T) hT 0 hu
  obtain ⟨e⟩ := hiso 1 (by omega)
  have : TStructure.t.IsGE Q (0 + 1) := hQ
  have : (Q⟦(1 : ℤ)⟧).IsGE 0 := TStructure.t.isGE_shift Q (0 + 1) 1 0 (by omega)
  let s : (homologyFunctor A 0).obj (Q⟦(1 : ℤ)⟧) ≅ (homologyFunctor A 1).obj X :=
    ((homologyFunctor A 0).shiftIso (1 : ℤ) 0 1 (by omega)).app Q ≪≫ e.symm
  have hz : φ ≫ π⟦(1 : ℤ)⟧' = 0 := eq_zero_of_forall_homology
    (fun g => (cancel_mono s.hom).1 ((hL _).trans zero_comp.symm)) _
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _
    (rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))) φ (by
      change φ ≫ (-π⟦(1 : ℤ)⟧' ) = 0
      rw [Preadditive.comp_neg, hz, neg_zero])
  change _ ⟶ ((singleFunctor A 0).obj N)⟦(1 : ℤ)⟧ at y
  change φ = y ≫ (-u⟦(1 : ℤ)⟧' ) at hy
  exact ⟨-y, by rw [hy]; simp⟩

end LanglandsSatake

end
