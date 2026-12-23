/-
The homology of the complement of a lifted subset in the double of a space with a collar.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Splitting
import Canon.Lemmas.Covering.SymmetricSplittingHomology

/-!
# The homology of the complement of a lifted subset in the double with a collar

Let `X` be a space and `Y`, `D` subsets of `X`; in the application `X` is a compact `4`-manifold
with the homology of a point, `Y` is its boundary and `D` is a slice disc.  The double of `X`
along `Y` with a collar contains the lift of `D`: two copies of `D` joined by a cylinder on
`D ∩ Y`.  The complement of the lift is split symmetrically along the complement of `D` in `Y`,
and each of the two pieces deforms onto the complement of `D` in `X`.

Suppose that the complements of `D` in `X` and in `Y` are path connected, that their first
integral homology groups are infinite cyclic, and that the complement in `Y` carries the first
homology of the complement in `X`.  The Mayer–Vietoris sequence of the splitting then gives, for
the complement of the lift of `D`:

* its first integral homology is infinite cyclic
  (`TopManifold.CollarDouble.nonempty_homology_compl_lift_addEquiv_int`), and is carried by the
  complement of `D` in the equator and by the upper piece
  (`TopManifold.CollarDouble.bijective_homology_equatorCompl`,
  `TopManifold.CollarDouble.bijective_homology_upperPiece`);
* its rational homology vanishes above degree one when the integral homology of the complement
  of `D` in `X` and the rational homology of the complement of `D` in `Y` do
  (`TopManifold.CollarDouble.subsingleton_homology_rat_compl_lift`);
* a subset of the complement of the lift that contains, in the top copy of `X`, a subset of `X`
  carrying the first homology of the complement of `D`, carries the first homology of the
  complement of the lift (`TopManifold.CollarDouble.surjective_homology_of_top_mem`).
-/

open Set CategoryTheory AlgebraicTopology SingularHomology

namespace TopManifold

namespace CollarDouble

variable {X : Type} [TopologicalSpace X] (Y D : Set X)

/-- The inclusion of the complement of `D` in `Y` into the complement of `D` in `X`. -/
def complInclusion : C(↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ, ↥Dᶜ) :=
  ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The first integral homology of the upper piece is infinite cyclic when that of the
complement of `D` in `X` is. -/
theorem nonempty_homology_upperPiece_addEquiv_int
    (hD : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Dᶜ) ≃+ ℤ)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(upperPiece Y D)) ≃+ ℤ) := by
  obtain ⟨e⟩ := hD
  exact ⟨(singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
    (upperPieceHomotopyEquiv Y D)).toAddEquiv.trans e⟩

/-- The complement of `D` in the equator carries the first homology of the upper piece when the
complement of `D` in `Y` carries that of the complement of `D` in `X`. -/
theorem surjective_homology_inclUpper [PathConnectedSpace ↥(lift Y D)ᶜ]
    (y₀ : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complInclusion Y D))).hom) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (symmetricSplitting Y D y₀).inclUpper)).hom := by
  intro u
  obtain ⟨c, hc⟩ := hsurj ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (upperPieceHomotopyEquiv Y D).toFun)).hom u)
  refine ⟨c, (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
    (upperPieceHomotopyEquiv Y D)).injective ?_⟩
  have e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (complInclusion Y D)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (symmetricSplitting Y D y₀).inclUpper) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (upperPieceHomotopyEquiv Y D).toFun) := by
    rw [← Functor.map_comp]
    rfl
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hc

section Homology

variable [PathConnectedSpace ↥Dᶜ] [PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ]
  (hD : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥Dᶜ) ≃+ ℤ))
  (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ))
  (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complInclusion Y D))).hom)

include hD hC hsurj

/-- **The first homology of the complement of the lift is infinite cyclic.**  Suppose that the
complements of `D` in `X` and in `Y` are path connected with infinite cyclic first integral
homology, and that the second carries the first homology of the first.  Then the first integral
homology of the complement of the lift of `D` in the double is infinite cyclic. -/
theorem nonempty_homology_compl_lift_addEquiv_int :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(lift Y D)ᶜ) ≃+ ℤ) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  have := pathConnectedSpace_compl_lift Y D y₀
  exact (symmetricSplitting Y D y₀).nonempty_homology_addEquiv_int hC
    (nonempty_homology_upperPiece_addEquiv_int Y D hD) (surjective_homology_inclUpper Y D y₀ hsurj)

/-- **The equator carries the first homology of the complement of the lift**: the inclusion of
the complement of `D` in `Y`, at height zero, induces a bijection on first integral homology. -/
theorem bijective_homology_equatorCompl :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (⟨equatorCompl Y D, continuous_equatorCompl Y D⟩ :
        C(↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ, ↥(lift Y D)ᶜ)))).hom := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  have := pathConnectedSpace_compl_lift Y D y₀
  exact (symmetricSplitting Y D y₀).bijective_homology_incl hC
    (nonempty_homology_upperPiece_addEquiv_int Y D hD) (surjective_homology_inclUpper Y D y₀ hsurj)

/-- **The upper piece carries the first homology of the complement of the lift**: the inclusion
of the upper piece induces a bijection on first integral homology. -/
theorem bijective_homology_upperPiece :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(upperPiece Y D), ↥(lift Y D)ᶜ)))).hom := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  have := pathConnectedSpace_compl_lift Y D y₀
  exact (symmetricSplitting Y D y₀).bijective_homology_upper hC
    (nonempty_homology_upperPiece_addEquiv_int Y D hD) (surjective_homology_inclUpper Y D y₀ hsurj)

/-- **The rational homology of the complement of the lift vanishes above degree one** when the
integral homology of the complement of `D` in `X` and the rational homology of the complement of
`D` in `Y` vanish above degree one. -/
theorem subsingleton_homology_rat_compl_lift
    (hD₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Dᶜ)))
    (hC₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)))
    (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of ↥(lift Y D)ᶜ)) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  have := pathConnectedSpace_compl_lift Y D y₀
  refine (symmetricSplitting Y D y₀).subsingleton_homology_rat hC
    (nonempty_homology_upperPiece_addEquiv_int Y D hD)
    (surjective_homology_inclUpper Y D y₀ hsurj) (fun j hj => ?_) hC₂ k hk
  have := hD₂ j hj
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) j
    (upperPieceHomotopyEquiv Y D)).toEquiv.subsingleton

/-- **Tubes in the upper copy.**  Let `V` be a subset of the complement of `D` in `X` that
carries the first integral homology of this complement.  Then every subset `W` of the complement
of the lift of `D` that contains the copy of `V` at the top of the double carries the first
integral homology of the complement of the lift. -/
theorem surjective_homology_of_top_mem {V : Set X} (hV : V ⊆ Dᶜ)
    (hVs : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (subspaceInclusion hV)).hom)
    {W : Set ↥(collarDouble Y)} (hW : W ⊆ (lift Y D)ᶜ) (htop : ∀ x ∈ V, top Y x ∈ W) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (subspaceInclusion hW)).hom := by
  intro u
  obtain ⟨u', rfl⟩ := (bijective_homology_upperPiece Y D hD hC hsurj).2 u
  obtain ⟨d, rfl⟩ := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
    (upperPieceHomotopyEquiv Y D).symm).surjective u'
  obtain ⟨v, rfl⟩ := hVs d
  let j : C(↥V, ↥W) := ⟨fun x => ⟨top Y x.1, htop x.1 x.2⟩,
    ((continuous_top Y).comp continuous_subtype_val).subtype_mk _⟩
  have e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom j) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (subspaceInclusion hW) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (subspaceInclusion hV) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (upperPieceHomotopyEquiv Y D).invFun) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(upperPiece Y D), ↥(lift Y D)ᶜ))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom j)).hom v, ?_⟩
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ v) e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

end Homology

end CollarDouble

end TopManifold
