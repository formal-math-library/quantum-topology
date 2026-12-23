/-
Continuous families of morphisms between the members of two families assemble into a
continuous family of morphisms between the families.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# The sum of continuous families of morphisms

Continuous families of morphisms between the one-member families of the members of two
families with `m` members assemble into a continuous family of morphisms between the two
families that sends the member of index `i` into the member of index `i`
(`OperadicNerve.Fam.exists_sHom_of_members`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- The space of morphisms from `M` to `N` embeds in the space of what a morphism from the
one-member family of `M` to the one-member family of `N` does with `M`. -/
theorem isEmbedding_inr_sigmaMk (M N : C) :
    Topology.IsEmbedding fun f : M ⟶ N =>
      (Sum.inr ⟨0, f⟩ : Component (singleObj U hC M) (singleObj U hC N) 0) :=
  Topology.IsEmbedding.inr.comp
    (Topology.IsEmbedding.sigmaMk (σ := fun _ : Fin 1 => (M ⟶ N)) (i := 0))

/-- Continuous families, parametrised by a simplex, of morphisms between the one-member
families of the members of two families, all with the identity as index map, are induced by
one continuous family of morphisms between the two families: on the member of index `i` its
morphisms are those of the family of index `i`. -/
theorem exists_continuousMap_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (X Y : Fin m → C) (w : ∀ i, (sHom (singleObj U hC (X i)) (singleObj U hC (Y i))).obj d)
    (hw : ∀ i t j, Hom.index (simplexMap (w i) t) j = some j) :
    ∃ F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), ofFn U hC X ⟶ ofFn U hC Y),
      (∀ t i, Hom.index (F t) i = some i) ∧
      ∀ i t, memberIncl (ofFn U hC X) i ≫ F t ≫ memberHom (ofFn U hC Y) i =
        simplexMap (w i) t := by
  choose φ hφ using fun (i : Fin m) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) =>
    Hom.exists_of_index_eq_some (simplexMap (w i) t) (hw i t 0)
  -- the components depend continuously on the parameter
  have hcont : ∀ i, Continuous fun t => φ i t := by
    intro i
    refine (isEmbedding_inr_sigmaMk (U := U) (hC := hC) (X i) (Y i)).continuous_iff.2 ?_
    have h1 : Continuous fun t : stdSimplex ℝ (Fin (d.unop.len + 1)) =>
        (simplexMap (w i) t).1 0 :=
      (continuous_apply (0 : Fin 1)).comp
        (continuous_subtype_val.comp (simplexMap (w i)).continuous)
    have h2 : ((fun f : X i ⟶ Y i => (Sum.inr ⟨0, f⟩ :
        Component (singleObj U hC (X i)) (singleObj U hC (Y i)) 0)) ∘ fun t => φ i t) =
        fun t => (simplexMap (w i) t).1 0 :=
      funext fun t => (hφ i t).symm
    rw [h2]
    exact h1
  have hinj : ∀ t i, Function.Injective (U.map (φ i t)) := fun t i =>
    (simplexMap (w i) t).2.1 0 0 (φ i t) (hφ i t)
  have hdisj : ∀ (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (i i' : Fin m), i < i' →
      ∀ (x : U.obj (X i)) (x' : U.obj (X i')),
        (⟨id i, U.map (φ i t) x⟩ : Σ j, U.obj (Y j)) ≠ ⟨id i', U.map (φ i' t) x'⟩ :=
    fun t i i' h x x' => sigma_mk_ne_of_fst (ne_of_lt h) _ _
  -- the assembled family of morphisms
  let F : stdSimplex ℝ (Fin (d.unop.len + 1)) → (ofFn U hC X ⟶ ofFn U hC Y) := fun t =>
    Hom.ofIndexed (X := ofFn U hC X) (Y := ofFn U hC Y) id (fun i => φ i t) (hinj t) (hdisj t)
  have hF : Continuous F :=
    Hom.continuous_ofIndexed (X := ofFn U hC X) (Y := ofFn U hC Y) id (fun t i => φ i t) hinj
      hdisj hcont
  refine ⟨⟨F, hF⟩, fun t i => rfl, fun i t => ?_⟩
  refine Subtype.ext (funext fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [comp_apply, memberIncl_apply]
  refine (compComponent_inr_id (X := ofFn U hC X) _ i).trans ?_
  rw [comp_apply]
  refine (compComponent_inr_of_eq_inr (X := ofFn U hC X) (Y := ofFn U hC Y) (i := i) (j := i)
    (φ i t) (memberHom_apply_self (ofFn U hC Y) i)).trans ?_
  rw [Category.comp_id]
  exact (hφ i t).symm

/-- Let `X` and `Y` be two families of `m` objects.  Simplices `w i` of the mapping objects
from the one-member family of `X i` to the one-member family of `Y i`, all of whose morphisms
have the identity as index map, are induced by a simplex of the mapping object from the family
`X` to the family `Y` all of whose morphisms have the identity as index map. -/
theorem exists_sHom_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ} (X Y : Fin m → C)
    (w : ∀ i, (sHom (singleObj U hC (X i)) (singleObj U hC (Y i))).obj d)
    (hw : ∀ i t j, Hom.index (simplexMap (w i) t) j = some j) :
    ∃ W : (sHom (ofFn U hC X) (ofFn U hC Y)).obj d,
      (∀ t i, Hom.index (simplexMap W t) i = some i) ∧
      ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn U hC X) i) d)
          (CoherentNerve.sComp W
            (CoherentNerve.constSimplex (memberHom (ofFn U hC Y) i) d)) = w i :=
  let ⟨F, hF₁, hF₂⟩ := exists_continuousMap_of_members X Y w hw
  ⟨(TopCat.toSSetObjEquiv (TopCat.of (ofFn U hC X ⟶ ofFn U hC Y)) d).symm F,
    fun t i => by rw [simplexMap_toSSetObjEquiv_symm]; exact hF₁ t i,
    fun i => simplexMap_injective (ContinuousMap.ext fun t => by
      rw [simplexMap_sComp, simplexMap_sComp, simplexMap_constSimplex, simplexMap_constSimplex,
        simplexMap_toSSetObjEquiv_symm]
      exact hF₂ i t)⟩

end Fam

end OperadicNerve

end InfinityCat
