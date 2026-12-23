import Canon.Bridge.Proofs.FactorizationHomology.Finality.PartFibration
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SingularCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic

/-!
# Slices of the coherent nerve of manifolds of the class

Composition with a topological embedding is an embedding of spaces of embeddings, whose image
consists of the embeddings that land in its image.  Hence, in the slice over a manifold, landing
in the image of an embedding is the same as factoring through it.

## Main definitions

* `FurtherTheory.GluedHomology.Mfld.Objs`, `FurtherTheory.GluedHomology.Mfld.nerveVertex`,
  `FurtherTheory.GluedHomology.Mfld.IsNerveDiskVertex`
* `FurtherTheory.GluedHomology.Mfld.embeddingArrow`, `FurtherTheory.GluedHomology.Mfld.rangePart`

## Main results

* `FurtherTheory.GluedHomology.Mfld.rangePart_eq_factorPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory Topology
open InfinityCat.OperadicNerve (Objects)
open SSet.coneSlice (Arrow point factorPart)

universe u

noncomputable section

namespace FurtherTheory.GluedHomology

namespace Mfld

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- A family of embeddings is continuous once its composite with an embedding is. -/
theorem continuous_of_continuous_comp {D N M : Mfld P} (g : N ⟶ M) {T : Type*}
    [TopologicalSpace T] (x : T → (D ⟶ N)) (h : Continuous fun t => x t ≫ g) : Continuous x :=
  continuous_iff.2 <| ((ContinuousMap.isInducing_postcomp g.1 g.2.isInducing).continuous_iff).2
    (continuous_iff.1 h)

variable (P) in
/-- The simplicial category of manifolds of a class and spaces of embeddings. -/
abbrev Objs : Type (u + 1) :=
  Objects (C := Mfld P) Mfld.continuous_comp

/-- A manifold as an object of the simplicial category of manifolds. -/
def toObjs (M : Mfld P) : Objs P := M

/-- A manifold as a vertex of the coherent nerve. -/
def nerveVertex (M : Mfld P) : (SimplicialNerve (Objs P)) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Objs P)).app _ (nerveEquiv.symm (toObjs M))

/-- The manifold at a vertex of the coherent nerve. -/
abbrev manifoldAt (z : (SimplicialNerve (Objs P)) _⦋0⦌) : Mfld P :=
  point (C := Objs P) z

/-- The vertices at disjoint unions of finitely many copies of `ℝ^n`. -/
def IsNerveDiskVertex (z : (SimplicialNerve (Objs P)) _⦋0⦌) : Prop :=
  IsDiskUnion (manifoldAt z)

/-- An embedding as an arrow that cancels. -/
def embeddingArrow {N M : Mfld P} (g : N ⟶ M) : Arrow (toObjs M) where
  obj := toObjs N
  hom := g
  injective X L f f' h := by
    refine Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    have h' := congrArg (fun z => Objects.simplexMap z t) h
    simp only [Objects.simplexMap_sComp] at h'
    exact Subtype.ext ((ContinuousMap.cancel_left g.2.injective).1 (congrArg Subtype.val h'))

/-- The simplices of maps landing in a set. -/
def rangePart {M : Mfld P} (U : Set M) (A : Objs P) :
    (sHom A (toObjs M)).Subcomplex :=
  TopCat.singPart (TopCat.of (A ⟶ toObjs M)) {f | Set.range f.1 ⊆ U}

/-- The maps landing in a set land in every larger one. -/
theorem rangePart_mono {M : Mfld P} {U V : Set M} (h : U ⊆ V) (A : Objs P) :
    rangePart U A ≤ rangePart V A :=
  TopCat.singPart_mono fun _ hf => Set.Subset.trans hf h

/-- Landing in the image of an embedding is factoring through it. -/
theorem rangePart_eq_factorPart {N M : Mfld P} (g : N ⟶ M) {U : Set M}
    (hg : Set.range g.1 = U) :
    rangePart U = factorPart (embeddingArrow g) := by
  subst hg
  suffices key : ∀ A : Mfld P, rangePart (Set.range g.1) (toObjs A) =
      factorPart (embeddingArrow g) (toObjs A) from funext key
  intro A
  refine Subfunctor.ext (funext fun L => Set.ext fun f => ⟨fun hf => ?_, ?_⟩)
  · let F : C(stdSimplex ℝ (Fin (L.unop.len + 1)), A ⟶ M) := Objects.simplexMap f
    choose j hj using fun t => exists_comp_eq_of_range_subset g (F t) (hf t)
    have hc : Continuous j := continuous_of_continuous_comp g j <| by
      simp only [hj]
      exact F.continuous
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (toObjs A ⟶ toObjs N)) L).symm ⟨j, hc⟩,
      Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
    refine (Objects.simplexMap_sComp _ _ t).trans ?_
    rw [Objects.simplexMap_constSimplex]
    refine Eq.trans ?_ (hj t)
    exact congrArg (· ≫ g) (congrArg (fun z : C(_, _) => z t)
      ((TopCat.toSSetObjEquiv (TopCat.of (toObjs A ⟶ toObjs N)) L).apply_symm_apply ⟨j, hc⟩))
  · rintro ⟨f', rfl⟩ t
    refine Set.mem_of_eq_of_mem ((Objects.simplexMap_sComp _ _ t).trans
      (congrArg (Objects.simplexMap f' t ≫ ·) (Objects.simplexMap_constSimplex _ L t))) ?_
    exact Set.range_comp_subset_range _ g.1

end Mfld

end FurtherTheory.GluedHomology
