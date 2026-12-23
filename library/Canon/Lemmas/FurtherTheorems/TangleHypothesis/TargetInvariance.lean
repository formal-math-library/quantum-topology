import Canon.Lemmas.Checks.FunctorSpace.TargetLifts
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Homotopy invariance of coherent transformations in their target

Composition of homotopy coherent natural transformations with a levelwise weak homotopy equivalence
of diagrams of Kan complexes is a weak homotopy equivalence.  Such a map is a section of a levelwise
trivial fibration followed by another one, as in the lemma of K. S. Brown.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_postcomp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen

namespace FurtherTheorems.TangleHypothesis

variable {D : Type} [SmallCategory D] {G G' : D ⥤ SSet.{u}}

/-- A levelwise weak homotopy equivalence of diagrams of Kan complexes is a section of a levelwise
trivial fibration followed by a levelwise trivial fibration. -/
theorem exists_trivialFibrations (β : G ⟶ G') (hβ : ∀ d, IsWeakEquivalence (β.app d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hG' : ∀ d, SSet.KanComplex (G'.obj d)) :
    ∃ (M : D ⥤ SSet.{u}) (i : G ⟶ M) (r : M ⟶ G) (q : M ⟶ G'), i ≫ r = 𝟙 G ∧ i ≫ q = β ∧
      (∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (r.app d)) ∧
      ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (q.app d) := by
  let data := MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp
  let A : D ⥤ Arrow SSet.{u} :=
    { obj := fun d => Arrow.mk (lift (𝟙 (G.obj d)) (β.app d))
      map := fun f => Arrow.homMk (G.map f) (G.map f ⊗ₘ G'.map f) (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp) }
  let i : G ⟶ A ⋙ data.Z :=
    { app := fun d => data.i.app (A.obj d)
      naturality := fun _ _ f => data.i.naturality (A.map f) }
  let p (d : D) : data.Z.obj (A.obj d) ⟶ G.obj d ⊗ G'.obj d := data.p.app (A.obj d)
  have hpn : ∀ {d d' : D} (f : d ⟶ d'),
      data.Z.map (A.map f) ≫ p d' = p d ≫ (G.map f ⊗ₘ G'.map f) := fun f =>
    data.p.naturality (A.map f)
  let r : A ⋙ data.Z ⟶ G :=
    { app := fun d => p d ≫ fst _ _
      naturality := fun _ _ f => by
        rw [Functor.comp_map, ← Category.assoc, hpn, Category.assoc, tensorHom_fst,
          Category.assoc] }
  let q : A ⋙ data.Z ⟶ G' :=
    { app := fun d => p d ≫ snd _ _
      naturality := fun _ _ f => by
        rw [Functor.comp_map, ← Category.assoc, hpn, Category.assoc, tensorHom_snd,
          Category.assoc] }
  have hir : ∀ d, i.app d ≫ r.app d = 𝟙 _ := fun d =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (data.fac_app (f := A.obj d))).trans
      (lift_fst _ _))
  have hiq : ∀ d, i.app d ≫ q.app d = β.app d := fun d =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (data.fac_app (f := A.obj d))).trans
      (lift_snd _ _))
  have hi : ∀ d, IsWeakEquivalence (i.app d) := fun d => .of_anodyneExtensions (data.hi (A.obj d))
  have hp : ∀ d, Fibration (p d) := fun d => (fibration_iff _).2 (data.hp (A.obj d))
  refine ⟨_, i, r, q, NatTrans.ext (funext hir), NatTrans.ext (funext hiq), fun d => ?_,
    fun d => ?_⟩
  · have := hp d
    have := hG' d
    have := fibration_fst (G.obj d) (G'.obj d)
    have : Fibration (r.app d) := inferInstanceAs (Fibration (p d ≫ fst _ _))
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ((hi d).of_comp_left (by
      rw [hir]
      exact isWeakEquivalence_id _))
  · have := hp d
    have := hG d
    have := fibration_snd (G.obj d) (G'.obj d)
    have : Fibration (q.app d) := inferInstanceAs (Fibration (p d ≫ snd _ _))
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ((hi d).of_comp_left (by
      rw [hiq]
      exact hβ d))

/-- **Invariance in the target**: composition of coherent transformations with a levelwise weak
homotopy equivalence of diagrams of Kan complexes is a weak homotopy equivalence. -/
theorem isWeakEquivalence_postcomp (F : D ⥤ SSet.{u}) (β : G ⟶ G')
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) : IsWeakEquivalence (coherentNat.postcomp F β) := by
  obtain ⟨M, i, r, q, hir, rfl, hr, hq⟩ := exists_trivialFibrations β hβ hG hG'
  have h : ∀ {X : D ⥤ SSet.{u}} (p : M ⟶ X), (∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (p.app d)) → IsWeakEquivalence (coherentNat.postcomp F p) := fun p hp =>
    isWeakEquivalence_of_rlp_monomorphisms (Checks.FunctorSpace.rlp_monomorphisms_postcomp F hp)
  rw [coherentNat.postcomp_comp]
  refine IsWeakEquivalence.comp ((h r hr).of_comp_right ?_) (h q hq)
  rw [← coherentNat.postcomp_comp, hir, coherentNat.postcomp_id]
  exact isWeakEquivalence_id _

end FurtherTheorems.TangleHypothesis
