import Canon.HomologyTheories.Proofs.Monoidal.PushTransformation
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.UnionDiscs

/-!
# Pushes of families of open disks

For the push of a family of manifolds along a map of pointed finite sets, the preimages in the
summands of an open disk of a member of the target have that open disk as disjoint union.  So the
pushes of the families of open disks of the source form a natural transformation to those of the
target, which ends at the push of the family.

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Section 3.

## Main definitions and results

* `FurtherTheory.GluedHomology.discsDiagram`
* `FurtherTheory.GluedHomology.exists_pushDiscsTransformation`
-/

universe u

open CategoryTheory Simplicial Opposite Set TopologicalSpace
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

open HomologyTheories FactorizationHomology

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The diagram of the open disks that an ordered set indexes in a manifold, followed by the
manifold, in the topological category of manifolds of the class. -/
abbrev discsDiagram (M : Mfld P) {T : Type (u + 1)} [Preorder T] (φ : T →o DiscOpens M) :
    WithTop T ⥤ Mfld P :=
  φ.monotone.withTop_map.functor ⋙ discsFunctor M

/-- The families of open disks that an ordered set indexes in the members of a family, followed
by the family. -/
abbrev discsFamilyDiagram (X : Fam (Mfld.forget P) Mfld.continuous_comp)
    {T : Type (u + 1)} [Preorder T] (φ : ∀ i, T →o DiscOpens (X.2 i)) :
    WithTop T ⥤ Fam (Mfld.forget P) Mfld.continuous_comp :=
  memberwiseFunctor (fun _ _ f => Mfld.injective_forget_map f)
    fun i => discsDiagram (X.2 i) (φ i)

section Push

variable (X : Fam (Mfld.forget P) Mfld.continuous_comp) {l : ℕ}
  (α : Fin X.1 → Option (Fin l)) (Y : Fin l → Mfld P)
  (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
  (hY : ∀ j, InfinityCat.IsDisjointUnion (Mfld.forget P)
    (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j))

/-- The embedding in a member of the target of the manifold at an element, in the category of
manifolds of the class. -/
abbrev discEmb (M : Mfld P) {T : Type (u + 1)} [Preorder T] (φ : T →o DiscOpens M)
    (a : WithTop T) : (discsDiagram M φ).obj a ⟶ M :=
  discArrow M (WithTop.map φ a)

/-- The embeddings in the manifold commute with the maps of the diagram. -/
theorem map_discsDiagram_comp (M : Mfld P) {T : Type (u + 1)} [Preorder T]
    (φ : T →o DiscOpens M) {a b : WithTop T} (f : a ⟶ b) :
    (discsDiagram M φ).map f ≫ discEmb M φ b = discEmb M φ a :=
  discsFunctor_map_comp_discArrow M (φ.monotone.withTop_map.functor.map f)

include hY in
/-- The image of an open disk of a summand is the preimage of that of the disjoint union. -/
theorem range_discEmb_sourceDiscs {j : Fin l} (i : {i : Fin X.1 // α i = some j})
    (a : WithTop (PushDiscs X α Y)) :
    range (discEmb (X.2 i.1) (sourceDiscs X α Y inc hY i.1) a).1 =
      (inc j i).1 ⁻¹' range (discEmb (Y j) (targetDiscs X α Y j) a).1 := by
  induction a using WithTop.recTopCoe with
  | top =>
    show range (id : X.2 i.1 → X.2 i.1) = (inc j i).1 ⁻¹' range (id : Y j → Y j)
    exact range_id.trans
      ((congrArg (fun S => (inc j i).1 ⁻¹' S) range_id).trans preimage_univ).symm
  | coe t =>
    refine (range_discHom (sourceDiscs X α Y inc hY i.1 t)).trans ?_
    rw [sourceDiscs_of_eq_some X α Y inc hY i.2]
    exact congrArg (fun S => (inc j i).1 ⁻¹' S) (range_discHom (t.target j)).symm

include hY in
/-- The pushes of the families of open disks of the source form a natural transformation to
those of the target, which ends at the push of the family and has coCartesian components. -/
theorem exists_pushDiscsTransformation :
    ∃ η : discsFamilyDiagram X (sourceDiscs X α Y inc hY) ⟶
        discsFamilyDiagram (Fam.ofFn _ Mfld.continuous_comp Y) (targetDiscs X α Y),
      η.app ⊤ = Fam.pushHom X α Y inc hY ∧
      ∀ a, IsCoCartesianEdge (proj (Mfld.forget P) Mfld.continuous_comp)
        (edge (η.app a)) := by
  let cs := fun (a : WithTop (PushDiscs X α Y)) (i : Fin X.1) =>
    discEmb (X.2 i) (sourceDiscs X α Y inc hY i) a
  let ct := fun (a : WithTop (PushDiscs X α Y)) (j : Fin l) =>
    discEmb (Y j) (targetDiscs X α Y j) a
  choose k hk using fun (a : WithTop (PushDiscs X α Y)) (j : Fin l)
      (i : {i : Fin X.1 // α i = some j}) =>
    Mfld.exists_comp_eq_of_range_subset (ct a j) (cs a i.1 ≫ inc j i) (by
      rintro _ ⟨x, rfl⟩
      exact (range_discEmb_sourceDiscs X α Y inc hY i a).le ⟨x, rfl⟩)
  have hk' : ∀ a j i x, (ct a j).1 ((k a j i).1 x) = (inc j i).1 ((cs a i.1).1 x) :=
    fun a j i x => congrArg (fun g => g.1 x) (hk a j i)
  let κ : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}),
      discsDiagram (X.2 i.1) (sourceDiscs X α Y inc hY i.1) ⟶
        discsDiagram (Y j) (targetDiscs X α Y j) := fun j i =>
    { app := fun a => k a j i
      naturality := fun a b f => Mfld.Hom.ext fun x => (ct b j).2.injective (by
        have hs := congrArg (fun g => g.1 x)
          (map_discsDiagram_comp (X.2 i.1) (sourceDiscs X α Y inc hY i.1) f)
        have ht := congrArg (fun g => g.1 ((k a j i).1 x))
          (map_discsDiagram_comp (Y j) (targetDiscs X α Y j) f)
        exact ((hk' b j i _).trans (congrArg (inc j i).1 hs)).trans
          ((hk' a j i x).symm.trans ht.symm)) }
  have hd : ∀ a j, InfinityCat.IsDisjointUnion (Mfld.forget P)
      (fun i : {i : Fin X.1 // α i = some j} =>
        (discsDiagram (X.2 i.1) (sourceDiscs X α Y inc hY i.1)).obj a)
      ((discsDiagram (Y j) (targetDiscs X α Y j)).obj a) fun i => (κ j i).app a := by
    intro a j
    refine Mfld.isDisjointUnion_of_cover _ (fun i i' hne => disjoint_left.2 ?_)
      (eq_univ_of_forall fun y => ?_)
    · rintro z ⟨x, rfl⟩ ⟨x', hx'⟩
      refine hne (eq_of_inc_eq X α Y inc hY (x := (cs a i.1).1 x) (x' := (cs a i'.1).1 x') ?_)
      exact (hk' a j i x).symm.trans ((congrArg (ct a j).1 hx'.symm).trans (hk' a j i' x'))
    · obtain ⟨i, x, hx⟩ := exists_inc_eq X α Y inc hY ((ct a j).1 y)
      obtain ⟨z, rfl⟩ := (range_discEmb_sourceDiscs X α Y inc hY i a).ge
        (show x ∈ _ from ⟨y, hx.symm⟩)
      exact mem_iUnion.2 ⟨i, z, (ct a j).2.injective ((hk' a j i z).trans hx)⟩
  obtain ⟨η, hη, hcc⟩ := exists_pushTransformation (hC := Mfld.continuous_comp)
    (fun _ _ f => Mfld.injective_forget_map f)
    (fun i => discsDiagram (X.2 i) (sourceDiscs X α Y inc hY i)) α
    (fun j => discsDiagram (Y j) (targetDiscs X α Y j)) κ hd
  refine ⟨η, (hη ⊤).trans (Subtype.ext (funext fun (i : Fin X.1) => ?_)), hcc⟩
  rcases h : α i with _ | j
  · exact (Fam.pushHom_apply_of_eq_none _ α _ _ (hd ⊤) h).trans
      (Fam.pushHom_apply_of_eq_none X α Y inc hY h).symm
  · refine (Fam.pushHom_apply_of_eq_some _ α _ _ (hd ⊤) h).trans (Eq.trans ?_
      (Fam.pushHom_apply_of_eq_some X α Y inc hY h).symm)
    have e : (κ j ⟨i, h⟩).app ⊤ = inc j ⟨i, h⟩ :=
      Mfld.Hom.ext fun x => hk' ⊤ j ⟨i, h⟩ x
    exact congrArg (fun m : X.2 i ⟶ Y j =>
      (Sum.inr ⟨j, m⟩ : Fam.Component X (Fam.ofFn _ _ Y) i)) e

end Push

end FurtherTheory.GluedHomology
