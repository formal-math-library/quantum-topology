/-
The framed manifolds over the link as a symmetric monoidal ∞-category.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FurtherTheory.LinkManifold
import Canon.Lemmas.FurtherTheory.LinkManifold.Edges

/-!
# Framed manifolds over the link with disjoint unions

Every finite family of framed manifolds over the link has a disjoint union, the union of the
manifolds with the maps to the link of the members.  So these manifolds are a symmetric monoidal
∞-category, and to forget the maps to the link is a symmetric monoidal functor.

## Main results

* `FurtherTheory.LinkManifold.exists_isUnion`: disjoint unions.
* `FurtherTheory.LinkManifold.isSymmetricMonoidal_overLink`.
* `FurtherTheory.LinkManifold.isSymMonFunctor_forget`.
-/

open CategoryTheory Topology Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

/-- Every finite family of framed manifolds over the link has a union whose map to the link is that
of the members. -/
theorem exists_isUnion {ι : Type} [Finite ι] (M : ι → LinkManifold d n) :
    ∃ (S : LinkManifold d n) (e : ∀ i, Emb1 (M i).piece S.piece), Emb1.IsUnion e ∧
      ∀ i p, S.toLink ((e i).map p) = (M i).toLink p := by
  obtain ⟨Q, e, he⟩ := FactorizationHomology.exists_isUnion fun i => (M i).piece
  let u : (Σ i, (M i).piece.pts) → Link d n := fun z => (M z.1).toLink z.2
  have hu : Continuous u := continuous_sigma fun i => (M i).toLink.continuous
  let g : C(Piece.pts (Sum.inr Q : Piece n), Link d n) :=
    ⟨fun q => u (he.homeomorph.symm q), hu.comp he.homeomorph.symm.continuous⟩
  exact ⟨.of (Sum.inr Q) g, e, he, fun i p => congrArg u (he.homeomorph_symm_map i p)⟩

/-- A disjoint union of two members is a binary disjoint union. -/
theorem isBinaryDisjointUnion_of_isDisjointUnion {C : Type 1} [Category.{0} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type} {M : Fin 2 → C} {S : C}
    {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U M S inc) :
    IsBinaryDisjointUnion U (M 0) (M 1) S (inc 0) (inc 1) := by
  refine ⟨⟨h.1 0, h.1 1⟩, h.2.1 (by decide), ?_, fun Z => ?_, fun Z f g hf hg hfg => ?_⟩
  · rw [← h.2.2.1]
    ext x
    simp [Fin.exists_fin_two]
  · exact (Homeomorph.piFinTwo fun i => (M i ⟶ Z)).isEmbedding.comp (h.2.2.2.1 Z)
  · let k : ∀ i, M i ⟶ Z := Fin.cons f (Fin.cons g fun i => i.elim0)
    obtain ⟨a, ha⟩ := h.2.2.2.2 Z k (Fin.forall_fin_two.2 ⟨hf, hg⟩) fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hfg
      · exact hfg.symm
      · exact absurd rfl hij
    exact ⟨a, ha 0, ha 1⟩

/-- The framed manifolds over the link with disjoint unions are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_overLink (d n : ℕ) : IsSymmetricMonoidal (overLink.proj d n) := by
  rw [proj_eq]
  refine OperadicNerve.isSymmetricMonoidal_proj _ _ ?_ fun A B => ?_
  · obtain ⟨S, e, he, h⟩ := exists_isUnion (Empty.elim : Empty → LinkManifold d n)
    have hS := isDisjointUnion_ofStrict he h
    refine ⟨S, ⟨fun x => ?_⟩, fun Z => ?_⟩
    · obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hS.2.2.1 ▸ Set.mem_univ x)
      exact i.elim
    · obtain ⟨a, -⟩ := hS.2.2.2.2 Z (fun i => i.elim) (fun i => i.elim) fun i => i.elim
      exact ⟨⟨⟨a⟩, fun b => hS.hom_ext fun i => i.elim⟩⟩
  · obtain ⟨S, e, he, h⟩ := exists_isUnion ![A, B]
    exact ⟨S, _, _, isBinaryDisjointUnion_of_isDisjointUnion (isDisjointUnion_ofStrict he h)⟩

/-- A morphism of families is exact if its embeddings in every member of the target are the parts of
a union. -/
theorem isExact_of_isUnion {X Y : FrFam.{1} n} {f : X ⟶ Y} {α : Fin X.card → Option (Fin Y.card)}
    (hα : FrFam.Hom.index f = α)
    {e : ∀ j (i : {i // α i = some j}), Emb1 (X.piece i.1) (Y.piece j)}
    (he : ∀ j i, f.1 i.1 = Sum.inr ⟨j, e j i⟩) (hu : ∀ j, Emb1.IsUnion (e j)) :
    FrFam.Hom.IsExact f := by
  subst hα
  intro j
  exact (congrArg Emb1.IsUnion (funext fun i => FrFam.Hom.emb_eq f (he j i))).mpr (hu j)

/-- **To forget the maps to the link is a symmetric monoidal functor.** -/
theorem isSymMonFunctor_forget (d n : ℕ) :
    IsSymMonFunctor (overLink.proj d n) (FrOp.proj.{1} n) (overLink d n).hom := by
  have : SSet.Quasicategory (overLink d n).left :=
    inferInstanceAs (SSet.Quasicategory (OperadicNerve (points d n) continuous_comp))
  have : ∀ a b : FrFam.{1} n, SSet.KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : SSet.Quasicategory (FrOp.{1} n) := CoherentNerve.quasicategory_simplicialNerve
  rw [proj_eq]
  refine ⟨proj_eq, fun ε hε => isCoCartesianEdge_map_of_exists_lift
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _)
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _) _ (fun x f hf => ?_) hε⟩
  let X : Families d n := OperadicNerve.family x
  have hf' : NFin.δ 1 f = NFin.pt X.1 :=
    hf.trans ((congrArg ((OperadicNerve.proj (points d n) continuous_comp).app _)
      (OperadicNerve.vertex_family x)).symm.trans (OperadicNerve.proj_app_vertex X))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose Y e he h using fun j : Fin l =>
    exists_isUnion fun i : {i : Fin X.1 // α i = some j} => X.2 i
  have hY := fun j => isDisjointUnion_ofStrict (he j) (h j)
  let F := OperadicNerve.Fam.pushHom X α Y _ hY
  refine ⟨OperadicNerve.edge F, (OperadicNerve.δ_one_edge _).trans (OperadicNerve.vertex_family x),
    ?_, OperadicNerve.isCoCartesianEdge_edge_pushHom _ α Y _ hY, ?_⟩
  · refine (OperadicNerve.proj_app_edge _).trans ?_
    rw [OperadicNerve.Fam.index_pushHom]
  rw [forget_app_edge]
  refine FrOp.isCoCartesianEdge_of_isExact (isExact_of_isUnion (e := e)
    ((index_forgetMap _).trans (OperadicNerve.Fam.index_pushHom X α Y _ hY)) (fun j i => ?_) he)
  exact congrArg forgetSlot (OperadicNerve.Fam.pushHom_apply_of_eq_some X α Y _ hY i.2)

end FurtherTheory.LinkManifold
