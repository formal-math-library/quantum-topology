/-
Operadic nerves of topological categories with finite disjoint unions.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Operadic nerves of topological categories with finite disjoint unions

When every finite family of objects of a topological category has a disjoint union, the operadic
nerve is a symmetric monoidal ∞-category, and a property that a disjoint union has exactly when one
of its parts has it is a symmetric monoidal functor to truth values.

## Main results

* `InfinityCat.OperadicNerve.isSymmetricMonoidal_of_exists_isDisjointUnion`.
* `InfinityCat.OperadicNerve.isSymMonFunctor_ofInvariant`.
-/

universe u w v

open CategoryTheory Set Topology Simplicial Opposite

noncomputable section

namespace InfinityCat

section

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type w}

/-- A disjoint union of a family with two members is one of two objects. -/
theorem IsDisjointUnion.isBinaryDisjointUnion {M : Fin 2 → C} {S : C} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion U M S inc) :
    IsBinaryDisjointUnion U (M 0) (M 1) S (inc 0) (inc 1) := by
  obtain ⟨hi, hd, hc, he, hx⟩ := h
  refine ⟨⟨hi 0, hi 1⟩, hd Fin.zero_ne_one, ?_, fun Z => ?_, fun Z f g hf hg hfg => ?_⟩
  · exact Eq.trans (by ext x; simp [Fin.exists_fin_two]) hc
  · exact (Homeomorph.piFinTwo fun i => M i ⟶ Z).isEmbedding.comp (he Z)
  · obtain ⟨k, hk⟩ := hx Z (Fin.cons f (Fin.cons g finZeroElim))
      (Fin.forall_fin_two.2 ⟨hf, hg⟩) (fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, hfg, hfg.symm, (hij rfl).elim])
    exact ⟨k, hk 0, hk 1⟩

/-- A disjoint union of no objects is empty and has one morphism to every object. -/
theorem IsDisjointUnion.nonempty_unique {ι : Type} [IsEmpty ι] {M : ι → C} {S : C}
    {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U M S inc) :
    IsEmpty (U.obj S) ∧ ∀ Z : C, Nonempty (Unique (S ⟶ Z)) := by
  obtain ⟨-, -, hc, he, hx⟩ := h
  refine ⟨⟨fun x => ?_⟩, fun Z => ?_⟩
  · obtain ⟨i, -⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x)
    exact isEmptyElim i
  · obtain ⟨k, -⟩ := hx Z (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun i => isEmptyElim i
    exact ⟨⟨⟨k⟩, fun k' => (he Z).injective (Subsingleton.elim _ _)⟩⟩

end

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The operadic nerve of a topological category with finite disjoint unions is symmetric
monoidal. -/
theorem isSymmetricMonoidal_of_exists_isDisjointUnion
    (hU : ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc) : IsSymmetricMonoidal (proj U hC) :=
  isSymmetricMonoidal_proj U hC
    (let ⟨S, _, h⟩ := hU Empty fun i => i.elim; ⟨S, h.nonempty_unique⟩)
    fun A B => let ⟨S, _, h⟩ := hU (Fin 2) (Fin.cons A (Fin.cons B finZeroElim))
      ⟨S, _, _, h.isBinaryDisjointUnion⟩

/-- A property that is inherited along morphisms is a symmetric monoidal functor to truth values
when a disjoint union has it only if one of its parts has it. -/
theorem isSymMonFunctor_ofInvariant {P : C → Prop} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P X → P Y}
    (hU : ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc ∧ (P S → ∃ i, P (M i))) :
    IsSymMonFunctor (proj U hC) PropFam.proj.{u + 1} (ofInvariant P hP) := by
  refine ⟨ofInvariant_comp_proj P hP, fun e he => ?_⟩
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  rw [ofInvariant_app_edge]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  choose Z inc hZ hPZ using fun j : Fin Y.1 =>
    hU {i : Fin X.1 // Fam.Hom.index F i = some j} fun i => X.2 i
  let A := memberSubcomplex U hC fun _ => True
  have hA : ∀ {X Y : Fam U hC} (G : X ⟶ Y), edge G ∈ A.obj (op ⦋1⦌) := fun G v i => trivial
  obtain ⟨H, hH⟩ := exists_hom_of_isCoCartesianEdge A F
    (Fam.pushHom X (Fam.Hom.index F) Z inc hZ) some (hA _) (hA _)
    (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he) fun i => by
      rw [Fam.index_pushHom]
      cases Fam.Hom.index F i <;> rfl
  obtain ⟨f, -⟩ := Fam.Hom.exists_of_index_eq_some H (a := j) (b := j) (by rw [hH])
  obtain ⟨i, hi⟩ := hPZ j (hP f hj)
  exact ⟨i.1, i.2, hi⟩

end OperadicNerve

end InfinityCat
