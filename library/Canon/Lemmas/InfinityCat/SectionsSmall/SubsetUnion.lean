import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.SectionsSmall.CoveredBase

/-!
# Small fillers of sections over unions of sets of vertices

Small fillers of coCartesian sections pass between isomorphic bases and, from two simplicial
subsets and their intersection, to the union of the two.  So they hold over the full simplicial
subset on a finite union of sets of vertices closed under edges and drawn from a class closed
under intersection as soon as they hold over each member of the class.

## Main results

* `InfinityCat.MarkedPair.hasSmallFillers_sectionsOver_sup`
* `InfinityCat.MarkedPair.hasSmallFillers_sectionsOver_iUnion`
-/

universe w u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S}

/-- Small fillers of sections pass along isomorphisms of bases. -/
theorem hasSmallFillers_sectionsOver_of_iso (e : C ≅ K) {u : C ⟶ S} {v : K ⟶ S}
    (h : e.hom ≫ v = u) (hK : HasSmallFillers.{w} (sectionsOver q v)) :
    HasSmallFillers.{w} (sectionsOver q u) := by
  have h' : e.inv ≫ u = v := by rw [← h, e.inv_hom_id_assoc]
  refine HasSmallFillers.of_iso
    { hom := restriction q e.inv h'
      inv := restriction q e.hom h
      hom_inv_id := sectionsAt_hom_ext ?_
      inv_hom_id := sectionsAt_hom_ext ?_ } hK
  · rw [whiskerLeft_comp_sectionFamily (restriction_family e.inv h') (restriction_family e.hom h),
      e.hom_inv_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · rw [whiskerLeft_comp_sectionFamily (restriction_family e.hom h) (restriction_family e.inv h'),
      e.inv_hom_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- The part of a simplicial subset inside another is that simplicial subset. -/
theorem hasSmallFillers_sectionsOver_preimage {A B : K.Subcomplex} (hAB : A ≤ B) {v : K ⟶ S}
    (hA : HasSmallFillers.{w} (sectionsOver q (A.ι ≫ v))) :
    HasSmallFillers.{w} (sectionsOver q ((A.preimage B.ι).ι ≫ B.ι ≫ v)) := by
  refine hasSmallFillers_sectionsOver_of_iso
    { hom := Subcomplex.lift ((A.preimage B.ι).ι ≫ B.ι) (by
        rintro Δ _ ⟨x, rfl⟩
        exact x.2)
      inv := Subcomplex.lift (Subcomplex.homOfLE hAB) (by
        rintro Δ _ ⟨x, rfl⟩
        exact x.2)
      hom_inv_id := by
        ext Δ x
        rfl
      inv_hom_id := by
        ext Δ x
        rfl } ?_ hA
  rfl

/-- **Small fillers of sections over a union of two simplicial subsets.** -/
theorem hasSmallFillers_sectionsOver_sup [InnerFibration q] {A B : K.Subcomplex} {v : K ⟶ S}
    (hA : HasSmallFillers.{w} (sectionsOver q (A.ι ≫ v)))
    (hB : HasSmallFillers.{w} (sectionsOver q (B.ι ≫ v)))
    (hI : HasSmallFillers.{w} (sectionsOver q ((A ⊓ B).ι ≫ v))) :
    HasSmallFillers.{w} (sectionsOver q ((A ⊔ B).ι ≫ v)) := by
  refine hasSmallFillers_sectionsOver_of_sup_eq_top (A := A.preimage (A ⊔ B).ι)
    (B := B.preimage (A ⊔ B).ι) ?_ (hasSmallFillers_sectionsOver_preimage le_sup_left hA)
    (hasSmallFillers_sectionsOver_preimage le_sup_right hB) ?_
  · ext Δ x
    exact ⟨fun _ => Set.mem_univ _, fun _ => x.2⟩
  · exact hasSmallFillers_sectionsOver_preimage (A := A ⊓ B) (inf_le_left.trans le_sup_left) hI

/-- **Small fillers of sections over a finite union of sets of vertices.**  The sets belong to a
class of sets closed under edges and under intersection, over each of which sections have small
fillers. -/
theorem hasSmallFillers_sectionsOver_iUnion [InnerFibration q] (v : K ⟶ S)
    (𝒞 : Set (Set (K _⦋0⦌))) (hedge : ∀ P ∈ 𝒞, ∀ {a b : K _⦋0⦌}, Edge a b → a ∈ P → b ∈ P)
    (hinter : ∀ P ∈ 𝒞, ∀ P' ∈ 𝒞, P ∩ P' ∈ 𝒞)
    (hsmall : ∀ P ∈ 𝒞, HasSmallFillers.{w}
      (sectionsOver q ((InfinityCat.fullSubcomplex K P).ι ≫ v)))
    {ι : Type v} {F : Finset ι} (hF : F.Nonempty) :
    ∀ V : ι → Set (K _⦋0⦌), (∀ i ∈ F, V i ∈ 𝒞) → HasSmallFillers.{w}
      (sectionsOver q ((InfinityCat.fullSubcomplex K (⋃ i ∈ F, V i)).ι ≫ v)) := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro V hV
    rw [Finset.set_biUnion_singleton]
    exact hsmall _ (hV a (Finset.mem_singleton_self a))
  | cons a F ha hF IH =>
    intro V hV
    have hVa := hV a (Finset.mem_cons_self a F)
    have hVF : ∀ i ∈ F, V i ∈ 𝒞 := fun i hi => hV i (Finset.mem_cons.2 (Or.inr hi))
    have h₂ : ∀ {x y : K _⦋0⦌}, Edge x y → x ∈ ⋃ i ∈ F, V i → y ∈ ⋃ i ∈ F, V i := fun e hx => by
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨i, hi, hedge _ (hVF i hi) e hx⟩
    have sq := LeftLocalization.bicartSq_fullSubcomplex (fun e => hedge _ hVa e) h₂
    have hI := IH (fun i => V a ∩ V i) fun i hi => hinter _ hVa _ (hVF i hi)
    rw [← Set.inter_iUnion₂] at hI
    have hU : (⋃ i ∈ Finset.cons a F ha, V i) = V a ∪ ⋃ i ∈ F, V i := by simp
    rw [hU, ← sq.sup_eq]
    exact hasSmallFillers_sectionsOver_sup (hsmall _ hVa) (IH V hVF) (sq.inf_eq.symm ▸ hI)

end InfinityCat.MarkedPair
