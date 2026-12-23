import Canon.Lemmas.HigherCat.GoodCoverNerve
import Mathlib.SetTheory.Cardinal.Order

/-!
# Covers that are closed under intersections

Let a partially ordered set `P` cover a contractible paracompact normal space `U` by contractible
open sets `O p`, monotone in `p`, such that any two elements whose sets meet have a greatest lower
bound, whose set is the intersection. Then the nerve of `P` is weakly contractible.

The chains of `P` are paired with the simplices of the nerve of the cover above them. Those above
a chain contract to its last element, those below a simplex to its greatest lower bound. So the
nerve of `P` is weakly equivalent to that of the cover, which is contractible by the nerve theorem.

## Main results

* `CoverNerve.isWeakEquivalence_toUnit_nerve_of_isGLB`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CoverNerve

variable {P : Type u}

/-- The chains of a preorder below one of its elements contract to a point. -/
theorem contractsToPoint_nervePart_le [Preorder P] (z : P) :
    ContractsToPoint (nervePart (C := P) (· ≤ z) : SSet.{u}) := by
  let z' : Set.Iic z := ⟨z, le_rfl⟩
  have h : ContractsToPoint (nerve (Set.Iic z)) := by
    refine ⟨nervePointAt z', ?_⟩
    have e : toUnit (nerve (Set.Iic z)) ≫ nervePointAt z' =
        nerveMap ((Functor.const (Set.Iic z)).obj z') := by
      ext k c
      rfl
    rw [e, ← nerveMap_id]
    exact (homotopyClass_nerveMap_eq
      ({ app := fun c => homOfLE c.2, naturality := fun _ _ _ => Subsingleton.elim _ _ } :
        𝟭 (Set.Iic z) ⟶ (Functor.const (Set.Iic z)).obj z')).symm
  refine h.of_retract
    { app := fun k => ↾fun c => Monotone.functor
        (f := fun j => (⟨(c.1 : ComposableArrows P k.unop.len).obj j, c.2 j⟩ : Set.Iic z))
        fun _ _ hij => leOfHom ((c.1 : ComposableArrows P k.unop.len).map (homOfLE hij))
      naturality := fun _ _ _ => rfl }
    (Subfunctor.lift (nerveMap (Monotone.functor (Subtype.mono_coe (· ∈ Set.Iic z)))) (by
      rintro k _ ⟨c, rfl⟩
      exact fun j => ((c : ComposableArrows _ _).obj j).2)) ?_
  ext k c
  rfl

variable {U : Type u} {O : P → Set U} [PartialOrder P]

/-- Finitely many elements whose sets have a common point have a greatest lower bound, whose set
contains the intersection. -/
theorem exists_isGLB_of_finite
    (h : ∀ p q, (O p ∩ O q).Nonempty → ∃ r, IsGLB {p, q} r ∧ O p ∩ O q ⊆ O r) {S : Set P}
    (hS : S.Finite) (hne : S.Nonempty) (hx : (⋂ p ∈ S, O p).Nonempty) :
    ∃ r, IsGLB S r ∧ ⋂ p ∈ S, O p ⊆ O r := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert p S _ _ ih =>
    rw [Set.biInter_insert] at hx ⊢
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨p, by simp, Set.inter_subset_left⟩
    · obtain ⟨q, hq, hq'⟩ := ih hS (hx.mono Set.inter_subset_right)
      obtain ⟨r, hr, hr'⟩ := h p q (hx.mono (Set.inter_subset_inter_right _ hq'))
      refine ⟨r, ?_, (Set.inter_subset_inter_right _ hq').trans hr'⟩
      have e : lowerBounds {p, q} = lowerBounds (insert p S) := by
        rw [lowerBounds_insert, lowerBounds_insert, lowerBounds_singleton, hq.lowerBounds_eq]
      exact ⟨e ▸ hr.1, e ▸ hr.2⟩

/-- **The nerve theorem for covers closed under intersections.** -/
theorem isWeakEquivalence_toUnit_nerve_of_isGLB [TopologicalSpace U] [NormalSpace U]
    [ParacompactSpace U] [ContractibleSpace U] (hO : ∀ p, IsOpen (O p)) (hcov : ∀ x, ∃ p, x ∈ O p)
    (hmono : Monotone O) (hcontr : ∀ p, ContractibleSpace (O p))
    (h : ∀ p q, (O p ∩ O q).Nonempty → ∃ r, IsGLB {p, q} r ∧ O p ∩ O q ⊆ O r) :
    IsWeakEquivalence (toUnit (nerve P)) := by
  obtain ⟨b⟩ : Nonempty ((Cardinal.mk P).ord.ToType ≃ P) := Cardinal.eq.1 (by simp)
  have hglb {l : SimplexCategoryᵒᵖ} (s : (complex (O ∘ b)).obj l) :
      ∃ z, (∀ p, p ≤ z ↔ ∀ i, p ≤ b ((s.1 : ComposableArrows _ l.unop.len).obj i)) ∧
        inter (O ∘ b) s.1 = O z := by
    have e : ⋂ p ∈ Set.range fun i => b ((s.1 : ComposableArrows _ l.unop.len).obj i), O p =
        inter (O ∘ b) s.1 := by
      ext x
      simp [inter]
    obtain ⟨z, hz, hz'⟩ := exists_isGLB_of_finite h (Set.finite_range _) (Set.range_nonempty _)
      (e ▸ inter_nonempty _ s)
    exact ⟨z, fun p => (le_isGLB_iff hz).trans Set.forall_mem_range, (e ▸ hz').antisymm
      fun x hx i => hmono (hz.1 (Set.mem_range_self i)) hx⟩
  let r (a l : SimplexCategoryᵒᵖ) (c : (nerve P).obj a) (s : (complex (O ∘ b)).obj l) : Prop :=
    ∀ j i, (c : ComposableArrows P a.unop.len).obj j ≤
      b ((s.1 : ComposableArrows _ l.unop.len).obj i)
  have hl {a a' l : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (c) (s) (h : r a l c s) :
      r a' l ((nerve P).map θ c) s := fun j => h (θ.unop.toOrderHom j)
  have hr {a l l' : SimplexCategoryᵒᵖ} (η : l ⟶ l') (c) (s) (h : r a l c s) :
      r a l' c ((complex (O ∘ b)).map η s) := fun j i => h j (η.unop.toOrderHom i)
  have hfst : IsWeakEquivalence ((simplexPairs r hl hr).ι ≫ fst _ _) := by
    refine isWeakEquivalence_simplexPairs_fst _ _ _ fun a c => ?_
    let c' : ComposableArrows P a.unop.len := c
    let L : (nerve (Cardinal.mk P).ord.ToType).Subcomplex :=
      { obj := fun l => {t | ∀ j i, c'.obj j ≤ b ((t : ComposableArrows _ l.unop.len).obj i)}
        map := fun η t ht j i => ht j (η.unop.toOrderHom i) }
    have hlast (j) : c'.obj j ≤ b (b.symm (c'.obj (Fin.last _))) := by
      rw [b.apply_symm_apply]
      exact leOfHom (c'.map (homOfLE (Fin.le_last j)))
    have hL : ContractsToPoint (L : SSet.{u}) := by
      refine contractsToPoint_of_addVertex L (b.symm (c'.obj (Fin.last _)))
        (fun l j i => hlast j) fun l l' t t' ht h j i => ?_
      rcases h i with e | ⟨i', e⟩
      · rw [e]
        exact hlast j
      · rw [e]
        exact ht j i'
    refine hL.of_retract (Subfunctor.lift (Subfunctor.ι _ ≫ (part (O ∘ b) Set.univ).ι) ?_)
      (Subfunctor.lift (Subfunctor.lift L.ι ?_) ?_) ?_
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      exact ht
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨x, hx⟩ : (O (c'.obj 0)).Nonempty := Set.nonempty_coe_sort.1 inferInstance
      exact ⟨x, Set.mem_univ x, fun i => hmono (ht 0 i) hx⟩
    · rintro l _ ⟨⟨t, ht⟩, rfl⟩
      exact ht
    · rfl
  have hsnd : IsWeakEquivalence ((simplexPairs r hl hr).ι ≫ snd _ _) := by
    refine isWeakEquivalence_simplexPairs_snd _ _ _ fun l s => ?_
    obtain ⟨z, hz, -⟩ := hglb s
    refine (contractsToPoint_nervePart_le z).of_retract
      (Subfunctor.lift (Subfunctor.ι _) ?_) (Subfunctor.lift (Subfunctor.ι _) ?_) ?_
    · rintro a _ ⟨⟨c, hc⟩, rfl⟩
      exact fun j => (hz _).2 (hc j)
    · rintro a _ ⟨⟨c, hc⟩, rfl⟩
      exact fun j => (hz _).1 (hc j)
    · rfl
  have hK : IsWeakEquivalence (toUnit (complex (O ∘ b))) :=
    isWeakEquivalence_toUnit_complex _ (fun i => hO _)
      (fun x => (hcov x).imp' b.symm fun p hp => by simpa using hp) fun l s => by
        obtain ⟨z, -, hz⟩ := hglb s
        rw [hz]
        infer_instance
  have hP : IsWeakEquivalence (toUnit (simplexPairs r hl hr : SSet.{u})) := by
    rw [← toUnit_unique (((simplexPairs r hl hr).ι ≫ snd _ _) ≫ toUnit _) (toUnit _)]
    exact hsnd.comp hK
  refine hfst.of_comp_left ?_
  rw [toUnit_unique (((simplexPairs r hl hr).ι ≫ fst _ _) ≫ toUnit _) (toUnit _)]
  exact hP

end CoverNerve
