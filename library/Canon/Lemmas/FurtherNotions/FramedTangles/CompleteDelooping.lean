import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainAdjoints
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal

/-!
# Complete deloopings of braided monoidal categories

The delooping of a braided monoidal category is a 3-fold Segal space with essentially one object and
one 1-morphism. Its invertible 2-morphisms are the objects of the category with an inverse. So it is
complete when every such object is isomorphic to the unit, in exactly one way.

## Main definitions

* `FurtherNotions.FramedTangles.HasTrivialPicard M`: every object with an inverse is isomorphic to the
  unit, in exactly one way.

## Main results

* `FurtherNotions.FramedTangles.isCompleteNFoldSegal_gridDelooping`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion
open CobordismProgram.HalfDualizableTarget (exists_triangles_of_isInvertible nonempty_hom_of_π₀_eq)

noncomputable section

namespace FurtherNotions.FramedTangles

/-- Every object of the monoidal category with an inverse is isomorphic to the unit, in exactly one
way: the Picard groupoid is trivial. -/
structure HasTrivialPicard (M : Type*) [Category M] [MonoidalCategory M] : Prop where
  /-- An object with an inverse is isomorphic to the unit. -/
  nonempty_iso : ∀ {v w : M}, (v ⊗ w ≅ 𝟙_ M) → Nonempty (v ≅ 𝟙_ M)
  /-- The unit has no automorphism but the identity. -/
  eq_id : ∀ f : 𝟙_ M ≅ 𝟙_ M, f.hom = 𝟙 _

/-- The monoidal category of chains has a trivial Picard groupoid as well. -/
theorem HasTrivialPicard.chain {E : Type*} [Category E] [MonoidalCategory E] [BraidedCategory E]
    (h : HasTrivialPicard E) (n : SimplexCategory) :
    @HasTrivialPicard (Chain E n) _ (rowMonoidal E n) := by
  let _ := rowMonoidal E n
  have := Chain.isEquivalence_edges (M := E) (n := n)
  exact
    { nonempty_iso := fun {v w} e => ⟨(Chain.edges E n).preimageIso (X := v) (Y := 𝟙_ (Chain E n))
        (Pi.isoMk fun r => (h.nonempty_iso
          ((Chain.eval E (Fin.castSucc_le_succ r)).mapIso e : v.obj _ ⊗ w.obj _ ≅ 𝟙_ E)).some)⟩
      eq_id := fun f => Chain.hom_ext fun hij => Chain.app_eq_of_edges (f := f.hom) (g := 𝟙 _)
        (fun r => h.eq_id ((Chain.eval E (Fin.castSucc_le_succ r)).mapIso f)) hij }

/-- The part of the nerve of a category on objects with exactly one morphism between any two of
them is contractible. -/
theorem isWeakEquivalence_toUnit_subcomplex {G : Type} [SmallCategory G] (B : (nerve G).Subcomplex)
    (Q : ObjectProperty G)
    (hB : ∀ (n : SimplexCategoryᵒᵖ) (t : (nerve G).obj n), t ∈ B.obj n ↔ ∀ i, Q (t.obj i))
    (hQ : IsPoint Q.FullSubcategory) : HigherCat.IsWeakEquivalence (toUnit (B : SSet.{0})) := by
  obtain ⟨τ, hτ, -⟩ := exists_isIso_lift_nerveMap_ι Q B hB
  let K : Q.FullSubcategory ⥤ Codiscrete PUnit := Codiscrete.functor fun _ => PUnit.unit
  have : K.IsEquivalence :=
    { faithful := ⟨fun {a b} _ _ _ =>
        (@Subsingleton.elim _ (hQ.2 a b).some.instSubsingleton _ _)⟩
      full := ⟨fun {a b} _ => ⟨(hQ.2 a b).some.default, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨hQ.1.some, ⟨Iso.refl _⟩⟩⟩ }
  have e : toUnit (B : SSet.{0}) = inv τ ≫ nerveMap K ≫ toUnit (nerve (Codiscrete PUnit)) :=
    toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_of_isIso (inv τ)).comp
    ((isWeakEquivalence_nerveMap_of_isEquivalence K).comp
      (isWeakEquivalence_toUnit_nerve_codiscrete PUnit))

section Chains

variable (M : Type) [SmallCategory M] [MonoidalCategory M]

/-- The chains in a monoidal category and their isomorphisms: its delooping without the morphisms
that are not invertible. -/
abbrev chainCores : SimplicialObject SSet.{0} :=
  chainCells M ⋙ (evaluation _ _).obj (op ⦋0⦌)

variable {M}

/-- An invertible arrow of the delooping is an object isomorphic to the unit. -/
theorem nonempty_iso_of_isInvertible (h : HasTrivialPicard M) (g : Core (Fin 1 ⥤ Chain M ⦋1⦌))
    (hg : IsInvertible (chainCores M) (ComposableArrows.mk₀ g)) :
    Nonempty ((g.of.obj 0).obj chainCells.zero_le_one ≅ 𝟙_ M) := by
  obtain ⟨⟨w, h₂, h₁⟩, -⟩ := exists_triangles_of_isInvertible hg
  obtain ⟨α⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 1 ⥤ Chain M ⦋1⦌)) h₂
  obtain ⟨β⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 1 ⥤ Chain M ⦋1⦌)) h₁
  let W : Chain M ⦋2⦌ :=
    ((show ComposableArrows (Core (Fin 1 ⥤ Chain M ⦋2⦌)) 0 from w).obj 0).of.obj 0
  let x : Chain M ⦋0⦌ := ((show ComposableArrows (Core (Fin 1 ⥤ Chain M ⦋0⦌)) 0 from
    edgeSource (chainCores M) (ComposableArrows.mk₀ g)).obj 0).of.obj 0
  let a : W.obj (show (0 : Fin 3) ≤ 1 by decide) ≅ (g.of.obj 0).obj chainCells.zero_le_one :=
    (Chain.eval M chainCells.zero_le_one).mapIso (α.iso.app 0)
  let b : W.obj (show (0 : Fin 3) ≤ 2 by decide) ≅ x.obj (le_refl 0) :=
    (Chain.eval M chainCells.zero_le_one).mapIso (β.iso.app 0)
  exact h.nonempty_iso (w := W.obj (show (1 : Fin 3) ≤ 2 by decide))
    (whiskerRightIso a.symm _ ≪≫ W.mul _ _ ≪≫ b ≪≫ (x.unit 0).symm)

/-- Any two invertible arrows of the delooping are isomorphic, in exactly one way. -/
theorem isPoint_invertible (h : HasTrivialPicard M)
    (Q : ObjectProperty (Core (Fin 1 ⥤ Chain M ⦋1⦌)))
    (hQ : ∀ g, Q g ↔ IsInvertible (chainCores M) (ComposableArrows.mk₀ g)) :
    IsPoint Q.FullSubcategory := by
  constructor
  · let x : ((chainCores M) _⦋0⦌) _⦋0⦌ := ComposableArrows.mk₀
      (Core.mk ((Functor.const (Fin 1)).obj (isPoint_chain M (n := ⦋0⦌) rfl).1.some))
    let s : ComposableArrows (Core (Fin 1 ⥤ Chain M ⦋1⦌)) 0 :=
      ((chainCores M).σ 0).app (op ⦋0⦌) x
    refine ⟨⟨s.obj 0, (hQ _).2 ?_⟩⟩
    have hs : ComposableArrows.mk₀ (s.obj 0) = s := ComposableArrows.ext₀ rfl
    rw [hs]
    exact isInvertible_degenerate (chainCores M) x
  · intro a b
    obtain ⟨va⟩ := nonempty_iso_of_isInvertible h a.obj ((hQ _).1 a.property)
    obtain ⟨vb⟩ := nonempty_iso_of_isInvertible h b.obj ((hQ _).1 b.property)
    have := isEquivalence_eval_step M
    let v := Chain.eval M chainCells.zero_le_one
    let e : a.obj.of.obj 0 ≅ b.obj.of.obj 0 := v.preimageIso (va ≪≫ vb.symm)
    have huniq : ∀ p q : v.obj (a.obj.of.obj 0) ≅ v.obj (b.obj.of.obj 0), p.hom = q.hom :=
      fun p q => (cancel_mono vb.hom).1 ((cancel_epi va.inv).1
        ((h.eq_id (va.symm ≪≫ p ≪≫ vb)).trans (h.eq_id (va.symm ≪≫ q ≪≫ vb)).symm))
    exact ⟨{ default := ObjectProperty.homMk ⟨ComposableArrows.isoMk₀ e⟩
             uniq := fun f => ObjectProperty.hom_ext _ (Core.hom_ext (ComposableArrows.hom_ext₀
              (v.map_injective (huniq (v.mapIso (f.hom.iso.app 0)) (v.mapIso e))))) }⟩

/-- The chains and their isomorphisms form a complete Segal space when the Picard groupoid is
trivial. -/
theorem isCompleteSegalSpace_chainCores (h : HasTrivialPicard M)
    (hS : IsSegalSpace (chainCores M)) : IsCompleteSegalSpace (chainCores M) := by
  let Q : ObjectProperty (Core (Fin 1 ⥤ Chain M ⦋1⦌)) := fun g =>
    IsInvertible (chainCores M) (ComposableArrows.mk₀ g)
  have h₁ : IsWeakEquivalence (toUnit (invSpace (chainCores M) : SSet.{0})) :=
    isWeakEquivalence_toUnit_subcomplex (invSpace (chainCores M)) Q
      (fun n t => forall_congr' fun i => Iff.of_eq
        (congrArg (IsInvertible (chainCores M)) (ComposableArrows.ext₀ rfl)))
      (isPoint_invertible h Q fun _ => Iff.rfl)
  refine ⟨hS, IsWeakEquivalence.of_comp_right h₁ ?_⟩
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  exact (isPoint_chain M (n := ⦋0⦌) rfl).isWeakEquivalence_toUnit (Fin 1)

end Chains

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- The second direction of the delooping, without the morphisms that are not invertible. -/
def chainCoresIso (k : Fin 3 → SimplexCategory) :
    @chainCores (Chain E (k 0)) _ (rowMonoidal E (k 0)) ≅
      (gridDelooping E).slice 1 (zeroAfter 1 k) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- **The delooping of a braided monoidal category with a trivial Picard groupoid is a complete
3-fold Segal space.** -/
theorem isCompleteNFoldSegal_gridDelooping (h : HasTrivialPicard E) :
    IsCompleteNFoldSegal (gridDelooping E) := by
  have H := (isKMonoidal_gridDelooping E).1
  refine ⟨H.1, H.2.1, fun i k => ?_⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine (isCompleteSegalSpace_iff_of_isWeakEquivalence
      ({ app := fun _ => toUnit _ } : (gridDelooping E).slice 0 (zeroAfter 0 k) ⟶
        (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ SSet.{0}))
      (fun _ => isWeakEquivalence_toUnit_gridDelooping E (.inr rfl))
      (fun _ => kanComplex_gridDelooping E _) fun _ => kanComplex_tensorUnit).2
      ((isCompleteSegalSpace_const_iff _).2 kanComplex_tensorUnit)
  · have e := chainCoresIso (E := E) k
    exact IsCompleteSegalSpace.of_iso e (@isCompleteSegalSpace_chainCores _ _ (rowMonoidal E (k 0))
      (h.chain (k 0)) (IsSegalSpace.of_iso e.symm (H.1.1 1 _)))
  · exact isCompleteSegalSpace_slice_gridDelooping E _

end FurtherNotions.FramedTangles

end
