import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.InfinityCat.CompactOrthogonal
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.FurtherNotions.StableExample.Accessible

/-!
# Filtered colimits in the derived infinity-category of a ring

Maps out of the free module in one degree are the homology in that degree.  The free module being
compact, the complexes of modules without homology above a degree are closed under filtered
colimits.  The compact complexes are not: every complex is a filtered colimit of compact ones.

See more: Lurie, *Higher algebra*, Proposition 1.3.5.21.

## Main results

* `FurtherNotions.StableExample.subsingleton_hom_free_iff`: maps out of the free module.
* `FurtherNotions.StableExample.isClosedUnderFilteredColimits_derivedLE`: complexes bounded above.
* `FurtherNotions.StableExample.not_isClosedUnderFilteredColimits_compact`: compact complexes.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.DerivedHo
  FurtherTheory.DerivedInfinityCategory
open scoped Cardinal

noncomputable section

namespace FurtherNotions.StableExample

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [Ring R] {n : ℤ} {x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌}

/-- The maps to a complex from the free module in degree `n` are all equal exactly when the complex
has no cohomology in degree `n`. -/
theorem subsingleton_hom_free_iff
    (i : (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R) ⟶ complexOf x)
    [QuasiIso i] (y : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌) :
    Subsingleton (hoObj x ⟶ hoObj y) ↔ IsZero ((complexOf y).homology n) := by
  let P := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0
  let Y := (toDerived (ModuleCat.{u} R)).obj (hoObj y)
  have : (toDerived (ModuleCat.{u} R)).IsEquivalence := isEquivalence_toDerived.{_, u}
  obtain ⟨e⟩ := nonempty_toDerived_iso i
  have h₁ : (hoObj x ⟶ hoObj y) ≃ (P ⟶ Y⟦n⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (toDerived (ModuleCat.{u} R))).homEquiv.trans
      ((e.homCongr (Iso.refl Y)).trans
        ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ n)).homEquiv.trans
          (((shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app P).homCongr (Iso.refl _))))
  have h₂ : H.obj (Y⟦n⟧) ≅ (complexOf y).homology n :=
    (H.shiftIso n 0 n (add_zero n)).app Y ≪≫ toDerivedHomologyIso y n
  rw [h₁.subsingleton_congr, ← h₂.isZero_iff, ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h => ⟨fun a b => ?_⟩, fun h => ⟨fun f g => ?_⟩⟩
  · have key : ∀ c : H.obj (Y⟦n⟧), ∃ f : P ⟶ Y⟦n⟧,
        ((DerivedCategory.singleHomologyIso (ModuleCat.of R R)).inv ≫ H.map f).hom (1 : R) = c :=
      fun c => (DerivedCategory.existsUnique_map_homologyFunctor (P := ModuleCat.of R R)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c))).exists.imp fun f hf =>
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) (1 : R)).trans (one_smul R c)
    obtain ⟨f, rfl⟩ := key a
    obtain ⟨g, rfl⟩ := key b
    rw [Subsingleton.elim f g]
  · exact (DerivedCategory.existsUnique_map_homologyFunctor
      (P := ModuleCat.of R R) (Y := Y⟦n⟧) _).unique rfl
      ((ModuleCat.isZero_iff_subsingleton.2 h).eq_of_tgt _ _)

variable (R) in
/-- **The complexes of modules without homology above a degree are closed under filtered
colimits.** -/
theorem isClosedUnderFilteredColimits_derivedLE (a : ℤ) :
    IsClosedUnderFilteredColimits.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedLE (ModuleCat.{u} R) a) := by
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} R)
  choose s j hj using fun m : ℤ => exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R))
  convert isClosedUnderFilteredColimits_of_compact.{u} (Set.range fun m : {m : ℤ // m < -a} => s m)
    (by rintro _ ⟨m, rfl⟩; exact (isCompactGenerator_free (j m)).1) using 1
  ext y
  rw [mem_derivedLE_iff y a (-a) rfl, CochainComplex.isGE_iff]
  constructor
  · rintro h _ ⟨m, rfl⟩
    exact (subsingleton_hom_free_iff (j m) y).2 (h m m.2).isZero_homology
  · intro h m hm
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (subsingleton_hom_free_iff (j m) y).1 (h _ ⟨⟨m, hm⟩, rfl⟩)

variable (R) in
/-- **The compact complexes over a nonzero ring are not closed under filtered colimits**: every
complex is a filtered colimit of compact ones. -/
theorem not_isClosedUnderFilteredColimits_compact [Nontrivial R] :
    ¬ IsClosedUnderFilteredColimits.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      {x | SSet.IsCardinalCompact.{u} ℵ₀ x} := by
  intro h
  have hC := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  have := locallySmall_hoFunctor_derived R
  have hco := isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R)
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  have hx := ((FurtherNotions.Generation.isCompactGenerator_iff hC hco (exists_small_homSpace R) x).1
    (isCompactGenerator_free i)).2
  have hdet : ∀ X : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)),
      (∀ (n : ℤ) (y : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌),
        IsShift (derivedInfinityCategory (ModuleCat.{u} R)) n x y →
          Subsingleton ((hoObj y : hoFunctor.obj (derivedInfinityCategory _)) ⟶ X)) → IsZero X := by
    intro X hX
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact isZero_hoObj (hx.isZeroVertex hC (by rintro _ rfl; exact hX))
  have hne : ¬ IsZero (hoObj x : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R))) := by
    intro h₀
    have h₁ := (subsingleton_hom_free_iff i x).1 ⟨fun f g => h₀.eq_of_src f g⟩
    have e := asIso (HomologicalComplex.homologyMap i 0)
    have e' := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
    exact not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1 ((h₁.of_iso e).of_iso e'.symm))
  obtain ⟨⟨-, -, -, S, -, hS, hgen⟩, -⟩ :=
    FurtherTheory.isCompactlyGenerated_of_shifts hC hco (factorsFiniteSums_free i) hdet
  obtain ⟨y, -, hy⟩ := FurtherTheory.exists_copower_not_isCardinalCompact hC hco
    (factorsFiniteSums_free i) hdet hne
  obtain ⟨K, hK, p, c, hf, hp, hc, rfl⟩ := hgen y
  exact hy (h K hK p c hf hc fun k => hS _ (hp k))

end FurtherNotions.StableExample

end
