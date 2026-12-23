import Canon.Lemmas.InfinityCat.FamilyTensor.PointwiseDual
import Canon.Lemmas.InfinityCat.Operators.Dualisable

/-!
# Dualisable global sections

The sections over a point of a family of symmetric monoidal infinity-categories are the member at
that point, by evaluation.  Hence a global coCartesian section with dualisable values at all
vertices is dualisable.

## Main results

* `InfinityCat.familyOver.isDualisable_of_forall_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] {hq : IsCoCartesianFamily q}
  {f : P ⟶ S}

/-- Evaluation identifies the sections over a point with the member there. -/
theorem exists_evaluation_point {D : SymmetricMonoidalInfinityCategory.{u}} {t : D.total ⟶ X}
    (p : P _⦋0⦌) (sq : IsPullback t D.proj q
      (CartesianMonoidalCategory.lift (SSet.const (f.app _ p)) (𝟙 NFin.{u}))) :
    ∃ (e : (sectionsCategory hq f (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P)).total ⟶ D.total)
      (he : IsSymmetricMonoidalFunctor (sectionsCategory hq f (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P))
        D e),
      IsEquivalence (underlyingFunctor he).hom ∧ e ≫ t = coCartesianSectionsEval q
        ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u})
          (stdSimplex.obj₀Equiv.symm 0) := by
  have := quasicategory_tensor_NFin S
  let C := sectionsCategory hq f (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P)
  let G := (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u}
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hg : CartesianMonoidalCategory.lift (SSet.const o : NFin.{u} ⟶ Δ[0]) (𝟙 NFin.{u}) ≫ G =
      CartesianMonoidalCategory.lift (SSet.const (f.app _ p)) (𝟙 NFin.{u}) := by
    simp only [G, lift_whiskerRight_assoc, const_comp, const_app_vertex, lift_whiskerRight]
  obtain ⟨e, eπ, et, he⟩ := hq.1.exists_evaluation_trivialFibration_of_contraction (g := G)
    (v₀ := o) (c := fst _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (t := t) (π := D.proj) (by rw [hg]; exact sq)
  have hF : IsSymmetricMonoidalFunctor C D e := by
    refine ⟨eπ, fun x hx => IsCoCartesianEdge.of_isPullback sq ?_⟩
    have h := (hq.1.isCoCartesianEdge_familiesProj_iff x).1 hx o
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app et (op ⦋1⦌)) x).trans ?_
    exact congrArg (fun z => (familiesMap q G).app _ (z, x))
      (const_app_one (A := C.total) o x)
  have hQ : Quasicategory (fibre D.proj (NFin.pt 1) : SSet.{u}) := quasicategory_fibre_proj D _
  refine ⟨e, hF, ?_, et⟩
  have : Quasicategory (fibre C.proj (NFin.pt 1) : SSet.{u}) := quasicategory_fibre_proj C _
  exact isEquivalence_of_trivialFibration (fibreMap e eπ (NFin.pt 1)) fun n =>
    fibreMap_rlp eπ he _ _ (MorphismProperty.monomorphisms.infer_property _)

omit [Quasicategory S] in
/-- The value of a section at a vertex, in the total space. -/
theorem sectionMap_toTotal_app {K : SSet.{u}} (h : K ⟶ P) (k : K _⦋0⦌)
    (a : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌) :
    (sectionMap q f (NFin.pt 1) h a ≫ toTotal q f (NFin.pt 1)).app _ k =
      (coCartesianSectionsEval q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) k).app _ a.1 := by
  rw [sectionMap, Category.assoc, sectionFamily_toTotal]
  exact congrArg ((familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u})).app _) (Prod.ext
    (const_app_vertex k a.1).symm (congrArg Subtype.val (const_app_vertex a k)))

variable [Quasicategory P] (hq) {D : P _⦋0⦌ → SymmetricMonoidalInfinityCategory.{u}}
  {t : ∀ p, (D p).total ⟶ X}

include hq in
/-- **A global section with dualisable values is dualisable.** -/
theorem isDualisable_of_forall_value
    (sq : ∀ p, IsPullback (t p) (D p).proj q
      (CartesianMonoidalCategory.lift (SSet.const (f.app _ p)) (𝟙 NFin.{u})))
    (b : (underlying (coCartesianSectionsProj q (f ▷ NFin.{u})) : SSet.{u}) _⦋0⦌)
    (hd : ∀ (p : P _⦋0⦌) (v : (underlying (D p).proj : SSet.{u}) _⦋0⦌),
      (t p).app _ v.1 = (coCartesianSectionsEval q (f ▷ NFin.{u}) p).app _ b.1 →
        IsDualisable (D p).proj v) :
    IsDualisable (coCartesianSectionsProj q (f ▷ NFin.{u})) b := by
  suffices key : ∀ g, g = (𝟙 P) ▷ NFin.{u} ≫ f ▷ NFin.{u} →
      ∀ b : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌,
        (∀ (p : P _⦋0⦌) (v : (underlying (D p).proj : SSet.{u}) _⦋0⦌),
          (t p).app _ v.1 = (coCartesianSectionsEval q g p).app _ b.1 →
            IsDualisable (D p).proj v) → IsDualisable (coCartesianSectionsProj q g) b from
    key _ (by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]) b hd
  rintro _ rfl b hd
  refine (isDualisable_iff_exactPairing (C := sectionsCategory hq f (𝟙 P))).2 ?_
  refine exists_exactPairing_of_hasPointwiseDuals b fun p b' hb' => ?_
  obtain ⟨e, he, hE, het⟩ := exists_evaluation_point (hq := hq) p (sq p)
  refine exists_exactPairing_of_isEquivalence he hE b' ?_
  refine (isDualisable_iff_exactPairing (C := D p)).1 (hd p _ ?_)
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine (congrArg ((t p).app _) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (underlyingMap_ι e he.1) (op ⦋0⦌)) b')).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app het (op ⦋0⦌)) b'.1).trans ?_
  refine (sectionMap_toTotal_app (SSet.const p) o b').symm.trans ?_
  refine (congrArg (fun m => (m ≫ toTotal q f (NFin.pt 1)).app _ o) hb').trans ?_
  refine Eq.trans ?_ (sectionMap_toTotal_app (𝟙 P) p b)
  rw [Category.assoc, NatTrans.comp_app_apply, const_app_vertex]

end InfinityCat.familyOver
