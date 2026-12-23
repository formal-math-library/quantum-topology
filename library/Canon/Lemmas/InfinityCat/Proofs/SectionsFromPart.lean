import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.InfinityCat.StableSections.SectionsConservative

/-!
# Sections with prescribed values, determined by a part of the base

Let `T → Z → K` be maps over the base of a coCartesian fibration whose fibres have pushouts and
sequential colimits, kept by transports, and `P` a condition on values closed under these.  If
from every vertex of `K` an edge leads to `T` along which transport is conservative on `P`, from
every vertex of `Z` one along which it is conservative, and every section over `T` has a universal
arrow to both restrictions that ends with values in `P`, then every section over `Z` extends to
one with values in `P`, and restriction to `Z` is fully faithful out of these.

## Main results

* `InfinityCat.MarkedPair.extend_and_fullyFaithfulOut_of_part`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S B K Z T : SSet.{u}} {q : E ⟶ S} [Quasicategory S] {v : K ⟶ S} {P : B _⦋0⦌ → Set (E _⦋0⦌)}

/-- **Sections with values in `P` are determined on `Z`.** -/
theorem extend_and_fullyFaithfulOut_of_part (hq : IsCoCartesianFibration q) (u : K ⟶ B)
    (z : Z ⟶ K) (z₀ : T ⟶ Z)
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}) ∧
      HasColimitsOfShape natNerve.{u} (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ PreservesColimitsOfShape natNerve.{u} F)
    (hPpush : ∀ (c : K _⦋0⦌) (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
      (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P (u.app _ c)) → x.1 ∈ P (u.app _ c))
    (hPseq : ∀ (c : K _⦋0⦌) (h : natNerve.{u} ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
      (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P (u.app _ c)) → x.1 ∈ P (u.app _ c))
    (hconsK : ∀ y : K _⦋0⦌, ∃ (w : T _⦋0⦌) (α : Edge y ((z₀ ≫ z).app _ w)),
      ∀ F, IsAssociatedFunctor q (α.map v) F →
        ∀ {p p' : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
          p.1 ∈ P (u.app _ y) → p'.1 ∈ P (u.app _ y) → IsInvertibleEdge (l.map F) →
            IsInvertibleEdge l)
    (hconsZ : ∀ y : Z _⦋0⦌, ∃ (w : T _⦋0⦌) (α : Edge y (z₀.app _ w)),
      ∀ F, IsAssociatedFunctor q (α.map (z ≫ v)) F →
        ∀ {p p' : (fibre q ((z ≫ v).app _ y) : SSet.{u}) _⦋0⦌} (l : Edge p p'),
          IsInvertibleEdge (l.map F) → IsInvertibleEdge l)
    (hL : ∀ W : (sectionsOver q (z₀ ≫ z ≫ v)) _⦋0⦌, ∃ d ∈ valuesIn q P u v,
      ∃ e : Edge W ((restriction q z (rfl : z ≫ v = _) ≫
          restriction q z₀ (rfl : z₀ ≫ z ≫ v = _)).app _ d),
        IsUniversalArrow (restriction q z rfl ≫ restriction q z₀ rfl) e ∧
          IsUniversalArrow (restriction q z₀ rfl) (d := (restriction q z rfl).app _ d) e) :
    (∀ s : (sectionsOver q (z ≫ v)) _⦋0⦌, ∃ t ∈ valuesIn q P u v,
      ∃ e : Edge ((restriction q z rfl).app _ t) s, IsInvertibleEdge e) ∧
      ∀ t ∈ valuesIn q P u v, ∀ M, InfinityFoundations.IsHomotopyEquivalence
        (mapSpaceMap (restriction q z (rfl : z ≫ v = _)) t M) := by
  have := hq.1
  have hquasi := fun {C : SSet.{u}} (w : C ⟶ S) => quasicategory_sectionsOver hq.1 w
  have := hquasi v
  have := hquasi (z ≫ v)
  have := hquasi (z₀ ≫ z ≫ v)
  have hcp := fun s => (hcol s).1
  have hcs := fun s => (hcol s).2
  have hFp : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F := fun f =>
    let ⟨F, h, h', _⟩ := hF f; ⟨F, h, h'⟩
  have hFs : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape natNerve.{u} F := fun f =>
    let ⟨F, h, _, h'⟩ := hF f; ⟨F, h, h'⟩
  obtain ⟨hff, hsurj⟩ := fullyFaithfulOut_and_essSurj_of_conservative
    (restriction q z (rfl : z ≫ v = _)) (restriction q z₀ (rfl : z₀ ≫ z ≫ v = _))
    (valuesIn q P u v)
    (fun h x hh hl c => value_mem_of_isColimitCocone hq hcp hFp (fun c => P (u.app _ c)) hPpush hh
      (fun l c => hl l c) c)
    (fun h x hh hl c => value_mem_of_isColimitCocone hq hcs hFs (fun c => P (u.app _ c)) hPseq hh
      (fun l c => hl l c) c)
    (fun {a b} e ha hb he => isInvertibleEdge_of_restriction hq (z₀ ≫ z) (fun c => P (u.app _ c))
      hconsK (Category.assoc z₀ z v) e ha hb (isInvertibleEdge_of_edge_eq (f := e.map (_ ≫ _)) (congrArg
        (fun φ : sectionsOver q v ⟶ _ => φ.app (op ⦋1⦌) e.edge)
        (restriction_comp (q := q) (rfl : z ≫ v = _) (rfl : z₀ ≫ z ≫ v = _))) he))
    (fun {a b} e he => isInvertibleEdge_of_restriction hq z₀ (fun _ => Set.univ)
      (fun y => let ⟨w, α, hα⟩ := hconsZ y; ⟨w, α, fun F hF _ _ l _ _ => hα F hF l⟩) rfl e
      (fun _ => trivial) (fun _ => trivial) he)
    hL (hasColimitsOfShape_sectionsOver hq hcp hFp v) (hasColimitsOfShape_sectionsOver hq hcs hFs v)
    (hasColimitsOfShape_sectionsOver hq hcp hFp _) (hasColimitsOfShape_sectionsOver hq hcs hFs _)
    (hasColimitsOfShape_sectionsOver hq hcs hFs _)
    (preservesColimitsOfShape_restriction hq hcp hFp z rfl)
    (preservesColimitsOfShape_restriction hq hcs hFs z rfl)
    (preservesColimitsOfShape_restriction hq hcs hFs z₀ rfl)
  exact ⟨hsurj, hff⟩

end InfinityCat.MarkedPair
