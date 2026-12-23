import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsLocality
import Canon.Lemmas.InfinityCat.PairingDescent

/-!
# Descent to a base with a pairing

If restriction of sections along `j` is fully faithful and sections descend along `j ≫ r`, they
descend along `r`.  When the source of `r` has a pairing, restriction along `j` is fully faithful
as soon as sections descend along the bases of the cones of the pairing.

## Main results

* `InfinityCat.MarkedPair.Descends.of_isFullyFaithful`
* `InfinityCat.MarkedPair.Descends.of_pairing`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S T T' K L C : SSet.{u}} {q : E ⟶ S} {v : K ⟶ S}

/-- **Descent from a fully faithful restriction.**  If sections descend along `j ≫ r` and
restriction along `j` is fully faithful, they descend along `r`. -/
theorem Descends.of_isFullyFaithful (hq : InnerFibration q) (r : L ⟶ K) (j : C ⟶ L)
    {g : L ⊗ T ⟶ S} {t : T _⦋0⦌} {g' : C ⊗ T' ⟶ S} {t' : T' _⦋0⦌}
    (hg : baseAt g t = r ≫ v) (hg' : baseAt g' t' = j ≫ r ≫ v)
    {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    (hF : C ◁ F ≫ sectionFamily q g' t' = j ▷ _ ≫ sectionFamily q g t) (hff : IsFullyFaithful F)
    (h : Descends q v (j ≫ r)) : Descends q v r := by
  have := quasicategory_sectionsAt (g := g) (t := t) hq
  have := quasicategory_sectionsAt (g := g') (t := t') hq
  have := quasicategory_sectionsOver hq v
  obtain ⟨R, hR⟩ := exists_restrict (q := q) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := g) (t' := t) r (by rw [baseAt_fst, hg])
  have hRF : IsEquivalence (R ≫ F) := (Descends.iff_isEquivalence hq (baseAt_fst v)
    (by rw [hg', Category.assoc]) (whiskerLeft_comp_sectionFamily hR hF)).2 h
  have hF' : IsEquivalence F := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj hff fun d => ?_
    obtain ⟨-, -, G, -, H, h₀, h₁, hH⟩ := id hRF
    refine ⟨R.app _ (G.app _ d), MapEdge.component H h₀ h₁ d, ?_⟩
    exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H))) rfl (hH d)
  exact (Descends.iff_isEquivalence hq (baseAt_fst v) hg hR).1
    (IsEquivalence.of_comp_right hF' hRF)

/-- **Descent to a base with a pairing.**  Sections descend along `r` when they descend along
`j ≫ r` and along the bases of the cones that the pairing forms on `j`. -/
theorem Descends.of_pairing [Quasicategory S] [Quasicategory L] (hq : IsCoCartesianFibration q)
    (μ : L ⊗ L ⟶ L) (α β : (L ⊗ L) ⊗ Δ[1] ⟶ L) (α₀ : ι₀ ≫ α = fst L L) (α₁ : ι₁ ≫ α = μ)
    (β₀ : ι₀ ≫ β = snd L L) (β₁ : ι₁ ≫ β = μ) (r : L ⟶ K) (j : C ⟶ L)
    (hright : ∀ l : L _⦋0⦌, Descends q (pairingConeRight β β₀ j l ≫ r ≫ v) (cylinderCone.base C))
    (hleft : ∀ x : C _⦋0⦌,
      Descends q (pairingConeLeft α α₀ j (j.app _ x) ≫ r ≫ v) (cylinderCone.base C))
    (h : Descends q v (j ≫ r)) : Descends q v r := by
  let g : L ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ r ≫ v
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hg' : baseAt (j ▷ (Δ[0] : SSet.{u}) ≫ g) t = j ≫ r ≫ v := by
    rw [whiskerRight_fst_assoc, baseAt_fst]
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := j ▷ (Δ[0] : SSet.{u}) ≫ g) (t := t) hq.1
  refine Descends.of_isFullyFaithful hq.1 r j (g := g) (t := t) (baseAt_fst _) hg'
    (F := fibreMap (coCartesianSectionsRestrict q g j)
      (coCartesianSectionsRestrict_proj q g j) t)
    (by simpa only [sectionFamily_eq_family] using whiskerLeft_fibreMap_restrict_family q g j t)
    (isFullyFaithful_iff.2 fun a b => ?_) h
  have hv : ∀ a : (sectionsAt q g t : SSet.{u}) _⦋0⦌,
      InfinityCat.sectionsAt.value q g t a ≫ q = r ≫ v := fun a => by
    rw [InfinityCat.sectionsAt.value_comp a, InfinityCat.sectionsAt.base, lift_fst_assoc,
      Category.id_comp]
  refine isHomotopyEquivalence_mapSpaceMap_coCartesianSectionsRestrict_of_pairing hq μ α β α₀ α₁
    β₀ β₁ j g t a b (fun l => ?_) fun x => ?_
  · refine isLocalAlong_sectionArrows_of_descends hq ((hv a).trans (hv b).symm)
      (InfinityCat.sectionsAt.isCoCartesianEdge_value a)
      (InfinityCat.sectionsAt.isCoCartesianEdge_value b) (cylinderCone.base C) _ ?_
    rw [hv a]
    exact hright l
  · refine isLocalAlong_sectionArrows_of_descends hq ((hv a).trans (hv b).symm)
      (InfinityCat.sectionsAt.isCoCartesianEdge_value a)
      (InfinityCat.sectionsAt.isCoCartesianEdge_value b) (cylinderCone.base C) _ ?_
    rw [hv a]
    exact hleft x

end InfinityCat.MarkedPair

end
