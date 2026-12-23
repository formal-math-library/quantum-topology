import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.PairingDescent

/-!
# Full faithfulness of restriction along a diagram in a base with a pairing

Restriction of the coCartesian sections without parameters along a diagram in a base with a
pairing is fully faithful when the arrows between any two sections have descent along the cones
of the pairing.

## Main results

* `InfinityCat.existsUnique_of_edge_eq`: coproducts depend only on the edges of their legs.
* `InfinityCat.MapEdge.component_whiskerRight`: components of a restricted homotopy.
* `InfinityCat.isFullyFaithful_coCartesianSectionsRestrict_of_pairing`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet (edgeClass)

noncomputable section

namespace InfinityCat

/-- The components of a restricted homotopy are those of the homotopy. -/
theorem MapEdge.component_whiskerRight {K' K X : SSet.{u}} {f g : K ⟶ X} {f' g' : K' ⟶ X}
    (F : K' ⟶ K) (H : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (h₀' : ι₀ ≫ F ▷ Δ[1] ≫ H = f') (h₁' : ι₁ ≫ F ▷ Δ[1] ≫ H = g') (x : K' _⦋0⦌) :
    (component (F ▷ Δ[1] ≫ H) h₀' h₁' x).edge = (component H h₀ h₁ (F.app _ x)).edge := by
  rw [component_edge, component_edge, ← σ_naturality_apply]
  rfl

/-- Being a coproduct depends only on the edges of the legs. -/
theorem existsUnique_of_edge_eq {X : SSet.{u}} {a b m a' b' m' : X _⦋0⦌} (e₁ : Edge a m)
    (e₂ : Edge b m) (e₁' : Edge a' m') (e₂' : Edge b' m') (h₁ : e₁.edge = e₁'.edge)
    (h₂ : e₂.edge = e₂'.edge)
    (hw : ∀ (z : X _⦋0⦌) (p₁ : hoObj a ⟶ hoObj z) (p₂ : hoObj b ⟶ hoObj z),
      ∃! t, edgeClass e₁ ≫ t = p₁ ∧ edgeClass e₂ ≫ t = p₂)
    (z : X _⦋0⦌) (p₁ : hoObj a' ⟶ hoObj z) (p₂ : hoObj b' ⟶ hoObj z) :
    ∃! t, edgeClass e₁' ≫ t = p₁ ∧ edgeClass e₂' ≫ t = p₂ := by
  obtain rfl : a = a' := by rw [← e₁.src_eq, ← e₁'.src_eq, h₁]
  obtain rfl : b = b' := by rw [← e₂.src_eq, ← e₂'.src_eq, h₂]
  obtain rfl : m = m' := by rw [← e₁.tgt_eq, ← e₁'.tgt_eq, h₁]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact hw z p₁ p₂

variable {B E K L : SSet.{u}} {q : E ⟶ B}

/-- **Restriction of sections along a diagram in a base with a pairing is fully faithful** when
the arrows between any two coCartesian sections have descent along the cones of the pairing. -/
theorem isFullyFaithful_coCartesianSectionsRestrict_of_pairing [Quasicategory B] [Quasicategory L]
    (hq : IsCoCartesianFibration q) (μ : L ⊗ L ⟶ L) (α β : (L ⊗ L) ⊗ Δ[1] ⟶ L)
    (α₀ : ι₀ ≫ α = fst L L) (α₁ : ι₁ ≫ α = μ) (β₀ : ι₀ ≫ β = snd L L) (β₁ : ι₁ ≫ β = μ)
    (j : K ⟶ L) (v : L ⊗ (Δ[0] : SSet.{u}) ⟶ B)
    (hcones : ∀ (A A' : L ⟶ E), A ≫ q = sectionsAt.base v (stdSimplex.obj₀Equiv.symm 0) →
      A' ≫ q = sectionsAt.base v (stdSimplex.obj₀Equiv.symm 0) →
      (∀ e, IsCoCartesianEdge q (A.app _ e)) → (∀ e, IsCoCartesianEdge q (A'.app _ e)) →
      (∀ l, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
          Over.mk (cylinderCone.base K ≫ pairingConeRight β β₀ j l) ⟶
            Over.mk (pairingConeRight β β₀ j l)) (Over.mk (sectionArrows.proj q A A'))) ∧
        ∀ x : K _⦋0⦌, IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
          Over.mk (cylinderCone.base K ≫ pairingConeLeft α α₀ j (j.app _ x)) ⟶
            Over.mk (pairingConeLeft α α₀ j (j.app _ x)))
          (Over.mk (sectionArrows.proj q A A'))) :
    IsFullyFaithful (coCartesianSectionsRestrict q v j) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let F := coCartesianSectionsRestrict q v j
  have hF := coCartesianSectionsRestrict_proj q v j
  have := hq.1
  have := HomInitial.quasicategory_point.{u}
  have := quasicategory_coCartesianSections_of_innerFibration q v
  have := quasicategory_coCartesianSections_of_innerFibration q (j ▷ (Δ[0] : SSet.{u}) ≫ v)
  let i := (fibre (coCartesianSectionsProj q v) pt).ι
  let i' := (fibre (coCartesianSectionsProj q (j ▷ (Δ[0] : SSet.{u}) ≫ v)) pt).ι
  have : IsIso i := isIso_fibre_ι_point _ pt
  have : IsIso i' := isIso_fibre_ι_point _ pt
  have := quasicategory_of_iso (asIso i).symm
  have := quasicategory_of_iso (asIso i').symm
  have hff : IsFullyFaithful (fibreMap F hF pt) := isFullyFaithful_iff.2 fun a b =>
    isHomotopyEquivalence_mapSpaceMap_coCartesianSectionsRestrict_of_pairing hq μ α β α₀ α₁ β₀ β₁
      j v pt a b
      (hcones _ _ (sectionsAt.value_comp a) (sectionsAt.value_comp b)
        (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)).1
      (hcones _ _ (sectionsAt.value_comp a) (sectionsAt.value_comp b)
        (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)).2
  have e : F = inv i ≫ fibreMap F hF pt ≫ i' := by
    rw [fibreMap, Subcomplex.lift_ι, IsIso.inv_hom_id_assoc]
  change IsFullyFaithful F
  rw [e]
  have hi : IsFullyFaithful (inv i) := (isEquivalence_of_isIso (inv i)).isFullyFaithful_mapSpace
  have hi' : IsFullyFaithful i' := (isEquivalence_of_isIso i').isFullyFaithful_mapSpace
  exact isFullyFaithful_comp_of_quasicategory hi (isFullyFaithful_comp_of_quasicategory hff hi')

end InfinityCat

end
