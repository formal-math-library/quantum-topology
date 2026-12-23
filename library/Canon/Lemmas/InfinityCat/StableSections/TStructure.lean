import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.TStructureTransfer
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# t-structures on coCartesian sections over a point

For a coCartesian fibration with stable fibres, exact transports and t-structures on the fibres,
whose connective parts every transport respects and whose coconnective parts the transports along
a diagram respect, the coCartesian sections of the diagram have a t-structure, computed value by
value.

## Main results

* `InfinityCat.isTStructure_coCartesianSections`: the t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {q : X ⟶ S} {M : K ⟶ S}
  {P Q : Set (X _⦋0⦌)}

/-- **The t-structure on coCartesian sections.** -/
theorem isTStructure_coCartesianSections (hq : IsCoCartesianFibration q)
    (ht : ∀ k, IsTStructure (fibre q (M.app _ k) : SSet.{u}) (fibreMembers q P (M.app _ k))
      (fibreMembers q Q (M.app _ k)))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hQ : ∀ (e : X _⦋1⦌) (a : K _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = M.app _ a →
      X.δ 1 e ∈ Q → X.δ 0 e ∈ Q)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hlim : ∀ s (d : (Λ[2, 2] : SSet.{u}) ⟶ (fibre q s : SSet.{u})),
      ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
        (x : (fibre q s : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x)
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v →
        IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v))
    (ev : ∀ k, (coCartesianSections q (fst K Δ[0] ≫ M) : SSet.{u}) ⟶
      (fibre q (M.app _ k) : SSet.{u}))
    (hev : ∀ k, ev k ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q _ k) :
    IsTStructure (coCartesianSections q (fst K Δ[0] ≫ M) : SSet.{u})
      {v | ∀ k, (ev k).app _ v ∈ fibreMembers q P (M.app _ k)}
      {v | ∀ k, (ev k).app _ v ∈ fibreMembers q Q (M.app _ k)} := by
  have := hq.1
  let C : Set (((ihom K).obj X) _⦋0⦌) :=
    {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}
  have hC : ∀ v ∈ (sections q M).obj (op ⦋0⦌), (v ∈ C ↔
      ∀ e, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)) := fun _ _ => Iff.rfl
  have hC' : ∀ v ∈ (sections q M).obj (op ⦋0⦌), (v ∈ C ↔ ∀ e ∈ Set.univ,
      IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)) := fun v hv =>
    (hC v hv).trans ⟨fun h e _ => h e, fun h e => h e trivial⟩
  have hsec : IsStableCategory (fullSections q M C : SSet.{u}) :=
    isStableCategory_fullSections hq hst hlim hcol hF hC'
  have hF' : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F := fun f =>
    let ⟨F, hF, hFc, _⟩ := hF f
    ⟨F, hF, hFc⟩
  have hV : ∀ k, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (fullSectionsValue q M C k) :=
    fun k h x hh => (isColimitCocone_fullSections_iff hq hcol hF' hC' hh.1).1 hh k
  obtain ⟨o, ho, hok⟩ := exists_isZeroVertex_fullSections hq (fun s => (hst s).exists_zero)
    (isFibreZero_of_isCoCartesianEdge hq fun f =>
      let ⟨F, hF, _, hF₀⟩ := hF f
      ⟨F, hF, hF₀⟩) M C fun x _ hx e => by
      rw [Equiv.symm_apply_apply]
      exact hx e
  have hV₀ : ∀ k v, IsZeroVertex (fullSections q M C : SSet.{u}) v →
      IsZeroVertex (fibre q (M.app _ k) : SSet.{u}) ((fullSectionsValue q M C k).app _ v) :=
    fun k v hv => isZeroVertex_fullSectionsValue ho
      (fun j => IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok j)) hv k
  have h := isTStructure_fullSections hq ht hP hQ (fun a => hF (a.map M)) hC hsec hV hV₀
  let φ := fullSectionsIsoCoCartesianSections q M
  have := hsec.quasicategory
  have : Quasicategory (coCartesianSections q (fst K Δ[0] ≫ M) : SSet.{u}) :=
    quasicategory_of_iso φ
  have he : ∀ k, φ.inv ≫ fullSectionsValue q M C k = ev k := fun k => by
    rw [fullSectionsValue_eq_iso_hom_comp q M k (hev k), Iso.inv_hom_id_assoc]
  have hpre : ∀ R : Set (X _⦋0⦌),
      φ.inv.app _ ⁻¹' valueMembers q M C R =
        {v | ∀ k, (ev k).app _ v ∈ fibreMembers q R (M.app _ k)} := fun R =>
    Set.ext fun v => forall_congr' fun k => by rw [← he]; rfl
  have := h.preimage (isEquivalence_of_isIso_map φ.inv)
  rwa [hpre, hpre] at this

end InfinityCat
