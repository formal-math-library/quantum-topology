import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.FreeResolution
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraColimits
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveAlgebrasAdjunction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UniversalArrowThroughEquivalence

/-!
# Connective algebras are algebras over themselves

Let restriction of algebras over themselves to the ground ring be fully faithful, with every
connective algebra over the ground ring in its image.  Then base change and restriction are an
adjunction between connective algebras, so every connective algebra over a semifree algebra is a
sifted colimit of base changes, and restriction is an equivalence on the maps out of it to
algebras over themselves.  Hence it has a universal arrow to an algebra over itself, a
quasi-isomorphism (Lurie, *Higher algebra*, Corollary 3.4.1.7 and Proposition 4.7.3.14).

## Main results

* `LanglandsSpectral.exists_siftedColimit_transport`
* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_of_connective`
* `LanglandsSpectral.exists_affine_connectiveAlgebra`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace LanglandsSpectral

/-- The connective algebras over the ground ring. -/
abbrev connectiveGroundAlgebras (k : Type u) [CommRing k] [Algebra ℚ k] :
    Set ((groundAlgebras k : SSet.{u + 1}) _⦋0⦌) :=
  {b | (groundAlgebras k).ι.app _ b ∈ connectiveAlgebras k}

variable {k : Type u} [Field k] [CharZero k]
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
  (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
  (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))
  (hG : InfinityCat.IsFullyFaithful (unitAlgebras k ≫ U))
  (hess : ∀ b ∈ connectiveGroundAlgebras k, ∃ (A₀ : (DGAlgebra k) _⦋0⦌)
    (e : Edge b ((unitAlgebras k ≫ U).app _ A₀)), InfinityCat.IsInvertibleEdge e)

include h₀ h₁ hH hG hess

/-- The connective algebras over the ground ring have small colimits. -/
theorem hasColimitsOfShape_connectiveGroundAlgebras {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) :
    HasColimitsOfShape L (InfinityCat.fullSubcomplex (groundAlgebras k : SSet.{u + 1})
      (connectiveGroundAlgebras k) : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_groundAlgebras k
  have := InfinityCat.quasicategory_fullSubcomplex (X := (groundAlgebras k : SSet.{u + 1}))
    (connectiveGroundAlgebras k)
  have hmem : ∀ A, (unitAlgebras k ≫ U).app _ A ∈ connectiveGroundAlgebras k := fun A =>
    mem_connectiveAlgebras_coreflection h₀ h₁ hH (mem_connectiveAlgebras_unitAlgebras A)
  let Φ : DGAlgebra k ⟶ (InfinityCat.fullSubcomplex (groundAlgebras k : SSet.{u + 1})
      (connectiveGroundAlgebras k) : SSet.{u + 1}) :=
    Subcomplex.lift (unitAlgebras k ≫ U) (range_le_fullSubcomplex _ hmem)
  have hΦ : InfinityCat.IsFullyFaithful Φ :=
    isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι _)
      (show InfinityCat.IsFullyFaithful (Φ ≫ _) by rw [Subcomplex.lift_ι]; exact hG)
  have hΦe : InfinityCat.IsEquivalence Φ := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj hΦ fun z => ?_
    have hz := (vertex_mem_fullSubcomplex_iff _).1 z.2
    obtain ⟨A, e, he⟩ := hess _ hz
    obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
    let e₂ : Edge (Φ.app _ A) z :=
      { edge := ⟨e'.edge, mem_fullSubcomplex_of_edge e' (hmem A) hz⟩
        src_eq := Subtype.ext e'.src_eq
        tgt_eq := Subtype.ext e'.tgt_eq }
    exact ⟨A, e₂, InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e₂.edge) rfl
      (isInvertibleEdge_fullSubcomplex _
        (InfinityCat.isInvertibleEdge_of_edge_eq (f := e') rfl he'))⟩
  exact hasColimitsOfShape_of_hasSmallColimits (hΦe.hasSmallColimits_iff.1
    ((isEquivalence_toAnimated (k := k)).hasSmallColimits_iff.2
      (hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
        animatedAlgebras.hasColimitsOfShape k hK))) hL

/-- **Connective algebras are sifted colimits of base changes.** -/
theorem exists_siftedColimit_transport (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {B : (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (hB : B.1 ∈ connectiveAlgebras k) :
    ∃ (J : SSet.{u + 1}) (_ : ∀ n, Small.{u} (J.obj n))
      (φ : J ⊗ Δ[1] ⟶
        (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1})),
      IsSifted J ∧ IsColimitCocone φ B ∧
        ∀ j : J _⦋0⦌, ∃ b ∈ connectiveGroundAlgebras k,
          ∃ c : Edge ((groundAlgebras k).ι.app _ b) ((ι₀ ≫ φ).app _ j).1,
            IsCoCartesianEdge (algebraFamilyProj k) c.edge := by
  have hQC := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  have hC : Quasicategory (groundAlgebras k : SSet.{u + 1}) := quasicategory_groundAlgebras k
  let v := algebraVertex R
  let F := InfinityCat.fibre (algebraFamilyProj k) v
  have hD : Quasicategory (F : SSet.{u + 1}) := quasicategory_fibre _ _
  let P := connectiveGroundAlgebras k
  let Q : Set ((F : SSet.{u + 1}) _⦋0⦌) := {x | x.1 ∈ connectiveAlgebras k}
  have := InfinityCat.quasicategory_fullSubcomplex (X := (groundAlgebras k : SSet.{u + 1})) P
  have := InfinityCat.quasicategory_fullSubcomplex (X := (F : SSet.{u + 1})) Q
  obtain ⟨T, hT, ⟨adj⟩⟩ := exists_adjunction_groundRestriction h₀ h₁ hH R
  obtain ⟨h, ⟨-, hh⟩, hh₀, hh₁⟩ := id hT
  -- the values of base change
  have hc : ∀ b, ∃ c : Edge ((groundAlgebras k).ι.app _ b) (F.ι.app _ (T.app _ b)),
      IsCoCartesianEdge (algebraFamilyProj k) c.edge := fun b =>
    ⟨MapEdge.component h hh₀ hh₁ b, hh b⟩
  have hTQ : ∀ b ∈ P, T.app _ b ∈ Q := fun b hb => by
    obtain ⟨A₀, e, he⟩ := hess b hb
    obtain ⟨η₀, hη₀, -⟩ := exists_cartesianEdge_unit_of_isInvertibleEdge h₀ h₁ hH e he
    obtain ⟨c, hc⟩ := hc b
    obtain ⟨A, η, hη⟩ := exists_cartesianEdge_unitAlgebras_of_free η₀ hη₀ c hc
    exact mem_connectiveAlgebras_of_isCartesianEdge η hη (mem_connectiveAlgebras_unitAlgebras A)
  have hUP : ∀ x ∈ Q, (F.ι ≫ U).app _ x ∈ P := fun x hx =>
    mem_connectiveAlgebras_coreflection h₀ h₁ hH hx
  let C : SSet.QCat.{u + 1} := ⟨(groundAlgebras k : SSet.{u + 1}), hC⟩
  let D : SSet.QCat.{u + 1} := ⟨(F : SSet.{u + 1}), hD⟩
  let adj' := adj.restrict (P := P) (Q := Q) hTQ hUP
  let iP := (InfinityCat.fullSubcomplex (groundAlgebras k : SSet.{u + 1}) P).ι
  let iQ := (InfinityCat.fullSubcomplex (F : SSet.{u + 1}) Q).ι
  let U' : (InfinityCat.fullSubcomplex (F : SSet.{u + 1}) Q : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex (groundAlgebras k : SSet.{u + 1}) P : SSet.{u + 1}) :=
    (fullQCatMap (C := D) (D := C) (ObjectProperty.homMk (F.ι ≫ U)) hUP).hom
  have hU' : U' ≫ iP = iQ ≫ F.ι ≫ U := fullQCatMap_ι _ _
  -- restriction is conservative
  have hcons : IsConservative U' := fun {x y} e he => by
    refine InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
      (isInvertibleEdge_fullSubcomplex _ (InfinityCat.isInvertibleEdge_of_edge_eq
        (f := e.map iQ) rfl (isInvertibleEdge_of_map_coreflection h₀ h₁ hH _ ?_)))
    exact InfinityCat.isInvertibleEdge_of_edge_eq (f := (e.map U').map iP)
      (congrArg (fun φ => φ.app _ e.edge) hU').symm (InfinityCat.IsInvertibleEdge.map he _)
  -- sifted colimits
  have hclosed : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → IsSifted L →
      ∀ (c : L ⊗ Δ[1] ⟶ (F : SSet.{u + 1})) x, IsColimitCocone c x →
        (∀ j : L _⦋0⦌, (ι₀ ≫ c).app _ j ∈ Q) → x ∈ Q := fun L hL hs c x hc hv =>
    mem_connectiveAlgebras_of_isColimitCocone R hL hs hc hv
  have hsift : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → IsSifted L →
      HasColimitsOfShape L (InfinityCat.fullSubcomplex (F : SSet.{u + 1}) Q : SSet.{u + 1}) := by
    intro L hL hs q
    obtain ⟨c, x, hc₀, hc⟩ := (algebraFamilyFibre_siftedColimits R hL hs).1 (q ≫ iQ)
    have hx : x ∈ Q := hclosed L hL hs c x hc fun j => by
      rw [hc₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 (q.app _ j).2
    have hr : ∀ z : (L ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌, c.app _ z ∈ Q := by
      rintro ⟨j, i⟩
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      fin_cases t
      · exact (congrArg (fun φ : L ⟶ (F : SSet.{u + 1}) => φ.app _ j) hc₀).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 (q.app _ j).2
      · refine (congrArg (fun φ : L ⟶ (F : SSet.{u + 1}) => φ.app _ j) hc.1).symm ▸ ?_
        exact (SSet.const_app_vertex x j).symm ▸ hx
    refine ⟨Subcomplex.lift c (range_le_fullSubcomplex c hr),
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, ?_,
      isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by rw [Subcomplex.lift_ι]; exact hc)⟩
    rw [← cancel_mono iQ, Category.assoc, Subcomplex.lift_ι, hc₀]
  have hUsift : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → IsSifted L →
      PreservesColimitsOfShape L U' := fun L hL hs c x hc => by
    have hd := preservesColimitsOfShape_fullSubcomplex_ι
      (algebraFamilyFibre_siftedColimits R hL hs).1 (hclosed L hL hs) c x hc
    have hd' := isColimitCocone_comp_groundRestriction h₀ h₁
      (fun z => (isCartesianEdge_algebraFamilyProj_iff k _).1 (hH z)) hL hs hd
    refine isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_
    rw [Category.assoc, hU']
    simp only [Category.assoc] at hd'
    exact (congrArg (IsColimitCocone _) (congrArg (fun φ => φ.app _ x) hU')).mpr hd'
  -- free resolutions
  have hpair : ∀ n, Small.{u} ((sset (ULift.{u + 1} Bool)).obj n) := fun n => by
    change Small.{u} (ULift.{u + 1} Bool)
    infer_instance
  obtain ⟨J, hJ, φ, hs, hφ, hfree⟩ := adj'.exists_siftedColimit_free.{u} hcons
    ((hasSmallFillers_algebraFamilyFibre R).fullSubcomplex Q)
    (hasColimitsOfShape_connectiveGroundAlgebras h₀ h₁ hH hG hess hpair) hsift hUsift
    ⟨B, (vertex_mem_fullSubcomplex_iff _).2 hB⟩
  refine ⟨J, hJ, φ ≫ iQ, hs, preservesColimitsOfShape_fullSubcomplex_ι
    (algebraFamilyFibre_siftedColimits R hJ hs).1 (hclosed J hJ hs) φ _ hφ, fun j => ?_⟩
  obtain ⟨b, hb⟩ := hfree j
  have hbP : b.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 b.2
  obtain ⟨c, hc⟩ := hc b.1
  have hval : F.ι.app _ (T.app _ b.1) = ((ι₀ ≫ φ ≫ iQ).app _ j).1 :=
    congrArg (fun z => z.1.1) hb.symm
  exact ⟨b.1, hbP, c.ofEq rfl hval, hc⟩

/-- **Restriction is an equivalence on the maps out of a connective algebra to algebras over
themselves.** -/
theorem isHomotopyEquivalence_mapSpaceMap_of_connective
    {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (hB : B ∈ connectiveAlgebras k)
    (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B ((unitAlgebras k).app _ y)) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_groundAlgebras k
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((algebraFamilyProj k).app _ B)
  let B' : (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨B, (vertex_mem_fibre_iff _ _ _).2 hR.symm⟩
  obtain ⟨J, hJ, φ, hs, hφ, hfree⟩ :=
    exists_siftedColimit_transport h₀ h₁ hH hG hess R (B := B') hB
  refine isHomotopyEquivalence_mapSpaceMap_of_isColimitCocone U
    (isColimitCocone_comp_algebraFamilyFibre hJ hs hφ)
    (isColimitCocone_comp_groundRestriction h₀ h₁
      (fun z => (isCartesianEdge_algebraFamilyProj_iff k _).1 (hH z)) hJ hs hφ) _ fun j => ?_
  obtain ⟨b, hb, c, hc⟩ := hfree j
  obtain ⟨A₀, e, he⟩ := hess b hb
  obtain ⟨η₀, hη₀, ⟨u₀⟩⟩ := exists_cartesianEdge_unit_of_isInvertibleEdge h₀ h₁ hH e he
  exact isHomotopyEquivalence_mapSpaceMap_of_free h₀ h₁ hH hG η₀ hη₀ u₀ c hc y

/-- **Every connective algebra has a universal arrow to an algebra over itself, a
quasi-isomorphism.** -/
theorem exists_affine_connectiveAlgebra
    {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (hB : B ∈ connectiveAlgebras k) :
    ∃ (A : (DGAlgebra k) _⦋0⦌) (η : Edge B ((unitAlgebras k).app _ A)),
      IsUniversalArrow (unitAlgebras k) η ∧
        IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_groundAlgebras k
  have := quasicategory_dgAlgebra k
  obtain ⟨A, e, he⟩ := hess _ (mem_connectiveAlgebras_coreflection h₀ h₁ hH hB)
  obtain ⟨η, hη, hη'⟩ := exists_isUniversalArrow_through_equivalence hG
    (isHomotopyEquivalence_mapSpaceMap_of_connective h₀ h₁ hH hG hess hB) e he
  exact ⟨A, η, hη, (isCartesianEdge_algebraFamilyProj_iff k _).1
    (isCartesianEdge_of_map_coreflection h₀ h₁ hH η hη')⟩

end LanglandsSpectral

end
