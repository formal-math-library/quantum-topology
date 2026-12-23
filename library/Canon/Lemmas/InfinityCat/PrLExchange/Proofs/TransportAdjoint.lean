import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.FurtherNotions.ModuleTensor.ToFibre

/-!
# The right adjoint of transport to a fibre

Let `q` be a family of presentable infinity-categories and colimit preserving transports, and let
`κ` be a cocone in its base with vertex `x`.  Transport along `κ`, from the family over the diagram
to the fibre over `x`, has a right adjoint over the diagram.  Its values are Cartesian.

## Main results

* `InfinityCat.exists_rightAdjoint_transport`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherNotions (IsTransportToFibre)

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

attribute [local instance] Adjunction.quasicategory_obj

variable {X Q : SSet.{u}} {q : X ⟶ Q} {x : Q _⦋0⦌}

/-- The edge of a cocone from a vertex of the diagram to the vertex of the cocone. -/
theorem exists_edge_of_cocone {L : SSet.{u}} {κ : L ⊗ Δ[1] ⟶ Q} (hκ : ι₁ ≫ κ = SSet.const x)
    (l : L _⦋0⦌) : ∃ f : Edge ((ι₀ ≫ κ).app _ l) x,
      SSet.yonedaEquiv.symm f.edge = lift (SSet.const l) (𝟙 Δ[1]) ≫ κ := by
  let f := (cylinderEdgeAt l).map κ
  refine ⟨Edge.mk f.edge f.src_eq (f.tgt_eq.trans ?_), ?_⟩
  · exact (congrArg (fun g : L ⟶ Q => g.app _ l) hκ).trans (const_app_vertex x l)
  · rw [← yonedaEquiv_symm_cylinderEdgeAt, SSet.yonedaEquiv.symm_apply_eq, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl

/-- Transport of a fibre along a cocone is a functor associated to the edge of the cocone. -/
theorem isAssociatedFunctor_of_isTransportToFibre {L : SSet.{u}} {κ : L ⊗ Δ[1] ⟶ Q} {l : L _⦋0⦌}
    (f : Edge ((ι₀ ≫ κ).app _ l) x)
    (hf : SSet.yonedaEquiv.symm f.edge = lift (SSet.const l) (𝟙 Δ[1]) ≫ κ)
    {T : (fibre q ((ι₀ ≫ κ).app _ l) : SSet.{u}) ⟶ fibre q x}
    (h : IsTransportToFibre q ((SSet.const l : _ ⟶ L) ▷ Δ[1] ≫ κ) (fibre q _).ι T) :
    IsAssociatedFunctor q f T := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  refine ⟨G, ⟨?_, hGc⟩, hG₀, hG₁⟩
  rw [hG, hf, ← Category.assoc]
  congr 1

/-- **Transport along a cocone has a right adjoint over the diagram**, with Cartesian values. -/
theorem exists_rightAdjoint_transport [Quasicategory Q] (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre q s : SSet.{u}))
    (htr : ∀ (s t : Q _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{u}) ⟶ fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T)
    {L Y : SSet.QCat.{u}} {κ : L.obj ⊗ Δ[1] ⟶ Q} (hκ : ι₁ ≫ κ = SSet.const x)
    {r : Y.obj ⟶ L.obj} {t : Y.obj ⟶ X} (sq : IsPullback t r q (ι₀ ≫ κ))
    [hE : Quasicategory (fibre q x : SSet.{u})]
    (I : Y ⟶ (⟨(fibre q x : SSet.{u}), hE⟩ : SSet.QCat.{u}))
    (hI : IsTransportToFibre q (r ▷ Δ[1] ≫ κ) t I.hom) :
    ∃ (G : timesQCat L ⟨(fibre q x : SSet.{u}), hE⟩ ⟶ Y)
      (adj : Adjunction (ObjectProperty.homMk (lift r I.hom) : Y ⟶ timesQCat L ⟨_, hE⟩) G),
      adj.IsOver r (fst L.obj (fibre q x : SSet.{u})) ∧
      ∀ e : (L.obj ⊗ (fibre q x : SSet.{u}) : SSet.{u}) _⦋1⦌,
        (fibre q x : SSet.{u}).IsInvertibleEdge e.2 →
          SSet.IsCartesianEdge r (G.hom.app _ e) := by
  have : Quasicategory L.obj := L.property
  have hr := hq.of_isPullback sq
  have := hr.1
  obtain ⟨G, adj, hG, hu, -, hcart⟩ := exists_rightAdjoint_over_of_fibres hr I
    (fun e he => (isInvertibleEdge_iff_edge _).1 (hI.isInvertibleEdge_app hq.1
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he))) fun l => by
    let a := fibreIsoOfIsPullback sq l
    obtain ⟨f, hf⟩ := exists_edge_of_cocone hκ l
    have hT : IsAssociatedFunctor q f (a.inv ≫ (fibre r l).ι ≫ I.hom) := by
      refine isAssociatedFunctor_of_isTransportToFibre f hf ?_
      have h := hI.comp_left (a.inv ≫ (fibre r l).ι)
      rw [← comp_whiskerRight_assoc, Category.assoc, Category.assoc, fibreIsoOfIsPullback_inv_ι,
        fibre_ι_comp, comp_const, Category.assoc] at h
      exact h
    obtain ⟨hs, hsp⟩ := hfib ((ι₀ ≫ κ).app _ l)
    obtain ⟨_, hxp⟩ := hfib x
    have hl : Quasicategory (fibre r l : SSet.{u}) := quasicategory_of_iso a.symm
    obtain ⟨σ, -, ⟨adj⟩⟩ := exists_section_terminalPart
      (hasTerminalArrows_of_preservesSmallColimits hsp hxp (htr _ _ f _ hT))
    exact ⟨hl, _, Adjunction.nonempty_iso_comp (A' := ⟨_, hl⟩) (B' := ⟨_, hE⟩) a (Iso.refl _) adj
      ((Iso.hom_inv_id_assoc a _).symm.trans (congrArg (a.hom ≫ ·) (Category.comp_id _).symm))
      rfl⟩
  have : InnerFibration (G.hom ≫ r) := by
    rw [hG]
    exact innerFibration_fst _ _
  obtain ⟨adj', -, hadj, -⟩ := exists_adjunction_isOver_of_unit (p := r)
    (F := (ObjectProperty.homMk (lift r I.hom) : Y ⟶ timesQCat L ⟨_, hE⟩)) (G := G)
    ((congrArg (_ ≫ ·) hG).trans (lift_fst _ _)) adj hu
  exact ⟨G, adj', by rwa [hG] at hadj, hcart⟩

end InfinityCat

end
