import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Transport in a family is an equivalence as soon as it is one on underlying categories

In a coCartesian family of symmetric monoidal infinity-categories over `S` transport along an
edge of `S` is a symmetric monoidal functor between the fibres.  So if transport along the edge is
an equivalence at `{*, 1}`, it is one at every pointed finite set.

## Main results

* `InfinityCat.IsCoCartesianFamily.isEquivalence_transport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- Whether every functor associated to an edge is an equivalence depends only on the edge. -/
theorem forall_isAssociatedFunctor_isEquivalence_of_edge_eq {p : X ⟶ S} {a b a' b' : S _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge)
    (he : ∀ F, IsAssociatedFunctor p e F → IsEquivalence F) :
    ∀ F, IsAssociatedFunctor p e' F → IsEquivalence F := by
  obtain rfl : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- **Transport along an edge of the parameters is an equivalence over every pointed finite set if
some transport along it is one over `{*, 1}`.** -/
theorem IsCoCartesianFamily.isEquivalence_transport [Quasicategory S]
    {q : X ⟶ S ⊗ NFin.{u}} (hq : IsCoCartesianFamily q) {s t : S _⦋0⦌} {f : Edge s t}
    (h₁ : ∃ F, IsAssociatedFunctor (familyAt q (NFin.pt 1)) f F ∧ IsEquivalence F)
    {a b : (S ⊗ NFin.{u} : SSet.{u}) _⦋0⦌} {e : Edge a b} {v : NFin.{u} _⦋0⦌}
    (he : e.edge = (f.edge, NFin.{u}.σ 0 v))
    {F : (fibre q a : SSet.{u}) ⟶ fibre q b} (hF : IsAssociatedFunctor q e F) :
    IsEquivalence F := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hqq : lift (q ≫ fst S NFin.{u}) (q ≫ snd S NFin.{u}) = q := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hq' : IsCoCartesianFibration (lift (q ≫ fst S NFin.{u}) (q ≫ snd S NFin.{u})) :=
    hqq.symm ▸ hq.1
  have := hq.1.1
  have : ∀ x, Quasicategory (fibre q x : SSet.{u}) := quasicategory_fibre q
  obtain ⟨G, T, hG₁, hG₂, hG₀, hT, hGc⟩ := hq'.exists_fibre_transport f
  have hTm := (hq'.isAssociatedFunctor_isSymMonFunctor_of_transport hG₁ hG₂ hG₀ hT hGc).2
  rw [hqq] at hGc
  -- over every pointed finite set `T` is the transport
  let σs : NFin.{u} ⟶ S ⊗ NFin.{u} := lift (SSet.const s) (𝟙 _)
  let σt : NFin.{u} ⟶ S ⊗ NFin.{u} := lift (SSet.const t) (𝟙 _)
  have sqs : CategoryTheory.IsPullback _ _ q σs := isPullback_familyFibre q s
  have sqt : CategoryTheory.IsPullback _ _ q σt := isPullback_familyFibre q t
  let E (w : NFin.{u} _⦋0⦌) : Edge (σs.app _ w) (σt.app _ w) :=
    Edge.mk (f.edge, NFin.{u}.σ 0 w)
      (Prod.ext (f.src_eq.trans (const_app_vertex s w).symm)
        (δ_comp_σ_succ_apply (i := (0 : Fin 1)) w))
      (Prod.ext (f.tgt_eq.trans (const_app_vertex t w).symm)
        (δ_comp_σ_self_apply (i := (0 : Fin 1)) w))
  have key : ∀ w, ∀ H, IsAssociatedFunctor q (E w) H → (IsEquivalence H ↔
      IsEquivalence (fibreMap T hTm.1 w)) := fun w H hH => by
    let j := (fibreIsoOfIsPullback sqs w).inv ≫ (fibre _ w).ι
    have hj : j ≫ (fibre (q ≫ fst S NFin.{u}) s).ι = (fibre q (σs.app _ w)).ι :=
      (Category.assoc _ _ _).trans (fibreIsoOfIsPullback_inv_ι sqs w)
    have hsym : SSet.yonedaEquiv.symm (E w).edge =
        lift (SSet.yonedaEquiv.symm f.edge) (SSet.const w) := by
      refine (Equiv.symm_apply_eq _).2 (Prod.ext ?_ (yonedaEquiv_const_one w).symm)
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv f.edge).symm
    have hC : IsAssociatedFunctor q (E w) ((fibreIsoOfIsPullback sqs w).inv ≫
        fibreMap T hTm.1 w ≫ (fibreIsoOfIsPullback sqt w).hom) := by
      refine ⟨j ▷ Δ[1] ≫ G, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
      · rw [hsym]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, lift_fst]
          rw [hG₁, whiskerRight_snd_assoc]
        · simp only [Category.assoc, lift_snd]
          rw [hG₂, whiskerRight_fst_assoc, comp_const]
          change fst _ _ ≫ ((fibreIsoOfIsPullback sqs w).inv ≫ (fibre _ w).ι) ≫ _ = _
          rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
      · rw [lift_whiskerRight_assoc, const_comp]
        exact hGc _
      · rw [ι₀_comp_assoc, hG₀, hj]
      · rw [ι₁_comp_assoc, hT]
        simp only [j, Category.assoc, fibreIsoOfIsPullback_hom_ι]
        rw [← Category.assoc (fibreMap T hTm.1 w), Straightening.fibreMap_ι, Category.assoc]
    have hne := hH.areNaturallyEquivalent hq.1 rfl hC
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := (h.of_areNaturallyEquivalent hne).iso_comp_iso (fibreIsoOfIsPullback sqs w)
        (fibreIsoOfIsPullback sqt w).symm
      simpa using h'
    · exact ((h.iso_comp_iso (fibreIsoOfIsPullback sqs w).symm
        (fibreIsoOfIsPullback sqt w))).of_areNaturallyEquivalent hne.symm
  have hex := fun w => hq.1.exists_isAssociatedFunctor (E w)
  -- at `{*, 1}` it is the given equivalence
  have hone : IsEquivalence (fibreMap T hTm.1 (NFin.pt 1)) := by
    obtain ⟨F₁, hF₁, hF₁e⟩ := h₁
    let g₁ : S ⟶ S ⊗ NFin.{u} := lift (𝟙 S) (SSet.const (NFin.pt.{u} 1))
    have sq₁ : CategoryTheory.IsPullback _ _ q g₁ := isPullback_familyAt q (NFin.pt 1)
    obtain ⟨H, hH⟩ := hq.1.exists_isAssociatedFunctor (f.map g₁)
    have hne := hF₁.areNaturallyEquivalent (hq.1.of_isPullback sq₁) rfl (hH.of_isPullback sq₁)
    have hHe : IsEquivalence H := by
      have h' := (hF₁e.of_areNaturallyEquivalent hne).iso_comp_iso
        (fibreIsoOfIsPullback sq₁ s).symm (fibreIsoOfIsPullback sq₁ t)
      simpa using h'
    have hall := forall_isAssociatedFunctor_isEquivalence_of_edge_eq (e := f.map g₁)
      (e' := E (NFin.pt 1))
      (Prod.ext rfl (const_app_one (NFin.pt.{u} 1) f.edge))
      fun H' hH' => hHe.of_areNaturallyEquivalent (hH.areNaturallyEquivalent hq.1 rfl hH')
    obtain ⟨K, hK⟩ := hex (NFin.pt 1)
    exact (key _ K hK).1 (hall K hK)
  have := (hq.2 s).isCoCartesianFibration.1
  have := (hq.2 t).isCoCartesianFibration.1
  have hv := ((hTm.isEquivalence_of_underlying (hq.2 s) (hq.2 t) hone).isEquivalenceOver
    (hq.2 s).isCoCartesianFibration (hq.2 t).isCoCartesianFibration
      hTm.1).isEquivalence_fibreMap v
  exact forall_isAssociatedFunctor_isEquivalence_of_edge_eq (e := E v) he.symm
    (fun H hH => (key v H hH).2 hv) F hF

end InfinityCat
