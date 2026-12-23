import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ClosedParam
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorGluing
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorSignature
import Canon.Lemmas.FurtherTheory.SignatureCircle.ComponentwiseBounding

/-!
# Signatures and the classes of 2-morphisms

Two representatives of 2-morphisms with diffeomorphic bordisms are compared over one component of
the closed-up 3-manifold at a time.  The parts of the two bounding 4-manifolds over the component
have interiors, whose difference is a class of closed 4-manifolds.  If all these differences
vanish, the two representatives are of one class.  Where the signature determines the classes of
closed 4-manifolds, it is enough that the signatures of the parts agree.

## Main definitions

* `FurtherTheory.SignatureCircle.AreInteriors x y φ D F G`: the fillings `F` and `G` are the
  interiors of the parts over `D` and over its image.

## Main results

* `FurtherTheory.SignatureCircle.exists_areInteriors`: there are such interiors over every
  component.
* `FurtherTheory.SignatureCircle.mk_eq_mk_of_delta_eq_zero`: representatives whose interiors have
  difference zero are of one class.
* `FurtherTheory.SignatureCircle.weightsDetermine`: signatures determine the classes of
  2-morphisms if they determine those of closed 4-manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace
open BordismB BordismB.CSig BordismPresentation.Signature

noncomputable section

namespace FurtherTheory.SignatureCircle

/-- A set of values of a bijection, parametrised by way of the arguments. -/
theorem mem_iff_mem_range_comp {α β γ : Type*} {φ : α → β} (hφ : Bijective φ) {e : γ → α}
    {S : Set β} (h : ∀ p, φ p ∈ S ↔ p ∈ range e) (z : β) : z ∈ S ↔ z ∈ range (φ ∘ e) := by
  obtain ⟨p, rfl⟩ := hφ.surjective z
  rw [h, range_comp, hφ.injective.mem_set_image]

variable {A B : CSig.Obj} {f g : CSig.Hom A B}

/-- The closed-up 3-manifold of a representative is locally connected. -/
theorem locallyConnectedSpace_closed (x : TwoHom f g) :
    LocallyConnectedSpace x.closed.carrier := by
  let J := (𝓡∂ 1).prod (𝓡∂ (1 + 1))
  have : LocallyPathConnectedSpace (range J) := J.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    J.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) x.closed.carrier

/-- The fillings `F` and `G` are the interiors of the parts of the bounding 4-manifolds of `x` and
`y` over the set `D` of the closed-up 3-manifold and over its image under `φ`. -/
def AreInteriors (x y : TwoHom f g) (φ : x.closed.carrier → y.closed.carrier)
    (D : Set x.closed.carrier) {Y : ClosedOrientedManifold 3} (F G : Filling Y) : Prop :=
  ∃ (e : Y.carrier → x.closed.carrier) (U : Opens x.bounding.carrier)
    (U' : Opens y.bounding.carrier) (j : F.carrier → x.bounding.carrier)
    (j' : G.carrier → y.bounding.carrier),
    (IsLocalDiffeomorph (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ e ∧ Injective e ∧ range e = D) ∧
    (IsClosed (U : Set x.bounding.carrier) ∧ ∀ p, p ∈ x.bounding.boundaryPart U ↔ p ∈ D) ∧
    (IsClosed (U' : Set y.bounding.carrier) ∧
      ∀ p, φ p ∈ y.bounding.boundaryPart U' ↔ p ∈ D) ∧
    IsInterior x.bounding U e F j ∧ IsInterior y.bounding U' (φ ∘ e) G j'

/-- **The parts over every component have interiors.** -/
theorem exists_areInteriors {x y : TwoHom f g}
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier)
    (hφ : x.closed.orientation.Preserves y.closed.orientation φ) (q : x.closed.carrier) :
    ∃ (Y : ClosedOrientedManifold 3) (_ : Nonempty Y.carrier) (F G : Filling Y),
      AreInteriors x y φ (connectedComponent q) F G := by
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier :=
    ⟨x.bounding.isInteriorPoint_boundary⟩
  have := locallyConnectedSpace_closed x
  have hD : IsClopen (connectedComponent q) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨Y, e, he, hei, heo, her⟩ := exists_closedParam finrank_closedModel x.closed.orientation hD
  have hYn : Nonempty Y.carrier := by
    obtain ⟨v, -⟩ : q ∈ range e := her.ge mem_connectedComponent
    exact ⟨v⟩
  obtain ⟨U, hU, hUi⟩ := x.componentwise.exists_opens_preimage_eq hD
  obtain ⟨U', hU', hUi'⟩ :=
    y.componentwise.exists_opens_preimage_eq (hD.preimage φ.symm.continuous)
  have hUD : ∀ p, p ∈ x.bounding.boundaryPart U ↔ p ∈ connectedComponent q := Set.ext_iff.1 hUi
  have hUD' : ∀ p, φ p ∈ y.bounding.boundaryPart U' ↔ p ∈ connectedComponent q := fun p =>
    (Set.ext_iff.1 hUi' (φ p)).trans (by simp)
  obtain ⟨F, j, hF⟩ := exists_isInterior x.bounding finrank_closedModel he hei heo hU
    fun p => by rw [hUD, her]
  obtain ⟨G, j', hG⟩ := exists_isInterior y.bounding finrank_closedModel
    (fun v => (he v).comp _ _ (φ.isLocalDiffeomorph _)) (φ.injective.comp hei)
    (fun v => (hφ _).comp (heo v) (φ.mdifferentiable (by simp) _)
      ((he v).mdifferentiableAt (by simp))) hU'
    (mem_iff_mem_range_comp φ.bijective fun p => (hUD' p).trans (by rw [her]))
  exact ⟨Y, hYn, F, G, e, U, U', j, j', ⟨he, hei, her⟩, ⟨hU, hUD⟩, ⟨hU', hUD'⟩, hF, hG⟩

/-- Interiors of parts with equal signatures differ by a class of signature zero. -/
theorem AreInteriors.signatureHom_delta_eq_zero {x y : TwoHom f g}
    {φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier} (hs : SameSignatures x y φ)
    {D : Set x.closed.carrier} {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier]
    {F G : Filling Y} (h : AreInteriors x y φ D F G) : signatureHom (F.delta G) = 0 := by
  obtain ⟨e, U, U', j, j', ⟨-, -, her⟩, ⟨hU, hUD⟩, ⟨hU', hUD'⟩, hF, hG⟩ := h
  obtain ⟨s, hsU⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  exact signatureHom_delta_eq_zero_of_isInterior finrank_closedModel hU hU'
    (fun p => by rw [hUD, her])
    (mem_iff_mem_range_comp φ.bijective fun p => (hUD' p).trans (by rw [her])) hF hG hsU
    ((hs U U' hU hU' (fun p => by rw [hUD, hUD']) s).1 hsU)

/-- The model of closed 4-manifolds inside that of the glued bounding manifolds, as a chart. -/
def gluedModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
    (ModelProd (EuclideanHalfSpace 1) SignatureQuadric.ClosedModel) :=
  EuclideanHalfSpace.expChart (3 + 1) ≫ₕ SignatureQuadric.fourModel

/-- Bounding manifolds whose interiors have difference zero over every component are cobordant. -/
theorem isCobordant_of_delta_eq_zero {x y : TwoHom f g}
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.closed.carrier)
    (hφ : x.closed.orientation.Preserves y.closed.orientation φ)
    (h : ∀ q, ∃ (Y : ClosedOrientedManifold 3) (_ : Nonempty Y.carrier) (F G : Filling Y),
      AreInteriors x y φ (connectedComponent q) F G ∧ F.delta G = 0) :
    x.bounding.IsCobordant y.bounding φ := by
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier :=
    ⟨x.bounding.isInteriorPoint_boundary⟩
  obtain ⟨V, _, _, _, _, _, _, oV, k, k', hseam⟩ :=
    x.bounding.exists_isSeamGluing y.bounding φ hφ
  refine ⟨V, _, _, ‹_›, oV, k, k', hseam, ?_⟩
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1)))) = 4 := by
    rw [Module.finrank_prod, finrank_closedModel, finrank_euclideanSpace_fin]
  obtain ⟨L, jL, hjL, hjLi, hjLo, hjLr⟩ := exists_closedParam hn oV isClopen_univ
  obtain ⟨hkc, hki, ⟨hcov, heq⟩, -⟩ := id hseam
  have hmk : ∀ C : ClosedOrientedManifold 4, ConnectedSpace C.carrier →
      ∀ i : C.carrier → L.carrier, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i → Injective i →
        C.orientation.Preserves L.orientation i → BordismGroup.mk C = 0 := by
    intro C hC i hid hii hio
    set jM : C.carrier → V := jL ∘ i
    have hjM : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ jM := fun v =>
      (hid v).comp _ _ (hjL _)
    have hR : IsClopen (range jM) :=
      ⟨(isCompact_range hjM.contMDiff.continuous).isClosed, hjM.isOpenMap.isOpen_range⟩
    -- a seam point of the component
    obtain ⟨q, hq⟩ : ∃ q, k (x.bounding.collar (Manifold.halfLineMk 0, q)) ∈ range jM := by
      obtain ⟨v⟩ := hC.toNonempty
      rcases hcov.ge (mem_univ (jM v)) with ⟨w, hw⟩ | ⟨w, hw⟩
      · obtain ⟨q, hq⟩ := x.componentwise.1 w
        exact ⟨q, (hR.preimage hkc.1).connectedComponent_subset
          (show k w ∈ range jM from ⟨v, hw.symm⟩) hq⟩
      · obtain ⟨z, hz⟩ := y.componentwise.1 w
        refine ⟨φ.symm z, ?_⟩
        rw [(heq _ _).2 ⟨φ.symm z, rfl, rfl⟩]
        have hz' := (hR.preimage hkc.2).connectedComponent_subset
          (show k' w ∈ range jM from ⟨v, hw.symm⟩) hz
        simpa using hz'
    obtain ⟨Y, hY, F, G, ⟨e, U, U', j, j', ⟨he, hei, her⟩, ⟨hU, hUD⟩, ⟨hU', hUD'⟩, hF, hG⟩, hd⟩ :=
      h q
    have hseamD : ∀ p ∈ connectedComponent q,
        k (x.bounding.collar (Manifold.halfLineMk 0, p)) ∈ range jM := fun p hp =>
      ((hR.preimage hkc.1).preimage (x.bounding.isOpenEmbedding_collar.continuous.comp
        (continuous_const.prodMk continuous_id))).connectedComponent_subset hq hp
    -- the component consists of the two parts over that of the seam point
    have hsub : k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) ⊆
        range jM := by
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨p, hp⟩ := x.componentwise.1 w
        have hp' := hseamD p ((hUD p).1 (IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hw hp))
        exact (hR.preimage hkc.1).connectedComponent_subset hp'
          ((connectedComponent_eq hp).subset mem_connectedComponent)
      · obtain ⟨z, hz⟩ := y.componentwise.1 w
        obtain ⟨p, rfl⟩ := φ.surjective z
        have hp' := hseamD p ((hUD' p).1 (IsClopen.connectedComponent_subset ⟨hU', U'.2⟩ hw hz))
        rw [(heq _ _).2 ⟨p, rfl, rfl⟩] at hp'
        exact (hR.preimage hkc.2).connectedComponent_subset hp'
          ((connectedComponent_eq hz).subset mem_connectedComponent)
    have hS : IsClopen
        (k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier)) := by
      refine ⟨((hU.isCompact.image hkc.1).union (hU'.isCompact.image hkc.2)).isClosed, ?_⟩
      rw [show k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) =
        (k '' (U : Set x.bounding.carrier)ᶜ ∪ k' '' (U' : Set y.bounding.carrier)ᶜ)ᶜ from ?_]
      · exact ((U.2.isClosed_compl.isCompact.image hkc.1).union
          (U'.2.isClosed_compl.isCompact.image hkc.2)).isClosed.isOpen_compl
      have hagree : ∀ a b, k a = k' b → (a ∈ U ↔ b ∈ U') := fun a b hab => by
        obtain ⟨p, rfl, rfl⟩ := (heq a b).1 hab
        exact (hUD p).trans (hUD' p).symm
      ext v
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', he'⟩ | ⟨b', hb', he'⟩)
        · exact ha' (hki.1 he' ▸ ha)
        · exact hb' ((hagree a b' he'.symm).1 ha)
        · exact ha' ((hagree a' b he').2 hb)
        · exact hb' (hki.2 he' ▸ hb)
      · intro hv
        rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact .inl ⟨a, not_not.1 fun ha => hv (.inl ⟨a, ha, rfl⟩), rfl⟩
        · exact .inr ⟨b, not_not.1 fun hb => hv (.inr ⟨b, hb, rfl⟩), rfl⟩
    have hjMr : range jM =
        k '' (U : Set x.bounding.carrier) ∪ k' '' (U' : Set y.bounding.carrier) :=
      ((isPreconnected_range hjM.contMDiff.continuous).subset_isClopen hS
        ⟨_, hq, .inl ⟨_, (hUD q).2 mem_connectedComponent, rfl⟩⟩).antisymm hsub
    rw [← delta_eq_mk_of_isSeamGluing φ hseam hU hU' he hei (fun p => by rw [hUD, her])
      (fun p => by rw [hUD', her]) hF hG C hjM (hjLi.comp hii)
      (fun v => (hjLo _).comp (hio v) ((hjL _).mdifferentiableAt (by simp))
        ((hid v).mdifferentiableAt (by simp))) hjMr, hd]
  obtain ⟨Z, hZ⟩ := exists_componentwise_bounding L hmk
  let J : L.carrier ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯ V :=
    hjL.diffeomorphOfBijective ⟨hjLi, range_eq_univ.1 hjLr⟩
  refine exists_componentwise_of_diffeomorph
    (ψ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod gluedModel) ?_ ?_
    (fun _ => ⟨trivial, trivial, SignatureQuadric.mem_source_fourModel _⟩) J.symm
    (show L.orientation.Preserves oV J from hjLo).diffeomorph_symm Z hZ
  · exact SignatureQuadric.contMDiffOn_modelProd SignatureQuadric.contMDiff_modelFst.contMDiffOn
      ((SignatureQuadric.contMDiffOn_fourModel.comp (Manifold.contMDiffOn_expChart (3 + 1) ∞)
        fun _ _ => SignatureQuadric.mem_source_fourModel _).comp
        SignatureQuadric.contMDiff_modelSnd.contMDiffOn fun _ _ => trivial)
  · exact SignatureQuadric.contMDiffOn_modelProd SignatureQuadric.contMDiff_modelFst.contMDiffOn
      (((Manifold.contMDiffOn_expChart_symm (3 + 1) ∞).comp
        (SignatureQuadric.contMDiffOn_fourModel_symm.mono inter_subset_left)
        fun _ hx => hx.2).comp
        SignatureQuadric.contMDiff_modelSnd.contMDiffOn fun _ hx => hx.2)

/-- **Representatives whose interiors have difference zero over every component are of one
class.** -/
theorem mk_eq_mk_of_delta_eq_zero (x y : TwoHom f g)
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier)
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.closed.carrier)
    (hψ : x.bordism.orientation.Preserves y.bordism.orientation ψ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.sourceCollar p) = y.bordism.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.targetCollar p) = y.bordism.targetCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.inCollar p) = y.bordism.inCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.outCollar p) = y.bordism.outCollar p)
    (hφ : x.closed.orientation.Preserves y.closed.orientation φ ∧
      (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) ∧
      (∀ p, φ (x.inclSource p) = y.inclSource p) ∧ (∀ p, φ (x.inclIn p) = y.inclIn p) ∧
      (∀ p, φ (x.inclOut p) = y.inclOut p) ∧ ∀ p, φ (x.inclTarget p) = y.inclTarget p)
    (h : ∀ q, ∃ (Y : ClosedOrientedManifold 3) (_ : Nonempty Y.carrier) (F G : Filling Y),
      AreInteriors x y φ (connectedComponent q) F G ∧ F.delta G = 0) :
    TwoClass.mk x = TwoClass.mk y :=
  Quot.sound ⟨ψ, φ, hψ, hφ, isCobordant_of_delta_eq_zero φ hφ.1 h⟩

/-- **Signatures determine the classes of 2-morphisms** if they determine the classes of closed
4-manifolds. -/
theorem weightsDetermine (h₄ : Injective signatureHom) (A B : CSig.Obj) : WeightsDetermine A B := by
  intro f g x y ψ φ hψ hφ hs
  refine mk_eq_mk_of_delta_eq_zero x y ψ φ hψ hφ fun q => ?_
  obtain ⟨Y, hY, F, G, h⟩ := exists_areInteriors φ hφ.1 q
  exact ⟨Y, hY, F, G, h, h₄ ((h.signatureHom_delta_eq_zero hs).trans (map_zero _).symm)⟩

end FurtherTheory.SignatureCircle
