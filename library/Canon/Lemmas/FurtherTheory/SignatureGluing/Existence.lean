/-
The bicategory with bounding manifolds from the classical facts on bordism groups.
-/
import Canon.Lemmas.Bordism.SignatureTwoHomSum
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Cells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Existence
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Laws
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Neutral
import Canon.Lemmas.BordismPresentation.Signature.Bicat.ZeroGluing
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Composite
import Canon.Lemmas.BordismPresentation.Signature.Locality.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Locality.Vertical
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CornerPatch
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseSeams
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HomGluing
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HorizontalAssembly
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimEngine
import Canon.Lemmas.BordismPresentation.Signature.WeightShift
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Existence of the bicategory with bounding manifolds

The gluing of bounding 4-manifolds along a surface or along a side, with its crease smoothed,
needs no computation of bordism groups.  So the bicategory exists as soon as every class of
3-dimensional bordisms carries a bounding 4-manifold of weight zero (the vanishing of the third
bordism group) and signatures determine bounding 4-manifolds up to bordism (the fourth).

## Main results

* `FurtherTheory.SignatureGluing.exists_stackedGluing`, `exists_horizontalGluing`: composites.
* `FurtherTheory.SignatureGluing.exists_isSignature`: every signature occurs on a connected
  closed-up 3-manifold.
* `FurtherTheory.SignatureGluing.exists_operationLaws`: the operations and their laws.
-/

open scoped Manifold ContDiff
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherTheory.SignatureGluing

open BordismB BordismB.CSig BordismPresentation.Signature
open BordismB.ClosedOrientedManifold (empty)
open BordismB.TwoBordism (stackLeft stackRight)

variable {A B C : Obj}

/-- The closed-up 3-manifold of a bordism between the surfaces of two 1-morphisms exists: it is
glued from the bordism, the two cylinders and the two bounding 3-manifolds. -/
theorem exists_closedUp {f g : CSig.Hom A B} (X : TwoBordism f.bordism g.bordism) :
    ∃ (K : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
      (eS : f.bounding.carrier → K.carrier)
      (eA : (TwoBordism.cylinder A.bounding).carrier → K.carrier) (eX : X.carrier → K.carrier)
      (eB : (TwoBordism.cylinder B.bounding.reverse).carrier → K.carrier)
      (eT : g.bounding.carrier → K.carrier), IsClosedUpBordism X K eS eA eX eB eT := by
  obtain ⟨G, a₁, a₂, c, hG, hc, hcI, hcS⟩ := f.isClosedUp
  obtain ⟨G', b₁, b₂, d, hG', hd, hdI, hdS⟩ := g.isClosedUp
  obtain ⟨P, p₁, p₂, hP⟩ :=
    TwoBordism.exists_isHorizontalGluing hG hG' (TwoBordism.cylinder A.bounding) X
  obtain ⟨Q, q₁, q₂, hQ⟩ :=
    TwoBordism.exists_isHorizontalGluing hc hd P (TwoBordism.cylinder B.bounding.reverse)
  obtain ⟨R, r₁, r₂, hR⟩ := TwoBordism.exists_isVerticalGluing f.bounding Q
  obtain ⟨K, n, eT, hK⟩ :=
    TwoBordism.exists_isVerticalGluing R (BordismPresentation.timeReverse g.bounding)
  exact ⟨K, _, _, _, _, eT, G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, p₁, p₂, q₁, q₂, r₁, r₂, n, hP,
    hQ, ⟨hcI.symm, hcS.symm, hdI.symm, hdS.symm⟩, hR, hK.1, rfl, rfl, rfl, rfl⟩

/-- **Two composable representatives have a stacked gluing.** -/
theorem exists_stackedGluing {f g h : CSig.Hom A B} (x : TwoHom f g) (y : TwoHom g h) :
    ∃ (z : TwoHom f h) (j₁ : x.bordism.carrier → z.bordism.carrier)
      (j₂ : y.bordism.carrier → z.bordism.carrier) (i₁ : x.bounding.carrier → z.bounding.carrier)
      (i₂ : y.bounding.carrier → z.bounding.carrier), IsStackedGluing x y z j₁ j₂ i₁ i₂ := by
  obtain ⟨Z, j₁, j₂, hZ, gZ⟩ := TwoBordism.exists_isVerticalGluing_isVGluing
    (TwoBordism.isGluing_stack A.manifold) (TwoBordism.isGluing_stack B.manifold) x.bordism
    y.bordism
  obtain ⟨K, eS, eA, eX, eB, eT, Rx, Ry, nx, ny, rx, ry, hK, hA, hB, hP, pS, pX, pI, pO, qT, qX,
    qI, qO⟩ := exists_stacked_of_isVGluing x y hZ gZ
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have := K.boundarylessManifold_of_isEmpty
  have : LocallyPathConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).locallyPathConnectedSpace
  have : LocallyConnectedSpace g.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  have : LocallyConnectedSpace K.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  obtain ⟨W, i₁, i₂, -, -, hW, hcw, hU, hV, -⟩ :=
    exists_componentwise_gluing_of_seams (F := g.bounding.carrier)
      (cU := Rx.targetCollar) (cV := Ry.sourceCollar) (cF := g.bounding.targetCollar)
      (oF := -g.bounding.orientation) (oF' := g.bounding.orientation)
      (uA := nx) (ιA := x.inclTarget) (ιB := y.inclSource) (vB := ny) (u := rx) (v := ry)
      hA.1 hB.1 (Manifold.Orientation.neg_neg _).symm hP.1
      Rx.isLocalDiffeomorph_targetCollar Rx.injective_targetCollar
      Ry.isLocalDiffeomorph_sourceCollar Ry.injective_sourceCollar
      g.bounding.isLocalDiffeomorph_targetCollar g.bounding.injective_targetCollar
      (boundary_eq_targetCollar g.bounding) g.componentwise
      x.bounding.isLocalDiffeomorph_collar x.bounding.injective_collar x.bounding.reverses_collar
      x.bounding.boundary_eq x.componentwise
      y.bounding.isLocalDiffeomorph_collar y.bounding.injective_collar y.bounding.reverses_collar
      y.bounding.boundary_eq y.componentwise
  have inL : ∀ {P : Type} {a : P → x.closed.carrier} {b : P → K.carrier},
      IsStackedPiece nx rx a b → ∀ p,
        W.collar (Manifold.halfLineMk 0, b p) = i₁ (x.boundaryIncl (a p)) := fun hab p => by
    obtain ⟨q, h₁, h₂⟩ := hab p
    rw [← h₁, ← h₂]
    exact hU q
  have inR : ∀ {P : Type} {a : P → y.closed.carrier} {b : P → K.carrier},
      IsStackedPiece ny ry a b → ∀ p,
        W.collar (Manifold.halfLineMk 0, b p) = i₂ (y.boundaryIncl (a p)) := fun hab p => by
    obtain ⟨q, h₁, h₂⟩ := hab p
    rw [← h₁, ← h₂]
    exact hV q
  exact ⟨⟨Z, K, eS, eA, eX, eB, eT, hK, W, hcw⟩, j₁, j₂, i₁, i₂, hZ, gZ, hW, inL pS, inR qT,
    inL pX, inR qX, fun u p => ⟨inL pI (u, p), inR qI (u, p)⟩,
    fun u p => ⟨inL pO (u, p), inR qO (u, p)⟩⟩

/-- **Two representatives side by side have a collared horizontal gluing.** -/
theorem exists_horizontalGluing {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom A C} {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {b₁ : f'.bordism.carrier → h'.bordism.carrier}
    {b₂ : g'.bordism.carrier → h'.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂) (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (x : TwoHom f f') (y : TwoHom g g') :
    ∃ (z : TwoHom h h') (j : x.bordism.carrier → z.bordism.carrier)
      (j' : y.bordism.carrier → z.bordism.carrier) (i : x.bounding.carrier → z.bounding.carrier)
      (i' : y.bounding.carrier → z.bounding.carrier),
      IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' := by
  obtain ⟨Z, j, j', hZ⟩ := TwoBordism.exists_isHorizontalGluing hh.isGluing.1 hh'.isGluing.1
    x.bordism y.bordism
  obtain ⟨K, eS, eA, eX, eB, eT, hK⟩ := exists_closedUp Z
  obtain ⟨β, γ, hJ⟩ := exists_isJoinedClosedUp hh.isGluing hh'.isGluing x y hZ hK
  obtain ⟨R, _, _, _, D, χ, ΞA, ΞB, q, hχ, hA, hB, hover, R₀, hR₀, hcov⟩ :=
    hJ.exists_rimPatch hh hh' hZ hK
  have hneg : (TwoBordism.cylinder B.bounding.reverse).orientation =
      -(TwoBordism.cylinder B.bounding).orientation :=
    Manifold.Orientation.prod_neg _ _
  have inner : ∀ p : (TwoBordism.cylinder B.bounding).carrier,
      p ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier →
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ∉ range B.bounding.outEnd := fun p hp =>
    ⟨fun h => hp (mem_boundary_cylinder_iff.2 (Or.inl h)),
      fun h => hp (mem_boundary_cylinder_iff.2 (Or.inr (Or.inl h))),
      fun h => hp (mem_boundary_cylinder_iff.2 (Or.inr (Or.inr h)))⟩
  have hin : ∀ p : (TwoBordism.cylinder B.bounding).carrier,
      p ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ y.inclIn p ∧
        (TwoBordism.cylinder B.bounding.reverse).orientation.PreservesAt (-y.closed.orientation)
          y.inclIn p := fun p hp => by
    obtain ⟨hd, ho⟩ := y.isClosedUp.locally_in (inner p hp).1 (inner p hp).2.1 (inner p hp).2.2
    exact ⟨hd, hneg ▸ ho.neg_neg⟩
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have := K.boundarylessManifold_of_isEmpty
  obtain ⟨W, i, i', hW, hl, hr⟩ := exists_bounding_of_rimPatch
    (oF := (TwoBordism.cylinder B.bounding.reverse).orientation) (hJ.isFreeSides hh hh' hZ hK)
    (x.continuous_incl_and_cover).1.2.2.2.1 x.isClosedUp.injective_out
    (fun p hp => x.isClosedUp.locally_out (inner p hp).1 (inner p hp).2.1 (inner p hp).2.2)
    (y.continuous_incl_and_cover).1.2.1 y.isClosedUp.injective_in hin
    x.bounding.isLocalDiffeomorph_collar x.bounding.injective_collar x.bounding.reverses_collar
    x.bounding.boundary_eq y.bounding.isLocalDiffeomorph_collar y.bounding.injective_collar
    y.bounding.reverses_collar y.bounding.boundary_eq hχ hA hB hover hR₀ hcov
  exact hJ.exists_isCollaredHGluing hh hh' hZ hK W hW
    (fun d hd => hl d ((offInner_inclOut x).symm ▸ hd))
    fun e he => hr e ((offInner_inclIn y).symm ▸ he)

/-- **Every signature occurs**: with a connected closed-up 3-manifold, the bounding 4-manifold of
a representative can be replaced by one whose signature is any given integer. -/
theorem exists_isSignature {f g : CSig.Hom A B} (x : TwoHom f g) (p : x.closed.carrier) (n : ℤ) :
    ∃ (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
      (h : IsComponentwise fun q => W.collar (Manifold.halfLineMk 0, q)),
      ({ x with bounding := W, componentwise := h } : TwoHom f g).weight ⊤ = n := by
  induction n using Int.inductionOn' (b := x.weight ⊤) with
  | zero => exact ⟨x.bounding, x.componentwise, rfl⟩
  | succ k _ ih =>
    obtain ⟨W, h, hw⟩ := ih
    obtain ⟨W', h', hw'⟩ :=
      ({ x with bounding := W, componentwise := h } : TwoHom f g).exists_weight_shift p (Or.inl rfl)
    exact ⟨W', h', (hw' ⊤).trans (by rw [hw, if_pos (show p ∈ (⊤ : Clopens _) from trivial)])⟩
  | pred k _ ih =>
    obtain ⟨W, h, hw⟩ := ih
    obtain ⟨W', h', hw'⟩ :=
      ({ x with bounding := W, componentwise := h } : TwoHom f g).exists_weight_shift p (Or.inr rfl)
    exact ⟨W', h', (hw' ⊤).trans
      (by rw [hw, if_pos (show p ∈ (⊤ : Clopens _) from trivial)]; ring)⟩

/-- **The operations and their laws follow from the two facts on bordism groups**: weight zero
over every class, and signatures determine the classes. -/
theorem exists_operationLaws
    (hzero : ∀ {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ A B : Obj, WeightsDetermine A B) :
    ∃ O : Operations, OperationLaws O := by
  obtain ⟨G⟩ := nonempty_gluingData
    (fun {A B C} f g => by
      obtain ⟨K, eI, eS, eO, hK, V, hV, k₁, k₂, h⟩ :=
        exists_hom_isCollaredGluing f g (isGluing_glueL_glueR f.bordism g.bordism)
      exact ⟨⟨K, eI, eS, eO, hK, V, hV⟩, k₁, k₂, h⟩)
    hzero exists_stackedGluing fun hh hh' x y => exists_horizontalGluing hh hh' x y
  exact ⟨_, G.operationLaws ⟨hdet, stackedLocality, horizontalLocality⟩ isNeutral isZeroGluing⟩

end FurtherTheory.SignatureGluing

end
