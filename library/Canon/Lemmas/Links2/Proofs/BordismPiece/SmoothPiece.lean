/-
Pieces of a manifold as subsets with collars and as embedded bordisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedComp
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SmoothPiece
import Canon.Published2.Bordism.Piece

/-!
# Pieces of a manifold

The proofs about surfaces cut a manifold `M` into pieces: a piece is a compact subset of `M` with
collars, read in `M`, of the two halves of its boundary.  An official piece is an abstract bordism
with an embedding in `M`.  The image of an official piece with its collars is a piece of the proofs.
This gives all the pieces of the proofs whose collars are immersed up to the boundary, and each of
them up to isomorphism once.

## Main definitions

* `Published2.Links.BordismPiece.ofPiece`: the image of an official piece.

## Main results

* `Published2.Links.BordismPiece.exists_ofPiece_eq_iff`
* `Published2.Links.BordismPiece.ofPiece_eq_iff`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BordismPiece

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (Canon.collarModel d) ∞ M] {A B : Unoriented.BordismB.ClosedManifold d}
  (Q : Published2.Bordism.Piece (Canon.collarModel d) M A B)

/-- The embedding of an official piece is a local diffeomorphism at the interior points. -/
theorem isLocalDiffeomorphAt_incl {x : Q.carrier} (hx : (𝓡∂ (d + 1)).IsInteriorPoint x) :
    IsLocalDiffeomorphAt (𝓡∂ (d + 1)) (Canon.collarModel d) ∞ Q.incl x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (Eventually.of_forall Q.contMDiff_incl) (Q.bijective_mfderiv_incl x)

/-- Exchanging the factors of a collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_swap {C : Unoriented.BordismB.ClosedManifold d}
    {c : EuclideanHalfSpace 1 × C.carrier → Q.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 d)) (𝓡∂ (d + 1)) ∞ c) :
    IsLocalDiffeomorph (Canon.collarModel d) (𝓡∂ (d + 1)) ∞ (c ∘ Prod.swap) := fun p =>
  ((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) C.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    p).comp _ _ (hc _)

/-- The points of a collar above the zero section are interior points, where the embedding is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collar {C : Unoriented.BordismB.ClosedManifold d}
    {c : EuclideanHalfSpace 1 × C.carrier → Q.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 d)) (𝓡∂ (d + 1)) ∞ c)
    {p : C.carrier × EuclideanHalfSpace 1} (hp : 0 < Canon.Manifold.halfLineCoord p.2) :
    IsLocalDiffeomorphAt (Canon.collarModel d) (Canon.collarModel d) ∞
      (Q.incl ∘ c ∘ Prod.swap) p := by
  have hp' : (Canon.collarModel d).IsInteriorPoint p := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    have h1 : p ∈ {p : C.carrier × EuclideanHalfSpace 1 | Canon.Manifold.halfLineCoord p.2 = 0} :=
      Canon.Manifold.boundary_prod_halfLine.subset h
    exact hp.ne' h1
  have h1 := isLocalDiffeomorph_comp_swap Q hc p
  exact h1.comp _ _ (isLocalDiffeomorphAt_incl Q ((h1.isInteriorPoint_iff (by simp)).1 hp'))

variable [T2Space M]

/-- A collar of an official piece is open in the image of the piece. -/
theorem isOpenEmbedding_collar {C : Unoriented.BordismB.ClosedManifold d}
    {c : EuclideanHalfSpace 1 × C.carrier → Q.carrier} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding fun p : C.carrier × EuclideanHalfSpace 1 =>
      (⟨Q.incl (c p.swap), mem_range_self _⟩ : range Q.incl) :=
  (Q.contMDiff_incl.continuous.isClosedEmbedding
    Q.injective_incl).isEmbedding.toHomeomorph.isOpenEmbedding.comp
      (hc.comp (Homeomorph.prodComm _ _).isOpenEmbedding)

omit [T2Space M] in
/-- The image of the interior of an official piece is the image of the piece without the zero
sections of the collars. -/
theorem image_interior : range Q.incl \
      ((Q.incl ∘ Q.inCollar ∘ Prod.swap) '' {p | p.2 = 0} ∪
        (Q.incl ∘ Q.outCollar ∘ Prod.swap) '' {p | p.2 = 0}) =
    Q.incl '' (𝓡∂ (d + 1)).interior Q.carrier := by
  simp only [image_comp, Unoriented.BordismB.image_swap_zero]
  rw [← image_union, ← Q.boundary_eq, ← image_univ, ← image_sdiff Q.injective_incl,
    ← compl_eq_univ_sdiff, ModelWithCorners.compl_boundary]

/-- The image of an official piece, with the collars of its two ends, as a piece of the proofs. -/
def ofPiece : Canon.SmoothPiece (d := d) M A.carrier B.carrier where
  carrier := range Q.incl
  inMap := Q.incl ∘ Q.inCollar ∘ Prod.swap
  outMap := Q.incl ∘ Q.outCollar ∘ Prod.swap
  isCompact_carrier := isCompact_range Q.contMDiff_incl.continuous
  inMap_mem _ := mem_range_self _
  outMap_mem _ := mem_range_self _
  isOpenEmbedding_inMap := isOpenEmbedding_collar Q Q.isOpenEmbedding_inCollar
  isOpenEmbedding_outMap := isOpenEmbedding_collar Q Q.isOpenEmbedding_outCollar
  contMDiff_inMap := Q.contMDiff_incl.comp
    (isLocalDiffeomorph_comp_swap Q Q.isLocalDiffeomorph_inCollar).contMDiff
  contMDiff_outMap := Q.contMDiff_incl.comp
    (isLocalDiffeomorph_comp_swap Q Q.isLocalDiffeomorph_outCollar).contMDiff
  isLocalDiffeomorphAt_inMap _ := isLocalDiffeomorphAt_collar Q Q.isLocalDiffeomorph_inCollar
  isLocalDiffeomorphAt_outMap _ := isLocalDiffeomorphAt_collar Q Q.isLocalDiffeomorph_outCollar
  disjoint_maps := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective Q.injective_incl Q.disjoint_range
  isOpen_inner := by
    rw [image_interior]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← (isLocalDiffeomorphAt_incl Q hx).map_nhds_eq']
    exact image_mem_map ((ModelWithCorners.isOpen_interior (n := ∞) (by simp)).mem_nhds hx)
  isInteriorPoint := by
    rw [image_interior]
    rintro _ ⟨x, hx, rfl⟩
    exact ((isLocalDiffeomorphAt_incl Q hx).isInteriorPoint_iff (by simp)).1 hx

omit [T2Space M] [IsManifold (Canon.collarModel d) ∞ M] in
/-- Two pieces of the proofs with the same points and collars are equal. -/
theorem smoothPiece_ext {P P' : Canon.SmoothPiece (d := d) M A.carrier B.carrier}
    (h : P.carrier = P'.carrier) (hi : P.inMap = P'.inMap) (ho : P.outMap = P'.outMap) :
    P = P' := by
  cases P
  cases P'
  rw [Canon.SmoothPiece.mk.injEq]
  exact ⟨h, hi, ho⟩

omit [T2Space M] in
/-- Where a collar of a piece of the proofs is immersed, so is the piece. -/
theorem bijective_mfderiv_val {P : Canon.SmoothPiece (d := d) M A.carrier B.carrier}
    (hi : ∀ p, Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.inMap p))
    (ho : ∀ p, Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.outMap p))
    (q : P.Space) :
    Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.val q) := by
  have key : ∀ {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin d)) C]
      {c : C × EuclideanHalfSpace 1 → P.Space} {p : C × EuclideanHalfSpace 1},
      IsLocalDiffeomorph (Canon.collarModel d) (Canon.collarModel d) ∞ c →
      Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) (P.val ∘ c) p) →
      Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.val (c p)) := by
    intro C _ _ c p hc hb
    rw [mfderiv_comp p (P.contMDiff_val.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))] at hb
    exact (Bijective.of_comp_iff _ ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective).1 hb
  obtain ⟨(w | p) | p, rfl⟩ := P.surjective_cover q
  · exact ((P.isLocalDiffeomorphAt_val (q := P.innerIncl w) w.2).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  · exact key P.isLocalDiffeomorph_inIncl (hi p)
  · exact key P.isLocalDiffeomorph_outIncl (ho p)

/-- **The pieces that come from official ones.**  A piece of the proofs is the image of an official
piece exactly when its two collars are immersed, also along the boundary. -/
theorem exists_ofPiece_eq_iff (P : Canon.SmoothPiece (d := d) M A.carrier B.carrier) :
    (∃ Q : Published2.Bordism.Piece (Canon.collarModel d) M A B, ofPiece Q = P) ↔
      (∀ p, Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.inMap p)) ∧
        ∀ p, Bijective (mfderiv (Canon.collarModel d) (Canon.collarModel d) P.outMap p) := by
  constructor
  · rintro ⟨Q, rfl⟩
    have key : ∀ {C : Unoriented.BordismB.ClosedManifold d}
        {c : EuclideanHalfSpace 1 × C.carrier → Q.carrier},
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 d)) (𝓡∂ (d + 1)) ∞ c → ∀ p, Bijective
          (mfderiv (Canon.collarModel d) (Canon.collarModel d) (Q.incl ∘ c ∘ Prod.swap) p) := by
      intro C c hc p
      have h := isLocalDiffeomorph_comp_swap Q hc
      rw [mfderiv_comp p (Q.contMDiff_incl.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))]
      exact (Q.bijective_mfderiv_incl _).comp
        ((h p).mfderivToContinuousLinearEquiv (by simp)).bijective
    exact ⟨key Q.isLocalDiffeomorph_inCollar, key Q.isLocalDiffeomorph_outCollar⟩
  · rintro ⟨hi, ho⟩
    let W : Canon.UnorientedBordism A.toOther B.toOther :=
      Canon.SmoothPiece.toUnorientedBordism (X := A.toOther) (Y := B.toOther) P
    let φ := Unoriented.BordismB.ofOtherDiffeomorph W
    let Q : Published2.Bordism.Piece (Canon.collarModel d) M A B :=
      { Unoriented.BordismB.ofOther W with
        incl := P.val ∘ φ.symm
        contMDiff_incl := P.contMDiff_val.comp φ.symm.contMDiff
        injective_incl := P.val_injective.comp φ.symm.injective
        bijective_mfderiv_incl := fun x => by
          rw [mfderiv_comp x (P.contMDiff_val.mdifferentiableAt (by simp))
            (φ.symm.contMDiff.mdifferentiableAt (by simp))]
          exact (bijective_mfderiv_val hi ho _).comp
            (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective }
    refine ⟨Q, smoothPiece_ext ?_ rfl rfl⟩
    exact (φ.symm.surjective.range_comp P.val).trans P.range_val

omit [T2Space M] in
/-- A map of official pieces that respects the embeddings and the collars is smooth. -/
theorem contMDiff_of_incl_eq {Q Q' : Published2.Bordism.Piece (Canon.collarModel d) M A B}
    {f : Q.carrier → Q'.carrier} (hf : ∀ x, Q'.incl (f x) = Q.incl x)
    (hi : ∀ p, f (Q.inCollar p) = Q'.inCollar p) (ho : ∀ p, f (Q.outCollar p) = Q'.outCollar p) :
    ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) ∞ f := by
  intro x
  by_cases hx : x ∈ (𝓡∂ (d + 1)).boundary Q.carrier
  · rw [Q.boundary_eq] at hx
    rcases hx with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
    · exact (Manifold.isLocalDiffeomorphAt_of_comp_right (Q.isLocalDiffeomorph_inCollar p)
        (by rw [show f ∘ Q.inCollar = Q'.inCollar from funext hi]
            exact Q'.isLocalDiffeomorph_inCollar p)).contMDiffAt
    · exact (Manifold.isLocalDiffeomorphAt_of_comp_right (Q.isLocalDiffeomorph_outCollar p)
        (by rw [show f ∘ Q.outCollar = Q'.outCollar from funext ho]
            exact Q'.isLocalDiffeomorph_outCollar p)).contMDiffAt
  · have hx' : f x ∉ (𝓡∂ (d + 1)).boundary Q'.carrier := by
      rw [Q'.boundary_eq]
      rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
      · rw [← hi] at e
        exact hx (Q.boundary_eq.superset (Or.inl ⟨p, hp, Q.injective_incl
          ((hf _).symm.trans ((congrArg Q'.incl e).trans (hf x)))⟩))
      · rw [← ho] at e
        exact hx (Q.boundary_eq.superset (Or.inr ⟨p, hp, Q.injective_incl
          ((hf _).symm.trans ((congrArg Q'.incl e).trans (hf x)))⟩))
    refine (Manifold.isLocalDiffeomorphAt_of_comp_left Q'.injective_incl
      (isLocalDiffeomorphAt_incl Q' ?_) ?_).contMDiffAt
    · exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx'
    · rw [show Q'.incl ∘ f = Q.incl from funext hf]
      exact isLocalDiffeomorphAt_incl Q
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx)

/-- **One official piece up to isomorphism.**  Two official pieces have the same image with the same
collars exactly when they are diffeomorphic, the embeddings and the collars being respected. -/
theorem ofPiece_eq_iff {Q Q' : Published2.Bordism.Piece (Canon.collarModel d) M A B} :
    ofPiece Q = ofPiece Q' ↔ ∃ φ : Q.carrier ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ Q'.carrier,
      (∀ x, Q'.incl (φ x) = Q.incl x) ∧ (∀ p, φ (Q.inCollar p) = Q'.inCollar p) ∧
        ∀ p, φ (Q.outCollar p) = Q'.outCollar p := by
  constructor
  · intro h
    have hi : ∀ p, Q.incl (Q.inCollar p) = Q'.incl (Q'.inCollar p) := fun p =>
      congrFun (congrArg Canon.SmoothPiece.inMap h) p.swap
    have ho : ∀ p, Q.incl (Q.outCollar p) = Q'.incl (Q'.outCollar p) := fun p =>
      congrFun (congrArg Canon.SmoothPiece.outMap h) p.swap
    let e : Q.carrier ≃ Q'.carrier := (Equiv.ofInjective _ Q.injective_incl).trans
      ((Equiv.setCongr (congrArg Canon.SmoothPiece.carrier h)).trans
        (Equiv.ofInjective _ Q'.injective_incl).symm)
    have he : ∀ x, Q'.incl (e x) = Q.incl x := fun x =>
      Equiv.apply_ofInjective_symm Q'.injective_incl _
    have he' : ∀ x, Q.incl (e.symm x) = Q'.incl x := fun x => by rw [← he, e.apply_symm_apply]
    refine ⟨⟨e, contMDiff_of_incl_eq he (fun p => Q'.injective_incl ?_) fun p =>
      Q'.injective_incl ?_, contMDiff_of_incl_eq he' (fun p => Q.injective_incl ?_) fun p =>
      Q.injective_incl ?_⟩, he, fun p => Q'.injective_incl ?_, fun p => Q'.injective_incl ?_⟩
    · rw [he, hi]
    · rw [he, ho]
    · rw [he', hi]
    · rw [he', ho]
    · exact (he _).trans (hi p)
    · exact (he _).trans (ho p)
  · rintro ⟨φ, h, hi, ho⟩
    refine smoothPiece_ext ?_ (funext fun p => ?_) (funext fun p => ?_)
    · exact (congrArg range (funext h)).symm.trans (φ.surjective.range_comp Q'.incl)
    · exact (h _).symm.trans (congrArg Q'.incl (hi p.swap))
    · exact (h _).symm.trans (congrArg Q'.incl (ho p.swap))

end Published2.Links.BordismPiece
