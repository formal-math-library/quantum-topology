/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Value
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Bounded
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.ExtendedTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.RowHom

/-!
# Vectors of coloured graphs in the surgery theory with gluing anomaly

The surgery theory with gluing anomaly is constructed from fillings whose arcs are named by the
inputs of the coupons.  Coloured graphs are read as such fillings, and the vector of a coloured
graph does not depend on the reading.

## Main results

* `FurtherTheory.GraphHQFT.exists_vectors`: the vectors of coloured graphs that fill surfaces span
  the spaces, follow cobordisms and disjoint unions and have the surgery values.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT AlgebraicTopology
open FieldTheoryResults.HQFTUnique ShortProofs.SurgeryHQFT
open FieldTheoryResults.SurgeryHQFT (unitFilling)
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Image

variable {E : ExtendedHQFT X x k} {v : ∀ P : ExtendedFilling S φ, E.space P.surface}
  (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
    {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤)
  (hunion : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i)
    (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (range F.index) (range F'.index) →
    Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
include hspan hunion

/-- A filling has the vector of its coloured graph, which is its union with the empty graph. -/
theorem extendedVector_ofFilling (P : ExtendedFilling S φ) (hP : ∀ w ∈ P.toFilling.graph.support,
      ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.toFilling.bare.W)) :
    v ⟨MappedGraph.toFilling (MappedGraph.mk_startTrack P.toFilling hP) (fun _ => rfl) φ
      (MappedGraph.arcColour_mem P.toFilling hP) (MappedGraph.couponHom P.toFilling hP)
      (MappedGraph.isFilling_ofFilling P.toFilling hP), P.lagrangian, P.isLagrangian, P.weight⟩ =
      v P := by
  let Q : ExtendedFilling S φ := ⟨MappedGraph.toFilling (MappedGraph.mk_startTrack P.toFilling hP)
    (fun _ => rfl) φ (MappedGraph.arcColour_mem P.toFilling hP)
    (MappedGraph.couponHom P.toFilling hP)
    (MappedGraph.isFilling_ofFilling P.toFilling hP), P.lagrangian, P.isLagrangian, P.weight⟩
  have hU : IsEmpty (toClosedSurface (unitFilling S φ).surface).carrier :=
    inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)
  let U : ExtendedFilling S φ :=
    ⟨unitFilling S φ, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, 0⟩
  have hW : IsEmpty U.toFilling.bare.W := inferInstanceAs (IsEmpty (unitFilling S φ).bare.W)
  have hc : IsEmpty (Fin U.toFilling.graph.coupons) :=
    ⟨fun c => hW.elim (U.toFilling.graph.coupon c 0)⟩
  let e : Q.surface.Iso P.surface := isoRefl P.surface
  let D := unionEmptyRight P.toFilling.surface U.toFilling.surface hU
  let D₁ : Q.surface.DisjointUnion U.surface P.surface :=
    ⟨D, lagrangian_eq_of_isEmpty (M := P.surface) (N := U.surface) (L := P.surface) D hU
      (isoRefl P.surface) fun _ => rfl⟩
  let D₀ := cobordismUnionEmptyRight P.toFilling.bare U.toFilling.bare hW
  let F : Q.toFilling.GraphImage P.toFilling id := MappedGraph.graphImageOfFilling P.toFilling hP
  let F' : U.toFilling.GraphImage P.toFilling D₀.j :=
    { index := fun c => hc.elim c
      index_injective := fun c => hc.elim c
      size_eq := fun c => hc.elim c
      perm_eq := fun a => (hc.false a.1).elim
      coupon_eq := fun c => hc.elim c
      arc_eq := fun a => (hc.false a.1).elim
      map_eq := fun w => hW.elim w
      arcTrack_eq := fun a => (hc.false a.1).elim
      couponTrack_eq := fun c => hc.elim c
      colour_eq := fun a => (hc.false a.1).elim
      hom_eq := fun c => hc.elim c }
  have h := eq_smul_act_of_tensorIso D₁ hU e (fun _ => rfl)
    (hunion Q U P D₀ D₁ F F' (fun _ => rfl) (fun m => hU.elim m) (by
      show IsCompl (range id) (range F'.index)
      rw [range_id, range_eq_empty]
      exact isCompl_top_bot) (add_zero P.weight).symm)
  rw [unitIso_vector_eq_one hspan hunion U hU hW rfl, one_smul] at h
  exact (h.trans (act_eq_refl E (isoRefl P.surface) (fun _ => rfl) (v Q))).symm

end Image

variable [PivotalCategoryB C] {D : k} {E : ExtendedHQFT X x k}

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The vector of a filling in the space of a surface, if the Lagrangian subspace is given in
another way. -/
theorem act_vector_eq (v : ∀ P : ExtendedFilling S φ, E.space P.surface)
    (P : FieldTheoryResults.SurgeryHQFT.Filling S φ)
    {L L' : Submodule ℝ (singularCohomologyB ℝ P.surface.M ℝ 1)}
    (hL : (toClosedSurface P.surface).IsLagrangianB L)
    (hL' : (toClosedSurface P.surface).IsLagrangianB L') (h : L = L') (n : ℤ)
    {N : ExtendedXSurface X x} (i : (ExtendedFilling.mk P L hL n).surface.Iso N)
    (i' : (ExtendedFilling.mk P L' hL' n).surface.Iso N)
    (hi : ∀ m : P.surface.M, i.toXHomeomorph.toDiffeomorph m = i'.toXHomeomorph.toDiffeomorph m) :
    E.act i (v ⟨P, L, hL, n⟩) = E.act i' (v ⟨P, L', hL', n⟩) := by
  subst h
  rw [E.act_comp (isoRefl _) i' i hi]
  exact congrArg (E.act i') (act_eq_refl E (isoRefl _) (fun _ => rfl) _)

open ColouredFilling in
/-- **The theory constructed from fillings whose arcs are named by the inputs** has vectors for the
coloured graphs that fill surfaces. -/
theorem exists_vectors (h : ShortProofs.SurgeryHQFT.IsSurgeryExtendedHQFT S D φ E) :
    ∃ V : ∀ {N : ExtendedXSurface X x}, ColouredFilling S φ N.toXManifold → ℤ → E.space N,
      (∀ N : ExtendedXSurface X x, Submodule.span k
        {y | ∃ (P : ColouredFilling S φ N.toXManifold) (n : ℤ), y = V P n} = ⊤) ∧
      (∀ (W : WeightedXCobordism X x) (P : ColouredFilling S φ W.base₀.toXManifold) (n : ℤ)
        (Q : ColouredFilling S φ W.base₁.toXManifold) (m : ℤ) (D : Glued W.toXCobordism P Q),
        WeightedXCobordism.IsGluing (P.weighted (N := W.base₀) n) W.forgetTarget
          (Q.weighted (N := W.base₁) m) (P.seamIso n) D.gluing →
          V (N := W.base₁) Q m = E.τ W (V (N := W.base₀) P n)) ∧
      (∀ {N N' N'' : ExtendedXSurface X x} (U : N.DisjointUnion N' N'')
        (P : ColouredFilling S φ N.toXManifold) (n : ℤ) (P' : ColouredFilling S φ N'.toXManifold)
        (n' : ℤ) (Q : ColouredFilling S φ N''.toXManifold), Joined U.toDisjointUnion P P' Q →
          E.tensorIso U (V Q (n + n')) = V P n ⊗ₜ V P' n') ∧
      ∀ {N : ExtendedXSurface X x} (P : ColouredFilling S φ N.toXManifold) (n : ℤ)
        (h : IsEmpty N.toXManifold.M), ConnectedSpace P.space.W →
        ∀ (hS : S.IsGRibbon) (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (m : G → ℕ)
          (J : ∀ a, Fin (m a) → C) (hJ : S.grading.IsRepresentativeSet k m J),
            E.unitIso N h (V P n) =
              (D / neutralGaussSum S (J 1) (hJ.mem 1) false) ^ (n - ((Matrix.of fun a b =>
                ReshetikhinTuraev.linkingMatrix T.word
                  (ReshetikhinTuraev.Component.mk T.word (T.componentSlot a))
                  (ReshetikhinTuraev.Component.mk T.word (T.componentSlot b))).map
                    (Int.cast : ℤ → ℝ)).signature) *
                (D ^ (-(Q.components : ℤ) - 1) * Q.colourSum T hS hJ) := by
  obtain ⟨hX, hS, hD, v, hspan, hglue, hunion, hclosed⟩ := h
  have := hX.1
  have hpres := fun P h hc => nonempty_surgeryPresentation (S := S) (φ := φ) P h hc
  -- the vector does not depend on the reading
  have hr : ∀ {N : ExtendedXSurface X x} (P : ColouredFilling S φ N.toXManifold) (n : ℤ)
      {g : P.mapClass.Rep} (hg : P.Extends g) (r r' : (P.withMap g).Reading),
      v (toExtendedFilling n hg r) = v (toExtendedFilling n hg r') := fun P n g hg r r' =>
    isTwinRelation_moved.vector_eq hX hS v hspan hglue hunion hclosed hpres
      (toExtendedFilling n hg r') _ (r'.moved r P.isFilling)
  -- and not on the map
  have hv : ∀ {N : ExtendedXSurface X x} (P : ColouredFilling S φ N.toXManifold) (n : ℤ)
      {g g' : P.mapClass.Rep} (hg : P.Extends g) (hg' : P.Extends g') (r : (P.withMap g).Reading)
      (r' : (P.withMap g').Reading),
      E.act (readIso n hg r) (v (toExtendedFilling n hg r)) =
        E.act (readIso n hg' r') (v (toExtendedFilling n hg' r')) := by
    intro N P n g g' hg hg' r r'
    obtain ⟨H⟩ := homotopicRel_of_extends hX hg hg'
    choose p t using fun e => P.toXGraph.exists_track e
    let s : P.TrackSystem := fun e => ⟨p e, (t e).some⟩
    obtain ⟨⟨A, hA⟩, T, hT⟩ := MappedGraph.exists_paths
      (P := (P.withMap g).toMappedGraph)
      (fun r => MappedGraph.image (s (.inl r)).2) fun c => MappedGraph.image (s (.inr c)).2
    obtain ⟨⟨A', hA'⟩, T', hT'⟩ := MappedGraph.exists_paths
      (P := (P.withMap g').toMappedGraph)
      (fun r => MappedGraph.image (s (.inl r)).2) fun c => MappedGraph.image (s (.inr c)).2
    let r₀ : (P.withMap g).Reading := .ofTracks (t := s) hA hT
    let r₁ : (P.withMap g').Reading := .ofTracks (t := s) hA' hT'
    let K : MapMove (toExtendedFilling n hg r₀).toFilling := mapMove H P.isFilling r₀
    have h₀ := K.vector_eq hX hS v hspan hglue hunion hclosed hpres (readIso n hg r₀)
    have h₁ := isTwinRelation_moved.vector_eq hX hS v hspan hglue hunion hclosed hpres K.extended _
      (moved_mapMove H P.isFilling hA hT hA' hT')
    refine (congrArg (E.act (readIso n hg r₀)) (hr P n hg r r₀)).trans (h₀.symm.trans ?_)
    refine (congrArg (E.act (readIso n hg' r₁)) h₁).symm.trans ?_
    exact congrArg (E.act (readIso n hg' r')) (hr P n hg' r₁ r')
  obtain ⟨V, hV⟩ : ∃ V : ∀ {N : ExtendedXSurface X x}, ColouredFilling S φ N.toXManifold → ℤ →
      E.space N, ∀ {N : ExtendedXSurface X x} (P : ColouredFilling S φ N.toXManifold) (n : ℤ)
        {g : P.mapClass.Rep} (hg : P.Extends g) (r : (P.withMap g).Reading),
        V P n = E.act (readIso n hg r) (v (toExtendedFilling n hg r)) :=
    ⟨fun P n => E.act (readIso n P.exists_extends.choose_spec (Classical.arbitrary
      (P.withMap P.exists_extends.choose).Reading)) (v _),
      fun P n g hg r => hv P n _ _ _ _⟩
  refine ⟨V, fun N => ?_, fun W P n Q m D hw => ?_, fun {N N' N''} U P n P' n' Q D => ?_,
    fun {N} P n h hc hS Q T m J hJ => ?_⟩
  · refine le_antisymm le_top
      ((span_bounded_eq_top v hspan hunion N).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, hb, rfl⟩
    have hP := fun w (_ : w ∈ P.toFilling.graph.support) => hb w
    let P' := ColouredMappedGraph.ofFilling P.toFilling hP
    let Q : ColouredFilling S φ N.toXManifold :=
      { toColouredXGraph := P'.toColouredXGraph
        isFilling := MappedGraph.isFilling_ofFilling P.toFilling hP
        target :=
          { toDiffeomorph := e.toXHomeomorph.symm.toDiffeomorph
            isPreserving := e.toXHomeomorph.symm.isPreserving
            image_basepoints := e.toXHomeomorph.symm.image_basepoints
            charClass_comp := congrArg BasedMap.HomotopyClass.mk
              (Subtype.ext (ContinuousMap.ext e.toXHomeomorph.symm.charMap_comp)) } }
    let r : (Q.withMap P'.rep).Reading :=
      ⟨_, _, _, MappedGraph.mk_startTrack P.toFilling hP, _, fun _ => rfl, _,
        MappedGraph.arcColour_mem P.toFilling hP, MappedGraph.couponHom P.toFilling hP,
        Colouring.frameOfSystem _ _ _ _ _⟩
    have hQ : Q.Extends P'.rep := e.toXHomeomorph.symm.charMap_comp
    refine ⟨Q, P.weight, ?_⟩
    have h : v ⟨r.toFilling Q.isFilling, P.lagrangian, P.isLagrangian, P.weight⟩ = v P :=
      extendedVector_ofFilling hspan hunion P hP
    refine Eq.trans ?_ (hV Q P.weight hQ r).symm
    rw [← h]
    exact act_vector_eq v (r.toFilling Q.isFilling) P.isLagrangian
      (toExtendedFilling P.weight hQ r).isLagrangian e.map_lagrangian.symm P.weight e
      (readIso P.weight hQ r) fun _ => rfl
  · let r' : (Q.withMap D.map).Reading := Classical.arbitrary _
    obtain ⟨r, I, hI⟩ := D.embedding.exists_reading P.isFilling Q.isFilling r'
    let e : W.base₁.Iso (toExtendedFilling (N := W.base₁) m D.extends r').surface :=
      isoSymm (readIso m D.extends r')
    have h := hglue (toExtendedFilling (N := W.base₀) n D.extends₀ r) W
      (toExtendedFilling (N := W.base₁) m D.extends r') (readIso n D.extends₀ r) D.gluing
      e I D.target_eq (hI ▸ D.bijective_coupon)
      (fun w h => D.map_eq w fun hw => h (Q.isFilling.2.support_byInputs.symm.subset hw)) hw
    refine (hV Q m D.extends r').trans ((congrArg (E.act (readIso m D.extends r')) (h.trans
      (act_symm_apply E (readIso m D.extends r') _))).trans ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (E.τ W) (hV P n D.extends₀ r).symm

  · let s : (Q.withMap D.map).Reading := Classical.arbitrary _
    obtain ⟨r, I, hI⟩ := D.embedding₀.exists_reading P.isFilling Q.isFilling s
    obtain ⟨r', I', hI'⟩ := D.embedding₁.exists_reading P'.isFilling Q.isFilling s
    let U₁ : (toExtendedFilling n D.extends₀ r).surface.toXManifold.DisjointUnion
        (toExtendedFilling n' D.extends₁ r').surface.toXManifold
        (toExtendedFilling (n + n') D.extends s).surface.toXManifold :=
      { D.union.base₁ with
        charMap_i := fun m => D.embedding₀.map_eq _ _ (D.union.incl₁_i m).symm
        charMap_j := fun m => D.embedding₁.map_eq _ _ (D.union.incl₁_j m).symm }
    have hi : ∀ m, (readIso (n + n') D.extends s).toXHomeomorph.toDiffeomorph (U₁.i m) =
        U.toDisjointUnion.i ((readIso n D.extends₀ r).toXHomeomorph.toDiffeomorph m) := fun m =>
      (Q.target.toDiffeomorph.symm_apply_eq).2 ((D.target_i _).trans
        (congrArg D.union.base₁.i (P.target.toDiffeomorph.apply_symm_apply m))).symm
    have hj : ∀ m, (readIso (n + n') D.extends s).toXHomeomorph.toDiffeomorph (U₁.j m) =
        U.toDisjointUnion.j ((readIso n' D.extends₁ r').toXHomeomorph.toDiffeomorph m) := fun m =>
      (Q.target.toDiffeomorph.symm_apply_eq).2 ((D.target_j _).trans
        (congrArg D.union.base₁.j (P'.target.toDiffeomorph.apply_symm_apply m))).symm
    let U₀ := unionOfIso U U₁ (readIso n D.extends₀ r) (readIso n' D.extends₁ r')
      (readIso (n + n') D.extends s) hi hj
    have h := hunion (toExtendedFilling n D.extends₀ r) (toExtendedFilling n' D.extends₁ r')
      (toExtendedFilling (n + n') D.extends s) D.union U₀ I I' (fun _ => rfl) (fun _ => rfl)
      (hI ▸ hI' ▸ D.isCompl_coupon) rfl
    have hn := E.tensorIso_natural U₀ U (readIso n D.extends₀ r) (readIso n' D.extends₁ r')
      (readIso (n + n') D.extends s) hi hj
    refine (congrArg (E.tensorIso U) (hV Q (n + n') D.extends s)).trans
      ((LinearMap.congr_fun hn _).trans ((congrArg (TensorProduct.map _ _) h).trans ?_))
    exact congrArg₂ (· ⊗ₜ[k] ·) (hV P n D.extends₀ r).symm (hV P' n' D.extends₁ r').symm
  · have hQ : P.Extends Q.map := fun m => h.elim m
    obtain ⟨⟨A, hA⟩, B, hB⟩ := MappedGraph.exists_paths
      (P := (P.withMap Q.map).toMappedGraph)
      (fun r => MappedGraph.image (T.tracks (.inl r)).2)
      fun c => MappedGraph.image (T.tracks (.inr c)).2
    let r : (P.withMap Q.map).Reading := .ofTracks (t := T.tracks) hA hB
    have h' : IsEmpty (toExtendedFilling n hQ r).surface.toXManifold.M :=
      ⟨fun m => h.elim ((readIso n hQ r).toXHomeomorph.toDiffeomorph m)⟩
    refine (congrArg (E.unitIso N h) (hV P n hQ r)).trans ?_
    refine (ShortProofs.SurgeryHQFT.unitIso_act E (readIso n hQ r) h' h _).trans ?_
    refine (hclosed (toExtendedFilling n hQ r) h' hc
      ((T.toPlainPresentation P.isFilling.2).byInputs P.isFilling hA hB) m J
        hJ.isRepresentativeSimples).trans ?_
    exact congrArg (_ * ·) (T.value_byInputs P.isFilling hA hB D hS hJ)

end FurtherTheory.GraphHQFT

end
