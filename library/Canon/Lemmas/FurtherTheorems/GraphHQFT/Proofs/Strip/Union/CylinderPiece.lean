/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.WeightedMap
import Canon.Lemmas.HQFT.StateSum.Cylinder.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Identity.CylinderSame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.SamePiece

/-!
# Pieces of cylinders

The part of a cylinder over some components of the surface is a cylinder over these components, but
for isomorphisms of the colours.  Hence the cylinders over both parts of a disjoint union are pieces
of the cylinder over the union.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.weakCylinder`: a part of a cylinder is a
  cylinder.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Cylinder.exists_piece`: the cylinders over both parts
  of a disjoint union are pieces.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Piece

variable {M N L : ColouredSurface S φ} {U : Set L.M} {Q : ColouredCobordism L L} {i : M.IsoOnto L U}
  (A : Q.Piece i i) (g : Q.mapClass.Rep) (K : Q.WeakCylinder)
  {F : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ A.space.W}
  (hF : ∀ m t, A.map (F (m, t)) = K.toDiffeomorph (i.toFun m, t))

/-- The arc at a marked point of the part is the arc over its image. -/
theorem partArc_tip (a : M.marks) :
    (Q.graph.partArc (range A.map) ((A.cob g).source.tip a).1 : Fin Q.graph.arcs) =
      K.arc (i.mark a) :=
  (ColouredSurface.EndIso.tip_eq_partArc g A.isInclusion i Q.source A.source A.map_source
    a).symm.trans (congrArg Prod.fst (K.source_tip (i.mark a)))

/-- The lines along the framings of the arcs of the part. -/
theorem apply_rise_arc {r : Fin (A.cob g).graph.arcs} {b : L.marks}
    (hr : (Q.graph.partArc (range A.map) r : Fin Q.graph.arcs) = K.arc b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    A.map ((A.cob g).graph.rise (.inl r) (1 / 2, t) z) =
      Q.graph.rise (.inl (K.arc b)) (1 / 2, t) z :=
  (Q.graph.apply_thick A.isInclusion (.inl r) ⟨by norm_num, ht, hz⟩).trans
    (congrArg (fun b => Q.graph.arc b (1 / 2, t, z)) hr)

include hF

/-- The product structure of the part is that of the cylinder. -/
theorem symm_map (w : A.space.W) :
    K.toDiffeomorph.symm (A.map w) = (i.toFun (F.symm w).1, (F.symm w).2) := by
  have h := hF (F.symm w).1 (F.symm w).2
  rw [Prod.mk.eta, F.apply_symm_apply] at h
  rw [h, K.toDiffeomorph.symm_apply_apply]

/-- The arcs of the part are those over the marked points. -/
theorem bijective_tip : Bijective fun a => ((A.cob g).source.tip a).1 := by
  refine ⟨fun a b h => ?_, fun r => ?_⟩
  · have h' := (A.partArc_tip g K a).symm.trans
      ((congrArg (fun r => (Q.graph.partArc (range A.map) r : Fin Q.graph.arcs)) h).trans
        (A.partArc_tip g K b))
    exact Subtype.ext (i.injective (congrArg Subtype.val (K.arc.injective h')))
  · obtain ⟨b, hb⟩ := K.arc.surjective (Q.graph.partArc (range A.map) r)
    have h := (A.apply_rise_arc g K hb.symm (t := 0) (by norm_num) (z := 0) (by norm_num)).trans
      (K.arc_eq b 0)
    have h' := (congrArg Prod.fst (A.symm_map K hF _)).symm.trans
      (congrArg Prod.fst (K.toDiffeomorph.symm_apply_eq.2 h))
    let a : M.marks := ⟨_, (i.mem_marks _).1 (mem_of_eq_of_mem h' b.2)⟩
    refine ⟨a, (Q.graph.partArc (range A.map)).injective (Subtype.ext ?_)⟩
    exact (A.partArc_tip g K a).trans ((congrArg K.arc (Subtype.ext h')).trans hb)

theorem arc_eq (a : M.marks) (t : I) :
    (A.cob g).graph.rise (.inl ((A.cob g).source.tip a).1) (1 / 2, t) 0 =
      F (a, if M.sign a then t else σ t) :=
  A.isInclusion.injective ((A.apply_rise_arc g K (A.partArc_tip g K a) t.2 (by norm_num)).trans
    ((K.arc_eq _ t).trans ((hF _ _).trans (by rw [← i.sign_eq]; rfl)).symm))

/-- The framing lifts the directions of the marked points. -/
theorem framing_eq (a : M.marks) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z =>
      (F.symm ((A.cob g).graph.rise (.inl ((A.cob g).source.tip a).1) (1 / 2, t) z)).1) 0 1 =
        c • (M.direction a).someVector := by
  obtain ⟨c, hc, h⟩ := K.framing_eq (i.mark a) t ht
  let r : ℝ → A.space.W := (A.cob g).graph.rise (.inl ((A.cob g).source.tip a).1) (1 / 2, t)
  let f (z : ℝ) : M.M := (F.symm (r z)).1
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) f 0 :=
    mdifferentiableAt_fst.comp (0 : ℝ) ((F.symm.mdifferentiable (by simp) _).comp (0 : ℝ)
      ((A.cob g).graph.mdifferentiableAt_rise (.inl ((A.cob g).source.tip a).1) (a := (1 / 2, t))
        ⟨rfl, ht⟩))
  have h₀ : f 0 = a := congrArg Prod.fst (F.symm_apply_eq.2 (A.arc_eq g K hF a ⟨t, ht⟩))
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) i.toFun (a : M.M)
  have hJ : Function.Injective J := by
    have := i.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (a : M.M)
    rw [show J = _ from this.symm]
    exact (i.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (a : M.M)).injective
  let v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := (M.direction a).someVector
  let w : EuclideanSpace ℝ (Fin 2) := (L.direction (i.mark a)).someVector
  have h₁ : J v = c • w := by
    have h₁ : HasMFDerivAt (𝓡 2) (𝓡 2) i.toFun (f 0) J := by
      rw [h₀]
      exact (i.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt
    have h₂ := congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => D 1)
      (h₁.comp (0 : ℝ) hf.hasMFDerivAt).mfderiv
    refine h₂.symm.trans (Eq.trans ?_ h)
    refine congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => D 1)
      (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz
    exact (congrArg Prod.fst (A.symm_map K hF _)).symm.trans (congrArg (fun w =>
      (K.toDiffeomorph.symm w).1) (A.apply_rise_arc g K (A.partArc_tip g K a) ht hz))
  have hw : w ≠ 0 := (L.direction (i.mark a)).someVector_ne_zero
  have h₂ : SameRay ℝ (J v) (J v₀) := h₁ ▸ ((i.direction_eq a).symm.pos_smul_left hc)
  obtain ⟨d, hd, h₃⟩ := (hJ.sameRay_map_iff.1 h₂).exists_pos_right
    (fun h₀ => smul_ne_zero hc.ne' hw (h₁.symm.trans ((congrArg J h₀).trans (map_zero J))))
      (M.direction a).someVector_ne_zero
  exact ⟨d, hd, h₃⟩

/-- Projections of tracks in the part are projections in the cylinder. -/
theorem projectsTrack_track {p : M.Point} {q : (A.cob g).Point} {r : Fin (A.cob g).graph.arcs}
    {a : M.marks} {τ : (A.cob g).Track q (.inl r)} {γ : M.Track p a} (h : ProjectsTrack F τ γ)
    {r' : Fin Q.graph.arcs} (hr : r' = Q.graph.partArc (range A.map) r) :
    ProjectsTrack K.toDiffeomorph (ColouredXGraph.track τ hr) (i.track γ) := by
  obtain ⟨δ', δ, t₀, ht₀, rfl, rfl, h, h'⟩ := h
  refine ⟨(δ'.map (Q.graph.offGraph A.isInclusion).continuous).cast rfl
    ((Q.inclusion g A.isInclusion).copy_arc ((Q.withMap g).mem_support_comap A.isInclusion) hr),
      i.arrival δ, t₀, ht₀, rfl, rfl,
      fun t ht => (congrArg Prod.fst (A.symm_map K hF _)).trans (congrArg i.toFun (h t ht)),
      fun t ht => ⟨Q.graph.apply_mem_above A.isInclusion hr (h' t ht).1, fun h₁ => ?_⟩⟩
  refine mem_of_eq_of_mem ?_ (Q.graph.apply_mem_above A.isInclusion hr ((h' t ht).2 h₁))
  exact (congrArg (fun s => K.toDiffeomorph (i.toFun (δ.1 t), s))
    (congrArg Prod.snd (A.symm_map K hF _))).trans (hF _ _).symm

/-- Projections of detours in the part are projections in the cylinder. -/
theorem projectsDetour_detour {p : M.Point} {q q' : (A.cob g).Point} {β' : (A.cob g).Detour q q'}
    {β : M.Loop p} (h : ProjectsDetour F β' β) :
    ProjectsDetour K.toDiffeomorph ((Q.inclusion g A.isInclusion).detour
      ((Q.withMap g).mem_support_comap A.isInclusion) ((Q.withMap g).mem_points_comap A.isInclusion)
        β') (i.loop β) := by
  obtain ⟨δ', δ, rfl, rfl, h⟩ := h
  exact ⟨δ'.map (Q.graph.offGraph A.isInclusion).continuous, δ.map i.offMarks.continuous, rfl, rfl,
    fun t => (congrArg Prod.fst (A.symm_map K hF _)).trans (congrArg i.toFun (h t))⟩

/-- The isomorphism of the colour of a track and that of its projection. -/
def colourIso {p : M.Point} {q : (A.cob g).Point} {r : Fin (A.cob g).graph.arcs} {a : M.marks}
    (τ : (A.cob g).Track q (.inl r)) (γ : M.Track p a) (h : ProjectsTrack F τ γ)
    (hr : r = ((A.cob g).source.tip a).1) : (A.cob g).colouring.colour τ ≅ M.colour γ :=
  K.colourIso (ColouredXGraph.track τ rfl) (i.track γ) (A.projectsTrack_track g K hF h rfl)
    (hr ▸ A.partArc_tip g K a) ≪≫ (i.colourIso γ _ rfl).symm

/-- At an end, these isomorphisms are those of the end. -/
theorem colourIso_eq_symm {o : Bool} {r : L.EndIso Q.toColouredXGraph o}
    (e : EndMap M.toPointedClosedManifold A.space o)
    (h₀ : ∀ m, A.map (e.toFun m) = r.toFun (i.toFun m))
    (H : ∀ {p : L.Point} {q : Q.Point} {a : L.marks} (γ : L.Track p a)
      (τ : Q.Track q (.inl (r.tip a).1)) (h h' hr),
        K.colourIso τ γ h' hr = (r.colourIso γ τ h).symm)
    {p : M.Point} {q : (A.cob g).Point} {a : M.marks} (γ : M.Track p a)
    (τ : (A.cob g).Track q (.inl ((ColouredSurface.EndIso.comap g A.isInclusion i r e h₀).tip a).1))
    (h : MarkedSurface.MapsTrack e.toFun γ τ) (h' hr) : A.colourIso g K hF τ γ h' hr =
      ((ColouredSurface.EndIso.comap g A.isInclusion i r e h₀).colourIso γ τ h).symm := by
  have ht := ColouredSurface.EndIso.tip_eq_partArc g A.isInclusion i r e h₀ a
  have key : ∀ {b : Fin Q.graph.arcs} (hb : b = Q.graph.partArc (range A.map) _) (h₁ h₂ h₃ h₄),
      eqToIso ((Q.inclusion g A.isInclusion).colour_track _ _ _ τ hb rfl) ≪≫
        K.colourIso (ColouredXGraph.track τ rfl) (i.track γ) h₃ h₄ =
          K.colourIso (ColouredXGraph.track τ hb) (i.track γ) h₁ h₂ := by
    rintro _ rfl _ _ _ _
    exact Iso.refl_trans _
  have aux : ∀ {A₀ A₁ A₂ A₃ : C} (a : A₀ ≅ A₁) {b : A₁ ≅ A₂} {e : A₂ ≅ A₃} {X : A₃ ≅ A₁}
      (_ : e ≪≫ X = b.symm), X ≪≫ a.symm = (a ≪≫ b ≪≫ e).symm := by
    intro A₀ A₁ A₂ A₃ a b e X h
    rw [Iso.trans_symm, Iso.trans_symm, ← h, Iso.symm_self_id_assoc]
  exact aux _ ((key ht (A.projectsTrack_track g K hF h' ht)
    (ht.trans (hr ▸ A.partArc_tip g K a)) _ _).trans (H (i.track γ) (ColouredXGraph.track τ ht)
      (ColouredSurface.EndIso.mapsTrack_comap g A.isInclusion i r e h₀ γ τ h) _ _))

/-- **The part of a cylinder** over some components is a cylinder over them, but for isomorphisms of
the colours. -/
def weakCylinder : (A.cob g).WeakCylinder where
  toDiffeomorph := F
  source_eq m :=
    A.isInclusion.injective ((A.map_source m).trans ((K.source_eq _).trans (hF m 0).symm))
  target_eq m :=
    A.isInclusion.injective ((A.map_target m).trans ((K.target_eq _).trans (hF m 1).symm))
  coupons_eq := by
    have : IsEmpty (Fin Q.graph.coupons) := K.coupons_eq ▸ Fin.isEmpty
    exact Nat.card_eq_zero.2 (.inl ⟨fun c => this.false c.1⟩)
  arc := .ofBijective _ (A.bijective_tip g K hF)
  arc_eq := A.arc_eq g K hF
  framing_eq a _ ht := A.framing_eq g K hF a ht
  mapClass_eq := by
    obtain ⟨g₁, h₁, H⟩ := K.mapClass_eq
    refine ⟨⟨g₁.1.comap i.offMarks fun m hm => (i.mem_basepoints m.1).2 hm,
      (congrArg (BasedMap.HomotopyClass.comap i.offMarks _) g₁.2).trans i.mapClass_comp⟩,
      ⟨h₁.1.comap (Q.graph.offGraph A.isInclusion) fun _ hp =>
        hp.imp (A.isInclusion.mem_boundaryPoints _).2 id,
        (MappedGraph.comap_mapClass (P := (A.cob g).toXGraph) (Q := (Q.withMap g).toMappedGraph)
          A.isInclusion).symm ▸ congrArg (BasedMap.HomotopyClass.comap _ _) h₁.2⟩,
      fun m t w hw => H (i.offMarks m) t (Q.graph.offGraph A.isInclusion w)
        ((congrArg A.map hw).trans (hF _ _))⟩
  colourIso := A.colourIso g K hF
  colourIso_detour {p q q' r a} β' β hβ τ γ h τ' γ' h' hτ hγ hr b hb' hb := by
    let s := (Q.withMap g).mem_support_comap A.isInclusion
    let t := (Q.withMap g).mem_points_comap A.isInclusion
    have hd : ((Q.inclusion g A.isInclusion).detour s t β').trans (ColouredXGraph.track τ rfl) =
        ColouredXGraph.track τ' rfl :=
      ((Q.inclusion g A.isInclusion).detour_trans_track s t β' τ rfl).trans
        (congrArg ((Q.inclusion g A.isInclusion).track s t · rfl) hτ)
    have hi : (i.track γ).comp (i.loop β) = i.track γ' := (i.track_comp β γ).trans (by rw [hγ])
    have he := ((Q.inclusion g A.isInclusion).elem_detour s t β').trans hb'
    have he' := (i.elem_loop φ β).trans hb
    exact ColouredXGraph.Iso.trans_eq_trans_mapIso (K.colourIso_detour
      ((Q.inclusion g A.isInclusion).detour s t β') (i.loop β) (A.projectsDetour_detour g K hF hβ)
        (ColouredXGraph.track τ rfl) (i.track γ) (A.projectsTrack_track g K hF h rfl)
          (ColouredXGraph.track τ' rfl) (i.track γ') (A.projectsTrack_track g K hF h' rfl) hd hi
            (hr ▸ A.partArc_tip g K a) b he he')
      (WeakCylinder.symm_trans_eq (i.colourIso_comp β _ rfl γ γ' _ _ rfl rfl hγ hi b hb he'))
  source_colourIso γ τ h h' hr :=
    A.colourIso_eq_symm g K hF A.source A.map_source K.source_colourIso γ τ h h' hr
  target_colourIso γ τ h h' hr :=
    A.colourIso_eq_symm g K hF A.target A.map_target K.target_colourIso γ τ h h' hr

omit hF

variable (D : M.DisjointUnion N L) {s : L.marks → ℝ} (hs : L.AreSizes s) {n : ℕ}
  (e : L.marks ≃ Fin n)

/-- The product of a part of a surface with `[0, 1]` is a piece of that of the surface. -/
def ofCylinder : (L.cylinder hs e).Piece D.i D.i where
  space := M.bare.cylinderCobordism.toCobordism
  map := XManifold.cylinderProdMap D.i.toFun
  isInclusion := .of_disjointUnion D.bare.cylinder
  source := ⟨M.endDiffeomorph false, M.orientation.isPreserving_id, image_id _⟩
  target := ⟨M.endDiffeomorph true, M.orientation.isPreserving_id, image_id _⟩
  map_source _ := rfl
  map_target _ := rfl

/-- This piece is a cylinder, but for isomorphisms of the colours. -/
def weakCylinderOfCylinder (g) : ((ofCylinder D hs e).cob g).WeakCylinder :=
  (ofCylinder D hs e).weakCylinder g (L.cylinderData hs e).weak
    (F := M.bare.cylinderData.toDiffeomorph) fun _ _ => rfl

end Piece

end FurtherTheory.GraphHQFT.ColouredCobordism

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : ColouredSurface S φ}

/-- **The cylinders over both parts of a disjoint union** are isomorphic to complementary pieces of
every cobordism that is isomorphic to the cylinder over the union. -/
theorem Cylinder.exists_piece (D : M.DisjointUnion N L) {W : ColouredCobordism M M}
    {W' : ColouredCobordism N N} {W'' Q : ColouredCobordism L L} (h : W.Cylinder) (h' : W'.Cylinder)
    (h'' : W''.Cylinder) (hQ : W''.Same Q) :
    ∃ (A : Q.Piece D.i D.i) (B : Q.Piece D.j D.j), IsCompl (range A.map) (range B.map) ∧
      ∀ g, W.Same (A.cob g) ∧ W'.Same (B.cob g) := by
  obtain ⟨s, hs⟩ := L.exists_areSizes
  have := L.finite_marks.to_subtype
  let e := Finite.equivFin L.marks
  obtain ⟨Φ, H⟩ := ((L.cylinderData hs e).same h'').trans hQ
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = (L.cylinder hs e).mapClass :=
    Quotient.exists_rep _
  obtain ⟨A, hA, H₁⟩ := Piece.exists_piece H (.ofCylinder D hs e) ⟨g, hg⟩
  obtain ⟨B, hB, H₂⟩ := Piece.exists_piece H (.ofCylinder D.symm hs e) ⟨g, hg⟩
  refine ⟨A, B, ?_, fun g' =>
    ⟨(WeakCylinder.same h.weak (Piece.weakCylinderOfCylinder D hs e _)).trans (H₁ g'),
      (WeakCylinder.same h'.weak (Piece.weakCylinderOfCylinder D.symm hs e _)).trans (H₂ g')⟩⟩
  rw [hA, hB, ← eq_compl_iff_isCompl]
  exact (congrArg (Φ.toDiffeomorph '' ·) D.bare.cylinder.isCompl_range.eq_compl).trans
    (image_compl_eq Φ.toDiffeomorph.toEquiv.bijective)

end FurtherTheory.GraphHQFT.ColouredCobordism

end
