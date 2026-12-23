/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Colours

/-!
# Ends on components

An end of a coloured cobordism gives one of its part on some components of the manifold.

## Main definitions

* `FurtherTheory.GraphHQFT.EndMap`: a surface is identified with an end of a cobordism.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.comap`: the ends of the part.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **A surface is identified with the outgoing (`o = true`) or the incoming end** of a
cobordism. -/
structure EndMap (M : PointedClosedManifold.{0} 2) (V : HQFT.Cobordism.{0} 2) (o : Bool) where
  /-- The diffeomorphism. -/
  toDiffeomorph : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface V o).M
  isPreserving : M.orientation.IsPreserving (endSurface V o).orientation toDiffeomorph
  image_basepoints : toDiffeomorph '' M.basepoints = (endSurface V o).basepoints

/-- The map to the manifold. -/
def EndMap.toFun {M : PointedClosedManifold.{0} 2} {V : HQFT.Cobordism.{0} 2} {o : Bool}
    (e : EndMap M V o) (m : M.M) : V.W :=
  endIncl V o (e.toDiffeomorph m)

/-- The map to the manifold is smooth. -/
theorem EndMap.contMDiff {M : PointedClosedManifold.{0} 2} {V : HQFT.Cobordism.{0} 2} {o : Bool}
    (e : EndMap M V o) : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ e.toFun :=
  (contMDiff_endIncl V o).comp e.toDiffeomorph.contMDiff

/-- Commutative squares are put together. -/
theorem trans_mapIso_three {C : Type u} [Category.{v} C] {F : C ⥤ C} {A A' B B' D D' E E' : C}
    {a : A ≅ B} {b : B ≅ D} {c : D ≅ E} {a' : A' ≅ B'} {b' : B' ≅ D'} {c' : D' ≅ E'}
    {i : A' ≅ F.obj A} {j : B' ≅ F.obj B} {l : D' ≅ F.obj D} {m : E' ≅ F.obj E}
    (h₁ : c' ≪≫ m = l ≪≫ F.mapIso c) (h₂ : b' ≪≫ l = j ≪≫ F.mapIso b)
    (h₃ : a' ≪≫ j = i ≪≫ F.mapIso a) :
    (a' ≪≫ b' ≪≫ c') ≪≫ m = i ≪≫ F.mapIso (a ≪≫ b ≪≫ c) := by
  rw [F.mapIso_trans, F.mapIso_trans, ← Iso.trans_assoc i, ← h₃, Iso.trans_assoc, Iso.trans_assoc,
    h₁, ← Iso.trans_assoc b', h₂, Iso.trans_assoc, Iso.trans_assoc]

/-- The velocity of the image of a curve. -/
theorem IsInclusion.mfderiv_velocity {V W : HQFT.Cobordism.{0} 2} {u : V.W → W.W}
    (hu : IsInclusion u) {c : ℝ → V.W} (hc : velocity c ≠ 0) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) u (c 0) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1))) (velocity c) = velocity (u ∘ c) := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 := by
    by_contra h
    exact hc (by rw [velocity, mfderiv_zero_of_not_mdifferentiableAt h]; rfl)
  exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => A 1) (mfderiv_comp (0 : ℝ)
    (hu.isLocalDiffeomorph.mdifferentiable (by simp) _) h)).symm

/-- A point above an arc in the part is above the arc. -/
theorem RibbonGraph.apply_mem_above {V W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {u : V.W → W.W}
    (hu : IsInclusion u) {a : Fin Γ.arcs} {b : Fin (Γ.comap hu).arcs}
    (h : a = Γ.partArc (range u) b) {w : V.W} (hw : w ∈ (Γ.comap hu).above (.inl b)) :
    u w ∈ Γ.above (.inl a) := by
  subst h
  obtain ⟨p, hp, rfl⟩ := hw
  exact ⟨p, hp, (Γ.apply_thick hu (.inl b) hp.1).symm⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {V : HQFT.Cobordism.{0} 2} {P : ColouredXGraph S φ} (g : P.mapClass.Rep)
  {u : V.W → P.space.W} (hu : IsInclusion u) {M L : ColouredSurface S φ} {U : Set L.M} {o : Bool}
  (i : M.IsoOnto L U) (r : L.EndIso P o) (e : EndMap M.toPointedClosedManifold V o)
  (h : ∀ m, u (e.toFun m) = r.toFun (i.toFun m))

include hu h in
/-- The arc at a marked point is in the part. -/
theorem inPart_tip (a : M.marks) : P.graph.InPart (range u) (.inl (r.tip (i.mark a)).1) :=
  (P.graph.thick_mem_iff hu.isClopen_range (e := .inl _) (RibbonGraph.end_mem_box _)).1
    ⟨_, (h a).trans (r.apply_mark (i.mark a))⟩

/-- The end of an arc in the part at a marked point. -/
def partTip (a : M.marks) : Fin (P.comap g hu).graph.arcs × Bool :=
  ((P.graph.partArc (range u)).symm ⟨_, inPart_tip hu i r e h a⟩, (r.tip (i.mark a)).2)

theorem tip_eq_partArc (a : M.marks) :
    (r.tip (i.mark a)).1 = P.graph.partArc (range u) (partTip g hu i r e h a).1 :=
  (congrArg Subtype.val ((P.graph.partArc (range u)).apply_symm_apply
    ⟨_, inPart_tip hu i r e h a⟩)).symm

/-- The line along the framing through the end of an arc. -/
theorem apply_rise_partTip (a : M.marks) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    u ((P.comap g hu).graph.rise (.inl (partTip g hu i r e h a).1)
      (1 / 2, level (r.tip (i.mark a)).2) z) =
        P.graph.rise (.inl (r.tip (i.mark a)).1) (1 / 2, level (r.tip (i.mark a)).2) z := by
  refine (P.graph.apply_thick hu (.inl _) ⟨by norm_num, RibbonGraph.level_mem _, hz⟩).trans ?_
  exact congrArg (fun b => P.graph.arc b _) (tip_eq_partArc g hu i r e h a).symm

/-- The track of the arc at a marked point. -/
theorem mapsTrack_comap {p : M.Point} {a : M.marks} (γ : M.Track p a) {q : (P.comap g hu).Point}
    (τ : (P.comap g hu).Track q (.inl (partTip g hu i r e h a).1))
    (hτ : MarkedSurface.MapsTrack e.toFun γ τ) :
    MarkedSurface.MapsTrack r.toFun (i.track γ)
      (ColouredXGraph.track τ (tip_eq_partArc g hu i r e h a)) := by
  obtain ⟨δ, δ', t, ht, rfl, rfl, h₁, h₂⟩ := hτ
  refine ⟨i.arrival δ, (δ'.map (P.graph.offGraph hu).continuous).cast rfl
    ((P.inclusion g hu).copy_arc ((P.withMap g).mem_support_comap hu)
      (tip_eq_partArc g hu i r e h a)), t, ht, rfl, rfl,
    fun s hs => (congrArg u (h₁ s hs)).trans (h _), fun s hs => ⟨?_, fun hs' => ?_⟩⟩
  · exact P.graph.apply_mem_above hu (tip_eq_partArc g hu i r e h a) (h₂ s hs).1
  · exact mem_of_eq_of_mem (h _).symm
      (P.graph.apply_mem_above hu (tip_eq_partArc g hu i r e h a) ((h₂ s hs).2 hs'))

/-- The end of the arc is on no coupon. -/
theorem partTip_notMem (a : M.marks) (c : Fin (P.comap g hu).graph.coupons) (top : Bool) :
    partTip g hu i r e h a ∉ (P.comap g hu).graph.legs c top := by
  refine (P.graph.forall_notMem_partLegs_iff hu.isClopen_range _ _).2 (fun c top hm => ?_) c top
  have he : ((P.graph.partArc (range u) (partTip g hu i r e h a).1 : Fin P.graph.arcs),
      (r.tip (i.mark a)).2) = r.tip (i.mark a) :=
    Prod.ext (tip_eq_partArc g hu i r e h a).symm rfl
  exact r.tip_notMem (i.mark a) c top (he ▸ hm)

/-- The direction of a marked point is that of the framing. -/
theorem direction_comap (a : M.marks) :
    SameRay ℝ (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) e.toFun (a : M.M) (M.direction a).someVector)
      (velocity ((P.comap g hu).graph.rise (.inl (partTip g hu i r e h a).1)
        (1 / 2, level (r.tip (i.mark a)).2))) := by
  let c : ℝ → V.W := (P.comap g hu).graph.rise (.inl (partTip g hu i r e h a).1)
    (1 / 2, level (r.tip (i.mark a)).2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) e.toFun (a : M.M)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) i.toFun (a : M.M)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (i.toFun a)
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) u (e.toFun a)
  have hc : c 0 = e.toFun a := hu.injective ((apply_rise_partTip g hu i r e h a (by norm_num)).trans
    ((r.apply_mark (i.mark a)).symm.trans (h a).symm))
  have h₁ : D (velocity c) = velocity (P.graph.rise (.inl (r.tip (i.mark a)).1)
      (1 / 2, level (r.tip (i.mark a)).2)) := by
    have h₁ := hu.mfderiv_velocity (c := c)
      ((P.comap g hu).graph.velocity_end_ne_zero (partTip_notMem g hu i r e h a))
    rw [hc] at h₁
    exact h₁.trans (velocity_congr fun z hz => apply_rise_partTip g hu i r e h a hz)
  have h₂ : D.comp A = J.comp B := by
    have h₁ := mfderiv_comp (a : M.M) (hu.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) (a : M.M))
    have h₂ := mfderiv_comp (a : M.M) (r.contMDiff.mdifferentiable (by simp) _)
      (i.isLocalDiffeomorph.mdifferentiable (by simp) (a : M.M))
    rw [show u ∘ e.toFun = r.toFun ∘ i.toFun from funext h] at h₁
    exact h₁.symm.trans h₂
  have hD : Function.Injective D := by
    have := hu.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (e.toFun a)
    rw [show D = _ from this.symm]
    exact (hu.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (e.toFun a)).injective
  refine hD.sameRay_map_iff.1 ?_
  have h₃ := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
    A (M.direction a).someVector) h₂
  refine (congrArg₂ (SameRay ℝ) h₃ h₁).mpr ?_
  exact ((i.direction_eq a).map J.toLinearMap).trans (r.direction_eq (i.mark a)) fun h₀ =>
    absurd (r.injective_mfderiv _ (h₀.trans (map_zero _).symm))
      (L.direction (i.mark a)).someVector_ne_zero

/-- **The end of a part.** -/
def comap : M.EndIso (P.comap g hu) o where
  toDiffeomorph := e.toDiffeomorph
  isPreserving := e.isPreserving
  image_basepoints := e.image_basepoints
  mem_marks m := (P.graph.mem_support_comap_iff hu _).trans
    ((iff_of_eq (congrArg (· ∈ P.graph.support) (h m))).trans
      ((r.mem_marks _).trans (i.mem_marks m)))
  tip := partTip g hu i r e h
  apply_mark a := hu.injective ((h a).trans ((r.apply_mark (i.mark a)).trans
    (apply_rise_partTip g hu i r e h a (by norm_num)).symm))
  direction_eq := direction_comap g hu i r e h
  sign_eq a := (i.sign_eq a).symm.trans (r.sign_eq (i.mark a))
  mapClass_eq := ⟨⟨(g.1.comap r.offMarks fun _ hm => .inl (r.toFun_mem_boundaryPoints hm)).comap
    i.offMarks fun m hm => (i.mem_basepoints m.1).2 hm, by
      rw [← i.mapClass_comp, ← r.comap_mapClass]
      exact congrArg (fun q => BasedMap.HomotopyClass.comap i.offMarks _
        (BasedMap.HomotopyClass.comap r.offMarks _ q)) g.2⟩,
    ((P.withMap g).toMappedGraph.comap hu).rep, fun m w hw =>
        congrArg g.1.1 (Subtype.ext ((h m.1).symm.trans (congrArg u hw.symm)))⟩
  colourIso γ τ hτ := i.colourIso γ _ rfl ≪≫
    r.colourIso _ _ (mapsTrack_comap g hu i r e h γ τ hτ) ≪≫
    eqToIso ((P.inclusion g hu).colour_track _ _ _ τ (tip_eq_partArc g hu i r e h _) rfl)
  colourIso_comp {p q a} β β' hβ γ γ' τ τ' hγ hτ h₀ h₀' b hb hb' := by
    subst hγ hτ
    let s := (P.withMap g).mem_support_comap hu
    let t := (P.withMap g).mem_points_comap hu
    have ht := tip_eq_partArc g hu i r e h a
    have hd := (P.inclusion g hu).detour_trans_track s t β' τ ht
    have he := ((P.inclusion g hu).elem_detour s t β').trans hb'
    have hi := (i.elem_loop φ β).trans hb
    refine trans_mapIso_three ((P.inclusion g hu).iso_track s t P.colouring.toPrecolouring rfl hb'
      ht rfl rfl hd he) (r.colourIso_comp (i.loop β) ((P.inclusion g hu).detour s t β') ?_
        (i.track γ) (i.track (γ.comp β)) _ _ (i.track_comp β γ) hd
        (mapsTrack_comap g hu i r e h γ τ h₀) (mapsTrack_comap g hu i r e h _ _ h₀') b hi he)
      (i.colourIso_comp β _ rfl γ _ _ _ rfl rfl rfl (i.track_comp β γ) b hb hi)
    obtain ⟨δ, δ', rfl, rfl, hδ⟩ := hβ
    exact ⟨δ.map i.offMarks.continuous, δ'.map (P.graph.offGraph hu).continuous, rfl, rfl,
      fun s => (congrArg u (hδ s)).trans (h _)⟩

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
