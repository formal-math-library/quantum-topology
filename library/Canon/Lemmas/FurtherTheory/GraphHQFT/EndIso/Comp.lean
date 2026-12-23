/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.UnionUnique

/-!
# Isomorphisms of coloured surfaces onto the same end

An isomorphism of a coloured surface onto an end of a coloured `G`-graph is followed by isomorphisms
from other coloured surfaces.  All isomorphisms onto this end are obtained so, and only once.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.comp`: the composite.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.bijective_comp`: the isomorphisms onto an end are
  those onto a surface that is this end.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

open MarkedSurface (MapsTrack MapsLoop)

variable {M N : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (b : N.EndIso P o)
  (f : M.IsoOnto N univ)

/-- A track determines the same track of an arc as its image. -/
theorem mapsTrack_track_of_comp {p : M.Point} {a : M.marks} {γ : M.Track p a} {q : P.Point}
    {r : Fin P.graph.arcs} {τ : P.Track q (.inl r)}
    (h : MapsTrack (fun m => b.toFun (f.toFun m)) γ τ) : MapsTrack b.toFun (f.track γ) τ := by
  obtain ⟨δ, δ', t, ht, rfl, h, h₁, h₂⟩ := h
  exact ⟨f.arrival δ, δ', t, ht, rfl, h, h₁, h₂⟩

/-- A loop determines the same loop as its image. -/
theorem mapsLoop_loop_of_comp {p : M.Point} {β : M.Loop p} {q : P.Point} {β' : P.Detour q q}
    (h : MapsLoop (fun m => b.toFun (f.toFun m)) β β') : MapsLoop b.toFun (f.loop β) β' := by
  obtain ⟨δ, δ', rfl, rfl, H⟩ := h
  exact ⟨δ.map f.offMarks.continuous, δ', rfl, rfl, H⟩

/-- The isomorphism `f` of coloured surfaces, followed by the isomorphism `b` onto an end. -/
def comp : M.EndIso P o where
  toDiffeomorph := f.toDiffeomorph.trans b.toDiffeomorph
  isPreserving := b.isPreserving.comp f.isPreserving (b.toDiffeomorph.mdifferentiable (by simp))
    (f.toDiffeomorph.mdifferentiable (by simp))
  image_basepoints := by
    have h : f.toDiffeomorph '' M.basepoints = N.basepoints := by
      rw [show M.basepoints = f.toFun ⁻¹' N.basepoints from (Set.ext f.mem_basepoints).symm]
      exact image_preimage_eq _ f.toDiffeomorph.surjective
    rw [← b.image_basepoints, ← h, ← image_comp]
    rfl
  mem_marks m := (b.mem_marks _).trans (f.mem_marks m)
  tip a := b.tip (f.mark a)
  apply_mark a := b.apply_mark (f.mark a)
  direction_eq a := by
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) b.toFun (f.toFun a)
    have h₁ : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (b.toFun ∘ f.toFun) (a : M.M) =
        J.comp (mfderiv (𝓡 2) (𝓡 2) f.toFun (a : M.M)) :=
      mfderiv_comp (a : M.M) (b.contMDiff.mdifferentiable (by simp) _)
        (f.isLocalDiffeomorph.mdifferentiable (by simp) _)
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      SameRay ℝ (A (M.direction a).someVector) _) h₁).mpr ?_
    refine SameRay.trans ((f.direction_eq a).map J.toLinearMap) (b.direction_eq (f.mark a))
      fun h₀ => absurd (b.injective_mfderiv _ (h₀.trans (map_zero J).symm))
        (N.direction (f.mark a)).someVector_ne_zero
  sign_eq a := (f.sign_eq a).symm.trans (b.sign_eq _)
  mapClass_eq := by
    obtain ⟨g, h, H⟩ := b.mapClass_eq
    exact ⟨⟨g.1.comap f.offMarks fun m hm => (f.mem_basepoints m.1).2 hm,
      (congrArg (BasedMap.HomotopyClass.comap f.offMarks _) g.2).trans f.mapClass_comp⟩, h,
        fun m w hw => H (f.offMarks m) w hw⟩
  colourIso {p q a} γ τ h := f.colourIso γ _ rfl ≪≫
    b.colourIso (p := f.point p) (a := f.mark a) _ τ (b.mapsTrack_track_of_comp f h)
  colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' g hg hg' := by
    have hγ' : (f.track γ).comp (f.loop β) = f.track γ' := by rw [← hγ, f.track_comp]
    have hl := (f.elem_loop φ β).trans hg
    exact ColouredXGraph.Iso.trans_eq_trans_mapIso
      (f.colourIso_comp β _ rfl γ γ' _ _ rfl rfl hγ hγ' g hg hl)
      (b.colourIso_comp (f.loop β) β' (b.mapsLoop_loop_of_comp f hβ) _ _ τ τ' hγ' hτ
        (b.mapsTrack_track_of_comp f h) (b.mapsTrack_track_of_comp f h') g hl hg')

/-- The isomorphism of colours for any name of the arc. -/
theorem colourIsoAt_of_comp {p : M.Point} {a : M.marks} {c : Fin P.graph.arcs}
    (hb : (b.tip (f.mark a)).1 = c) (γ : M.Track p a) {q : P.Point} (τ : P.Track q (.inl c)) (h) :
    (b.comp f).colourIsoAt hb γ τ h =
      f.colourIso γ _ rfl ≪≫ b.colourIsoAt hb _ τ (b.mapsTrack_track_of_comp f h) := by
  subst hb
  rfl

theorem colourIsoAt_congr {r s : M.EndIso P o} (h : r = s) {p : M.Point} {a : M.marks}
    (γ : M.Track p a) {c : Fin P.graph.arcs} (hr : (r.tip a).1 = c) (hs : (s.tip a).1 = c)
    {q : P.Point} (τ : P.Track q (.inl c)) (h₁ h₂) :
    r.colourIsoAt hr γ τ h₁ = s.colourIsoAt hs γ τ h₂ := by
  subst h
  rfl

/-- Isomorphisms onto an end are equal if their maps and their isomorphisms of colours are. -/
theorem ext_of_colours {r s : M.EndIso P o} (h : ∀ m, r.toFun m = s.toFun m)
    (H : ∀ {p : M.Point} {a : M.marks} (γ : M.Track p a) {q : P.Point} {c : Fin P.graph.arcs}
      (hr : (r.tip a).1 = c) (hs : (s.tip a).1 = c) (τ : P.Track q (.inl c)) (h₁ h₂),
        r.colourIsoAt hr γ τ h₁ = s.colourIsoAt hs γ τ h₂) : r = s := by
  obtain ⟨f, _, _, _, t, ht, _, _, _, c, hc⟩ := r
  obtain ⟨f', _, _, _, t', ht', _, _, _, c', hc'⟩ := s
  obtain rfl : f = f' := Diffeomorph.ext fun m => injective_endIncl P.space o (h m)
  obtain rfl : t = t' := funext fun a => P.graph.end_injective ((ht a).symm.trans (ht' a))
  have e : @c = @c' := by
    funext p q a γ τ hτ
    exact H γ rfl rfl τ hτ hτ
  subst e
  rfl

/-- **The isomorphisms onto an end** are those onto a surface that is this end. -/
theorem bijective_comp : Function.Bijective (b.comp (M := M)) := by
  refine ⟨fun f f' h => ?_, fun r => ⟨r.changeIso b, ext_of_colours (r.toFun_change b) ?_⟩⟩
  · have h₁ : f.toMarkedIso = f'.toMarkedIso := MarkedSurface.IsoOnto.ext_toFun
      (funext fun m => b.injective (congrArg (fun r : M.EndIso P o => r.toFun m) h))
    obtain ⟨F, c, hc⟩ := f
    obtain ⟨F', c', hc'⟩ := f'
    obtain rfl : F = F' := h₁
    have e : @c = @c' := by
      funext p a γ γ' hγ
      subst hγ
      have hτ := ((b.comp ⟨F, c, hc⟩).mapsTrack_iff (γ := γ)).2 rfl
      exact Iso.ext ((cancel_mono (b.colourIso _ _ (b.mapsTrack_track_of_comp ⟨F, c, hc⟩ hτ)).hom).1
        (congrArg Iso.hom (colourIsoAt_congr h γ rfl rfl _ hτ hτ)))
    subst e
    rfl
  · intro p a γ q c hs hr τ h₂ h₁
    subst hr
    obtain rfl := r.eq_point h₁
    obtain rfl := r.mapsTrack_iff.1 h₁
    refine (b.colourIsoAt_of_comp (r.changeIso b) hs γ _ h₂).trans ?_
    exact (Iso.trans_assoc _ _ _).trans
      ((congrArg (_ ≪≫ ·) (Iso.symm_self_id _)).trans (Iso.trans_refl _))

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
