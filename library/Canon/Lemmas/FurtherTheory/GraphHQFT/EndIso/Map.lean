/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries

/-!
# Ends carried along isomorphisms

An isomorphism of coloured `G`-graphs that maps an end onto an end carries the identifications of
the first end with a coloured surface to those of the second one.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.map`: the identification of the other end.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_carriesEnds`: the same for both ends of a
  coloured cobordism.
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

variable {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

/-- The isomorphism `r` of a surface onto an end of `P`, followed by an isomorphism `F` from `P` to
`Q` that is `E` on the end. -/
def map (F : P.Iso Q) (E : (endSurface P.space o).M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface Q.space o).M)
    (hE : (endSurface P.space o).orientation.IsPreserving (endSurface Q.space o).orientation E)
    (hb : E '' (endSurface P.space o).basepoints = (endSurface Q.space o).basepoints)
    (h : ∀ m, endIncl Q.space o (E m) = F.toDiffeomorph (endIncl P.space o m)) : M.EndIso Q o where
  toDiffeomorph := r.toDiffeomorph.trans E
  isPreserving := hE.comp r.isPreserving (E.mdifferentiable (by simp))
    (r.toDiffeomorph.mdifferentiable (by simp))
  image_basepoints := by
    rw [← hb, ← r.image_basepoints, ← image_comp]
    rfl
  mem_marks m := (iff_of_eq (congrArg (· ∈ Q.graph.support) (h _))).trans
    (F.mem_support_iff.trans (r.mem_marks m))
  tip a := Prod.map F.arc id (r.tip a)
  apply_mark a := (h _).trans ((congrArg F.toDiffeomorph (r.apply_mark a)).trans
    (F.map_end (r.tip a).1 (r.tip a).2))
  direction_eq a := by
    have hp : ((1 / 2, level (r.tip a).2) : ℝ × ℝ) ∈ P.graph.face (.inl (r.tip a).1) :=
      ⟨rfl, RibbonGraph.level_mem _⟩
    let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F.toDiffeomorph (r.toFun a)
    have h₁ : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun m => endIncl Q.space o (E (r.toDiffeomorph m))) a =
        D.comp (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun a) := by
      rw [funext fun m => h (r.toDiffeomorph m)]
      exact (HasMFDerivAt.comp (a : M.M) (g := F.toDiffeomorph)
        (F.toDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt
        (r.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt).mfderiv
    have h₂ := velocity_comp F.toDiffeomorph (P.graph.mdifferentiableAt_rise _ hp)
    rw [← r.apply_mark a] at h₂
    have h₃ := (F.framing_eq _ _ hp (1 / 2, level (r.tip a).2) ⟨rfl, RibbonGraph.level_mem _⟩
      (F.map_end _ _)).2
    refine (congrArg (SameRay ℝ · _) (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) => A (M.direction a).someVector) h₁)).mpr ?_
    exact SameRay.trans (h₂ ▸ (r.direction_eq a).map D.toLinearMap) h₃ fun h₀ => absurd h₀
      (velocity_comp_ne_zero _ (P.graph.mdifferentiableAt_rise _ hp)
        (P.graph.velocity_rise_ne_zero _ hp))
  sign_eq := r.sign_eq
  mapClass_eq := by
    obtain ⟨g, h', H⟩ := r.mapClass_eq
    let e := F.toGraphIso.symm
    exact ⟨g, ⟨h'.1.comap e.mapCompl e.mapsTo_mapCompl, (congrArg (BasedMap.HomotopyClass.comap
      e.mapCompl e.mapsTo_mapCompl) h'.2).trans e.comap_mapClass⟩,
      fun m w hw => H _ _ (F.toDiffeomorph.symm_apply_eq.2 (hw.trans (h _)))⟩
  colourIso γ τ hτ := r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫
    F.colourIso rfl (r.track γ) τ (r.mapsTrack_map F.toGraphIso (fun _ => h _) rfl hτ)
  colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h₁ h₂ c hc hc' := by
    have hβ' : F.MapsDetour (r.loop β) β' := by
      obtain ⟨δ, δ', rfl, rfl, H⟩ := hβ
      exact ⟨δ.map r.offMarks.continuous, δ', rfl, rfl, fun s => (H s).trans (h _)⟩
    have hl : (r.loop β).trans (r.track γ) = r.track γ' :=
      (r.track_comp β γ).symm.trans (congrArg r.track hγ)
    have hb := (F.elem_eq_of_mapsDetour φ hβ').symm.trans hc'
    exact ColouredXGraph.Iso.trans_eq_trans_mapIso
      (r.colourIso_comp β _ (r.mapsLoop_iff.2 rfl) γ γ' _ _ hγ hl (r.mapsTrack_iff.2 rfl)
        (r.mapsTrack_iff.2 rfl) c hc hb)
      (F.colourIso_detour rfl _ β' hβ' _ τ (r.mapsTrack_map F.toGraphIso (fun _ => h _) rfl h₁) _
        τ' hl hτ (r.mapsTrack_map F.toGraphIso (fun _ => h _) rfl h₂) c hb hc')

/-- It carries the identification of the end. -/
theorem carries_map (F : P.Iso Q) (E hE hb h) : r.Carries (r.map F E hE hb h) (.refl M rfl)
    F.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h :=
  carries_iff.2 ⟨fun _ => h _, fun _ _ _ => rfl⟩

end ColouredSurface.EndIso

/-- **Cobordisms carried along isomorphisms**: an isomorphism from a coloured cobordism to a
coloured `G`-graph that maps ends onto ends makes this a coloured cobordism. -/
theorem ColouredCobordism.exists_carriesEnds {M N : ColouredSurface S φ} (P : ColouredCobordism M N)
    {Q : ColouredXGraph S φ} (F : P.toColouredXGraph.Iso Q)
    (E : ∀ o, (endSurface P.space o).M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface Q.space o).M)
    (hE : ∀ o, (endSurface P.space o).orientation.IsPreserving (endSurface Q.space o).orientation
      (E o))
    (hb : ∀ o, E o '' (endSurface P.space o).basepoints = (endSurface Q.space o).basepoints)
    (h : ∀ o m, endIncl Q.space o (E o m) = F.toDiffeomorph (endIncl P.space o m)) :
    ∃ s t, P.CarriesEnds ⟨Q, s, t⟩ F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h :=
  ⟨P.source.map F _ (hE _) (hb _) (h _), P.target.map F _ (hE _) (hb _) (h _),
    P.source.carries_map F _ (hE _) (hb _) (h _), P.target.carries_map F _ (hE _) (hb _) (h _)⟩

end FurtherTheory.GraphHQFT
