/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.MarkIsotopy

/-!
# Other identifications of an end

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.moved`: the end, after an isotopy of the surface.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat Clasper HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (KeepsRay)

section Fixed

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} {h : C(Y, Y)}

/-- A map that is homotopic to the identity relative to the ends of a path carries the path to a
homotopic one. -/
theorem homotopic_of_homotopicRel (H : (ContinuousMap.id Y).HomotopicRel h S) {p q : Y} (hp : p ∈ S)
    (hq : q ∈ S) {δ δ' : Path p q} (hδ : ∀ s, δ' s = h (δ s)) : δ.Homotopic δ' := by
  obtain ⟨H⟩ := H
  refine ⟨⟨⟨⟨fun z => H (z.1, δ z.2), by fun_prop⟩, fun s => H.apply_zero _,
    fun s => (H.apply_one _).trans (hδ s).symm⟩, fun t s hs => ?_⟩⟩
  rcases hs with rfl | rfl
  · exact (congrArg (fun y => H (t, y)) δ.source).trans ((H.eq_fst t hp).trans δ.source.symm)
  · exact (congrArg (fun y => H (t, y)) δ.target).trans ((H.eq_fst t hq).trans δ.target.symm)

/-- It keeps the homotopy classes of maps. -/
theorem mk_comap_of_homotopicRel {X : Type*} [TopologicalSpace X] {x : X}
    (H : (ContinuousMap.id Y).HomotopicRel h S) (hS : MapsTo h S S) (g : BasedMap X x Y S) :
    BasedMap.HomotopyClass.mk (g.comap h hS) = .mk g := by
  obtain ⟨H⟩ := H
  exact (Quotient.sound (show g.1.HomotopicRel (g.1.comp h) S from ⟨H.compContinuousMap g.1⟩)).symm

end Fixed

namespace MarkedSurface.KeepsMarks

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : MarkedSurface X x}
  {ψ : SupportedIsotopy (𝓡 2) M.M} (h : M.KeepsMarks ψ)

include h

/-- The end of the isotopy off the marked points. -/
def offMarks : C(↥M.marksᶜ, ↥M.marksᶜ) :=
  ⟨fun m => ⟨ψ.toFun 1 m, fun hm => m.2 ((h.mem_marks 1 m).1 hm)⟩,
    ((ψ.contMDiff 1).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- It is homotopic to the identity. -/
theorem homotopicRel_offMarks :
    (ContinuousMap.id _).HomotopicRel h.offMarks (Subtype.val ⁻¹' M.basepoints) :=
  ⟨⟨⟨⟨fun z => ⟨ψ.toFun z.1 z.2, fun hm => z.2.2 ((h.mem_marks z.1 z.2).1 hm)⟩,
    (ψ.contMDiff_toFun.continuous.comp (f := fun z : I × ↥M.marksᶜ => ((z.1 : ℝ), (z.2 : M.M)))
      (by fun_prop)).subtype_mk _⟩, fun m => Subtype.ext (ψ.map_zero _), fun _ => rfl⟩,
    fun s _ hm => Subtype.ext (h.basepoint s _ hm)⟩⟩

variable {P : GGraph X x} {i : M.M → P.space.W} {p : M.Point} {q : P.Point}

/-- A class of loops that has an image after the isotopy has the same image before. -/
theorem mapsLoop {β : M.Loop p} {β' : P.Detour q q}
    (H : MapsLoop (fun m => i (ψ.toFun 1 m)) β β') : MapsLoop i β β' := by
  obtain ⟨δ, δ', rfl, rfl, H⟩ := H
  have hp : h.offMarks p.1 = p.1 := Subtype.ext (h.basepoint 1 _ p.2)
  let ε : Path p.1 p.1 := (δ.map h.offMarks.continuous).cast hp.symm hp.symm
  exact ⟨ε, δ', (Path.Homotopic.Quotient.eq.2 (homotopic_of_homotopicRel h.homotopicRel_offMarks p.2
    p.2 fun _ => rfl)).symm, rfl, H⟩

/-- A track that has an image after the isotopy has the same image before. -/
theorem mapsTrack {a : M.marks} {r : Fin P.graph.arcs} {γ : M.Track p a} {τ : P.Track q (.inl r)}
    (H : MapsTrack (fun m => i (ψ.toFun 1 m)) γ τ) : MapsTrack i γ τ := by
  obtain ⟨δ, δ', t₀, ht, rfl, hτ, H⟩ := H
  exact ⟨h.arrival δ, δ', t₀, ht, (Quot.sound (h.homotopic_arrival δ)).symm, hτ, H⟩

end MarkedSurface.KeepsMarks

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {ψ : SupportedIsotopy (𝓡 2) M.M}

/-- **The identification of an end after an isotopy** of the surface that keeps the marks. -/
def ColouredSurface.EndIso.moved (r : M.EndIso P o) (h : M.KeepsMarks ψ) : M.EndIso P o where
  toDiffeomorph := (ψ.diffeo 1).trans r.toDiffeomorph
  isPreserving := r.isPreserving.comp (fun m => (M.orientation.preservesAt_toOrientation_iff _ m).1
      (M.orientation.toOrientation.preserves_of_diffeomorph_family ψ.diffeo ψ.contMDiff_toFun
        ψ.diffeo_zero 1 m)) (r.toDiffeomorph.mdifferentiable (by simp))
    ((ψ.diffeo 1).mdifferentiable (by simp))
  image_basepoints := by
    rw [← r.image_basepoints]
    exact image_congr fun m hm => congrArg r.toDiffeomorph (h.basepoint 1 m hm)
  mem_marks m := (r.mem_marks _).trans (h.mem_marks 1 m)
  tip := r.tip
  apply_mark a := (congrArg r.toFun (h.apply_mark 1 a)).trans (r.apply_mark a)
  direction_eq a := by
    obtain ⟨ha, D, hD, l, hl, hv⟩ := h.mark 1 a
    let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : M.M)
    have hR : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : M.M) R :=
      ((r.contMDiff (a : M.M)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₁ : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (r.toFun ∘ ψ.toFun 1) (a : M.M) (R.comp D) :=
      HasMFDerivAt.comp (a : M.M) (by rw [ha]; exact hR) hD
    refine (congrArg (SameRay ℝ · _) ?_).mpr ((r.direction_eq a).pos_smul_left hl)
    exact (DFunLike.congr_fun h₁.mfderiv _).trans ((congrArg R hv).trans (map_smul R l _))
  sign_eq := r.sign_eq
  mapClass_eq := by
    obtain ⟨g, g', H⟩ := r.mapClass_eq
    exact ⟨⟨g.1.comap h.offMarks fun m hm => (congrArg (· ∈ M.basepoints)
      (h.basepoint 1 _ hm)).mpr hm, (mk_comap_of_homotopicRel h.homotopicRel_offMarks _ _).trans
        g.2⟩, g', fun m => H (h.offMarks m)⟩
  colourIso γ τ H := r.colourIso γ τ (h.mapsTrack H)
  colourIso_comp β β' hβ γ γ' τ τ' hγ hτ H H' b hb hb' :=
    r.colourIso_comp β β' (h.mapsLoop hβ) γ γ' τ τ' hγ hτ _ _ b hb hb'

end FurtherTheory.GraphHQFT

end
