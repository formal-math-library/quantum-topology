/-
Lemmas only: windows on a stage absorb at every vertex over the stage.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.CarriedTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.AbsorbingWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.Chain

/-!
# Windows at the vertices over a stage

The surface of a stage is carried to the surfaces of all vertices over pairs of systems there.  So
windows that the lower system keeps off a set are absorbing at all of them, when the upper system
avoids the set, and so are the windows of a frame that the upper system follows, when the lower one
avoids its tether.

## Main results

* `FurtherProofs.ContactClass.isAbsorbing_meeting`: windows that are kept absorb.
* `FurtherProofs.ContactClass.isAbsorbing_meeting_upper`: the windows of a frame absorb.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3
open RefinedNotions (KeepsTuples)
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Carried

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {κ : Type*} {Z C : Set S}
  {Ψ : κ → OpenPartialHomeomorph S ℂ} {ζ : ℂ}

/-- Sets that follow a frame are carried with it. -/
theorem Follows.map (h : Follows Z Ψ ζ C) (e : S ≃ₜ S') :
    Follows (e '' Z) (fun j => carriedWindow e (Ψ j)) ζ (e '' C) where
  disjoint := disjoint_image_of_injective e.injective h.disjoint
  exists_isGraphOn j := by
    obtain ⟨r, g, h1, h2, hg⟩ := h.exists_isGraphOn j
    exact ⟨r, g, h1, h2, hg.contDiffAt, hg.abs_lt, fun x hx y hy =>
      (e.injective.mem_set_image).trans (hg.mem_iff x hx y hy)⟩

/-- The tether of a carried frame. -/
theorem tether_map (e : S ≃ₜ S') :
    tether (e '' Z) (fun j => carriedWindow e (Ψ j)) ζ = e '' tether Z Ψ ζ := by
  rw [tether, tether, image_union]
  refine congrArg _ (ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨j, t, y, ht, hy, rfl⟩
    exact ⟨_, ⟨j, t, y, ht, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, t, y, ht, hy, rfl⟩, rfl⟩
    exact ⟨j, t, y, ht, hy, rfl⟩

end Carried

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} {A : Stage X.toClosed}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface} {n : FloerVertex X Flavour.hat s}

/-- **The surface of a vertex** over a pair of systems is that of the stage: a diffeomorphism
carries the circles and the basepoints. -/
private theorem exists_diffeomorph_of_isOver (hside : IsSide A.side) {g : A.IsSystemPair a b}
    (hn : g.stage.IsOver n.diagram) :
    ∃ e : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface,
      IsOrientationPreservingOn e univ ∧ (∀ x, n.diagram.inclusion (e x) = A.map x) ∧
      range (range ∘ n.diagram.lower) = (range fun i => range (e ∘ a i)) ∧
      range (range ∘ n.diagram.upper) = (range fun i => range (e ∘ b i)) ∧
      n.diagram.basepoint ∈ e '' range A.diagram.w := by
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_stage (A := A)
    (IsDiagramOverStage.genus_pos hn.isDiagramOverStage) hside hn.lowerBody_eq.symm
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have he' : ∀ x, n.diagram.inclusion (φ.symm x) = A.map x := fun x => by
    rw [← he, φ.apply_symm_apply]
  have hc : ∀ {c : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
      {c' : Fin A.diagram.d → Circle → A.diagram.Surface},
      (range fun i => range (n.diagram.inclusion ∘ c i)) = (range fun i => range (A.map ∘ c' i)) →
        range (range ∘ c) = range fun i => range (φ.symm ∘ c' i) := by
    intro c c' h
    refine hinj.image_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg range (funext fun i => (range_comp _ _).symm)
    · refine congrArg range (funext fun i => ?_)
      rw [comp_apply, ← range_comp]
      exact congrArg range (funext fun z => (he' _).symm)
  refine ⟨φ.symm, isOrientationPreservingOn_symm hφ, he', hc hn.lower_eq, hc hn.upper_eq, ?_⟩
  obtain ⟨x, hx, hm⟩ := hn.basepoint_eq.ge rfl
  exact ⟨x, hx, hinj ((he' _).trans hm)⟩

/-- **Windows that are kept** absorb at every vertex over a pair of systems, if the lower one keeps
them off a set that the upper one avoids. -/
theorem isAbsorbing_meeting (hside : IsSide A.side) {w : A.diagram.Surface}
    (hw : ∀ m, A.diagram.w m = w) {K C : Set A.diagram.Surface} {W : κ → Set A.diagram.Surface}
    (hR : KeepsTuples a w K C {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j})
    (hb : Disjoint K (circleSet b)) (g : A.IsSystemPair a b) (hn : g.stage.IsOver n.diagram) :
    IsAbsorbing n.diagram (meeting n.diagram fun j => A.map '' W j) := by
  have hg := IsDiagramOverStage.genus_pos hn.isDiagramOverStage
  obtain ⟨e, he, hi, ha', hb', _, ⟨m, rfl⟩, hm⟩ := exists_diffeomorph_of_isOver hside hn
  have hca := Diag.isCurveFamily_of_isSmoothEmbedding g.lower.isSmoothEmbedding g.lower.disjoint
  have hmeet : (meeting n.diagram fun j => A.map '' W j) =
      {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x.1, p ∈ e '' W j} := by
    refine Set.ext fun x => forall_congr' fun j => exists_congr fun p => and_congr_right fun _ => ?_
    have hW : A.map '' W j = n.diagram.inclusion '' (e '' W j) := by
      rw [← image_comp]
      exact image_congr fun x _ => (hi x).symm
    exact (iff_of_eq (congrArg (_ ∈ ·) hW)).trans
      n.diagram.isDiagram.complexStructure.isEmbedding.injective.mem_set_image
  rw [hmeet]
  refine isAbsorbing_of_keepsTuples (by omega) (Diag.isCurveFamily_of_isSmoothEmbedding
    (g.lower.map e).isSmoothEmbedding (g.lower.map e).disjoint) ha' (K := e '' K) (C := e '' C)
    ?_ ?_
  · rw [← hm, hw]
    exact hR.map g.lower.isSmoothEmbedding hca e he
  · have h : circleSet n.diagram.upper = e '' circleSet b := by
      rw [← Manifold3.circleSet_comp]
      exact (sUnion_range _).symm.trans ((congrArg sUnion hb').trans (sUnion_range _))
    rw [h]
    exact disjoint_image_of_injective e.injective hb

/-- **The windows of a frame** absorb at every vertex over a pair of systems, if the upper one
follows the frame and the lower one avoids its tether. -/
theorem isAbsorbing_meeting_upper (hside : IsSide A.side) {Z : Set A.diagram.Surface}
    {Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ} (hΨ : IsFrame Z Ψ)
    (hw : range A.diagram.w ⊆ Z) (hb : Follows Z Ψ I (circleSet b))
    (ha : Disjoint (tether Z Ψ I) (circleSet a)) {g : A.IsSystemPair a b}
    (hn : g.stage.IsOver n.diagram) (J : Set κ) :
    IsAbsorbing n.diagram (meeting n.diagram fun j : J => A.map '' square (Ψ j)) := by
  have hg := IsDiagramOverStage.genus_pos hn.isDiagramOverStage
  obtain ⟨e, he, hi, ha', hb', x, hx, hm⟩ := exists_diffeomorph_of_isOver hside hn
  -- the frame with the windows in the set
  have hΨJ : IsFrame Z fun j : J => Ψ j :=
    ⟨hΨ.isClosed, hΨ.isPathConnected, fun j => hΨ.isWindow j, fun j => hΨ.corner_mem j⟩
  have hbJ : Follows Z (fun j : J => Ψ j) I (circleSet b) :=
    ⟨hb.disjoint, fun j => hb.exists_isGraphOn j⟩
  have hc : ∀ {c : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
      {c' : Fin A.diagram.d → Circle → A.diagram.Surface},
      range (range ∘ c) = (range fun i => range (e ∘ c' i)) →
        circleSet c = e.toHomeomorph '' circleSet c' := fun {c c'} h =>
    (sUnion_range _).symm.trans ((congrArg sUnion h).trans ((sUnion_range _).trans
      (Manifold3.circleSet_comp e c')))
  have hmeet : (meeting n.diagram fun j : J => A.map '' square (Ψ j)) =
      {x | MeetsSquares (fun j : J => carriedWindow e.toHomeomorph (Ψ j)) x.1} := by
    ext x
    rw [mem_ofPred_eq, ← mem_meeting_iff]
    refine iff_of_eq (congrArg (x ∈ meeting n.diagram ·) (funext fun j => ?_))
    rw [square_carriedWindow, ← image_comp]
    exact image_congr fun x _ => (hi x).symm
  rw [hmeet]
  have hZ : n.diagram.basepoint ∈ e.toHomeomorph '' Z := ⟨x, hw hx, hm⟩
  refine isAbsorbing_upper (by omega) (hΨJ.map he) hZ (hc hb' ▸ hbJ.map _) ?_
  have hTJ : tether Z (fun j : J => Ψ j) I ⊆ tether Z Ψ I :=
    union_subset_union_right _ fun _ ⟨j, h⟩ => ⟨j, h⟩
  rw [tether_map, hc ha']
  exact disjoint_image_of_injective e.injective (ha.mono_left hTJ)

end FurtherProofs.ContactClass

end
