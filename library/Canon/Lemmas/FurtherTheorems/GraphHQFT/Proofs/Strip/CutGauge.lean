/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeSum

/-!
# The entries of a composite with the paths of both parts

The paths of a composite can be chosen as those of both parts, but for the copies of the strata.
There they differ by loops.  These loops can be added if the colours of the composite are turned.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.loop`: the loops at the copies.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.exists_entry_gauge`: entries of the
  composite by the region with the paths of both parts.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {T : PointedEilenbergMacLaneOne G X x}
  {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
  {P' : ColouredCobordism M N} {Q : ColouredCobordism L N} {D : P.Composite P' Q} {a : Frame L}
  {b : Frame M} {c : Frame N} (d : D.Choice a b c)

open scoped Classical in
/-- **The loops** by which the paths of the composite and those of both parts differ at the copies
of the strata. -/
def loop (w : ↥Q.graph.supportᶜ) : Path x x :=
  if w ∈ range Q.graph.copy then (d.whole.path w).symm.trans (d.pathOff w) else .refl x

theorem loop_copy (s : Q.graph.Stratum) :
    T.fundamentalGroupEquiv (.mk (d.loop (Q.graph.copy s))) = d.turn s := by
  rw [loop, if_pos (mem_range_self s)]
  rfl

theorem loop_eq_refl {w : ↥Q.graph.supportᶜ} (hw : ∀ s, w ≠ Q.graph.copy s) : d.loop w = .refl x :=
  if_neg fun ⟨s, h⟩ => hw s h.symm

/-- At the ends the paths of the composite are those of both parts. -/
theorem path_eq_pathOff {w : ↥Q.graph.supportᶜ}
    (hw : (w : Q.space.W) ∈ range Q.source.toFun ∪ range Q.target.toFun) :
    d.whole.path w = d.pathOff w := by
  refine Path.ext (funext fun t => ?_)
  obtain ⟨m, hm⟩ | ⟨n, hn⟩ := hw
  · have h : m ∈ L.marksᶜ := fun h => w.2 (hm ▸ (Q.source.mem_marks m).2 h)
    refine (d.whole.source.path_eq ⟨m, h⟩ w hm.symm t).trans (Eq.trans ?_
      (d.path_left (P.source.offMarks ⟨m, h⟩) _ (hm.symm.trans (D.source_eq.1 m)) t).symm)
    exact (d.left.source.path_eq ⟨m, h⟩ _ rfl t).symm
  · have h : n ∈ N.marksᶜ := fun h => w.2 (hn ▸ (Q.target.mem_marks n).2 h)
    refine (d.whole.target.path_eq ⟨n, h⟩ w hn.symm t).trans (Eq.trans ?_
      (d.path_right (P'.target.offMarks ⟨n, h⟩) _ (hn.symm.trans (D.target_eq.1 n)) t).symm)
    exact (d.right.target.path_eq ⟨n, h⟩ _ rfl t).symm

/-- The paths of the composite, followed by the loops, are those of both parts. -/
theorem homotopic_pathOff {w : ↥Q.graph.supportᶜ}
    (hw : (w : Q.space.W) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W →
      (w : Q.space.W) ∈ range Q.source.toFun ∪ range Q.target.toFun) :
    (((d.whole.withPath d.pathOff).path w).trans (d.loop w)).Homotopic (d.pathOff w) := by
  unfold ColouredCobordism.Choice.withPath loop
  dsimp only
  split_ifs with h h' h'
  · refine (Path.Homotopic.trans_assoc ..).symm.trans ?_
    exact (Path.Homotopic.hcomp (Path.Homotopic.trans_symm _) (.refl _)).trans
      (Path.Homotopic.refl_trans _)
  · rw [d.path_eq_pathOff (hw (h.resolve_right h'))]
    exact Path.Homotopic.trans_refl _
  · exact (h (.inr h')).elim
  · exact Path.Homotopic.trans_refl _

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] {R : Reps k γ} [Nonempty R.Label] (hQ : Q.graph.IsTied)
  (ha : Q.source.Fits a) (hc : Q.target.Fits c)

include hQ ha hc

/-- The state sum with the loops is that with the paths of both parts. -/
theorem sum_loop (hγ : γ.IsGFusion k) (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (Q.space.W → R.Label) → (Q.space.W → ℕ) → k} (hΨ : d.region.IsWeight R Ψ) :
    ((d.whole.withPath d.pathOff).region.withMap Q.graph.support d.whole.map.1.1 fun w =>
        ((d.whole.withPath d.pathOff).path w).trans (d.loop w)).sum T.fundamentalGroupEquiv R Ψ =
      d.region.sum T.fundamentalGroupEquiv R Ψ := by
  have h : d.region.IsRegular := isRegular_region (d.whole.isRegular_region hQ ha hc)
  refine (Region.sum_withMap (P := d.region) (S := Q.graph.support) (g := d.whole.map.1.1)
    (η := fun w => ((d.whole.withPath d.pathOff).path w).trans (d.loop w)) h hγ hdim
      h.graph_inter_subset subset_rfl (.refl _) (fun q i l e => ?_) h.vertex_notMem hΨ).symm
  refine (d.homotopic_pathOff fun hq => ?_).trans (Path.Homotopic.refl_trans _).symm
  obtain ⟨t | t, p, h⟩ := mem_iUnion.1 ((iUnion_range_frameTri ha hc).superset
    ⟨e ▸ h.isProper.face_mem i _, hq⟩)
  exacts [.inl ⟨_, h⟩, .inr ⟨_, h⟩]

/-- **Entries of a composite** by the region with the paths of both parts: the colours of the
composite are turned. -/
theorem exists_entry_gauge {hS : IsGCentreConstruction γ S} (hR : IsStandard hS R) :
    letI := Fintype.ofFinite a.Tri
    ∃ e : Q.Choice a c, ∀ j i, e.entry hS R j i =
      i.1.norm * d.region.sum T.fundamentalGroupEquiv R fun χ s =>
        d.whole.region.frozen (.inr ∘ .inr) j.1 χ s * d.whole.region.frozen (.inr ∘ .inl) i.1 χ s *
          ((d.whole.gdress.gauge fun s => (d.turn s)⁻¹).toDress hS).weight d.whole.rises
            (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => i.2 m) fun n => j.2 n) R
              d.whole.sheet χ s := by
  let e : Q.Choice a c := d.whole.withPath d.pathOff
  refine ⟨e, fun j i => congrArg (HMul.hMul _) ?_⟩
  have h := ColouredCobordism.Choice.sum_gauge hR hQ ha hc (D := e.gdress)
    (fun r => ⟨_, (hS.2.1 _ _).1 (Q.colouring.colour_mem _)⟩) e (u := fun s => (d.turn s)⁻¹)
    (l := d.loop) (fun s => (d.loop_copy s).trans (inv_inv _).symm) (fun _ => d.loop_eq_refl) j i
  rw [e.toDress_gdress hS] at h
  refine h.symm.trans (d.sum_loop hQ ha hc hR.isGFusion hR.categoryDim_ne_zero ?_)
  have hw : d.region.IsWeight R fun χ s =>
      ((d.whole.gdress.gauge fun s => (d.turn s)⁻¹).toDress hS).weight d.whole.rises
        (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => i.2 m) fun n => j.2 n) R
          d.whole.sheet χ s := fun _ _ _ _ hχ hs =>
    Dress.weight_congr _ _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c)
  have hw := Region.IsWeight.frozen_mul (P := d.region) (Sum.inr ∘ Sum.inr) j.1
    (Region.IsWeight.frozen_mul (Sum.inr ∘ Sum.inl) i.1 hw)
  simp only [← mul_assoc] at hw
  exact hw

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice

end
