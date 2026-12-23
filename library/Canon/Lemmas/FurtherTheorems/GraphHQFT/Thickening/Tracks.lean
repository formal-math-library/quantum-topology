/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Fitting

/-!
# The images of tracks

The image of a track under an isomorphism of `G`-graphs is its image under the homeomorphism that is
fitted to the boxes.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.eq_track`
-/

open Set
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph GGraph)

/-- The image of a path in two parts at the end of a homotopy, after the way of its start. -/
theorem evalAt_trans_map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {g₀ g₁ : C(Y, Z)}
    (H : g₀.Homotopy g₁) {a w b : Y} (δ : Path a w) (ρ : Path w b) {a' b' : Z} (ha : a' = g₀ a)
    (hb : b' = g₁ b) :
    ((Path.Homotopic.Quotient.mk (H.evalAt a)).trans ((Path.Homotopic.Quotient.mk
      (δ.trans ρ)).map g₁)).cast ha hb = .mk (((δ.map g₀.continuous).cast ha rfl).trans
        (((H.evalAt w).trans (ρ.map g₁.continuous)).cast rfl hb)) := by
  subst ha hb
  have h : (Path.Homotopic.Quotient.mk (δ.map g₀.continuous)).trans (.mk (H.evalAt w)) =
      (Path.Homotopic.Quotient.mk (H.evalAt a)).trans (.mk (δ.map g₁.continuous)) :=
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H δ)
  rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.mk_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc, ← h, Path.Homotopic.Quotient.trans_assoc]

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)

namespace Fitting

/-- The maps of the complements of the graphs. -/
def offGraph (u : I) : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ) where
  toFun w := ⟨F.move u w, fun h => w.2 ((F.isHomeomorph_move u).injective.mem_set_image.1
    ((F.image_support u).symm ▸ h))⟩
  continuous_toFun :=
    ((F.isHomeomorph_move u).continuous.comp continuous_subtype_val).subtype_mk _

/-- The isotopy of the complements of the graphs. -/
def homotopy : (F.offGraph 0).Homotopy (F.offGraph 1) where
  toFun a := F.offGraph a.1 a.2
  continuous_toFun := (F.continuous_move.comp
    (f := fun a : I × ↥P.graph.supportᶜ => (a.1, (a.2 : P.space.W))) (by fun_prop)).subtype_mk _
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- The first map is the isomorphism. -/
theorem coe_offGraph_zero (w : ↥P.graph.supportᶜ) :
    (F.offGraph 0 w : Q.space.W) = f.toDiffeomorph w :=
  F.move_zero w

variable {e : P.graph.Stratum} {e' : Q.graph.Stratum} (he : e' = e.map f.arc f.coupon)

include he in
/-- The middle of the parallel copy of a stratum is carried to that of its image. -/
theorem offGraph_copy : Q.graph.copy e' = F.offGraph 1 (P.graph.copy e) := by
  subst he
  exact Subtype.ext (F.move_one e _ ⟨by norm_num [RibbonGraph.centre],
    by norm_num [RibbonGraph.centre], by norm_num⟩).symm

include he in
/-- The last map keeps the points above a stratum above it. -/
theorem offGraph_mem_above {w : ↥P.graph.supportᶜ} (hw : (w : P.space.W) ∈ P.graph.above e) :
    (F.offGraph 1 w : Q.space.W) ∈ Q.graph.above e' := by
  subst he
  obtain ⟨p, hp, hpw⟩ := hw
  exact ⟨p, hp, by rw [← F.move_one e p hp.1, hpw]; rfl⟩

variable {p : P.Point} {q : Q.Point} (hq : q.1 = F.offGraph 0 p.1)

/-- The **image of a track**: the way of the base point, followed by the image under the
homeomorphism that carries the boxes to the boxes. -/
def track (γ : P.Track p e) : Q.Track q e' :=
  ((Path.Homotopic.Quotient.mk (F.homotopy.evalAt p.1)).trans (γ.map (F.offGraph 1))).cast hq
    (F.offGraph_copy he)

/-- The image of a track that consists of two paths. -/
theorem track_trans {w : ↥P.graph.supportᶜ} (δ : Path p.1 w) (ρ : Path w (P.graph.copy e)) :
    F.track he hq (.mk (δ.trans ρ)) = .mk (((δ.map (F.offGraph 0).continuous).cast hq rfl).trans
      (((F.homotopy.evalAt w).trans (ρ.map (F.offGraph 1).continuous)).cast rfl
        (F.offGraph_copy he))) :=
  evalAt_trans_map F.homotopy δ ρ hq (F.offGraph_copy he)

/-- **The image of a track under an isomorphism** of `G`-graphs. -/
theorem eq_track {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    γ' = F.track he hq γ := by
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, hρ, a, ha, h, hh, hmid, hw, hz⟩ := h
  obtain rfl : w' = F.offGraph 0 w :=
    Subtype.ext ((by simpa using hδ 1 : (w' : Q.space.W) = _).trans (F.coe_offGraph_zero _).symm)
  have hδ' : δ' = (δ.map (F.offGraph 0).continuous).cast hq rfl :=
    Path.ext (funext fun s => Subtype.ext ((hδ s).trans (F.coe_offGraph_zero _).symm))
  obtain ⟨z, hz₀, hz₁⟩ := ((F.move_rise e a ha (he ▸ hmid)).and (Ioo_mem_nhdsGT hh.1)).exists
  -- the line down to a point from which all moves lead above the image of the stratum
  have hzh : ∀ y ∈ Icc z h, y ∈ Ioc 0 h := fun y hy => ⟨hz₁.1.trans_le hy.1, hy.2⟩
  have hup : ∀ y ∈ Icc z h, y ∈ Ioc (0 : ℝ) 1 := fun y hy => ⟨(hzh y hy).1, hy.2.trans hh.2⟩
  have hzI := left_mem_Icc.2 hz₁.2.le
  obtain ⟨τ, hτ⟩ := P.graph.exists_path_of_convex (K := {a.1} ×ˢ {a.2} ×ˢ Icc z h) (x := w)
    (y := ⟨_, P.graph.rise_notMem e ha (hup z hzI)⟩)
    ((P.graph.continuousOn_thick e).mono (by
      rintro ⟨b, c, y⟩ ⟨rfl, rfl, hy⟩
      exact P.graph.face_subset e ha ⟨by linarith [(hup y hy).1], (hup y hy).2⟩))
    ((convex_singleton _).prod ((convex_singleton _).prod (convex_Icc z h)))
    (by
      rintro ⟨b, c, y⟩ ⟨rfl, rfl, hy⟩
      exact P.graph.rise_notMem e ha (hup y hy))
    ⟨(a.1, a.2, h), ⟨rfl, rfl, right_mem_Icc.2 hz₁.2.le⟩, hw.symm⟩
    ⟨(a.1, a.2, z), ⟨rfl, rfl, hzI⟩, rfl⟩
  have hτ' : ∀ s, ∃ y ∈ Icc z h, P.graph.rise e a y = τ s := fun s => by
    obtain ⟨⟨b, c, y⟩, ⟨rfl, rfl, hy⟩, h⟩ := hτ s
    exact ⟨y, hy, h⟩
  have hγ : Path.Homotopic.Quotient.mk (δ.trans ρ) =
      .mk ((δ.trans τ).trans (τ.symm.trans ρ)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (.mk τ), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [hγ, track_trans]
  set r := ((F.homotopy.evalAt _).trans ((τ.symm.trans ρ).map (F.offGraph 1).continuous)).cast rfl
    (F.offGraph_copy he)
  have hr : ρ'.Homotopic ((τ.map (F.offGraph 0).continuous).trans r) := by
    refine Q.graph.homotopic_of_above e' _ _ (fun s => (hρ s).2) ?_
    refine Q.graph.trans_mem_above (fun s => ?_) (Q.graph.trans_mem_above (fun u => ?_) fun s => ?_)
    · obtain ⟨y, hy, h⟩ := hτ' s
      change (F.offGraph 0 (τ s) : Q.space.W) ∈ _
      rw [F.coe_offGraph_zero, ← h]
      exact hz y (hzh y hy)
    · exact he ▸ hz₀ u
    · refine F.offGraph_mem_above he (P.graph.trans_mem_above (fun s => ?_) (fun s => (hρ s).1) s)
      obtain ⟨y, hy, h⟩ := hτ' (unitInterval.symm s)
      exact (congrArg (· ∈ P.graph.above e) h).mp (P.graph.rise_mem_above e ha (hup y hy))
  have hδτ : ((δ.trans τ).map (F.offGraph 0).continuous).cast hq rfl =
      δ'.trans (τ.map (F.offGraph 0).continuous) := by
    rw [hδ', Path.map_trans]
    rfl
  rw [hδτ]
  exact Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.hcomp (.refl _) hr).trans
    (Path.Homotopic.trans_assoc _ _ _).symm)

end Fitting

end FurtherTheorems.GraphHQFT.Thickening

end
