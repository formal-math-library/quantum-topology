/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.DrawnSlots
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkCoupons
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkLongitude
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeredSpace
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.SimplyConnected

/-!
# The point above a surgery presentation

The base point of the graph in space that a surgery presentation gives is a point high above the
link and the graph.  The base point of the presented graph can be moved to this point, so loops from
both have the same degrees.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.apply_two_lt`: the link and the graph lie below.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.points_eq`: the base point is the point above.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.exists_homotopic`: paths from the base point of the
  presented graph are paths from the point above.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.exists_elem_eq`: the meridians of the slots
  as loops from the base point of the presented graph.
-/

open Set DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped unitInterval Manifold ContDiff

universe w' v'

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A path `δ` whose image, continued by a homotopy `H` from `F` to `V`, is trivial makes the image
under `F` of a loop at its end a loop at its start with the image under `V`. -/
theorem map_conj_eq {Y : Type*} [TopologicalSpace Y] {F V : C(Y, X)} (H : F.Homotopy V) {p w : Y}
    (δ : Path p w) (c : Path w w) (hp : F p = x) (hw : V w = x)
    (h : ((δ.map F.continuous).trans (H.evalAt w)).Homotopic ((Path.refl x).cast hp hw)) :
    ((Path.Homotopic.Quotient.mk ((δ.trans c).trans δ.symm)).map F).cast hp.symm hp.symm =
      .mk ((c.map V.continuous).cast hw.symm hw.symm) := by
  have aux : ∀ {a b v : X} (ha : a = x) (hv : v = x) (d : Path.Homotopic.Quotient a b)
      (e : Path.Homotopic.Quotient b v) (f : Path.Homotopic.Quotient b b)
      (g : Path.Homotopic.Quotient v v), d.trans e = (Path.Homotopic.Quotient.refl x).cast ha hv →
      f.trans e = e.trans g →
        ((d.trans f).trans d.symm).cast ha.symm ha.symm = g.cast hv.symm hv.symm := by
    rintro a b _ rfl rfl d e f g h₁ h₂
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h₁ ⊢
    have hd : d.symm = e := by
      rw [← Path.Homotopic.Quotient.trans_refl d.symm, ← h₁, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [hd, Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₁,
      Path.Homotopic.Quotient.refl_trans]
  refine Eq.trans (congrArg (fun γ => Path.Homotopic.Quotient.cast γ hp.symm hp.symm) ?_)
    (aux hp hw (.mk (δ.map F.continuous)) (.mk (H.evalAt w)) (.mk (c.map F.continuous))
      (.mk (c.map V.continuous)) (Path.Homotopic.Quotient.eq.2 h)
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H c)))
  refine congrArg Path.Homotopic.Quotient.mk ?_
  change ((δ.trans c).trans δ.symm).map F.continuous = _
  rw [Path.map_trans, Path.map_trans]
  rfl

/-- Such a path can be prolonged along a path that `V` sends to the base point. -/
theorem homotopic_trans {Y : Type*} [TopologicalSpace Y] {F V : C(Y, X)} (H : F.Homotopy V)
    {p z w : Y} (β : Path p z) (u : Path z w) (hp : F p = x) (hu : ∀ s, V (u s) = x) (hz : V z = x)
    (hw : V w = x)
    (h : ((β.map F.continuous).trans (H.evalAt z)).Homotopic ((Path.refl x).cast hp hz)) :
    (((β.trans u).map F.continuous).trans (H.evalAt w)).Homotopic ((Path.refl x).cast hp hw) := by
  have aux : ∀ {a b y v v' : X} (ha : a = x) (hv : v = x) (hv' : v' = x)
      (d : Path.Homotopic.Quotient a b) (e : Path.Homotopic.Quotient b v)
      (f : Path.Homotopic.Quotient b y) (e' : Path.Homotopic.Quotient y v')
      (g : Path.Homotopic.Quotient v v'), d.trans e = (Path.Homotopic.Quotient.refl x).cast ha hv →
      f.trans e' = e.trans g → g = (Path.Homotopic.Quotient.refl x).cast hv hv' →
        (d.trans f).trans e' = (Path.Homotopic.Quotient.refl x).cast ha hv' := by
    rintro a b y _ _ rfl rfl rfl d e f e' g h₁ h₂ h₃
    rw [Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₁, h₃,
      Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.refl_trans]
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.map_trans]
  refine aux hp hz hw (.mk (β.map F.continuous)) (.mk (H.evalAt z)) (.mk (u.map F.continuous))
    (.mk (H.evalAt w)) (.mk (u.map V.continuous)) (Path.Homotopic.Quotient.eq.2 h)
    (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H u)) ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hu))

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x}

/-- The element of a detour is given by any map in the homotopy class. -/
theorem GGraph.elem_eq_of_rep (g : P.mapClass.Rep) {p q : P.Point} (β : P.Detour p q) :
    elem φ β = φ (.op (FundamentalGroup.fromPath
      ((β.map g.1.1).cast (g.1.2 p.1 p.2).symm (g.1.2 q.1 q.2).symm))) := by
  obtain ⟨g, hg⟩ := g
  unfold elem
  revert hg
  generalize P.mapClass = M
  rintro rfl
  rfl

namespace SurgeryPresentation

variable (Q : SurgeryPresentation P)

/-- **The link and the graph lie below the viewer.** -/
theorem apply_two_lt {p : EuclideanSpace ℝ (Fin 3)}
    (h : Q.ofSphere (Knot.stereoInv p) ∈ Q.stabilised.graph.support) : p 2 < 1 := by
  have key (e : Q.stabilised.graph.Stratum) {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
      (h : Q.stabilised.graph.thick e q = Q.ofSphere (Knot.stereoInv p)) : p 2 < 1 := by
    obtain ⟨p', hp', e⟩ := Q.thick_low e q hq
    exact Knot.stereoInv_injective (Q.ofSphere.injective (e.symm.trans h)) ▸ hp'
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, hq, h⟩ := h
    exact key (.inr c) ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩ h
  · obtain ⟨r, q, hq, h⟩ := h
    exact key (.inl r) ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩ h

/-- **The base point of `Ω̄`** is the point above, unless there is neither a link nor a graph. -/
theorem points_eq (h : Q.stabilised.graph.support.Nonempty) :
    Q.stabilised.points = {Q.ofSphere (Knot.stereoInv Q.viewpoint)} := by
  have hb : (𝓡∂ (2 + 1)).boundary Q.stabilised.space.W = ∅ :=
      eq_empty_of_forall_notMem fun w hw => by
    rw [← ModelWithCorners.compl_interior] at hw
    obtain ⟨y, rfl⟩ := Q.ofSphere.surjective w
    exact hw (MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (Q.ofSphere.mdifferentiable (by simp) y)
      (Q.ofSphere.mfderivToContinuousLinearEquiv (by simp) y).surjective
      BoundarylessManifold.isInteriorPoint)
  obtain ⟨w, hw⟩ := h
  obtain ⟨p, ⟨hp, -⟩, -⟩ := Q.stabilised.existsUnique_point w hw (hb ▸ disjoint_empty _)
  exact (Q.point_eq p hp ▸ Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
    (Q.point_eq q hq).trans (Q.point_eq p hp).symm⟩)

/-- Points as high as the viewer are off the link, and the surgery map leads them off the graph. -/
theorem mem_complement {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ p 2) :
    Knot.stereoInv p ∈ Q.link.toSphere.complement ∧
      Q.surgery (Knot.stereoInv p) ∈ P.graph.supportᶜ := by
  have h : Q.ofSphere (Knot.stereoInv p) ∉ Q.stabilised.graph.support := fun h =>
    hp.not_gt (Q.apply_two_lt h)
  refine ⟨(Knot.Link.mem_complement _ _).2 fun c s e => h ?_, Q.notMem_support h⟩
  rw [← e]
  exact Q.link_mem_support c s

/-- **Paths from the base point of `P` are paths from the viewer**: for every path off the graph
from the base point there is one from the point above with the same end and the same image. -/
theorem exists_homotopic {p : P.Point} {w : ↥P.graph.supportᶜ} (γ : Path p.1 w) :
    ∃ h, ∃ δ : Path (⟨Q.surgery (Knot.stereoInv Q.viewpoint), h⟩ : ↥P.graph.supportᶜ) w,
      ((γ.map Q.map.1.1.continuous).trans (Q.homotopy.evalAt w)).Homotopic
        ((δ.map Q.viewed.continuous).cast
          ((Q.map.1.2 _ p.2).trans (Q.viewed_high _ Q.viewpoint_high h).symm) rfl) := by
  obtain ⟨hz, β, hβ⟩ := Q.exists_path p
  have aux : ∀ {a b y v v' : X} (ha : a = x) (hv : v = x) (d : Path.Homotopic.Quotient a b)
      (e : Path.Homotopic.Quotient b v) (f : Path.Homotopic.Quotient a y)
      (e' : Path.Homotopic.Quotient y v') (g : Path.Homotopic.Quotient v v'),
      d.trans e = (Path.Homotopic.Quotient.refl x).cast ha hv →
        (d.symm.trans f).trans e' = e.trans g → f.trans e' = g.cast (ha.trans hv.symm) rfl := by
    rintro a b y _ v' rfl rfl d e f e' g h₁ h₂
    have h := congrArg (Path.Homotopic.Quotient.trans d) h₂
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc, h₁] at h
    simpa using h
  refine ⟨hz, β.symm.trans γ, Path.Homotopic.Quotient.eq.1 ?_⟩
  refine aux (Q.map.1.2 _ p.2) (Q.viewed_high _ Q.viewpoint_high hz) (.mk (β.map _))
    (.mk (Q.homotopy.evalAt _)) (.mk (γ.map _)) (.mk (Q.homotopy.evalAt w))
    (.mk ((β.symm.trans γ).map Q.viewed.continuous)) (Path.Homotopic.Quotient.eq.2 hβ)
    (Eq.trans ?_ (Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.map_trans_evalAt Q.homotopy (β.symm.trans γ))))
  exact congrArg (fun r => Path.Homotopic.Quotient.mk (Path.trans r (Q.homotopy.evalAt w)))
    (Path.map_trans β.symm γ Q.map.1.1.continuous).symm

/-- **The base point of `P` sees the same degrees as the viewer**: a path off the graph joins it to
the meridian of a slot, such that this meridian, with the path and back, has the degree that the
label of the slot gives. -/
theorem Drawing.exists_elem_eq {Q : SurgeryPresentation P} (D : Q.Drawing φ) (p : P.Point)
    (i : Fin D.slots) : ∃ (w : ↥P.graph.supportᶜ) (δ : Path p.1 w) (c : Path w w),
      (∀ s : I, (c s : P.space.W) = Q.surgery (Knot.stereoInv
        (spacePoint D.slots (slotLoop i s) (Real.pi / 2)))) ∧
      GGraph.elem φ (p := p) (q := p) (.mk ((δ.trans c).trans δ.symm)) =
        strandDegree (signedDegree (Q.degree φ D.tracks D.linkTrack)) (D.label i) := by
  obtain ⟨hz, β, hβ⟩ := Q.exists_path p
  obtain ⟨l, hl, hd⟩ := D.meridian i
  let m (s : ℝ) : EuclideanSpace ℝ (Fin 3) := spacePoint D.slots (slotLoop i s) (Real.pi / 2)
  have hm : Continuous m := by
    have := XBraidSurgery.continuous_slotLoop (i : ℕ)
    unfold m spacePoint Braid.ClosedBraid.pagePos Braid.ClosedBraid.cyl
    fun_prop
  have h₀ : slotLoop i 0 = -Complex.I := by simp [slotLoop]
  have h₁ : slotLoop i 1 = -Complex.I := by norm_num [slotLoop]
  have hm₀ : m 0 2 = 1 := by simp [m, spacePoint_apply_two, h₀]
  have hlink (s : ℝ) : Knot.stereoInv (m s) ∈ Q.link.toSphere.complement := by
    rw [Knot.Link.mem_complement]
    intro c t h
    have h := Knot.stereoInv_injective h
    obtain ⟨k, hk⟩ := D.exists_slot c
    rw [D.link_eq c k (hk.trans (D.slotsBefore_eq false _).symm)] at h
    have hs := XBraidSurgery.slotLoop_mem i s
    obtain ⟨h, j, hj⟩ := eq_of_spacePoint_eq (by linarith [(Exact.drawnPoint_re_mem D.word k
      (Function.minimalPeriod (Braid.strandPerm D.word) k * t)).2]) hs.1 h
    rw [hj, Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le _ _
      (by rw [abs_of_pos (by positivity)])] at h
    exact hs.2 _ h.symm
  let across (s : ℝ) : EuclideanSpace ℝ (Fin 3) := AffineMap.lineMap Q.viewpoint (m 0) s
  have hacross (s : I) : 1 ≤ across s 2 := by
    have := Q.viewpoint_high
    simp only [across, AffineMap.lineMap_apply, hm₀, PiLp.add_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith [s.2.1, s.2.2]
  have ha₀ : across 0 = Q.viewpoint := AffineMap.lineMap_apply_zero _ _
  have ha₁ : across 1 = m 0 := AffineMap.lineMap_apply_one _ _
  let w : ↥P.graph.supportᶜ := ⟨Q.surgery (Knot.stereoInv (m 0)), (Q.mem_complement hm₀.ge).2⟩
  let u : Path (⟨_, hz⟩ : ↥P.graph.supportᶜ) w :=
    { toFun := fun s => ⟨_, (Q.mem_complement (hacross s)).2⟩
      continuous_toFun := (Q.isSurgeryMap.continuousOn.comp_continuous
        (f := fun s : I => Knot.stereoInv (across s))
          (Knot.continuous_stereoInv.comp (by fun_prop))
          fun s => (Q.mem_complement (hacross s)).1).subtype_mk _
      source' := Subtype.ext (congrArg (fun p => Q.surgery (Knot.stereoInv p)) ha₀)
      target' := Subtype.ext (congrArg (fun p => Q.surgery (Knot.stereoInv p)) ha₁) }
  let c : Path w w :=
    { toFun := fun s => ⟨_, (hl s).choose⟩
      continuous_toFun := (Q.isSurgeryMap.continuousOn.comp_continuous
        (f := fun s : I => Knot.stereoInv (m s))
          (Knot.continuous_stereoInv.comp (hm.comp continuous_subtype_val))
          fun s => hlink s).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg (fun z => Q.surgery (Knot.stereoInv
        (spacePoint D.slots z (Real.pi / 2)))) (h₁.trans h₀.symm)) }
  refine ⟨w, β.trans u, c, fun s => rfl, ?_⟩
  rw [GGraph.elem_eq_of_rep Q.map, ← hd]
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) ?_
  refine (map_conj_eq Q.homotopy (β.trans u) c (Q.map.1.2 _ p.2) (Q.viewed_high _ hm₀.ge _)
    (homotopic_trans Q.homotopy β u _ (fun s => Q.viewed_high _ (hacross s) _) _ _ hβ)).trans ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => (hl s).choose_spec.symm))

end SurgeryPresentation

end FurtherTheory.GraphHQFT
