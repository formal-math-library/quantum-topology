/-
The join of the cylinder over slices, cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ZeroCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts

/-!
# The cut at time zero

The slices of the join near time zero are the new manifold.  So the join is cut there into the part
with negative times, which leads from the old slices to the new ones, and the part with positive
times.

## Main results

* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.apply_neck`: continuous functions near time
  zero.
* `FurtherProofs.InstantonKnot.SliceCrossing.nonempty_timeCut`: the cut.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open InstantonKnot.Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}
  {J : C.Join}

/-- Continuous functions on a neck near time zero. -/
private theorem apply_eq {K : FloerSlice} {a : K.Space → C.Target}
    (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) {c : OpenPartialHomeomorph (ℝ × K.Space) J.Space}
    (hc : c.source = Ioo (-1) 1 ×ˢ univ)
    (hcJ : ∀ t y x, |t| < 1 → x ∉ range (fun p => C.collar (p, 0)) → a y = C.glue x →
      c (t, y) = J.left (t, x)) {V : Type*} [TopologicalSpace V] [T2Space V] {G : J.Space → V}
    (hG : Continuous G) {g : C.Target → V} (hg : Continuous g)
    (h : ∀ t x, |t| < 1 → x ∉ range (fun p => C.collar (p, 0)) → G (J.left (t, x)) = g (C.glue x))
    {t : ℝ} (ht : |t| < 1) (y : K.Space) : G (c (t, y)) = g (a y) := by
  have h1 : Continuous fun y => c (t, y) := c.continuousOn.comp_continuous (by fun_prop) fun y =>
    hc.ge ⟨abs_lt.1 ht, mem_univ y⟩
  refine congrFun (Continuous.ext_on (C.isCrossing.dense_compl_middle.preimage ha.isOpenMap)
    (hG.comp h1) (hg.comp ha.contMDiff.continuous) fun y hy => ?_) y
  have h2 : C.glue.symm (a y) ∉ range fun p => C.collar (p, 0) := fun h2 => hy (by
    rwa [← C.isCrossing.isReglued.apply_mem_iff, C.glue.apply_symm_apply] at h2)
  have h3 := h t _ ht h2
  rwa [← hcJ t y _ ht h2 (C.glue.apply_symm_apply _).symm, C.glue.apply_symm_apply] at h3

/-- Continuous functions on the necks. -/
theorem TimeCut.apply_neck (r : TimeCut J) {V : Type*} [TopologicalSpace V] [T2Space V]
    {G : J.Space → V} (hG : Continuous G) {g : C.Target → V} (hg : Continuous g)
    (h : ∀ t x, |t| < 1 → x ∉ range (fun p => C.collar (p, 0)) → G (J.left (t, x)) = g (C.glue x))
    (k : ι') (t : ℝ) (y : (N' k).Space) (ht : |t| < 1) :
    G (r.neck k (t, y)) = g (C.slice' k y) :=
  apply_eq (C.isDivision'.isLocalDiffeomorph k) (r.isLineCut.isCut.source_eq k)
    (r.neck_apply k) hG hg h ht y

/-- **The join is cut at time zero.** -/
theorem nonempty_timeCut (J : C.Join) : Nonempty (TimeCut J) := by
  have h0 : 0 < far := one_pos.trans Join.one_lt_far
  have hT := J.isTimed
  have hL (p : ℝ × C.Source) (hp : far < |p.1|) : J.line (J.left p) = C.line p.2 :=
    J.line_left p (hT.mem_source p hp)
  -- the ends
  obtain ⟨e, e', hE, he, he'⟩ := hT.exists_isLineSpace h0.le C.isDivision.elim_noSlice
    C.isDivision.noSlice_elim J.isOriented J.isLineField hL
    (Sum.rec C.isOfLine fun k => k.elim) (Sum.rec (fun k => k.elim) C.isOfLine)
  -- the necks
  obtain ⟨c, hcs, hct, hc, hc', hc1, hc2⟩ := J.isCylinderJoin.exists_neck C.isCrossing
  obtain ⟨n, hcut, hn0, hnp, htn, hdn⟩ := exists_isCut_zero hT.continuous_time hcs hct hc hc' hc1
    (fun k => (N' k).isOriented) C.isDivision'.isLocalDiffeomorph C.isDivision'.preserves
    C.isDivision'.bijective J.isOriented
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) J.Space)
  have hnt (k : ι') (t : ℝ) (y : (N' k).Space) (ht : |t| < 1) : J.time (n k (t, y)) = t := by
    rw [hn0]
    exact (hc1 _ (hcs.ge ⟨abs_lt.1 ht, mem_univ _⟩)).2
  have hnJ (k : ι') (t : ℝ) (y : (N' k).Space) (x : C.Source) (ht : |t| < 1)
      (hx : x ∉ range fun p => C.collar (p, 0)) (hy : C.slice' k y = C.glue x) :
      n k (t, y) = J.left (t, x) := by
    rw [hn0, hy, hc2 t x ht hx]
  -- the times
  have ht (i) {z : J.Space} (hz : z ∈ (e i).target) : J.time z < -far := by
    obtain ⟨p, hp, rfl⟩ := (e i).image_source_eq_target.ge hz
    have hp : p.1 < 0 := (hE.source_incoming i).le hp
    rw [he, hT.time_apply _ (hT.mem_source _ (lt_abs.2 (.inr (by linarith))))]
    linarith
  have ht' (k) {z : J.Space} (hz : z ∈ (e' k).target) : far < J.time z := by
    obtain ⟨p, hp, rfl⟩ := (e' k).image_source_eq_target.ge hz
    have hp : 0 < p.1 := (hE.source_outgoing k).le hp
    rw [he', hT.time_apply _ (hT.mem_source _ (lt_abs.2 (.inl (by linarith))))]
    linarith
  have hf := Join.one_lt_far
  have hd (k j) : Disjoint (n k).target
      (Sum.elim (fun i => (e i).target) (fun k => (e' k).target) j) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := abs_lt.1 (htn k z hz)
    rcases j with j | j
    · linarith [ht j hz']
    · linarith [ht' j hz']
  obtain ⟨s⟩ := C.nonempty_surface
  have hleft (t : ℝ) (h : far < |t|) : J.time (J.left (t, C.collar (copy true s, 0))) = t :=
    hT.time_apply _ (hT.mem_source _ h)
  have hp : far < |far + 1| := (lt_add_one far).trans_le (le_abs_self _)
  refine ⟨n, e, e', ⟨hE, hcut, ⟨_, (hleft (-(far + 1)) (by rwa [abs_neg])).trans_lt (by linarith)⟩,
    ⟨_, (by linarith : 0 < far + 1).trans_eq (hleft (far + 1) hp).symm⟩,
    fun k => ⟨hnp k, _, C.isOfLine' k, fun p hp => ?_⟩, ?_,
    fun i z hz => (ht _ hz).trans (neg_neg_of_pos h0), fun i => i.elim, fun i => i.elim,
    fun k z hz => h0.trans (ht' _ hz)⟩, fun i => he (.inl i), fun i => he' (.inr i), hnt, hnJ⟩
  · refine apply_eq (C.isDivision'.isLocalDiffeomorph k) (hcut.source_eq k) (hnJ k)
      (continuous_matrix fun a b => (J.isLineField.contMDiff a b).continuous)
      (continuous_matrix fun a b => (C.symm.isLineField.contMDiff a b).continuous)
      (fun t x ht hx => ?_) (abs_lt.2 ((hcut.source_eq k).le hp).1) p.2
    refine (J.line_left (t, x) ?_).trans (congrArg C.line (C.glue.symm_apply_apply x).symm)
    rw [J.isCylinderJoin.source_left, mem_compl_iff, mem_slits_collarTube_iff]
    exact fun h => hx h.2
  · rintro (k | j) (k' | j') hne
    · exact hdn (ne_of_apply_ne _ hne)
    · exact hd k j'
    · exact (hd k' j).symm
    · exact hE.disjoint (Sum.inr_injective.ne_iff.1 hne)

end FurtherProofs.InstantonKnot.SliceCrossing
