/-
A loop at a node of a clasper can be cut.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Transition
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.SplitClasper
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Basic
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Clasp
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Near
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Stretch

/-!
# Cutting a loop: existence

A thin slab between the node and the band at slot `0` is stretched, and a clasp is placed in it: its
first ring is that of the node, its second ring is a new leaf.  The second leaf of the cut is the
preimage, under the surgery map of the clasp, of a leaf squeezed towards a parallel of the first
ring.

## Main results

* `FurtherNotions.NullClaspers.exists_isLoopCut`
-/

open Set Function Clasper Clasper.TreeSurgery FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.NullClaspers

namespace LoopCut

/-- The points near the ring at slot `0` in real coordinates. -/
theorem closedRing_of_mem_slotRing {p : ℝ × ℂ} (hp : p ∈ slotRing) : p ∈ closedRing (1 / 5) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, h3.le⟩ <;> rw [← Complex.sq_norm]
  · exact pow_le_pow_left₀ (by norm_num) h1.le 2
  · exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2

/-- A leaf in the zone of the slot, put at the other end of the clasp, lies before the band and off
the region around the far end of its ring. -/
theorem flip_slotZone {p : ℝ × ℂ} (hp : p ∈ slotZone) :
    |(stdFlip false p).1| < 1 ∧ (stdFlip false p).2.re ∈ Ioo (17 / 10) (63 / 10) ∧
      (stdFlip false p).2.im ^ 2 < 9 - (79 / 50) ^ 2 ∧ stdFlip false p ∉ farZone := by
  obtain ⟨h1, h2, h3⟩ := bounds_of_mem_diskLeafDomain hp.1
  have e1 : (stdFlip false p).1 = p.1 := by simp [stdFlip_false_apply]
  rw [e1, stdFlip_false_re, stdFlip_false_im, neg_sq]
  rcases hp.2 with h | h
  · refine ⟨h1, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rcases h3 with h3 | h3 <;> nlinarith
    rintro (h' | ⟨h', -⟩) <;> rw [stdFlip_false_re] at h' <;> linarith
  · obtain ⟨h4, h5, h6⟩ := mem_closedRing_iff.1 (closedRing_of_mem_slotRing h)
    have h7 : -(208 / 100) ≤ p.2.re - 1 := (abs_le.1 (abs_le_of_sq_le_sq
      (by linarith [sq_nonneg p.2.im]) (by norm_num))).1
    refine ⟨h1, ⟨by linarith, by linarith⟩, by linarith [sq_nonneg (p.2.re - 1)], ?_⟩
    rintro (h' | ⟨h8, h9, h10⟩)
    · rw [stdFlip_false_re] at h'
      linarith
    · rw [stdFlip_false_re] at h8 h10
      rw [stdFlip_false_im, abs_neg] at h9
      rw [e1] at h10
      obtain ⟨hy1, hy2⟩ := abs_lt.1 h9
      have hy3 : p.2.im ^ 2 ≤ 1 / 400 := by nlinarith
      have hu : p.2.re - 1 ≤ -(191 / 100) := by nlinarith
      have hc : |coreHeight (p.2.re - 1) p.2.im| ≤ 21 / 1000 := by
        have e : coreHeight (p.2.re - 1) p.2.im =
          -(3 * (p.2.re - 1) ^ 2 - p.2.im ^ 2) / 32 * p.2.im := by rw [coreHeight]; ring
        have hn : |-(3 * (p.2.re - 1) ^ 2 - p.2.im ^ 2) / 32| ≤ 41 / 100 := by
          rw [abs_le]
          constructor <;> linarith [sq_nonneg (p.2.re - 1), sq_nonneg p.2.im]
        rw [e, abs_mul]
        exact (mul_le_mul hn h9.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hh := (abs_sub_abs_le_abs_sub p.1 (coreHeight (p.2.re - 1) p.2.im)).trans h6
      have hh2 : p.1 ^ 2 ≤ (221 / 1000) ^ 2 :=
        sq_le_sq' (by linarith [neg_abs_le p.1]) (by linarith [le_abs_self p.1])
      nlinarith

/-- A set which contains the support of the surgery on the clasp. -/
def claspRoom : Set (ℝ × ℂ) :=
  edgeSupport ∪ {p | |p.1| < 2 / 5 ∧ 29 / 5 < p.2.re ∧ p.2.re < 69 / 10 ∧ |p.2.im| < 1 / 25}

/-- Beyond the solid torus at slot `0` this set lies beyond the slab. -/
theorem cases_of_mem_claspRoom {p : ℝ × ℂ} (hp : p ∈ claspRoom) : p ∈ tubeRegion ∨
    |p.1| ≤ 9 / 10 ∧ p.2.re ∈ Ioo 2 7 ∧ p.2.im ^ 2 ≤ (206 / 100) ^ 2 := by
  rcases hp with (h | h) | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · obtain ⟨h1, h2⟩ := mem_flip_image.1 h
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have e1 : (stdFlip false p).1 = p.1 := by simp [stdFlip_false_apply]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, stdFlip_false_re,
      stdFlip_false_im, Complex.one_re, Complex.one_im, ← sq, ← sq, sub_zero, neg_sq] at h3
    rw [e1] at h1
    have h5 := abs_le.1 (abs_le_of_sq_le_sq (a := 26 / 5 - p.2.re - 1) (b := 206 / 100)
      (by linarith [sq_nonneg p.2.im]) (by norm_num))
    exact .inr ⟨h1, ⟨by linarith, by linarith⟩, by linarith [sq_nonneg (26 / 5 - p.2.re - 1)]⟩
  · exact .inr ⟨by linarith, ⟨by linarith, by linarith⟩, by nlinarith [abs_lt.1 h4]⟩

/-- After shrinking, this set and the room lie in the node, off its bands. -/
theorem shrink_mem_of_mem {p : ℝ × ℂ} (hp : p ∈ claspRoom ∪ room) :
    shrink p ∈ nodeDomain \ ⋃ k, slotRot k '' stdOverlap := by
  rcases hp with hp | ⟨⟨h1, h2, h3, h4⟩, -⟩
  · rcases cases_of_mem_claspRoom hp with h | ⟨h1, h2, h3⟩
    · obtain ⟨h1, -, h2, h3, h4⟩ := endCylinder_bounds
        (innerCylinder_subset (tubeRegion_subset_innerCylinder h))
      exact shrink_mem (by linarith) (by linarith) (fun _ => h4) fun _ => by nlinarith [abs_le.1 h3]
    · exact shrink_mem (by linarith) (by linarith [h2.2]) (fun h => by linarith [h2.1])
        fun _ => by linarith
  · refine shrink_mem (by linarith) h3.le (fun h => ?_) fun _ => by nlinarith [abs_lt.1 h2]
    have h5 := (h4.resolve_left (not_lt.2 h)).2
    rw [Complex.normSq_apply] at h5
    simpa [sq] using h5.le

/-- This set and the room avoid the solid tori at the other slots. -/
theorem notMem_otherTubes_of_mem {p : ℝ × ℂ} (hp : p ∈ claspRoom ∪ room) : p ∉ otherTubes := by
  rcases hp with hp | h
  · rcases cases_of_mem_claspRoom hp with h | ⟨-, h, -⟩
    · obtain ⟨h1, h2, h3⟩ := heightPoly_tube h
      exact notMem_otherTubes_of_mem_closedRing ⟨by linarith, by linarith, by linarith⟩
    · exact fun h' => by linarith [re_le_of_mem_otherTubes h', h.1]
  · exact h.2

variable {ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}

/-- The surgery map of the clasp is smooth and positive around the far end of the second ring. -/
theorem smoothPosAt_of_mem_farZone (hf : IsSupportedExchange stdOr edgeTubes ν f S) {p : ℝ × ℂ}
    (hp : p ∈ farZone) : SmoothPosAt f p := by
  have hc : p ∈ (GraphClasper.tubeCores edgeTubes)ᶜ := notMem_claspCores_of_mem_farZone hp
  exact ⟨contMDiffAt_iff_contDiffAt.1 (hf.exchange.1.contMDiffAt
    (hf.isClosed_cores.isOpen_compl.mem_nhds hc)),
    det_fderiv_pos_of_preservesAt (hf.exchange.2.2.1 p hc)⟩

/-- The surgery map of the clasp is injective there. -/
theorem injOn_farZone (hf : IsSupportedExchange stdOr edgeTubes ν f S) : InjOn f farZone :=
  hf.exchange.2.1.mono fun _ hp => notMem_claspCores_of_mem_farZone hp

/-- The surgery map of the clasp is open there. -/
theorem isOpen_image_farZone (hf : IsSupportedExchange stdOr edgeTubes ν f S) :
    IsOpen (f '' farZone) :=
  (SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℂ)) (J := 𝓘(ℝ, ℝ × ℂ))
    isOpen_farZone (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun p hp => (smoothPosAt_of_mem_farZone hf hp).contMDiffAt.contMDiffWithinAt)
    fun p hp => by
      rw [mfderiv_eq_fderiv]
      exact (smoothPosAt_of_mem_farZone hf hp).bijective_fderiv).1

/-- The inverse of the surgery map of the clasp is smooth and positive. -/
theorem smoothPosAt_invFunOn (hf : IsSupportedExchange stdOr edgeTubes ν f S) {z : ℝ × ℂ}
    (hz : z ∈ f '' farZone) : SmoothPosAt (invFunOn f farZone) z := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact (smoothPosAt_of_mem_farZone hf hp).of_comp (smoothPosAt_id p)
    (Filter.mem_of_superset (isOpen_farZone.mem_nhds hp) (injOn_farZone hf).leftInvOn_invFunOn)

/-- Beyond the clasp the surgery map moves no point. -/
theorem apply_eq_self_of_lt (hf : IsSupportedExchange stdOr edgeTubes ν f S) (hS : S ⊆ claspRoom)
    {p : ℝ × ℂ} (hp : 7 < p.2.re) : f p = p := by
  refine hf.apply_of_notMem p fun h => ?_
  rcases cases_of_mem_claspRoom (hS h) with h | ⟨-, h, -⟩
  · linarith [(endCylinder_bounds (innerCylinder_subset (tubeRegion_subset_innerCylinder h))).2.2.1]
  · linarith [h.2]

/-- The surgery on the clasp, followed by the inverse of a squeezing and seen in the shrunk model
space. -/
theorem exchange_shrink (hf : IsSupportedExchange stdOr edgeTubes ν f S)
    (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :
    IsSupportedExchange stdOr (fun b => shrink ∘ edgeTubes (0, b))
      (fun b => shrink ∘ ψ.invFun 1 ∘ ν (0, b)) (shrink ∘ ψ.invFun 1 ∘ f ∘ stretch)
      (shrink '' (S ∪ ψ.support)) := by
  let i : Bool ≃ Fin 1 × Bool :=
    ⟨fun b => (0, b), Prod.snd, fun _ => rfl, fun x => Prod.ext (Subsingleton.elim _ _) rfl⟩
  have hfix : ∀ p ∉ ψ.support, ψ.symm.diffeo 1 p = p := fun p hp => ψ.inv_fixed 1 hp
  have h := ((hf.postcomp (preserves_of_eq_self ψ.isCompact_support hfix) ψ.isCompact_support
    hfix).map (fun p => (smoothPosAt_shrink p).contMDiffAt)
      shrink_injective fun p => (smoothPosAt_shrink p).preservesAt).reindex i
  rwa [show extend shrink (shrink ∘ ψ.symm.diffeo 1 ∘ f) id = shrink ∘ ψ.invFun 1 ∘ f ∘ stretch from
    funext fun p => by
      conv_lhs => rw [← shrink_stretch p]
      exact shrink_injective.extend_apply _ _ _] at h

end LoopCut

open LoopCut

/-- **A loop at a node can be cut.** -/
theorem exists_isLoopCut : ∃ (s l r f : ℝ × ℂ → ℝ × ℂ) (ν : Bool → ℝ × ℂ → ℝ × ℂ)
    (S : Set (ℝ × ℂ)), IsLoopCut s l r f ν S := by
  obtain ⟨ν, f, S, hf, hS, hP, hJ⟩ := exists_clasp
  obtain ⟨σ, hσi, hσ, hσo, hσt⟩ := exists_zoneChart
  have hbeyond : ∀ p : ℝ × ℂ, 7 < p.2.re → p ∈ f '' farZone := fun p hp =>
    ⟨p, .inl hp, apply_eq_self_of_lt hf hS hp⟩
  obtain ⟨ψ, hψ, hψW⟩ := exists_squeeze (ρ := 3201 / 1600) (e := lineFun) (isOpen_image_farZone hf)
    (by norm_num) (by norm_num) (fun t => by
      rw [show 20 * (3201 / 1600 - 2 : ℝ) = 1 / 80 by norm_num]
      exact hP t) (fun x hx => hJ x (by linarith [hx.1])) hbeyond contDiff_lineFun.continuous
    strictMono_lineFun.monotone (fun x hx => lineFun_of_le hx)
    ((lineFun_of_ge le_rfl).trans (by norm_num))
  have hfar : ∀ p : ℝ × ℂ, 79 / 50 < p.2.re →
      7 < (stretch p).2.re ∧ ψ.toFun 1 (stretch p) = stretch p := fun p hp => by
    have e : (stretch p).2.re = p.2.re + 6 := (updRe_snd_re _ p).trans (lineFun_of_ge (by linarith))
    exact ⟨by linarith, ψ.fixed 1 _ fun h => by linarith [(hψ h).1.2.2.1]⟩
  have hR : ∀ q ∈ leafDomain, ψ.toFun 1 (stretch (σ q)) ∈ f '' farZone := fun q hq => by
    rcases (hσ q hq).2.2 with h | h
    · rw [(hfar _ h).2]
      exact hbeyond _ (hfar _ h).1
    · exact hψW _ (closedRing_of_mem_slotRing h)
  let g : ℝ × ℂ → ℝ × ℂ := fun q => invFunOn f farZone (ψ.toFun 1 (stretch (σ q)))
  have hg : ∀ q ∈ leafDomain, g q ∈ farZone := fun q hq => invFunOn_mem (hR q hq)
  have hfg : ∀ q ∈ leafDomain, f (g q) = ψ.toFun 1 (stretch (σ q)) := fun q hq =>
    invFunOn_eq (hR q hq)
  have hgre : ∀ q ∈ leafDomain, 57 / 10 < (g q).2.re := fun q hq =>
    (hg q hq).elim (fun h => by linarith) fun h => h.1
  have hT : S ∪ ψ.support ⊆ claspRoom ∪ room := union_subset_union hS hψ
  have hψs : ∀ p, SmoothPosAt (ψ.toFun 1) p := fun p =>
    ⟨contMDiffAt_iff_contDiffAt.1 (ψ.contMDiff 1 p), det_fderiv_pos_of_preservesAt
      (preserves_of_eq_self (θ := ψ.diffeo 1) ψ.isCompact_support (ψ.fixed 1) p)⟩
  refine ⟨shrink, shrink ∘ stdFlip false ∘ σ, shrink ∘ g, _, _, _,
    { node := fun p hp => ⟨smoothPosAt_shrink p, shrink_mem_nodeDomain hp⟩
      node_inj := shrink_injective.injOn
      node_eq := ?_
      left := ?_
      left_inj := (shrink_injective.comp
        ((LeftInverse.injective stdFlip_false_involutive).comp hσi)).injOn
      right := ?_
      right_inj := ?_
      right_eq := ?_
      node_left := ?_
      node_right := ?_
      left_right := ?_
      exchange := (exchange_shrink hf ψ).congr_tube ?_
      subset := ?_
      notMem := ?_
      map_tube := ?_ }⟩
  · rintro k hk q (hq | hq) <;> refine shrink_eq_self ?_
    · have h := re_slotRotInv_le hk.symm (slotRot k q)
      rw [slotRotInv_slotRot, show slotRotInv 0 (slotRot k q) = slotRot k q by
        simp [slotRotInv, slotDir]] at h
      have h3 : √3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h4 := mul_le_mul h3 hq.2.2.2.le (abs_nonneg _) (by norm_num)
      linarith [hq.2.1]
    · linarith [re_le_of_mem_otherTubes (mem_iUnion.2 ⟨⟨k, hk⟩, q, hq, rfl⟩)]
  · intro q hq
    obtain ⟨h1, h2, h3, -⟩ := flip_slotZone (hσ q hq).2
    have h4 := shrink_re_mem (p := stdFlip false (σ q)) (by linarith [h2.1]) (by linarith [h2.2])
    exact ⟨(smoothPosAt_shrink _).comp ((smoothPosAt_stdFlip _).comp (hσ q hq).1),
      ⟨(shrink_mem h1 (by linarith [h2.2]) (fun h => by linarith [h2.1]) fun _ => h3).1,
        fun h => (h.2.1.trans_le h4.2).not_ge (by norm_num)⟩,
      lt_trans (by norm_num) h4.1⟩
  · intro q hq
    refine ⟨(smoothPosAt_shrink _).comp (SmoothPosAt.comp (F := ψ.toFun 1 ∘ stretch ∘ σ)
      (smoothPosAt_invFunOn hf (hR q hq)) ((hψs _).comp (F := stretch ∘ σ)
        ((smoothPosAt_stretch _).comp (hσ q hq).1))), ?_, ?_⟩
    · by_cases hy : g q ∈ S ∪ ψ.support
      · exact (shrink_mem_of_mem (hT hy)).1
      · rw [mem_union, not_or] at hy
        have h1 := (hf.apply_of_notMem _ hy.1).symm.trans (hfg q hq)
        have h2 : g q = stretch (σ q) := h1.trans (ψ.fixed 1 _ fun h =>
          hy.2 (h1 ▸ ψ.mapsTo_support 1 h))
        rw [comp_apply, h2, shrink_stretch, ← slotRot_zero (σ q)]
        exact slotRot_mem_nodeDomain 0 (hσ q hq).2.1
    · rw [comp_apply, shrink, updRe_snd_re, lt_symm_iff, lineFun_of_le (by norm_num)]
      linarith [hgre q hq]
  · intro p hp q hq h
    have h1 := congrArg f (shrink_injective h)
    rw [hfg p hp, hfg q hq] at h1
    exact hσi (stretch_injective ((ψ.diffeo 1).injective h1))
  · intro q hq
    have hq' := stdOverlap_subset_leafDomain hq
    obtain ⟨h1, h2⟩ := hfar q (by linarith [hq.2.1])
    have h3 := hfg q hq'
    rw [hσo q hq, h2, ← apply_eq_self_of_lt hf hS h1] at h3
    rw [comp_apply, injOn_farZone hf (hg q hq') (.inl h1) h3, shrink_stretch]
  · intro p hp q hq
    refine ⟨fun h => ?_, ?_⟩
    · obtain rfl : p = stdFlip false (σ q) := shrink_injective h
      have h1 := diskLeafDomain_inter_flip.subset ⟨mem_diskLeafDomain_of_mem_nodeDomain hp
        (lt_trans (by norm_num) (flip_slotZone (hσ q hq).2).2.1.1), _, (hσ q hq).2.1, rfl⟩
      have h2 := stdOverlap_stdFlip_mem false h1
      rw [stdFlip_false_involutive] at h2
      have h3 : σ q = q := hσi (hσo _ h2)
      exact ⟨h3 ▸ h2, by rw [h3]⟩
    · rintro ⟨h, rfl⟩
      rw [comp_apply, comp_apply, hσo q h]
  · intro p hp q hq h
    have h1 : 57 / 10 < p.2.re := (hgre q hq).trans_eq (by rw [shrink_injective h])
    linarith [(bounds_of_mem_diskLeafDomain
      (mem_diskLeafDomain_of_mem_nodeDomain hp (by linarith))).2.1]
  · exact fun p hp q hq h => (flip_slotZone (hσ p hp).2).2.2.2
      (mem_of_eq_of_mem (shrink_injective h) (hg q hq))
  · rintro (_ | _) t w hw
    · rfl
    · exact congrArg (fun p => shrink (stdFlip false p))
        (hσt _ (stdTube_mem_tubeRegion t (by linarith)))
  · rintro _ ⟨p, hp, rfl⟩
    exact shrink_mem_of_mem (hT hp)
  · rintro k hk q hq ⟨p, hp, e⟩
    have h : slotRot k q ∈ otherTubes := mem_iUnion.2 ⟨⟨k, hk⟩, q, hq, rfl⟩
    rw [← shrink_eq_self ((re_le_of_mem_otherTubes h).trans (by norm_num))] at e
    exact notMem_otherTubes_of_mem (hT hp) (shrink_injective e ▸ h)
  · intro t w hw
    have h := stdTube_mem_tubeRegion t (hw.trans (by norm_num))
    simp only [comp_apply, stretch_shrink, hfg _ (tubeRegion_subset_leafDomain h), ψ.left_inv,
      shrink_stretch, hσt _ h]

end FurtherNotions.NullClaspers

end
