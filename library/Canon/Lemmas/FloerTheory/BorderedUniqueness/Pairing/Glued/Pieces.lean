/-
The regions of the corners of a code of a nice bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.PieceSign
import Canon.Lemmas.BorderedFloer.Gluing.Nice

/-!
# The regions of the corners of a code

The corners of a face of a code lie in one region of the diagram.  When the loops are those at the
ends, the corner `0` at the extra point is in the direction of the basepoint and the corners `1`,
`2`, `3` lie between consecutive ends, so the marked corners are those whose region meets that
direction.  In a nice diagram the two crossing corners of a rectangle at the puncture form one
face with the corner at the extra point between the same ends.

## Main results

* `FloerTheory.BorderedUniqueness.mem_iff_not_disjoint_baseRay`: the marked corners.
* `FloerTheory.BorderedUniqueness.mem_faceOf_iff_of_rectangle`: the face of a rectangle.
* `FloerTheory.BorderedUniqueness.notMem_faceOf_of_disjoint`: a region off the end chart.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing FloerTheory.BorderedPairing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The end after which the corner `j` at the extra point comes, for `j` other than `0`. -/
def cornerEnd : ZMod 4 → Fin (4 * 1) := ![0, 2, 1, 0]

theorem val_cornerEnd {j : ZMod 4} (hj : j ≠ 0) : (cornerEnd j).val + j.val = 3 := by
  revert j
  decide

variable {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}

/-- The region of a corner of a code. -/
def cornerComponent (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ)
    (d : Fin m × ZMod 4) : Set H.Surface :=
  connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (quadrantPoint (c d.1) d.2)

/-- A point of such a region has it as its region. -/
theorem cornerComponent_eq {d : Fin m × ZMod 4} {x : H.Surface} (hx : x ∈ cornerComponent c d) :
    connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x = cornerComponent c d :=
  (connectedComponentIn_eq hx).symm

variable {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPairAt H γ)
  (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s)) {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge low up P
    pt c w)
include hγ hZ h

/-- The curves of the code are those of the diagram. -/
theorem curves_eq : ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) = H.alphaSet ∧
    (⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) = H.betaSet :=
  have := h
  ⟨hγ.union_eq hZ,
    (finCongr (add_comm H.alphaCount 1)).surjective.iUnion_comp fun j => range (H.beta j)⟩

theorem cornerSet_subset_cornerComponent (d : Fin m × ZMod 4) :
    cornerSet (c d.1) d.2 ⊆ cornerComponent c d :=
  (CodeGluing.isPreconnected_cornerSet h d).subset_connectedComponentIn
    ⟨_, CornerChart.middle_mem_sector d.2, rfl⟩
    (CodeDomain.cornerSet_subset h (curves_eq hγ hZ h).1 (curves_eq hγ hZ h).2 d)

/-- The corners of a face lie in one region. -/
theorem cornerComponent_faceNext (d : Fin m × ZMod 4) :
    cornerComponent c (faceNext edge d) = cornerComponent c d := by
  obtain ⟨hA, hB⟩ := curves_eq hγ hZ h
  obtain ⟨-, -, F, hF, -, -, -, -, -, hs⟩ := h.2.2.2.2.2.1 d
  obtain ⟨h₀, h₁, hin⟩ := hs 1 ⟨one_pos, le_rfl⟩
  have hK : IsPreconnected ((fun t => F t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have hsub : (fun t => F t 1) '' Icc 0 1 ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have := (hin t ht).2
    rwa [hA, hB] at this
  rw [← cornerComponent_eq (cornerSet_subset_cornerComponent hγ hZ h _ h₁),
    ← cornerComponent_eq (cornerSet_subset_cornerComponent hγ hZ h _ h₀)]
  exact (connectedComponentIn_eq (hK.subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hsub ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)).symm

theorem cornerComponent_of_mem_faceOf {d e : Fin m × ZMod 4} (he : e ∈ faceOf edge d) :
    cornerComponent c e = cornerComponent c d := by
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 he
  clear he
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', cornerComponent_faceNext hγ hZ h, ih]

/-- The corners at the extra point reach the direction of the basepoint and the sectors between
consecutive ends. -/
theorem sectors_subset_cornerComponent :
    H.baseRay ⊆ cornerComponent c (p₀, 0) ∧
      ∀ j : ZMod 4, j ≠ 0 → ∀ q' : Fin (4 * 1), q'.val = (cornerEnd j).val + 1 →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
          endPoint H (cornerEnd j) q' s t ∈ cornerComponent c (p₀, j) := by
  classical
  obtain ⟨ρ, hρ, hρ1, -, -, -, hquad⟩ := exists_rays hγ hZ h
  obtain ⟨hanti, hIoo⟩ := H.angle_spec
  have hlo := fun q => (hIoo q).1
  have hhi := fun q => (hIoo q).2
  have h10 : H.angle 1 < H.angle 0 := hanti (by decide)
  have h21 : H.angle 2 < H.angle 1 := hanti (by decide)
  have h32 : H.angle 3 < H.angle 2 := hanti (by decide)
  set n : Fin m × ZMod 4 → H.Surface → ℤ := fun d y => if y ∈ cornerComponent c d then 1 else 0
  have hn : ∀ d, ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n d b = n d a := fun d a ha b hb => by
    have : b ∈ cornerComponent c d ↔ a ∈ cornerComponent c d :=
      ⟨fun hd => by rw [← cornerComponent_eq hd, ← connectedComponentIn_eq hb]
                    exact mem_connectedComponentIn ha,
        fun hd => by rw [← cornerComponent_eq hd]; exact hb⟩
    simp only [n, this]
  have hone : ∀ {d x}, n d x = 1 ↔ x ∈ cornerComponent c d := fun {d x} => by
    simp only [n]; split_ifs with hx <;> simp [hx]
  -- a point of each corner at the extra point, with its sector
  have hpoint : ∀ j, ∀ i : Fin (4 * 1 + 1), i.val = ![0, 3, 2, 1] j →
      n (p₀, j) (H.sectorPoint i) = 1 := by
    intro j i hi
    obtain ⟨z, hz, hzb⟩ := exists_mem_sector_inter_ball j hρ
    obtain ⟨r, hr, θ, he, h0, h1, h2, h3⟩ := hquad z hzb (re_ne_zero_of_mem_sector hz)
      (im_ne_zero_of_mem_sector hz)
    have hmem : chartPolar H r θ ∈ cornerComponent c (p₀, j) :=
      he ▸ cornerSet_subset_cornerComponent hγ hZ h (p₀, j) ⟨z, hz, rfl⟩
    obtain ⟨-, hs1, hs2⟩ := (mem_sector_iff j z).1 hz
    have hper : chartPolar H r θ = chartPolar H r (θ - 2 * π) := by
      simp only [chartPolar]
      congr 2
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hin : ∀ {i' : Fin (4 * 1 + 1)} {φ : ℝ}, InSector H.angle i' φ →
        chartPolar H r θ = chartPolar H r φ → n (p₀, j) (H.sectorPoint i') = 1 :=
      fun {i' φ} hφ e => by
        rw [← (apply_inSector H (hn _) hr hφ).2]
        exact hone.2 (e ▸ hmem :)
    rcases quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl] at hs1 hs2 hi
    · subst hi
      obtain ⟨ha, hb⟩ := h0 hs1 hs2
      rcases le_or_gt θ 0 with hθ | hθ
      · exact hin ⟨⟨by linarith [hlo 0], hθ⟩, fun q => ⟨fun hq => absurd hq (by simp),
          fun _ => (hanti.antitone (Fin.zero_le q)).trans_lt ha⟩⟩ rfl
      · rw [← apply_sectorPoint_last H (hn _)]
        exact hin ⟨⟨by linarith, by linarith [hhi 3]⟩, fun q => ⟨fun _ =>
          lt_of_lt_of_le (by linarith : θ - 2 * π < H.angle 3)
            (hanti.antitone (Fin.le_def.2 (show q.val ≤ 3 by omega))),
          fun hq => absurd hq (by simp)⟩⟩ hper
    · obtain ⟨ha, hb⟩ := h1 (by linarith) (by linarith)
      refine hin ⟨⟨?_, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩ hper
      · linarith [hlo 3, hlo 2, hlo 1]
      · linarith [hhi 2, hhi 1, hhi 0]
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢ <;> linarith
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢; linarith
    · obtain ⟨ha, hb⟩ := h2 (by linarith) (by linarith)
      refine hin ⟨⟨?_, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩ hper
      · linarith [hlo 3, hlo 2, hlo 1]
      · linarith [hhi 2, hhi 1, hhi 0]
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢ <;> linarith
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢ <;> linarith
    · obtain ⟨ha, hb⟩ := h3 (by linarith) (by linarith)
      refine hin ⟨⟨?_, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩ hper
      · linarith [hlo 3, hlo 2, hlo 1]
      · linarith [hhi 2, hhi 1, hhi 0]
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢; linarith
      · rw [hi] at hq
        fin_cases q <;> simp at hq ⊢ <;> linarith
  refine ⟨fun a ha => hone.1 ?_, fun j hj q' hq' s hs t ht => hone.1 ?_⟩
  · rw [apply_baseRay H (hn _) ha]
    exact hpoint 0 0 rfl
  · set i : Fin (4 * 1 + 1) := q'.castSucc
    have hval : i.val = ![0, 3, 2, 1] j := by
      show q'.val = _
      rw [hq']
      revert hj
      rcases quarter_cases j with rfl | rfl | rfl | rfl <;> decide
    have hlt : H.angle q' < H.angle (cornerEnd j) := hanti (Fin.lt_def.2 (by omega))
    have hθ : InSector H.angle i ((1 - s) * H.angle (cornerEnd j) + s * H.angle q') := by
      refine ⟨⟨?_, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
      · nlinarith [hlo q', hs.1, hs.2]
      · nlinarith [hhi (cornerEnd j), hs.1, hs.2]
      · have : H.angle (cornerEnd j) ≤ H.angle q :=
          hanti.antitone (Fin.le_def.2 (by change q.val < q'.val at hq; omega))
        nlinarith [hs.1]
      · have : H.angle q ≤ H.angle q' :=
          hanti.antitone (Fin.le_def.2 (by change q'.val ≤ q.val at hq; exact hq))
        nlinarith [hs.2]
    rw [endPoint, (apply_inSector H (hn _) ⟨ht.1, ht.2⟩ hθ).2]
    exact hpoint j i hval

/-- **The marked corners** are those whose region meets the direction of the basepoint. -/
theorem mem_iff_not_disjoint_baseRay (hP : (p₀, 0) ∈ P) (d : Fin m × ZMod 4) :
    d ∈ P ↔ ¬ Disjoint (cornerComponent c d) H.baseRay := by
  obtain ⟨hA, hB⟩ := curves_eq hγ hZ h
  have hbase := (sectors_subset_cornerComponent hγ hZ h).1
  obtain ⟨a, ha⟩ : H.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hw : ∀ e, e ∈ P ↔ quadrantPoint (c e.1) e.2 ∈
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w := fun e => by
    rw [mem_iff_of_mem_cornerSet h e ⟨_, CornerChart.middle_mem_sector e.2, rfl⟩, region, hA, hB,
      ← compl_eq_univ_sdiff]
    rfl
  have h0 : cornerComponent c (p₀, 0) = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w :=
    (connectedComponentIn_eq ((hw _).1 hP)).symm
  refine ⟨fun hd => not_disjoint_iff.2 ⟨a, ?_, ha⟩, fun hd => ?_⟩
  · rw [cornerComponent, ← connectedComponentIn_eq ((hw _).1 hd), ← h0]
    exact hbase ha
  · obtain ⟨a, ha, hab⟩ := not_disjoint_iff.1 hd
    have := cornerComponent_eq (hbase hab)
    rw [cornerComponent_eq ha, h0] at this
    exact (hw _).2 (this ▸ mem_connectedComponentIn
      (CodeDomain.cornerSet_subset h hA hB d ⟨_, CornerChart.middle_mem_sector d.2, rfl⟩))

/-- The region of a corner at the extra point meets the end chart. -/
theorem not_disjoint_source (j : ZMod 4) :
    ¬ Disjoint (cornerComponent c (p₀, j)) H.endChart.source := by
  obtain ⟨ρ, hρ, -, hsrc, -⟩ := exists_rays hγ hZ h
  obtain ⟨z, hz, hzb⟩ := exists_mem_sector_inter_ball j hρ
  exact not_disjoint_iff.2
    ⟨_, cornerSet_subset_cornerComponent hγ hZ h (p₀, j) ⟨z, hz, rfl⟩, hsrc z hzb⟩

/-- A face whose region is off the end chart has no corner at the extra point. -/
theorem notMem_faceOf_of_disjoint {d : Fin m × ZMod 4}
    (hd : Disjoint (cornerComponent c d) H.endChart.source) (j : ZMod 4) :
    (p₀, j) ∉ faceOf edge d := fun hj =>
  not_disjoint_source hγ hZ h j (cornerComponent_of_mem_faceOf hγ hZ h hj ▸ hd)

/-- A crossing corner in a region with two corners lies on every face in it with two crossing
corners. -/
theorem mem_of_hasCorners_two {R : Set H.Surface}
    (h2 : HasCorners H.alphaSet H.betaSet 2 R) {F : Finset (Fin m × ZMod 4)}
    (hF : ∀ e ∈ F, e.1 ≠ p₀ ∧ cornerComponent c e = R) (hcard : F.card = 2)
    {d : Fin m × ZMod 4} (hdp : d.1 ≠ p₀) (hd : cornerComponent c d = R) : d ∈ F := by
  classical
  obtain ⟨hA, hB⟩ := curves_eq hγ hZ h
  obtain ⟨hinj, hp₀, hnB, hr⟩ := h.1
  have hcov : ∀ y : (H.alphaSet ∩ H.betaSet : Set H.Surface), ∃ p, p ≠ p₀ ∧ pt p = y := fun y => by
    obtain ⟨p, hp⟩ := (hr y).2 (.inr (by rw [hA, hB]; exact y.2))
    refine ⟨p, fun e => hnB ?_, hp⟩
    rw [hB, ← e, hp]
    exact y.2.2
  choose pre hpre hpre' using hcov
  have henc := h2 (fun y => c (pre y)) fun y =>
    hpre' y ▸ CodeDomain.isCrossingChart h hA hB (hpre y)
  have hpt : ∀ p, p ≠ p₀ → pt p ∈ H.alphaSet ∩ H.betaSet := fun p hp => by
    rcases (hr (pt p)).1 ⟨p, rfl⟩ with e | e
    · exact absurd (hinj (e.trans hp₀.symm)) hp
    · rwa [hA, hB] at e
  set φ : {e : Fin m × ZMod 4 // e.1 ≠ p₀} → (H.alphaSet ∩ H.betaSet : Set H.Surface) × ZMod 4 :=
    fun e => (⟨pt e.1.1, hpt _ e.2⟩, e.1.2) with hφ
  set T := {e : (H.alphaSet ∩ H.betaSet : Set H.Surface) × ZMod 4 |
    cornerSet (c (pre e.1)) e.2 ⊆ R}
  have hφi : Function.Injective φ := fun e e' he => Subtype.ext (Prod.ext
    (hinj (congrArg Subtype.val (congrArg Prod.fst he))) (congrArg Prod.snd he :))
  have hφT : ∀ e, cornerComponent c e.1 = R → φ e ∈ T := fun e he => by
    have : pre (φ e).1 = e.1.1 := hinj ((hpre' _).trans rfl)
    simp only [T, mem_ofPred_eq, this]
    exact he ▸ cornerSet_subset_cornerComponent hγ hZ h e.1
  by_contra hdF
  set F' : Finset {e : Fin m × ZMod 4 // e.1 ≠ p₀} := (insert d F).subtype _
  have hF' : F'.card = 3 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun e he => ?_,
      Finset.card_insert_of_notMem hdF, hcard]
    rcases Finset.mem_insert.1 he with rfl | he
    exacts [hdp, (hF e he).1]
  have hsub : ((F'.image φ : Finset _) : Set _) ⊆ T := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    refine hφT e ?_
    rcases Finset.mem_insert.1 (Finset.mem_subtype.1 he) with e' | e'
    · rw [e', hd]
    · exact (hF _ e').2
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hφi, hF', henc] at this
  norm_num at this

/-- **The face of a rectangle at the puncture.**  A crossing corner whose region is a rectangle
between consecutive ends with two corners lies on one face with exactly one corner at the extra
point, the one between these ends. -/
theorem mem_faceOf_iff_of_rectangle (hc : IsLoopCode p₀ edge low P) {d : Fin m × ZMod 4}
    (hdp : d.1 ≠ p₀) {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1)
    (hR : IsEndRectangle H q q' (cornerComponent c d))
    (hb : Disjoint (cornerComponent c d) H.baseRay)
    (h2 : HasCorners H.alphaSet H.betaSet 2 (cornerComponent c d)) (j : ZMod 4) :
    (p₀, j) ∈ faceOf edge d ↔ j ≠ 0 ∧ cornerEnd j = q := by
  classical
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hbase, hsec⟩ := sectors_subset_cornerComponent hγ hZ h
  have hkey : ∀ j, cornerComponent c (p₀, j) = cornerComponent c d → j ≠ 0 ∧ cornerEnd j = q := by
    intro j he
    have hj : j ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha⟩ : H.baseRay.Nonempty := ⟨_, 1 / 2, hh, rfl⟩
      exact disjoint_left.1 hb (he ▸ hbase ha) ha
    refine ⟨hj, ?_⟩
    have hlt : (cornerEnd j).val + 1 < 4 * 1 := by
      have := val_cornerEnd hj
      have : j.val ≠ 0 := fun e => hj ((ZMod.val_eq_zero j).1 e)
      omega
    exact (eq_of_endPoint_mem H (q' := ⟨_, hlt⟩) rfl hq hR hh ⟨by norm_num, by norm_num⟩
      (he ▸ hsec j hj ⟨_, hlt⟩ rfl _ hh _ hh)).1.symm
  refine ⟨fun hj => hkey j (cornerComponent_of_mem_faceOf hγ hZ h hj), fun ⟨hj0, hjq⟩ => ?_⟩
  have hcomp : cornerComponent c (p₀, j) = cornerComponent c d := by
    have hm := hsec j hj0 q' (hjq.symm ▸ hq) _ hh _ hh
    rw [hjq] at hm
    rw [← cornerComponent_eq hm, cornerComponent_eq (endPoint_mem H hR)]
  set F := (faceOf edge (p₀, j)).filter fun e => e.1 ≠ p₀
  have hnP : (p₀, j) ∉ P := fun hP => by
    rw [mem_iff_not_disjoint_baseRay hγ hZ h hc.base_mem, hcomp] at hP
    exact hP hb
  have hsm := hc.hasSmallFaces _ hnP
  have hself : (p₀, j) ∈ faceOf edge (p₀, j) := (mem_faceOf_iff hc.edge_edge).2 ⟨0, rfl⟩
  rw [if_pos (Finset.mem_image.2 ⟨_, hself, rfl⟩)] at hsm
  have hF : F.card = 2 := by
    have := Finset.card_filter_add_card_filter_not (s := faceOf edge (p₀, j)) (fun e => e.1 = p₀)
    simp only [hsm.1, hsm.2] at this
    change 1 + F.card = 3 at this
    omega
  have hdF : d ∈ F := mem_of_hasCorners_two hγ hZ h h2 (fun e he =>
    ⟨(Finset.mem_filter.1 he).2, (cornerComponent_of_mem_faceOf hγ hZ h
      (Finset.mem_filter.1 he).1).trans hcomp⟩) hF hdp rfl
  exact (mem_faceOf_comm hc.edge_edge).1 (Finset.mem_filter.1 hdF).1

end FloerTheory.BorderedUniqueness

end
