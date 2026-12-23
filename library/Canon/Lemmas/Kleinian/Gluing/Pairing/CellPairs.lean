/-
Every foot on a subdivided bent surface lies in a face of a triangle with enough planes.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellCover
import Canon.Lemmas.Kleinian.Gluing.Pairing.CornerCount
import Canon.Lemmas.Kleinian.Gluing.Pairing.Matching

/-!
# The pieces of a subdivided bent surface

A foot inside a face lies in a triangle of the subdivision with the plane of the face, a foot on
a side in the half of the side with its two planes, and a finite corner has its three planes.  The
last two arise from the first by exchanging a vertex for a plane, so if the triangles of two
matched surfaces are reversed all these faces are.

## Main results

* `Kleinian.Gluing.Pairing.IsFrame.isPosed_midCells`: the vertices are future and in the chamber.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.exists_comparable_midCell`: triangles are comparable.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.exists_isPair_midCells`: the faces with their planes.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P P' : RightAngledWalls ι} {A : Set ι} {C C' : ι → Fin 4 → ℝ}

/-- A timelike vector on three orthogonal planes spans their intersection. -/
theorem eq_smul_of_orth_three {u v w x y : Fin 4 → ℝ} (hu : lorentz u u = 1)
    (hv : lorentz v v = 1) (hw : lorentz w w = 1) (huv : lorentz u v = 0) (huw : lorentz u w = 0)
    (hvw : lorentz v w = 0) (hxu : lorentz u x = 0) (hxv : lorentz v x = 0)
    (hxw : lorentz w x = 0) (hx : lorentz x x < 0) (hx0 : 0 < x 0) (hyu : lorentz u y = 0)
    (hyv : lorentz v y = 0) (hyw : lorentz w y = 0) : ∃ c : ℝ, y = c • x := by
  refine ⟨lorentz x y / lorentz x x, ?_⟩
  set z := y - (lorentz x y / lorentz x x) • x with hz
  have hxz : lorentz x z = 0 := by simp [hz, hx.ne]
  refine sub_eq_zero.1 (show z = 0 from ?_)
  rcases le_total 0 (lorentz z z) with hzz | hzz
  · exact eq_zero_of_orth_three hu hv hw huv huw hvw (by simp [hz, hxu, hyu])
      (by simp [hz, hxv, hyv]) (by simp [hz, hxw, hyw]) hzz
  · have e := eq_smul_of_lorentz_eq_zero hx.le hx0 hzz hxz
    rw [e, map_smul, smul_eq_mul, mul_eq_zero] at hxz
    rw [e, hxz.resolve_right hx.ne, zero_smul]

/-- Only one plane orthogonal to the face of a flag is through both its corners. -/
theorem IsFlag.eq_side {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) {i j : ι}
    (hi : i ∈ s) (hi' : i ∈ t) (hni : IsOrth P n i) (hj : j ∈ s) (hj' : j ∈ t)
    (hnj : IsOrth P n j) : i = j := by
  obtain ⟨-, hs, ht, hst, hns, hnt, -⟩ := hf
  by_contra hij
  set r := midVector (cornerVector P s) (cornerVector P t)
  have h3 := hs.lorentz_cornerVector_neg ht hst
  have hr := lorentz_midVector_self_neg hs.lorentz_cornerVector_self_nonpos
    ht.lorentz_cornerVector_self_nonpos h3
  have hr0 := midVector_zero_pos h3 hs.cornerVector_zero_pos ht.cornerVector_zero_pos
  have hzero : ∀ {k : ι}, k ∈ s → k ∈ t → lorentz (P.wall k).normalVector r = 0 :=
    fun hks hkt => by
      simp [r, midVector, hs.lorentz_cornerVector_eq_zero_iff.2 hks,
        ht.lorentz_cornerVector_eq_zero_iff.2 hkt]
  have hij' : lorentz (P.wall i).normalVector (P.wall j).normalVector = 0 := by
    rw [← Wall.inner_eq_lorentz]
    exact inner_eq_zero_of_feet hr hr0 hij (hzero hi hi') (hzero hj hj')
  rw [IsOrth, Wall.inner_eq_lorentz] at hni hnj
  have key : ∀ {u : Finset ι}, IsCorner P A u → n ∈ u → i ∈ u → j ∈ u →
      ∃ c : ℝ, c ≠ 0 ∧ cornerVector P u = c • r := fun {u} hu hnu hiu hju => by
    obtain ⟨c, e⟩ := eq_smul_of_orth_three (Wall.lorentz_normalVector_self _)
      (Wall.lorentz_normalVector_self _) (Wall.lorentz_normalVector_self _) hni hnj hij'
      (hzero hns hnt) (hzero hi hi') (hzero hj hj') hr hr0
      (hu.lorentz_cornerVector_eq_zero_iff.2 hnu) (hu.lorentz_cornerVector_eq_zero_iff.2 hiu)
      (hu.lorentz_cornerVector_eq_zero_iff.2 hju)
    exact ⟨c, fun hc => hu.cornerVector_zero_pos.ne' (by simp [e, hc]), e⟩
  obtain ⟨c, hc, es⟩ := key hs hns hi hj
  obtain ⟨d, hd, et⟩ := key ht hnt hi' hj'
  exact hst (hs.eq_of_smul ht (div_ne_zero hd hc) (by rw [et, es, smul_smul, div_mul_cancel₀ _ hc]))

/-- A finite corner has three pairwise orthogonal planes. -/
theorem IsCorner.card_eq_three {s : Finset ι} (hs : IsCorner P A s) (hf : IsFinite P s) :
    s.card = 3 := by
  classical
  obtain ⟨n, -, a, b, hab, hna, hnb, -, hmem⟩ := hs
  have ho : IsOrth P a b := hf a ((hmem a).2 (.inr (.inl rfl))) b
    ((hmem b).2 (.inr (.inr (.inl rfl)))) hab
  refine Finset.card_eq_three.2 ⟨n, a, b, hna.ne, hnb.ne, hab, Finset.ext fun i => ?_⟩
  simp [hmem, ho]

namespace IsFrame

variable (h : IsFrame P A C)
include h

open Classical in
/-- The vertices of the subdivision are future and in the chamber. -/
theorem isPosed_midCells : IsPosed P (midCells P A) (midPos P C) where
  future _ hc _ hv := ⟨h.midPos_zero_pos hc hv, h.lorentz_midPos_self_nonpos hc hv⟩
  nonneg c hc v hv i := by
    obtain ⟨n, s, t, hf, hv⟩ := exists_flag_of_vertex hc hv
    obtain ⟨h1, -, h3⟩ := h.lorentz_flag_neg hf
    have h4 := h.lorentz_centre_midVector_neg hf
    obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) n hf.2.2.2.1
    have hmid : ∀ {x y : Fin 4 → ℝ}, lorentz x y < 0 →
        0 ≤ lorentz (P.wall i).normalVector x → 0 ≤ lorentz (P.wall i).normalVector y →
        0 ≤ lorentz (P.wall i).normalVector (midVector x y) := fun hxy hx hy => by
      rw [midVector, map_smul, map_add, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (neg_pos.2 hxy).le) (add_nonneg hx hy)
    have hC := h.centre_nonneg n hf.1 i
    have hs := hf.2.1.cornerVector_nonneg i
    have ht := hf.2.2.1.cornerVector_nonneg i
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact hC
    · rw [e2]; exact hmid h4 hC (hmid h3 hs ht)
    · rw [e3]; exact hmid h1 hC hs
    · rw [e4]; exact hmid h3 hs ht
    · rw [e5]; exact hs

open Classical in
/-- The planes through the vertices in a flag. -/
theorem lorentz_midPos_flag {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) (i : ι) :
    (lorentz (P.wall i).normalVector (midPos P C {Sum.inl n}) = 0 → ¬ IsOrth P n i) ∧
      (lorentz (P.wall i).normalVector (midPos P C {Sum.inl n, Sum.inr s, Sum.inr t}) = 0 →
        ¬ IsOrth P n i) ∧
      (IsOrth P n i → 0 < lorentz (P.wall i).normalVector (midPos P C {Sum.inl n, Sum.inr s})) ∧
      (lorentz (P.wall i).normalVector (midPos P C {Sum.inr s, Sum.inr t}) = 0 ↔ i ∈ s ∧ i ∈ t) ∧
      (lorentz (P.wall i).normalVector (midPos P C {Sum.inr s}) = 0 ↔ i ∈ s) := by
  obtain ⟨h1, -, h3⟩ := h.lorentz_flag_neg hf
  have h4 := h.lorentz_centre_midVector_neg hf
  obtain ⟨hn, hs, ht, hst, -⟩ := hf
  obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) n hst
  have hc3 := inv_pos.2 (neg_pos.2 h3)
  have hr : lorentz (P.wall i).normalVector (midVector (cornerVector P s) (cornerVector P t)) =
      (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ *
        (lorentz (P.wall i).normalVector (cornerVector P s) +
          lorentz (P.wall i).normalVector (cornerVector P t)) := by simp [midVector, mul_add]
  have hr0 : 0 ≤ lorentz (P.wall i).normalVector
      (midVector (cornerVector P s) (cornerVector P t)) :=
    hr ▸ mul_nonneg hc3.le (add_nonneg (hs.cornerVector_nonneg i) (ht.cornerVector_nonneg i))
  refine ⟨fun e ho => ?_, fun e ho => ?_, fun ho => ?_, ?_,
    e5 ▸ hs.lorentz_cornerVector_eq_zero_iff⟩
  · exact (h.centre_pos n hn i ho).ne' (e1 ▸ e)
  · rw [e2, midVector, map_smul, map_add, smul_eq_mul] at e
    exact (mul_pos (inv_pos.2 (neg_pos.2 h4))
      (add_pos_of_pos_of_nonneg (h.centre_pos n hn i ho) hr0)).ne' e
  · rw [e3, midVector, map_smul, map_add, smul_eq_mul]
    exact mul_pos (inv_pos.2 (neg_pos.2 h1))
      (add_pos_of_pos_of_nonneg (h.centre_pos n hn i ho) (hs.cornerVector_nonneg i))
  · rw [e4, hr, mul_eq_zero, or_iff_right hc3.ne',
      add_eq_zero_iff_of_nonneg (hs.cornerVector_nonneg i) (ht.cornerVector_nonneg i),
      hs.lorentz_cornerVector_eq_zero_iff, ht.lorentz_cornerVector_eq_zero_iff]

open Classical in
/-- A triangle of the subdivision with the plane of its face. -/
theorem isPair_face {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t)
    {c : Finset (Finset (ι ⊕ Finset ι))}
    (hc : c = {{Sum.inl n}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inr s, Sum.inr t}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}}) :
    IsPair P (midCells P A) (midPos P C) c {n} := by
  have hcm : c ∈ midCells P A := ⟨n, s, t, hf, hc⟩
  have hcard : c.card = 3 := by
    have hst : s ≠ t := hf.2.2.2.1
    rcases hc with rfl | rfl | rfl <;> refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      intro e <;>
      first
        | simpa [hst] using congrArg Finset.card e
        | simpa using Finset.ext_iff.1 e (Sum.inl n)
  refine ⟨⟨c, hcm, Subset.rfl⟩, by rw [hcard, Finset.card_singleton],
    Finset.singleton_nonempty n, by simp, fun v hv i hi => ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hi
    obtain ⟨hn, hs, ht, hst, hns, hnt, -⟩ := hf
    obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) i hst
    have hC := h.centre_eq_zero i hn
    have hs0 := hs.lorentz_cornerVector_eq_zero_iff.2 hns
    have ht0 := ht.lorentz_cornerVector_eq_zero_iff.2 hnt
    rcases hc with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl | rfl <;>
      simp [e1, e2, e3, e4, e5, midVector, hC, hs0, ht0]
  · by_contra! hge
    have hnull : ∀ v ∈ c, lorentz (midPos P C v) (midPos P C v) = 0 := fun v hv =>
      le_antisymm (h.lorentz_midPos_self_nonpos hcm hv) (hge v hv)
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 (by omega : 1 < c.card)
    exact hvw (h.eq_of_lorentz_midPos_self hcm hv hw (hnull v hv) (hnull w hw))

open Classical in
/-- The half of a side at a corner with the two planes of the side. -/
theorem isPair_side {n m : ι} {s t : Finset ι} (hf : IsFlag P A n s t) (hms : m ∈ s) (hmt : m ∈ t)
    (hnm : IsOrth P n m) :
    IsPair P (midCells P A) (midPos P C) {{Sum.inr s, Sum.inr t}, {Sum.inr s}} {m, n} := by
  have hst : s ≠ t := hf.2.2.2.1
  have hne : ({Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inr s} := fun e => by
    simpa [hst] using congrArg Finset.card e
  refine ⟨⟨_, ⟨n, s, t, hf, .inr (.inr rfl)⟩, Finset.subset_insert _ _⟩, ?_,
    Finset.insert_nonempty _ _, fun i hi j hj hij => ?_, fun v hv i hi => ?_, ?_⟩
  · rw [Finset.card_pair hne, Finset.card_pair hnm.ne.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    exacts [absurd rfl hij, hnm.symm, hnm, absurd rfl hij]
  · obtain ⟨-, -, -, hr, hs⟩ := h.lorentz_midPos_flag hf i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hv
    have hmem : i ∈ s ∧ i ∈ t := by
      rcases hi with rfl | rfl
      exacts [⟨hms, hmt⟩, ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1⟩]
    rcases hv with rfl | rfl
    exacts [hr.2 hmem, hs.2 hmem.1]
  · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
    rw [(midPos_flag (P := P) (C := C) n hst).2.2.2.1]
    exact lorentz_midVector_self_neg hf.2.1.lorentz_cornerVector_self_nonpos
      hf.2.2.1.lorentz_cornerVector_self_nonpos (h.lorentz_flag_neg hf).2.2

open Classical in
/-- A finite corner with its three planes. -/
theorem isPair_corner {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) (hfin : IsFinite P s) :
    IsPair P (midCells P A) (midPos P C) {{Sum.inr s}} s := by
  refine ⟨⟨_, ⟨n, s, t, hf, .inr (.inr rfl)⟩, by simp⟩, ?_, ⟨n, hf.2.2.2.2.1⟩, hfin,
    fun v hv i hi => ?_, ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · rw [Finset.card_singleton, hf.2.1.card_eq_three hfin]
  · obtain rfl := Finset.mem_singleton.1 hv
    exact (h.lorentz_midPos_flag hf i).2.2.2.2.2 hi
  · rw [(midPos_flag (P := P) (C := C) n hf.2.2.2.1).2.2.2.2, hf.2.1.lorentz_cornerVector_self,
      if_pos hfin]
    norm_num

end IsFrame

namespace IsMatchedFrames

variable (h : IsMatchedFrames P P' A C C')
include h

/-- The same vertices are ideal. -/
theorem lorentz_midPos_eq_zero_iff {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) :
    lorentz (midPos P C v) (midPos P C v) = 0 ↔ lorentz (midPos P' C' v) (midPos P' C' v) = 0 := by
  classical
  obtain ⟨n, s, t, hf, hv'⟩ := exists_flag_of_vertex hc hv
  have hf' := h.isFlag_iff.1 hf
  have hc' : c ∈ midCells P' A := h.cells_eq.2 ▸ hc
  obtain ⟨e1, -, -, -, e5⟩ := midPos_flag (P := P) (C := C) n hf.2.2.2.1
  obtain ⟨e1', -, -, -, e5'⟩ := midPos_flag (P := P') (C := C') n hf.2.2.2.1
  have hne : (∀ x, v ≠ {x}) → ¬ lorentz (midPos P C v) (midPos P C v) = 0 ∧
      ¬ lorentz (midPos P' C' v) (midPos P' C' v) = 0 := fun hv1 =>
    ⟨fun e => (((h.left.midPos_spec hc hv).2.2 e).elim fun x hx => hv1 x hx),
      fun e => (((h.right.midPos_spec hc' hv).2.2 e).elim fun x hx => hv1 x hx)⟩
  have hcard : ∀ {x : ι ⊕ Finset ι} {w : Finset (ι ⊕ Finset ι)}, w = {x} → w.card = 1 :=
    fun e => e ▸ Finset.card_singleton _
  rcases hv' with rfl | rfl | rfl | rfl | rfl
  · rw [e1, e1']
    exact h.centre_null_iff n hf.1
  · exact iff_of_false (hne fun x e => by simpa [hf.2.2.2.1] using hcard e).1
      (hne fun x e => by simpa [hf.2.2.2.1] using hcard e).2
  · exact iff_of_false (hne fun x e => by simpa using hcard e).1
      (hne fun x e => by simpa using hcard e).2
  · exact iff_of_false (hne fun x e => by simpa [hf.2.2.2.1] using hcard e).1
      (hne fun x e => by simpa [hf.2.2.2.1] using hcard e).2
  · rw [e5, e5', hf.2.1.lorentz_cornerVector_self_eq_zero_iff,
      hf'.2.1.lorentz_cornerVector_self_eq_zero_iff, h.isFinite_iff]

/-- **The triangles of two matched surfaces are comparable.** -/
theorem exists_comparable_midCell
    (hm : IsMatched P P' A (midCells P A) (midPos P C) (midPos P' C'))
    {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A) :
    ∃ L, Comparable L (cellForm (midPos P C)) (cellForm (midPos P' C')) (coords {c}) := by
  classical
  have hc' : c ∈ midCells P' A := h.cells_eq.2 ▸ hc
  obtain ⟨n, s, t, hf, he⟩ := id hc
  refine exists_comparable_cell hm hc (h.left.isPosed_midCells.future c hc)
    (h.right.isPosed_midCells.future c hc') (fun v hv => h.lorentz_midPos_eq_zero_iff hc hv)
    (fun v hv hv0 w hw hwv => ?_) (h.left.isPair_face hf he).timelike
  exact ⟨fun hw0 => hwv (h.left.eq_of_lorentz_midPos_self hc hw hv hw0 hv0),
    h.left.lorentz_midPos_eq_neg_one hc hv hw hwv.symm hv0,
    h.right.lorentz_midPos_eq_neg_one hc' hv hw hwv.symm
      ((h.lorentz_midPos_eq_zero_iff hc hv).1 hv0)⟩

open Classical in
/-- The halves of the sides are reversed if the triangles are. -/
theorem isReversedPair_side {n m : ι} {s t : Finset ι} (hf : IsFlag P A n s t) (hms : m ∈ s)
    (hmt : m ∈ t) (hnm : IsOrth P n m)
    (hrev : IsReversedPair P P' (midPos P C) (midPos P' C')
      {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}} {n}) :
    IsReversedPair P P' (midPos P C) (midPos P' C')
      {{Sum.inr s, Sum.inr t}, {Sum.inr s}} {m, n} := by
  have hf' := h.isFlag_iff.1 hf
  have key : ∀ {Q : RightAngledWalls ι} {D : ι → Fin 4 → ℝ}, IsFrame Q A D → IsFlag Q A n s t →
      ∀ w ∈ ({{Sum.inr s, Sum.inr t}, {Sum.inr s}} : Finset (Finset (ι ⊕ Finset ι))),
        lorentz (Q.wall m).normalVector (midPos Q D w) = 0 := fun {Q D} hQ hg w hw => by
    obtain ⟨-, -, -, hr, hs⟩ := hQ.lorentz_midPos_flag hg m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hr.2 ⟨hms, hmt⟩, hs.2 hms]
  exact hrev.exchange ((h.left.lorentz_midPos_flag hf m).2.2.1 hnm)
    ((h.right.lorentz_midPos_flag hf' m).2.2.1 ((h.orth_iff n m).1 hnm))
    (key h.left hf) (key h.right hf') (fun i hi => (Finset.mem_singleton.1 hi) ▸ hnm.symm)
    fun i hi => (Finset.mem_singleton.1 hi) ▸ ((h.orth_iff n m).1 hnm).symm

open Classical in
/-- The finite corners are reversed if the halves of the sides are. -/
theorem isReversedPair_corner {n m : ι} {s t : Finset ι} (hf : IsFlag P A n s t) (hms : m ∈ s)
    (hmt : m ∈ t) (hnm : IsOrth P n m) (hfin : IsFinite P s)
    (hrev : IsReversedPair P P' (midPos P C) (midPos P' C')
      {{Sum.inr s, Sum.inr t}, {Sum.inr s}} {m, n}) :
    IsReversedPair P P' (midPos P C) (midPos P' C') {{Sum.inr s}} s := by
  have hf' := h.isFlag_iff.1 hf
  have hns : n ∈ s := hf.2.2.2.2.1
  have hsub : ({m, n} : Finset ι) ⊆ s := by simp [Finset.insert_subset_iff, hms, hns]
  obtain ⟨b, hbs, hb⟩ : ∃ b ∈ s, b ∉ ({m, n} : Finset ι) :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [Finset.card_pair hnm.ne.symm, hf.2.1.card_eq_three hfin]; norm_num)
  have hs : insert b {m, n} = s := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hbs hsub) (by
      rw [Finset.card_insert_of_notMem hb, Finset.card_pair hnm.ne.symm,
        hf.2.1.card_eq_three hfin])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have hbn : IsOrth P b n := hfin b hbs n hns hb.2
  have hbm : IsOrth P b m := hfin b hbs m hms hb.1
  have hbt : b ∉ t := fun hbt => hb.1 (hf.eq_side hbs hbt hbn.symm hms hmt hnm)
  have hpos : ∀ {Q : RightAngledWalls ι} {D : ι → Fin 4 → ℝ}, IsFrame Q A D → IsFlag Q A n s t →
      0 < lorentz (Q.wall b).normalVector (midPos Q D {Sum.inr s, Sum.inr t}) ∧
      ∀ w ∈ ({{Sum.inr s}} : Finset (Finset (ι ⊕ Finset ι))),
        lorentz (Q.wall b).normalVector (midPos Q D w) = 0 := fun {Q D} hQ hg => by
    obtain ⟨-, -, -, hr, hs'⟩ := hQ.lorentz_midPos_flag hg b
    have hmem : ({Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ∈
        ({{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}} :
          Finset (Finset (ι ⊕ Finset ι))) := by simp
    refine ⟨(hQ.isPosed_midCells.nonneg _ ⟨n, s, t, hg, .inr (.inr rfl)⟩ _ hmem b).lt_of_ne'
      fun e => hbt (hr.1 e).2, fun w hw => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hw
    exact hs'.2 hbs
  have horth : ∀ i ∈ ({m, n} : Finset ι), IsOrth P b i := fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    exacts [hbm, hbn]
  have e : IsReversedPair P P' (midPos P C) (midPos P' C') {{Sum.inr s}} (insert b {m, n}) :=
    hrev.exchange (hpos h.left hf).1 (hpos h.right hf').1 (hpos h.left hf).2 (hpos h.right hf').2
      horth fun i hi => (h.orth_iff b i).1 (horth i hi)
  rwa [hs] at e

open Classical in
/-- **The faces with their planes.** A foot, with planes of `A` through it, lies in a face of a
triangle with planes filling up four dimensions, containing these, and reversed if the triangles
with the planes of their faces are. -/
theorem exists_isPair_midCells
    (hrev : ∀ n s t, IsFlag P A n s t → ∀ c : Finset (Finset (ι ⊕ Finset ι)),
      (c = {{Sum.inl n}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s}} ∨
        c = {{Sum.inl n, Sum.inr s}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inr s, Sum.inr t}} ∨
        c = {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}}) →
      IsReversedPair P P' (midPos P C) (midPos P' C') c {n})
    {k : Finset (ι ⊕ Finset ι) →₀ ℝ} (hk : k ∈ coords (midCells P A))
    (hY : point (midPos P C) k ∈ feetDomain P A) (N : Finset ι) (_ : ↑N ⊆ A)
    (hN : ∀ i ∈ N, lorentz (P.wall i).normalVector (point (midPos P C) k) = 0)
    (hNY : N.Nonempty → lorentz (point (midPos P C) k) (point (midPos P C) k) < 0) :
    ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧ IsPair P (midCells P A) (midPos P C) s T ∧
      IsPair P' (midCells P A) (midPos P' C') s T ∧
      IsReversedPair P P' (midPos P C) (midPos P' C') s T := by
  obtain ⟨hk0, c, hc, hkc⟩ := hk
  obtain ⟨n, s, t, hf, he⟩ := id hc
  obtain ⟨hn, hs, ht, hst, hns, hnt, m, hms, hmt, hnm⟩ := id hf
  have hf' := h.isFlag_iff.1 hf
  have hcells := h.cells_eq.2
  by_cases hNn : N ⊆ {n}
  · exact ⟨c, {n}, hkc, hNn, h.left.isPair_face hf he,
      hcells.symm ▸ h.right.isPair_face hf' he, hrev n s t hf c he⟩
  obtain ⟨i, hiN, hin⟩ := Finset.not_subset.1 hNn
  rw [Finset.mem_singleton] at hin
  have hYneg := hNY ⟨i, hiN⟩
  set Y := point (midPos P C) k with hYdef
  have hYsum : ∀ j, lorentz (P.wall j).normalVector Y =
      ∑ v ∈ k.support, k v * lorentz (P.wall j).normalVector (midPos P C v) := fun j => by
    simp [hYdef, point, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  have hzero : ∀ j, lorentz (P.wall j).normalVector Y = 0 →
      ∀ v ∈ k.support, lorentz (P.wall j).normalVector (midPos P C v) = 0 := fun j e v hv => by
    rw [hYsum, Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
      mul_nonneg (hk0 w) (h.left.isPosed_midCells.nonneg c hc w (hkc hw) j)] at e
    exact (mul_eq_zero.1 (e v hv)).resolve_left (Finsupp.mem_support_iff.1 hv)
  have hnY : lorentz (P.wall n).normalVector Y = 0 := by
    rw [hYsum]
    exact Finset.sum_eq_zero fun v hv => by
      rw [(h.left.isPair_face hf he).zero v (hkc hv) n (Finset.mem_singleton_self n), mul_zero]
  have horth : ∀ j ∈ N, j ≠ n → IsOrth P n j := fun j hj hjn =>
    inner_eq_zero_of_feet hYneg hY.1 (Ne.symm hjn) hnY (hN j hj)
  have hsupp : ∀ v ∈ k.support, v = {Sum.inr s, Sum.inr t} ∨ v = {Sum.inr s} := fun v hv => by
    have hz := hzero i (hN i hiN) v hv
    have ho := horth i hiN hin
    obtain ⟨hA, hB, hQ, -, -⟩ := h.left.lorentz_midPos_flag hf i
    have hv' := hkc hv
    rcases he with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv' <;>
      rcases hv' with rfl | rfl | rfl <;>
      first
        | exact .inl rfl
        | exact .inr rfl
        | exact absurd ho (hA hz)
        | exact absurd ho (hB hz)
        | exact absurd hz (hQ ho).ne'
  have hside := h.isReversedPair_side hf hms hmt hnm (hrev n s t hf _ (.inr (.inr rfl)))
  by_cases hr : ({Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ∈ k.support
  · refine ⟨{{Sum.inr s, Sum.inr t}, {Sum.inr s}}, {m, n}, fun v hv => ?_, fun j hj => ?_,
      h.left.isPair_side hf hms hmt hnm,
      hcells.symm ▸ h.right.isPair_side hf' hms hmt ((h.orth_iff n m).1 hnm), hside⟩
    · simpa using hsupp v hv
    · rcases eq_or_ne j n with rfl | hjn
      · simp
      · obtain ⟨hjs, hjt⟩ := (h.left.lorentz_midPos_flag hf j).2.2.2.1.1 (hzero j (hN j hj) _ hr)
        simp [hf.eq_side hjs hjt (horth j hj hjn) hms hmt hnm]
  · have hall : ∀ v ∈ k.support, v = {Sum.inr s} := fun v hv =>
      (hsupp v hv).resolve_left fun e => hr (e ▸ hv)
    obtain ⟨v, hv⟩ : k.support.Nonempty := Finsupp.support_nonempty_iff.2 fun e => by
      simp [hYdef, e] at hYneg
    obtain rfl := hall v hv
    have hYs : Y = k {Sum.inr s} • cornerVector P s := by
      rw [hYdef, point, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_eq_single_of_mem _ hv fun w hw hws => absurd (hall w hw) hws,
        (midPos_flag (P := P) (C := C) n hst).2.2.2.2]
    have hfin : IsFinite P s := by
      by_contra hnf
      simp [hYs, hs.lorentz_cornerVector_self_eq_zero_iff.2 hnf] at hYneg
    refine ⟨{{Sum.inr s}}, s, fun v hv => by simpa using hall v hv, fun j hj => ?_,
      h.left.isPair_corner hf hfin, hcells.symm ▸ h.right.isPair_corner hf' ((h.isFinite_iff s).1 hfin),
      h.isReversedPair_corner hf hms hmt hnm hfin hside⟩
    exact (h.left.lorentz_midPos_flag hf j).2.2.2.2.1 (hzero j (hN j hj) _ hv)

end IsMatchedFrames

end Kleinian.Gluing.Pairing
