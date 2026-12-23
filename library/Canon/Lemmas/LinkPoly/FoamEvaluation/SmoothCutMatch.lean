/-
Cut diagrams that correspond, from smoothed crossings read on arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutCycles
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutMatch
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeSmoothing
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Cuts from smoothed crossings

Along a diagram smoothed at some crossings the segments follow each other turning there, and on
a segment that leaves such a crossing come the two pieces of the upright before its carrier.
When the arcs of another diagram are the rows of these, both can be cut so that the pieces
correspond.

* `GlFoam.DrawnDiagram.turnEdge`: the segment that follows along the smoothed diagram.
* `GlFoam.DrawnDiagram.CutMatch.ofConj`: corresponding cut diagrams from conjugate parts.
* `GlFoam.DrawnDiagram.SmoothMatch.exists_cutMatch`: the corresponding cut diagrams.
* `GlFoam.DrawnDiagram.CodeMatch.toSmoothMatch`: diagrams with one code.
-/

namespace GlFoam

open Function Set

namespace DrawnDiagram

variable (D : DrawnDiagram) (S : Set (Fin D.numCrossings))

/-- The segment that follows along the diagram smoothed at the crossings of `S`. -/
noncomputable def turnEdge : Equiv.Perm (Fin D.numEdges) :=
  D.succEdge.trans ((D.turnSide S).viaEmbedding ⟨D.strand, D.strand_injective⟩)

/-- Before a crossing the following segment is that of the side to which it turns. -/
theorem turnEdge_of_succ_strand {e : Fin D.numEdges} {y : Fin D.numCrossings × Bool}
    (h : D.succEdge e = D.strand y) : D.turnEdge S e = D.strand (D.turnSide S y) := by
  rw [turnEdge, Equiv.trans_apply, h]
  exact (D.turnSide S).viaEmbedding_apply ⟨D.strand, D.strand_injective⟩ y

/-- A following plain segment stays the following one. -/
theorem turnEdge_of_succ_plain {e : Fin D.numEdges} (h : D.IsPlain (D.succEdge e)) :
    D.turnEdge S e = D.succEdge e :=
  (D.turnSide S).viaEmbedding_apply_of_notMem ⟨D.strand, D.strand_injective⟩ _
    fun hh => D.not_isPlain_iff.2 hh h

/-- At a smoothed crossing the other side. -/
theorem turnSide_of_mem {x : Fin D.numCrossings × Bool} (h : x.1 ∈ S) :
    D.turnSide S x = (x.1, !x.2) :=
  if_pos h

/-- Elsewhere the same side. -/
theorem turnSide_of_notMem {x : Fin D.numCrossings × Bool} (h : x.1 ∉ S) :
    D.turnSide S x = x :=
  if_neg h

/-- The segment before one along the smoothed diagram. -/
theorem succEdge_turnEdge_symm (e : Fin D.numEdges) :
    (D.IsPlain e → D.succEdge ((D.turnEdge S).symm e) = e) ∧
      ∀ y, D.strand y = e →
        D.succEdge ((D.turnEdge S).symm e) = D.strand (D.turnSide S y) := by
  have he := (D.turnEdge S).apply_symm_apply e
  rcases D.isPlain_or_strand (D.succEdge ((D.turnEdge S).symm e)) with hp | ⟨z, hz⟩
  · rw [D.turnEdge_of_succ_plain S hp] at he
    exact ⟨fun _ => he, fun y hy => absurd (he ▸ hp) (hy ▸ D.not_isPlain_strand y)⟩
  · rw [D.turnEdge_of_succ_strand S hz.symm] at he
    refine ⟨fun hp => absurd (he ▸ hp) (D.not_isPlain_strand _), fun y hy => ?_⟩
    rw [← hz, ← D.strand_injective (he.trans hy.symm)]
    congr 1
    exact ((D.turnSide S).symm_apply_apply z).symm

/-- Segments of crossings return along their arcs and turn. -/
theorem turnEdge_returns (x : Fin D.numCrossings × Bool) :
    ∃ n, (D.turnEdge S)^[n + 1] (D.strand x) = D.strand (D.turnPerm S x) ∧
      ∀ j < n, (D.turnEdge S)^[j + 1] (D.strand x) ∉ range D.strand := by
  have hit : ∀ j ≤ D.arcLength x,
      (D.turnEdge S)^[j] (D.strand x) = D.succEdge^[j] (D.strand x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', ih (by omega),
        D.turnEdge_of_succ_plain S, iterate_succ_apply']
      rw [← iterate_succ_apply' D.succEdge]
      exact D.isPlain_iterate (by omega)
  refine ⟨D.arcLength x, ?_, fun j hj hh => ?_⟩
  · rw [iterate_succ_apply', hit _ le_rfl,
      D.turnEdge_of_succ_strand S (y := D.arcEnd x) ?_]
    · rfl
    · rw [← iterate_succ_apply' D.succEdge, D.strand_arcEnd]
  · rw [hit (j + 1) hj] at hh
    exact D.not_isPlain_iff.2 hh (D.isPlain_iterate hj)

/-- The cycles without crossings are the components without crossings. -/
theorem cyclesWithin_succEdge :
    cyclesWithin D.succEdge (range D.strand)ᶜ = D.plainComponents := by
  have hset : ∀ e, {z | D.succEdge.SameCycle e z} =
      {z | Relation.ReflTransGen D.Follows e z} := fun e => Set.ext fun z => by
    rw [mem_ofPred_eq, mem_ofPred_eq, D.reflTransGen_follows_iff]
    exact ⟨exists_iterate_of_sameCycle, fun ⟨n, hn⟩ => hn ▸ sameCycle_iterate _ e n⟩
  have hplain : ∀ z, z ∈ (range D.strand)ᶜ ↔ D.IsPlain z := fun z => by
    rw [mem_compl_iff, mem_range, ← D.not_isPlain_iff, not_not]
  ext O
  constructor
  · rintro ⟨e, rfl, he⟩
    exact ⟨e, hset e, fun z hz => (hplain z).1 (he hz)⟩
  · rintro ⟨e, rfl, he⟩
    exact ⟨e, (hset e).symm, fun z hz => (hplain z).2 (he z hz)⟩

/-- Smoothing leaves the cycles without crossings. -/
theorem cyclesWithin_turnEdge :
    cyclesWithin (D.turnEdge S) (range D.strand)ᶜ = D.plainComponents := by
  rw [← D.cyclesWithin_succEdge]
  refine (cyclesWithin_congr (fun x hx => ?_) fun x hx => ?_).symm
  · exact D.turnEdge_of_succ_plain S (by_contra fun h => hx (D.not_isPlain_iff.1 h))
  · rcases D.isPlain_or_strand (D.succEdge x) with hp | ⟨z, hz⟩
    · exact (D.turnEdge_of_succ_plain S hp).symm
    · exact absurd ⟨_, (D.turnEdge_of_succ_strand S hz.symm).symm⟩ hx

open Classical in
/-- The number of pieces of uprights before the carrier of a segment along the smoothed
diagram. -/
noncomputable def turnParts (e : Fin D.numEdges) : ℕ :=
  if ∃ x : Fin D.numCrossings × Bool, x.1 ∈ S ∧ D.strand x = e then 2 else 0

variable {D S}

/-- A segment that leaves a smoothed crossing has two pieces before it. -/
theorem turnParts_of_mem {x : Fin D.numCrossings × Bool} (h : x.1 ∈ S) :
    D.turnParts S (D.strand x) = 2 := by
  classical
  exact if_pos ⟨x, h, rfl⟩

/-- Other segments of crossings have none. -/
theorem turnParts_of_notMem {x : Fin D.numCrossings × Bool} (h : x.1 ∉ S) :
    D.turnParts S (D.strand x) = 0 := by
  classical
  exact if_neg fun ⟨y, hy, he⟩ => h (D.strand_injective he ▸ hy)

/-- Plain segments have none. -/
theorem turnParts_of_isPlain {e : Fin D.numEdges} (h : D.IsPlain e) : D.turnParts S e = 0 := by
  classical
  exact if_neg fun ⟨y, _, he⟩ => D.not_isPlain_iff.2 ⟨y, he⟩ h

variable (D S) (cuts : Fin D.numEdges → ℕ)

/-- A part of a segment along the smoothed diagram. -/
abbrev TurnBit : Type :=
  Σ e, Fin (D.turnParts S e + cuts e + 1)

/-- A bit of a carrier among the parts. -/
noncomputable def turnCut (b : D.CutBit cuts) : D.TurnBit S cuts :=
  ⟨b.1, ⟨D.turnParts S b.1 + b.2, by omega⟩⟩

open Classical in
/-- The bit at a part: first the two pieces of the upright, then the carrier. -/
noncomputable def turnBit (z : D.TurnBit S cuts) : D.Bit cuts :=
  if h : ∃ x : Fin D.numCrossings × Bool, x.1 ∈ S ∧ D.strand x = z.1 ∧ (z.2 : ℕ) < 2 then
    .inl (h.choose.1,
      if (z.2 : ℕ) = 0 then (bif h.choose.2 then 1 else 0) else bif h.choose.2 then 3 else 2)
  else .inr ⟨z.1, ⟨z.2 - D.turnParts S z.1, by omega⟩⟩

variable {D S cuts}

/-- The bit of a piece of an upright. -/
theorem turnBit_upright {x : Fin D.numCrossings × Bool} (hx : x.1 ∈ S) {z : D.TurnBit S cuts}
    (h : z.1 = D.strand x) (hk : (z.2 : ℕ) < 2) :
    D.turnBit S cuts z = .inl (x.1,
      if (z.2 : ℕ) = 0 then (bif x.2 then 1 else 0) else bif x.2 then 3 else 2) := by
  classical
  have he : ∃ y : Fin D.numCrossings × Bool, y.1 ∈ S ∧ D.strand y = z.1 ∧ (z.2 : ℕ) < 2 :=
    ⟨x, hx, h.symm, hk⟩
  rw [turnBit, dif_pos he, D.strand_injective (he.choose_spec.2.1.trans h)]

/-- The bit of a part of a carrier. -/
theorem turnBit_turnCut (b : D.CutBit cuts) :
    D.turnBit S cuts (D.turnCut S cuts b) = .inr b := by
  classical
  rw [turnBit, dif_neg]
  · exact congrArg Sum.inr (cutBit_ext rfl (by simp [turnCut]))
  · rintro ⟨x, hx, he, hk⟩
    have h2 : D.turnParts S b.1 = 2 :=
      (congrArg (D.turnParts S) he).symm.trans (turnParts_of_mem hx)
    simp only [turnCut] at hk
    omega

/-- A part is a piece of an upright or a part of a carrier. -/
theorem turnBit_cases (z : D.TurnBit S cuts) :
    (∃ x : Fin D.numCrossings × Bool, x.1 ∈ S ∧ z.1 = D.strand x ∧ (z.2 : ℕ) < 2) ∨
      ∃ b, z = D.turnCut S cuts b := by
  classical
  by_cases h : ∃ x : Fin D.numCrossings × Bool, x.1 ∈ S ∧ z.1 = D.strand x ∧ (z.2 : ℕ) < 2
  · exact .inl h
  · refine .inr ⟨⟨z.1, ⟨z.2 - D.turnParts S z.1, by omega⟩⟩, sigmaFin_ext rfl ?_⟩
    simp only [turnCut]
    have : D.turnParts S z.1 ≤ z.2 := by
      by_cases hx : ∃ x : Fin D.numCrossings × Bool, x.1 ∈ S ∧ D.strand x = z.1
      · obtain ⟨x, hx, he⟩ := hx
        exact ((congrArg (D.turnParts S) he).symm.trans (turnParts_of_mem hx)).le.trans
          (not_lt.1 fun hk => h ⟨x, hx, he.symm, hk⟩)
      · exact ((if_neg hx : D.turnParts S z.1 = 0)).le.trans (Nat.zero_le _)
    omega

/-- Different parts have different bits. -/
theorem turnBit_injective : Injective (D.turnBit S cuts) := by
  intro z w h
  rcases turnBit_cases z with ⟨x, hx, hz, hk⟩ | ⟨b, rfl⟩ <;>
    rcases turnBit_cases w with ⟨y, hy, hw, hk'⟩ | ⟨b', rfl⟩
  · rw [turnBit_upright hx hz hk, turnBit_upright hy hw hk'] at h
    obtain ⟨hc, hi⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
    obtain ⟨c, l⟩ := x
    obtain ⟨c', l'⟩ := y
    obtain rfl : c = c' := hc
    have : l = l' ∧ (z.2 : ℕ) = w.2 := by
      cases l <;> cases l' <;> rcases Nat.lt_succ_iff.1 hk |>.eq_or_lt with e | e <;>
        rcases Nat.lt_succ_iff.1 hk' |>.eq_or_lt with e' | e' <;>
        simp_all
    exact sigmaFin_ext (hz.trans (this.1 ▸ hw.symm)) this.2
  · rw [turnBit_upright hx hz hk, turnBit_turnCut] at h
    simp at h
  · rw [turnBit_upright hy hw hk', turnBit_turnCut] at h
    simp at h
  · rw [turnBit_turnCut, turnBit_turnCut] at h
    rw [Sum.inr_injective h]

/-- A piece of an upright ends at an inner point of its ladder. -/
theorem tgtSpot_turnBit_upright {x : Fin D.numCrossings × Bool} (hx : x.1 ∈ S)
    {z : D.TurnBit S cuts} (h : z.1 = D.strand x) (hk : (z.2 : ℕ) < 2) :
    D.tgtSpot cuts (D.turnBit S cuts z) = .inl (x.1,
      if (z.2 : ℕ) = 0 then (bif x.2 then 1 else 0) else bif x.2 then 2 else 3) := by
  rw [turnBit_upright hx h hk]
  obtain ⟨c, l⟩ := x
  rcases Nat.lt_succ_iff.1 hk |>.eq_or_lt with e | e <;> cases l <;> simp_all [tgtSpot]

/-- Different parts end at different spots. -/
theorem tgtSpot_turnBit_injective :
    Injective fun z => D.tgtSpot cuts (D.turnBit S cuts z) := by
  intro z w h
  rcases turnBit_cases z with ⟨x, hx, hz, hk⟩ | ⟨b, rfl⟩ <;>
    rcases turnBit_cases w with ⟨y, hy, hw, hk'⟩ | ⟨b', rfl⟩
  · dsimp only at h
    rw [tgtSpot_turnBit_upright hx hz hk, tgtSpot_turnBit_upright hy hw hk'] at h
    obtain ⟨hc, hi⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
    obtain ⟨c, l⟩ := x
    obtain ⟨c', l'⟩ := y
    obtain rfl : c = c' := hc
    have : l = l' ∧ (z.2 : ℕ) = w.2 := by
      cases l <;> cases l' <;> rcases Nat.lt_succ_iff.1 hk |>.eq_or_lt with e | e <;>
        rcases Nat.lt_succ_iff.1 hk' |>.eq_or_lt with e' | e' <;>
        simp_all
    exact sigmaFin_ext (hz.trans (this.1 ▸ hw.symm)) this.2
  · dsimp only at h
    rw [tgtSpot_turnBit_upright hx hz hk, turnBit_turnCut] at h
    simp [tgtSpot] at h
  · dsimp only at h
    rw [tgtSpot_turnBit_upright hy hw hk', turnBit_turnCut] at h
    simp [tgtSpot] at h
  · dsimp only at h
    rw [turnBit_turnCut, turnBit_turnCut] at h
    exact congrArg _ (Sum.inr_injective h)

/-- At a crossing that is kept the first part is the first bit of the carrier. -/
theorem turnCut_startBit {x : Fin D.numCrossings × Bool} (hx : x.1 ∉ S) :
    D.turnCut S cuts (D.startBit cuts x) = ⟨D.strand x, 0⟩ :=
  sigmaFin_ext rfl (by simp [turnCut, startBit, turnParts_of_notMem hx])

/-- The last part before a segment is the last bit of the carrier before it along the diagram. -/
theorem turnPrev_zero {e e' : Fin D.numEdges}
    (h : D.succEdge ((D.turnEdge S).symm e) = e') :
    (cutPerm (D.turnEdge S) (fun b => D.turnParts S b + cuts b)).symm ⟨e, 0⟩ =
      D.turnCut S cuts (D.cutPrev cuts ⟨e', 0⟩) := by
  have hp : (D.turnEdge S).symm e = D.succEdge.symm e' := by rw [← h, Equiv.symm_apply_apply]
  rw [cutPerm_symm_zero, hp]
  refine sigmaFin_ext ?_ ?_ <;> simp [turnCut, cutPrev]

/-- **A part begins where the part before it ends**, but for the first bit after a crossing that
is kept. -/
theorem srcSpot_turnBit (z : D.TurnBit S cuts)
    (hz : ∀ x : Fin D.numCrossings × Bool, x.1 ∉ S → z ≠ ⟨D.strand x, 0⟩) :
    D.srcSpot cuts (D.turnBit S cuts z) = D.tgtSpot cuts (D.turnBit S cuts
      ((cutPerm (D.turnEdge S) (fun b => D.turnParts S b + cuts b)).symm z)) := by
  have hstep : ∀ (e : Fin D.numEdges) (k : ℕ) (h : k + 1 < D.turnParts S e + cuts e + 1),
      (cutPerm (D.turnEdge S) (fun b => D.turnParts S b + cuts b)).symm ⟨e, k + 1, h⟩ =
        ⟨e, k, by omega⟩ := fun e k h => by
    rw [Equiv.symm_apply_eq]
    exact (cutPerm_apply_of_lt (D.turnEdge S) (fun b => D.turnParts S b + cuts b)
      (x := ⟨e, k, by omega⟩) (show k < D.turnParts S e + cuts e by omega)).symm
  rcases turnBit_cases z with ⟨⟨c, l⟩, hc, he, hk⟩ | ⟨b, rfl⟩
  · obtain ⟨e, k, hk'⟩ := z
    obtain rfl : e = D.strand (c, l) := he
    rcases k with - | k
    · rw [turnBit_upright hc rfl hk,
        show (⟨D.strand (c, l), 0, hk'⟩ : D.TurnBit S cuts) = ⟨D.strand (c, l), 0⟩ from rfl,
        turnPrev_zero ((D.succEdge_turnEdge_symm S _).2 _ rfl), turnBit_turnCut]
      rw [D.turnSide_of_mem S hc]
      cases l <;> simp [srcSpot, tgtSpot, startBit] <;> rfl
    · obtain rfl : k = 0 := by simp only at hk; omega
      rw [hstep, turnBit_upright hc rfl hk, tgtSpot_turnBit_upright hc rfl (by simp)]
      cases l <;> simp [srcSpot]
  · rw [turnBit_turnCut]
    obtain ⟨e, i, hi⟩ := b
    by_cases hs : ∃ x, D.startBit cuts x = (⟨e, i, hi⟩ : D.CutBit cuts)
    · obtain ⟨⟨c, l⟩, hx⟩ := hs
      rw [← hx] at hz ⊢
      have hc : c ∈ S := by_contra fun hc => hz (c, l) hc (turnCut_startBit hc)
      have hw : (cutPerm (D.turnEdge S) (fun b => D.turnParts S b + cuts b)).symm
          (D.turnCut S cuts (D.startBit cuts (c, l))) =
            ⟨D.strand (c, l), 1, by rw [turnParts_of_mem (x := (c, l)) hc]; omega⟩ := by
        have h2 := turnParts_of_mem (x := (c, l)) hc
        refine Eq.trans ?_ (hstep (D.strand (c, l)) 1 (by rw [h2]; omega))
        exact congrArg _ (sigmaFin_ext rfl (by simp [turnCut, startBit, h2]))
      rw [hw, D.srcSpot_startBit, tgtSpot_turnBit_upright hc rfl (by simp)]
      cases l <;> simp
    · rw [D.srcSpot_of_not_start cuts hs]
      rcases i with - | i
      · have hp : D.IsPlain e := (D.isPlain_or_strand e).resolve_right fun ⟨x, hx⟩ =>
          hs ⟨x, cutBit_ext hx rfl⟩
        have h0 : D.turnCut S cuts ⟨e, 0, hi⟩ = ⟨e, 0⟩ :=
          sigmaFin_ext rfl (by simp [turnCut, turnParts_of_isPlain hp])
        rw [h0, turnPrev_zero ((D.succEdge_turnEdge_symm S _).1 hp), turnBit_turnCut]
        rfl
      · rw [show D.turnCut S cuts ⟨e, i + 1, hi⟩ =
          ⟨e, D.turnParts S e + i + 1, by omega⟩ from sigmaFin_ext rfl rfl, hstep,
          show (⟨e, D.turnParts S e + i, by omega⟩ : D.TurnBit S cuts) =
            D.turnCut S cuts ⟨e, i, by omega⟩ from rfl, turnBit_turnCut]
        exact congrArg Sum.inr (cutBit_ext (by simp [cutPrev]) (by simp [cutPrev]))

/-- The bit before one along the diagram is the part before it. -/
theorem cutPerm_symm_eq_cutPrev (b : D.CutBit cuts) :
    (cutPerm D.succEdge cuts).symm b = D.cutPrev cuts b :=
  rfl

variable {D' : DrawnDiagram} {S : Set (Fin D'.numCrossings)}

section Conj

variable {cuts : Fin D.numEdges → ℕ} {cuts' : Fin D'.numEdges → ℕ}
  (crossing : Fin D.numCrossings ≃ {c // c ∉ S}) (f : D.CutBit cuts ≃ D'.TurnBit S cuts')

/-- The bit for a bit, along a bijection of the parts of the carriers with the parts along the
smoothed diagram. -/
noncomputable def conjBit : D.Bit cuts → D'.Bit cuts' :=
  Sum.elim (fun q => .inl ((crossing q.1).1, q.2)) fun b => D'.turnBit S cuts' (f b)

/-- The spot for a spot. -/
noncomputable def conjSpot : D.Spot cuts → D'.Spot cuts' :=
  Sum.elim (fun q => .inl ((crossing q.1).1, q.2))
    fun b => D'.tgtSpot cuts' (D'.turnBit S cuts' (f b))

/-- Spots correspond. -/
theorem conjSpot_bijective : Bijective (conjSpot crossing f) := by
  classical
  have hkept : ∀ (c : Fin D.numCrossings) (i : Fin 4) (z : D'.TurnBit S cuts'),
      D'.tgtSpot cuts' (D'.turnBit S cuts' z) ≠ .inl ((crossing c).1, i) := fun c i z hz => by
    rcases turnBit_cases z with ⟨y, hy, hz₁, hk⟩ | ⟨b, rfl⟩
    · rw [tgtSpot_turnBit_upright hy hz₁ hk] at hz
      have hy' : y.1 = (crossing c).1 := congrArg Prod.fst (Sum.inl_injective hz)
      exact (crossing c).2 (hy' ▸ hy)
    · simp [turnBit_turnCut, tgtSpot] at hz
  refine ⟨?_, fun t => ?_⟩
  · rintro (⟨c, i⟩ | b) (⟨c', i'⟩ | b') he
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Sum.inl_injective he)
      exact congrArg Sum.inl (Prod.ext (crossing.injective (Subtype.ext h₁)) h₂)
    · exact absurd he.symm (hkept c i (f b'))
    · exact absurd he (hkept c' i' (f b))
    · exact congrArg Sum.inr (f.injective (tgtSpot_turnBit_injective he))
  · rcases t with ⟨c, i⟩ | b
    · by_cases hc : c ∈ S
      · have hp := fun l => turnParts_of_mem (D := D') (x := (c, l)) hc
        obtain ⟨z, hz⟩ : ∃ z, D'.tgtSpot cuts' (D'.turnBit S cuts' z) = .inl (c, i) := by
          obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          · exact ⟨⟨D'.strand (c, false), 0⟩, by
              rw [tgtSpot_turnBit_upright (x := (c, false)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, true), 0⟩, by
              rw [tgtSpot_turnBit_upright (x := (c, true)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, true), 1, by rw [hp]; omega⟩, by
              rw [tgtSpot_turnBit_upright (x := (c, true)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, false), 1, by rw [hp]; omega⟩, by
              rw [tgtSpot_turnBit_upright (x := (c, false)) hc rfl (by simp)]; simp⟩
        obtain ⟨b, hb⟩ := f.surjective z
        exact ⟨.inr b,
          (congrArg (fun w => D'.tgtSpot cuts' (D'.turnBit S cuts' w)) hb).trans hz⟩
      · exact ⟨.inl (crossing.symm ⟨c, hc⟩, i), by simp [conjSpot]⟩
    · obtain ⟨b', hb⟩ := f.surjective (D'.turnCut S cuts' b)
      refine ⟨.inr b',
        (congrArg (fun w => D'.tgtSpot cuts' (D'.turnBit S cuts' w)) hb).trans ?_⟩
      simp [turnBit_turnCut, tgtSpot]

variable (hf : ∀ b, f (cutPerm D.succEdge cuts b) =
    cutPerm (D'.turnEdge S) (fun e => D'.turnParts S e + cuts' e) (f b))
  (hf' : ∀ x, f (D.startBit cuts x) = ⟨D'.strand ((crossing x.1).1, x.2), 0⟩)

include hf hf'

/-- The bits begin at corresponding spots. -/
theorem conjSpot_srcSpot (b : D.Bit cuts) :
    conjSpot crossing f (D.srcSpot cuts b) = D'.srcSpot cuts' (conjBit crossing f b) := by
  let up : Fin D.numCrossings × Bool → Fin D'.numCrossings × Bool :=
    fun x => ((crossing x.1).1, x.2)
  let s' := D'.strand ∘ up
  have hsymm : ∀ b, f ((cutPerm D.succEdge cuts).symm b) =
      (cutPerm (D'.turnEdge S) (fun e => D'.turnParts S e + cuts' e)).symm (f b) := fun b => by
    rw [Equiv.eq_symm_apply]
    exact (hf _).symm.trans (congrArg f ((cutPerm D.succEdge cuts).apply_symm_apply b))
  have hfirst : ∀ x, conjSpot crossing f (.inr (D.cutPrev cuts (D.startBit cuts x))) =
      .inr (D'.cutPrev cuts' (D'.startBit cuts' (up x))) := fun x => by
    have hx : (up x).1 ∉ S := (crossing x.1).2
    show D'.tgtSpot cuts' (D'.turnBit S cuts' (f _)) = _
    rw [← cutPerm_symm_eq_cutPrev, hsymm, show f (D.startBit cuts x) = ⟨s' x, 0⟩ from hf' x]
    dsimp only [s', Function.comp_apply]
    rw [turnPrev_zero ((D'.succEdge_turnEdge_symm S _).2 _ rfl), turnBit_turnCut]
    rw [D'.turnSide_of_notMem S hx]
    simp [tgtSpot, startBit]
  revert b
  rintro (⟨c, i⟩ | b)
  · fin_cases i
    · exact hfirst (c, true)
    · exact hfirst (c, false)
    all_goals rfl
  · show conjSpot crossing f _ = D'.srcSpot cuts' (D'.turnBit S cuts' (f b))
    by_cases hs : ∃ x, D.startBit cuts x = b
    · obtain ⟨x, rfl⟩ := hs
      have hx : (up x).1 ∉ S := (crossing x.1).2
      rw [show f (D.startBit cuts x) = ⟨s' x, 0⟩ from hf' x]
      rw [show (⟨s' x, 0⟩ : D'.TurnBit S cuts') = D'.turnCut S cuts' (D'.startBit cuts' (up x)) from
        (turnCut_startBit hx).symm, turnBit_turnCut, D.srcSpot_startBit, D'.srcSpot_startBit]
      rfl
    · rw [D.srcSpot_of_not_start cuts hs, srcSpot_turnBit (f b) fun y hy he => hs ?_,
        ← hsymm, cutPerm_symm_eq_cutPrev]
      · rfl
      · refine ⟨(crossing.symm ⟨y.1, hy⟩, y.2), f.injective ?_⟩
        refine ((hf' _).trans ?_).trans he.symm
        exact sigmaFin_ext (congrArg D'.strand (Prod.ext
          (congrArg Subtype.val (crossing.apply_symm_apply ⟨y.1, hy⟩)) rfl)) rfl

/-- **Cut diagrams from conjugate parts.**  If the parts of the carriers of the first diagram
follow each other as those along the smoothed second one do, the first parts after crossings
corresponding, then so do the cut diagrams. -/
noncomputable def CutMatch.ofConj : CutMatch D D' S where
  cuts := cuts
  cuts' := cuts'
  crossing := crossing
  bit := conjBit crossing f
  spot := Equiv.ofBijective _ (conjSpot_bijective crossing f)
  bit_injective := by
    rintro (⟨c, i⟩ | b) (⟨c', i'⟩ | b') he
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Sum.inl_injective he)
      exact congrArg Sum.inl (Prod.ext (crossing.injective (Subtype.ext h₁)) h₂)
    · rcases turnBit_cases (f b') with ⟨y, hy, hz, hk⟩ | ⟨d, hd⟩
      · simp only [conjBit, Sum.elim_inl, Sum.elim_inr, turnBit_upright hy hz hk] at he
        have hy' : (crossing c).1 = y.1 := congrArg Prod.fst (Sum.inl_injective he)
        exact absurd hy (hy' ▸ (crossing c).2)
      · simp [conjBit, hd, turnBit_turnCut] at he
    · rcases turnBit_cases (f b) with ⟨y, hy, hz, hk⟩ | ⟨d, hd⟩
      · simp only [conjBit, Sum.elim_inl, Sum.elim_inr, turnBit_upright hy hz hk] at he
        have hy' : y.1 = (crossing c').1 := congrArg Prod.fst (Sum.inl_injective he)
        exact absurd (hy' ▸ hy) (crossing c').2
      · simp [conjBit, hd, turnBit_turnCut] at he
    · exact congrArg Sum.inr (f.injective (turnBit_injective he))
  keeps_bit := by
    rintro (⟨c, i⟩ | b) c₀ i₀ he hc₀
    · have hc' : (crossing c).1 = c₀ := congrArg Prod.fst (Sum.inl_injective he)
      exact absurd hc₀ (hc' ▸ (crossing c).2)
    · rcases turnBit_cases (f b) with ⟨⟨y, l⟩, hy, hz, hk⟩ | ⟨d, hd⟩
      · simp only [conjBit, Sum.elim_inr, turnBit_upright hy hz hk] at he
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective he)
        cases l <;> split_ifs <;> simp
      · simp [conjBit, hd, turnBit_turnCut] at he
  exists_bit := by
    rintro (⟨c, i⟩ | b) hb
    · by_cases hc : c ∈ S
      · have hp := fun l => turnParts_of_mem (D := D') (x := (c, l)) hc
        obtain ⟨h4, h5⟩ := hb c i rfl hc
        obtain ⟨z, hz⟩ : ∃ z, D'.turnBit S cuts' z = .inl (c, i) := by
          obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          · exact ⟨⟨D'.strand (c, false), 0⟩, by
              rw [turnBit_upright (x := (c, false)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, true), 0⟩, by
              rw [turnBit_upright (x := (c, true)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, false), 1, by rw [hp]; omega⟩, by
              rw [turnBit_upright (x := (c, false)) hc rfl (by simp)]; simp⟩
          · exact ⟨⟨D'.strand (c, true), 1, by rw [hp]; omega⟩, by
              rw [turnBit_upright (x := (c, true)) hc rfl (by simp)]; simp⟩
        obtain ⟨d, hd⟩ := f.surjective z
        exact ⟨.inr d, (congrArg (D'.turnBit S cuts') hd).trans hz⟩
      · exact ⟨.inl (crossing.symm ⟨c, hc⟩, i), by simp [conjBit]⟩
    · obtain ⟨d, hd⟩ := f.surjective (D'.turnCut S cuts' b)
      exact ⟨.inr d, (congrArg (D'.turnBit S cuts') hd).trans (turnBit_turnCut b)⟩
  bit_inner _ _ := rfl
  spot_inner _ _ := rfl
  spot_src := conjSpot_srcSpot crossing f hf hf'
  spot_tgt := by
    rintro (⟨c, i⟩ | b)
    · fin_cases i <;> rfl
    · rfl

end Conj

/-- **Cut diagrams from smoothed crossings.**  Diagrams that match after smoothing can be cut so
that their pieces correspond, with the same correspondence of the crossings. -/
theorem SmoothMatch.exists_cutMatch (m : SmoothMatch D D' S) :
    ∃ M : CutMatch D D' S, M.crossing = m.crossing := by
  classical
  let up : Fin D.numCrossings × Bool → Fin D'.numCrossings × Bool :=
    fun x => ((m.crossing x.1).1, x.2)
  have hup : Injective up := fun x y h => Prod.ext
    (m.crossing.injective (Subtype.ext (congrArg Prod.fst h)))
    (congrArg Prod.snd h :)
  let s' := D'.strand ∘ up
  have hs' : Injective s' := D'.strand_injective.comp hup
  have hrange : range s' = D'.strand '' {y | y.1 ∉ S} := by
    rw [range_comp]
    congr 1
    refine Set.ext fun y => ⟨?_, fun hy => ⟨(m.crossing.symm ⟨y.1, hy⟩, y.2), by simp [up]⟩⟩
    rintro ⟨x, rfl⟩
    exact (m.crossing x.1).2
  have h : ∀ x, ∃ n, D.succEdge^[n + 1] (D.strand x) = D.strand (D.arcEnd x) ∧
      ∀ j < n, D.succEdge^[j + 1] (D.strand x) ∉ range D.strand := fun x =>
    ⟨D.arcLength x, (D.strand_arcEnd x).symm, fun j hj hh =>
      D.not_isPlain_iff.2 hh (D.isPlain_iterate hj)⟩
  have h' : ∀ x, ∃ n, (D'.turnEdge S)^[n + 1] (s' x) = s' (D.arcEnd x) ∧
      ∀ j < n, (D'.turnEdge S)^[j + 1] (s' x) ∉ range s' := fun x => by
    obtain ⟨n, hn, hin⟩ := m.arcEnd_map x
    obtain ⟨N, hN, hle, hN'⟩ := exists_iterate_returns (D'.turnEdge_returns S) (up x) (n + 1)
    refine ⟨N - 1, ?_, fun j hj hh => ?_⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact hN.trans (congrArg D'.strand hn)
    · rw [hrange] at hh
      obtain ⟨y, hy, he⟩ := hh
      obtain ⟨i, hi, hie, h0⟩ := hN' (j + 1) (by omega) ⟨y, he⟩
      obtain rfl := D'.strand_injective (he.trans hie)
      rcases i with - | i
      · exact Nat.succ_ne_zero j (h0 rfl)
      · exact hy (hin i (by omega))
  obtain ⟨g⟩ : Nonempty (cyclesWithin D.succEdge (range D.strand)ᶜ ≃
      cyclesWithin (D'.turnEdge S) (range s')ᶜ) := by
    obtain ⟨g⟩ := nonempty_cyclesWithin_image_equiv (D'.turnEdge_returns S) D'.strand_injective
      {y | y.1 ∉ S}
    refine ⟨(Equiv.setCongr D.cyclesWithin_succEdge).trans (m.loop.trans
      (((Equiv.sumCongr (Equiv.setCongr (D'.cyclesWithin_turnEdge S)).symm
        (Equiv.setCongr ?_)).trans g.symm).trans (Equiv.setCongr (by rw [hrange]))))⟩
    rw [show {y : Fin D'.numCrossings × Bool | y.1 ∉ S}ᶜ = {y | y.1 ∈ S} by ext; simp]
  obtain ⟨a, a', f, hf, hf'⟩ := exists_cutPerm_conj D.strand_injective hs' h h' g (fun _ => 0)
    (D'.turnParts S)
  set cuts : Fin D.numEdges → ℕ := fun e => 0 + a e
  exact ⟨CutMatch.ofConj (cuts := fun e => 0 + a e) (cuts' := a') m.crossing f hf hf', rfl⟩

/-- Diagrams with one code match with no crossing smoothed. -/
noncomputable def CodeMatch.toSmoothMatch (m : CodeMatch D D') :
    SmoothMatch D D' (∅ : Set (Fin D'.numCrossings)) where
  crossing := m.crossing.trans (Equiv.subtypeUnivEquiv fun c => Set.notMem_empty c).symm
  positive_iff c := m.positive_iff c
  arcEnd_map x := ⟨0, by
    rw [iterate_one]
    exact turnPerm_of_notMem (m.arcEnd_map x) (Set.notMem_empty _),
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  loop :=
    haveI : IsEmpty (cyclesWithin (D'.turnPerm (∅ : Set (Fin D'.numCrossings)))
        {x | x.1 ∈ (∅ : Set (Fin D'.numCrossings))}) :=
      Set.isEmpty_coe_sort.2 (cyclesWithin_eq_empty fun _ hy => (Set.notMem_empty _ hy).elim)
    m.loop.trans (Equiv.sumEmpty _ _).symm

end DrawnDiagram

end GlFoam
