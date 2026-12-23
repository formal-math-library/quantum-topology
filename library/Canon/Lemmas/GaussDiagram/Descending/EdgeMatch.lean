/-
Making two plane curves of descending diagrams agree along one more edge of the prohibited tree.
-/
import Canon.Lemmas.GaussDiagram.Descending.Plane
import Canon.Lemmas.Analysis.ArcPush

/-!
# Matching one edge of the prohibited tree

Suppose that two curves agree near the part of the prohibited set built from the first chords.
The next edge runs from a point of that part to the next double point.  Each of the two curves is
moved by an ambient isotopy that shrinks this edge into the common part and fixes the rest; the
shrinking is the same reparametrisation for both, so afterwards the first shrinking followed by
the inverse of the second one makes the curves agree along the edge.

## Main results

* `Descending.ChordTimes.thick`: a neighbourhood of the built parameters.
* `Descending.exists_edgeMatch`: the matching.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Descending

namespace ChordTimes

variable {k : ℕ} (τ : ChordTimes k)

/-- The parameters within `ρ` of those built from the first `j` chords. -/
def thick (M ρ : ℝ) (j : ℕ) : Set ℝ :=
  {t | t ≤ -M + ρ ∨ ∃ i : Fin k, (i : ℕ) < j ∧
    (t ∈ Icc (τ.prev M i - ρ) (τ.L i + ρ) ∨ t ∈ Icc (τ.R i - ρ) (τ.R i + ρ))}

/-- The thickened prohibited set is closed. -/
theorem isClosed_thick (M ρ : ℝ) (j : ℕ) : IsClosed (τ.thick M ρ j) := by
  have h : τ.thick M ρ j = Iic (-M + ρ) ∪ ⋃ i ∈ {i : Fin k | (i : ℕ) < j},
      (Icc (τ.prev M i - ρ) (τ.L i + ρ) ∪ Icc (τ.R i - ρ) (τ.R i + ρ)) := by
    ext t
    simp [thick]
  rw [h]
  exact isClosed_Iic.union
    ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_Icc.union isClosed_Icc)

/-- A smaller radius gives a smaller thickened prohibited set. -/
theorem thick_mono {M ρ ρ' : ℝ} (h : ρ' ≤ ρ) (j : ℕ) : τ.thick M ρ' j ⊆ τ.thick M ρ j := by
  rintro t (ht | ⟨i, hi, ht | ht⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨i, hi, Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · exact Or.inr ⟨i, hi, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

variable {τ}

/-- The point where the edge before a left end starts is deep in the parameters built so far. -/
theorem mem_thick_of_near_prev {M ρ : ℝ} (hM : τ.Within M) (i : Fin k) {t : ℝ}
    (h₁ : τ.prev M i - ρ ≤ t) (h₂ : t ≤ τ.prev M i + ρ) : t ∈ τ.thick M ρ i := by
  rcases τ.prev_eq_or_exists_lt M i with h | ⟨j, hj, h | h⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨j, hj, Or.inl ⟨by linarith [τ.prev_lt hM j], by linarith⟩⟩
  · exact Or.inr ⟨j, hj, Or.inr ⟨by linarith, by linarith⟩⟩

/-- A thickened built parameter is far from the next edge and from the next right end. -/
theorem thick_bounds {M δ ρ : ℝ} (hgap : τ.IsGap M δ) (hM : τ.Within M)
    (hρδ : 2 * ρ < δ) {i : Fin k} {t : ℝ} (ht : t ∈ τ.thick M ρ i) :
    (t ≤ τ.prev M i + ρ ∨ τ.L i + δ - ρ ≤ t) ∧ t ≠ τ.R i := by
  have hRend : τ.R i ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inr rfl⟩
  rcases ht with ht | ⟨j, hj, ht | ht⟩
  · refine ⟨Or.inl (by linarith [τ.neg_le_prev M i]), fun he => ?_⟩
    linarith [(hgap.mem_bounds hM hRend).1, hgap.1]
  · have hji : τ.L j ≤ τ.prev M i := τ.le_prev (τ.mem_ends.2 ⟨j, Or.inl rfl⟩) (τ.mono hj)
    refine ⟨Or.inl (by linarith [ht.2]), fun he => ?_⟩
    linarith [ht.2, hgap.prev_add_le hM i, τ.lt i, hgap.1]
  · have hjend : τ.R j ∈ τ.ends := τ.mem_ends.2 ⟨j, Or.inr rfl⟩
    refine ⟨?_, fun he => ?_⟩
    · rcases hgap.dist_prev (i := i) hjend (τ.R_ne_L j i) with h | h
      · exact Or.inl (by linarith [ht.2])
      · exact Or.inr (by linarith [ht.1])
    · rcases lt_or_gt_of_ne (τ.R_injective.ne (Fin.ne_of_lt hj)) with h | h
      · linarith [ht.2, hgap.add_le hjend hRend h]
      · linarith [ht.1, hgap.add_le hRend hjend h]

/-- The thickened set of the first `i + 1` chords adds the two intervals of chord `i` to that of the
first `i`. -/
theorem thick_succ (M ρ : ℝ) (i : Fin k) :
    τ.thick M ρ (i + 1) = τ.thick M ρ i ∪
      (Icc (τ.prev M i - ρ) (τ.L i + ρ) ∪ Icc (τ.R i - ρ) (τ.R i + ρ)) := by
  ext t
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact Or.inl (Or.inr ⟨j, hj, h⟩)
      · obtain rfl := Fin.ext hj
        exact Or.inr h
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self _, h⟩

end ChordTimes

variable {k : ℕ} {τ : ChordTimes k} {ε : Fin k → ℝ} {M δ η ρ : ℝ} {p q : ℝ → ℝ × ℝ}

/-- A margin smaller than half the gap between chord ends keeps the prohibited interval before a
left end free of the other chord ends. -/
theorem not_mem_ends_of_mem_edge (hgap : τ.IsGap M δ) {i : Fin k} {t : ℝ}
    (h₁ : τ.prev M i < t) (h₂ : t < τ.L i + δ) (hne : t ≠ τ.L i) : t ∉ τ.ends := fun ht => by
  rcases hgap.dist_prev ht hne with h | h <;> linarith

/-- The edge before a left end, continued a little, is embedded. -/
theorem injOn_edge (hp : IsDescPlane τ ε M η p) (hgap : τ.IsGap M δ) {i : Fin k} {B : ℝ}
    (hBη : B ≤ τ.L i + η) (hBδ : B < τ.L i + δ) : InjOn p (Icc (τ.prev M i) B) := by
  intro t ht s hs he
  have hmem : t ∈ τ.prohibited M η := Or.inr (Or.inr ⟨i, Or.inl
    ⟨by linarith [ht.1, hp.pos], by linarith [ht.2]⟩⟩)
  refine ((hp.unique t hmem s he.symm).resolve_right ?_).symm
  rintro ⟨l, hl⟩
  obtain ⟨hLl, hRl⟩ : τ.L l ∈ Icc (τ.prev M i) B ∧ τ.R l ∈ Icc (τ.prev M i) B := by
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ ht, h2 ▸ hs⟩
    · exact ⟨h2 ▸ hs, h1 ▸ ht⟩
  have hRp : τ.R l ≤ τ.prev M i := by
    rcases hgap.dist_prev (i := i) (τ.mem_ends.2 ⟨l, Or.inr rfl⟩) (τ.R_ne_L l i) with h | h
    · exact h
    · linarith [hRl.2]
  linarith [τ.lt l, hLl.1]

/-- **Matching an edge.**  Two curves that agree near the parameters built from the first chords
are connected to two curves that agree, in addition, near the next edge. -/
theorem exists_edgeMatch (hp : IsDescPlane τ ε M η p) (hq : IsDescPlane τ ε M η q)
    (hgap : τ.IsGap M δ) (hρ : 0 < ρ) (hρδ : 2 * ρ < δ) (hρη : ρ ≤ η) (i : Fin k)
    (h : EqOn p q (τ.thick M ρ i)) :
    ∃ p', IsDescPlane τ ε M η p' ∧ Connected τ ε p p' ∧ EqOn p' q (τ.thick M (ρ / 8) i) ∧
      EqOn p' q (Icc (τ.prev M i - ρ / 8) (τ.L i + ρ / 8)) := by
  have hM := hp.within
  have hPL := hgap.prev_add_le hM i
  set P := τ.prev M i
  set Li := τ.L i
  obtain ⟨θ, -, hθd, hθfix, hθe, -, hθ⟩ := ArcPush.exists_shrink (E := ℝ × ℝ) (A := P)
    (B := Li + ρ / 2) (a := P + ρ / 4) (b := Li + ρ / 3) (m := P + ρ / 2) (e := Li + ρ / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  -- the parameters whose points are kept
  set N := τ.thick M (ρ / 8) i ∪ {t | M ≤ |t|} with hN
  have hNc : IsClosed N :=
    (τ.isClosed_thick M _ i).union (isClosed_le continuous_const continuous_abs)
  have hshrink : ∀ {f : ℝ → ℝ × ℝ}, IsDescPlane τ ε M η f →
      ∃ (C : Set (ℝ × ℝ)) (φ : ℝ → ℝ × ℝ → ℝ × ℝ), CompactFamily.IsIsotopy C φ ∧
        (∀ t ∈ N, f t ∉ C) ∧ ∀ t ∈ Icc P (Li + ρ / 2), φ 1 (f t) = f (θ t) := by
    intro f hf
    have hinj := injOn_edge hf hgap (i := i) (B := Li + ρ / 2) (by linarith) (by linarith)
    have hd : ∀ t ∈ Icc P (Li + ρ / 2), deriv f t ≠ 0 := fun t ht =>
      hf.deriv_ne_zero t (Or.inr (Or.inr ⟨i, Or.inl
        ⟨by linarith [ht.1, hf.pos], by linarith [ht.2]⟩⟩))
    have hclosed : IsClosed (f '' N) := by
      have hsplit : f '' N = f '' (N ∩ Icc (-M) M) ∪
          {x : ℝ × ℝ | M ≤ |x.1| ∧ x.2 = 0} := by
        apply Subset.antisymm
        · rintro _ ⟨t, ht, rfl⟩
          by_cases h' : t ∈ Icc (-M) M
          · exact Or.inl ⟨t, ⟨ht, h'⟩, rfl⟩
          · have hM' : M ≤ |t| := by
              by_contra hc
              exact h' (abs_le.1 (le_of_not_ge hc))
            exact Or.inr (by rw [hf.eq_axis t hM']; exact ⟨hM', rfl⟩)
        · rintro x (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
          · exact mem_image_of_mem f ht.1
          · exact ⟨x.1, Or.inr h1, by rw [hf.eq_axis _ h1]; exact Prod.ext rfl h2.symm⟩
      rw [hsplit]
      exact ((isCompact_Icc.inter_left hNc).image hf.contDiff.continuous).isClosed.union
        ((isClosed_le continuous_const (continuous_abs.comp continuous_fst)).inter
          (isClosed_eq continuous_snd continuous_const))
    have hdisj : f '' Icc (P + ρ / 4) (Li + ρ / 3) ⊆ (f '' N)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
      have hmem : t ∈ τ.prohibited M η :=
        Or.inr (Or.inr ⟨i, Or.inl ⟨by linarith [ht.1, hf.pos], by linarith [ht.2]⟩⟩)
      have huN : ∀ v ∈ N, (v ≤ P + ρ / 8 ∨ Li + δ - ρ / 8 ≤ v) ∧ v ≠ τ.R i := by
        rintro v (hv | hv)
        · exact τ.thick_bounds hgap hM (by linarith) hv
        · have hR := hgap.mem_bounds hM (τ.mem_ends.2 ⟨i, Or.inr rfl⟩)
          have hL := hgap.mem_bounds hM (τ.mem_ends.2 ⟨i, Or.inl rfl⟩)
          rcases le_abs.1 (show M ≤ |v| from hv) with hv | hv
          · exact ⟨Or.inr (by linarith), fun he => by linarith⟩
          · exact ⟨Or.inl (by linarith [τ.neg_le_prev M i]), fun he => by linarith⟩
      rcases hf.unique t hmem u he with rfl | ⟨l, hl⟩
      · rcases (huN _ hu).1 with h' | h' <;> linarith [ht.1, ht.2]
      · by_cases htl : t = Li
        · rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := τ.mono.injective (htl ▸ h1 : Li = τ.L l)
            exact (huN _ hu).2 h2
          · exact τ.R_ne_L l i (h1 ▸ htl)
        · refine not_mem_ends_of_mem_edge hgap (by linarith [ht.1]) (by linarith [ht.2]) htl ?_
          rcases hl with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact τ.mem_ends.2 ⟨l, Or.inl h1⟩
          · exact τ.mem_ends.2 ⟨l, Or.inr h1⟩
    obtain ⟨C, φ, hCU, hφ, hφc⟩ :=
      hθ f (f '' N)ᶜ hf.contDiff hinj hd hclosed.isOpen_compl hdisj
    exact ⟨C, φ, hφ, fun t ht hC => hCU hC ⟨t, ht, rfl⟩, hφc⟩
  obtain ⟨Cp, φ, hφ, hCp, hφp⟩ := hshrink hp
  obtain ⟨Cq, ψ, hψ, hCq, hψq⟩ := hshrink hq
  have hiso := hψ.inverse.comp hφ
  have haxis : ∀ t, M ≤ |t| → ((t, 0) : ℝ × ℝ) ∉ Cq ∪ Cp := fun t ht => by
    rintro (h' | h')
    · exact hCq t (Or.inr ht) (by rwa [hq.eq_axis t ht])
    · exact hCp t (Or.inr ht) (by rwa [hp.eq_axis t ht])
  obtain ⟨hp', hconn⟩ := connected_of_isIsotopy hp hiso haxis
  have hthick : ∀ t ∈ τ.thick M (ρ / 8) i, Function.invFun (ψ 1) (φ 1 (p t)) = q t := by
    intro t ht
    rw [hφ.eq_self 1 _ (hCp t (Or.inl ht)), h (τ.thick_mono (by linarith) i ht)]
    exact hψ.inverse.eq_self 1 _ (hCq t (Or.inl ht))
  refine ⟨_, hp', hconn, hthick, fun t ht => ?_⟩
  show Function.invFun (ψ 1) (φ 1 (p t)) = q t
  rcases le_or_gt t P with htP | htP
  · exact hthick t (τ.mem_thick_of_near_prev hM i ht.1 (by linarith))
  · have htI : t ∈ Icc P (Li + ρ / 2) := ⟨htP.le, by linarith [ht.2]⟩
    have hmono := (strictMono_of_deriv_pos hθd).monotone
    have hθt : θ t ∈ τ.thick M ρ i := by
      refine τ.mem_thick_of_near_prev hM i ?_ ?_
      · have h1 : θ P ≤ θ t := hmono htP.le
        rw [hθfix P fun h' => by linarith [h'.1]] at h1
        linarith
      · have h1 : θ t ≤ θ (Li + ρ / 4) := hmono (by linarith [ht.2])
        linarith
    rw [hφp t htI, h hθt, ← hψq t htI]
    exact Function.leftInverse_invFun (hψ.bijective 1).1 _

end Descending
