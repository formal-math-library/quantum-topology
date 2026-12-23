/-
The framed tangle above two standing 1-handles that change places.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.ExchangeMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.LayeredCollar
import Canon.Lemmas.FurtherNotions.KirbySteps.MovedFeet
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing

/-!
# Exchange of two neighbouring handles

Two neighbouring standing 1-handles change places.  Below the framed tangle above them, the strands
on one handle then pass in front of those on the other one.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_exchange`
-/

open Set Function TangleB FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c s t m : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c} {ζ : ℝ}

/-- The number of lower ends of a placed framed tangle to the left of a standing handle. -/
theorem IsPlaced.length_left (hS : IsPlaced s t m k S) {A B : List (ℝ × Bool)}
    (hL : IsFloor S (A ++ B) ζ) {i : ℕ} (hi : i ≤ m) (hA : ∀ b ∈ A, b.1 < 2 * (s + i))
    (hB : ∀ b ∈ B, 2 * ((s : ℝ) + i) < b.1) : A.length = 2 * (s + ∑ j : Fin i, k j) := by
  obtain ⟨P, hPc, hPw, hP⟩ := exists_finset_lowerLegs s i k
  have hiff : ∀ x, x ∈ P ↔ (x, 0, 0) ∈ S.carrier ∧ x < 2 * (s + i) := fun x => by
    rw [hP, hS.bottom]
    constructor
    · intro hx
      refine ⟨⟨hx.1, hx.2.imp_right fun ⟨j, hj, h⟩ => ⟨j, hj.trans_le hi, h⟩⟩, ?_⟩
      exact (hPw x ((hP x).2 hx)).2
    · rintro ⟨⟨h1, h | ⟨j, hj, h⟩⟩, hx⟩
      · exact ⟨h1, Or.inl h⟩
      · refine ⟨h1, Or.inr ⟨j, ?_, h⟩⟩
        obtain ⟨-, -, b, hb⟩ := exists_of_mem_legs zero_le_one h
        have h2 : raise (-1 / 2) !₂[x, 0, 1] 0 = x := by simp [raise]
        rw [h2, abs_le] at hb
        have h3 : (0 : ℝ) ≤ b.toNat := Nat.cast_nonneg _
        push_cast at hb
        have h4 : (j : ℝ) < i := by linarith
        exact_mod_cast h4
  have hA' : (A.map Prod.fst).toFinset = P := by
    ext x
    rw [hiff, hL.mem_iff _ hL.pos.le]
    simp only [List.mem_toFinset, List.mem_map, List.mem_append, Prod.mk.injEq, and_true, le_rfl,
      true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, Or.inl hb, rfl⟩, hA b hb⟩
    · rintro ⟨⟨b, hb | hb, rfl⟩, hx⟩
      · exact ⟨b, hb, rfl⟩
      · exact absurd hx (hB b hb).not_gt
  rw [← hPc, ← hA', List.toFinset_card_of_nodup, List.length_map]
  exact (List.pairwise_map.2 (List.pairwise_append.1 hL.sorted).1).imp fun h => h.ne

/-- The lower ends of a placed framed tangle keep away from the integers. -/
theorem IsPlaced.ne_natCast (hS : IsPlaced s t m k S) {x : ℝ} (hx : (x, 0, 0) ∈ S.carrier) (n : ℕ) :
    x ≠ n := by
  rintro rfl
  obtain ⟨-, -, N, hN, -⟩ := exists_of_mem_lowerLegs zero_le_one ((hS.bottom _).1 hx)
  have hN : |(n : ℝ) - (N + 1 / 2)| ≤ 3 / 16 := hN
  rw [abs_le] at hN
  obtain h | h := le_or_gt n N
  · have : (n : ℝ) ≤ N := by exact_mod_cast h
    linarith
  · have : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith

/-- The lower ends of a placed framed tangle, sorted by two neighbouring handles. -/
theorem IsPlaced.exists_split (hS : IsPlaced s t m k S) {i : ℕ} (hi : i + 1 < m) :
    ∃ (L B K R : List (ℝ × Bool)) (ζ : ℝ), IsFloor S (L ++ (B ++ (K ++ R))) ζ ∧
      (∀ b ∈ L, b.1 < 2 * (s + i)) ∧
      (∀ b ∈ B, 2 * ((s : ℝ) + i) < b.1 ∧ b.1 < 2 * (s + i) + 2) ∧
      (∀ b ∈ K, 2 * ((s : ℝ) + i) + 2 < b.1 ∧ b.1 < 2 * (s + i) + 4) ∧
      (∀ b ∈ R, 2 * ((s : ℝ) + i) + 4 < b.1) ∧ L.length = 2 * (s + ∑ j : Fin i, k j) ∧
      B.length = 2 * k i ∧ K.length = 2 * k (i + 1) := by
  obtain ⟨L, ζ, hL⟩ := exists_isFloor S hS.hasVerticalEnds hS.hasBlackboardEnds
  have hne : ∀ b ∈ L, ∀ n : ℕ, b.1 ≠ n := fun b hb =>
    hS.ne_natCast ((hL.mem_iff _ hL.pos.le).2 ⟨le_rfl, b, hb, rfl⟩)
  obtain ⟨A, R, rfl, hA, hR⟩ := exists_append_of_pairwise hL.sorted (t := 2 * (s + i) + 4)
    fun b hb => by exact_mod_cast hne b hb (2 * (s + i) + 4)
  obtain ⟨A, K, rfl, hA', hK⟩ := exists_append_of_pairwise (List.pairwise_append.1 hL.sorted).1
    (t := 2 * (s + i) + 2) fun b hb => by
      exact_mod_cast hne b (List.mem_append_left _ hb) (2 * (s + i) + 2)
  obtain ⟨L, B, rfl, hLi, hB⟩ := exists_append_of_pairwise
    (List.pairwise_append.1 (List.pairwise_append.1 hL.sorted).1).1
    (t := 2 * (s + i)) fun b hb => by
      exact_mod_cast hne b (List.mem_append_left _ (List.mem_append_left _ hb)) (2 * (s + i))
  have hKR : ∀ b ∈ K ++ R, 2 * ((s : ℝ) + i) + 2 < b.1 := fun b hb =>
    (List.mem_append.1 hb).elim (hK b) fun hb => by linarith [hR b hb]
  have h0 := hS.length_left (A := L) (B := B ++ (K ++ R)) (i := i)
    (by simpa only [List.append_assoc] using hL) (by omega) hLi fun b hb =>
      (List.mem_append.1 hb).elim (hB b) fun hb => by linarith [hKR b hb]
  have h1 := hS.length_left (A := L ++ B) (B := K ++ R) (i := i + 1)
    (by simpa only [List.append_assoc] using hL) (by omega)
    (fun b hb => by push_cast; linarith [hA' b hb]) fun b hb => by push_cast; linarith [hKR b hb]
  have h2 := hS.length_left (A := L ++ B ++ K) (B := R) (i := i + 2) hL (by omega)
    (fun b hb => by push_cast; linarith [hA b hb]) fun b hb => by push_cast; linarith [hR b hb]
  rw [Fin.sum_univ_castSucc] at h1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h2
  simp only [List.length_append, Fin.val_castSucc, Fin.val_last] at h1 h2
  refine ⟨L, B, K, R, ζ, by simpa only [List.append_assoc] using hL, hLi, fun b hb => ⟨hB b hb,
    hA' b (List.mem_append_right _ hb)⟩, fun b hb => ⟨hK b hb, hA b (List.mem_append_right _ hb)⟩,
    hR, h0, by omega, by omega⟩

/-- The strands on the standing handle `j` are moved along with it. -/
theorem IsPlaced.apply_eq {π : Equiv.Perm ℕ} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℕ → ℝ → ℝ × ℝ}
    (hS : IsPlaced s t m k S) (h : IsFootMotion s m π Θ d) {x : ℝ} (hx : (x, 0, 0) ∈ S.carrier)
    {j : ℕ} (hj : j < m) (h0 : 2 * ((s : ℝ) + j) < x) (h1 : x < 2 * (s + j) + 2) (u : ℝ) :
    Θ u (x, 0) = (x, 0) + d j u := by
  obtain ⟨-, -, N, hN, -⟩ := exists_of_mem_lowerLegs zero_le_one ((hS.bottom x).1 hx)
  have hN : |x - (N + 1 / 2)| ≤ 3 / 16 := hN
  have hN' := abs_le.1 hN
  have h2 : 2 * (s + j) < N + 1 := by
    have : 2 * ((s : ℝ) + j) < N + 1 := by linarith
    exact_mod_cast this
  have h3 : N < 2 * (s + j) + 2 := by
    have : (N : ℝ) < 2 * (s + j) + 2 := by linarith
    exact_mod_cast this
  obtain ⟨b, hb⟩ : ∃ b : Bool, N = 2 * (s + j) + b.toNat := by
    obtain h4 | h4 : N = 2 * (s + j) ∨ N = 2 * (s + j) + 1 := by omega
    · exact ⟨false, h4⟩
    · exact ⟨true, h4⟩
  exact h.apply_eq j hj b (x, 0) (by rw [← hb]; exact hN.trans (by norm_num)) (by simp) u

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbySteps

/-- The strands on the right one of two neighbouring handles pass in front of all others. -/
theorem isLayered_exchange {W H X : ℝ} (hW : 0 < W) (hH : 0 < H) {L B K R : List (ℝ × Bool)}
    (hsort : (L ++ (B ++ (K ++ R))).Pairwise fun q q' => q.1 < q'.1) (hL : ∀ b ∈ L, b.1 < X)
    (hB : ∀ b ∈ B, X < b.1 ∧ b.1 < X + 2) (hK : ∀ b ∈ K, X + 2 < b.1 ∧ b.1 < X + 4)
    (hR : ∀ b ∈ R, X + 4 < b.1) {P : ℝ × Bool → ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    (hv : ∀ z, v z ∈ Icc (0 : ℝ) 1) (hPL : ∀ b ∈ L ++ R, ∀ z, P b z = (b.1, 0))
    (hPB : ∀ b ∈ B, ∀ z, P b z = (b.1, 0) + exchangeWay (v z))
    (hPK : ∀ b ∈ K, ∀ z, P b z = (b.1, 0) + -exchangeWay (v z))
    (hP : ∀ b ∈ K ++ (L ++ (B ++ R)), ContDiff ℝ ∞ (P b))
    (hbox : ∀ b ∈ K ++ (L ++ (B ++ R)), ∀ z ∈ Icc (0 : ℝ) H,
      0 < (P b z).1 ∧ (P b z).1 < W ∧ -1 < (P b z).2 ∧ (P b z).2 < 1)
    (h0 : ∀ b ∈ K ++ (L ++ (B ++ R)), (P b 0).2 = 0)
    (h1 : ∀ b ∈ K ++ (L ++ (B ++ R)), (P b H).2 = 0) :
    IsLayered W H (K ++ (L ++ (B ++ R))) P := by
  refine ⟨hW, hH, hP, hbox, h0, h1, fun z _ => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = exchangeWay (v z) := ⟨_, rfl⟩
  have hw1 : 0 ≤ w.1 ∧ w.1 ≤ 2 ∧ 0 ≤ w.2 ∧ (w.2 = 0 → w.1 = 0 ∨ w.1 = 2) := by
    have h2 : 0 ≤ Real.sin (Real.pi * v z) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hv z).1)
        (mul_le_of_le_one_right Real.pi_pos.le (hv z).2)
    have h3 := Real.neg_one_le_cos (Real.pi * v z)
    have h4 := Real.cos_le_one (Real.pi * v z)
    have h5 := Real.sin_sq_add_cos_sq (Real.pi * v z)
    rw [hw, exchangeWay]
    refine ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, fun h6 => ?_⟩
    have h7 : Real.sin (Real.pi * v z) = 0 := by simp only at h6; linarith
    rw [h7] at h5
    obtain h8 | h8 := sq_eq_one_iff.1 (by linarith : Real.cos (Real.pi * v z) ^ 2 = 1)
    · exact Or.inl (by simp only; linarith)
    · exact Or.inr (by simp only; linarith)
  obtain ⟨hw0, hw2, hw3, hw4⟩ := hw1
  have eL : ∀ b ∈ L, P b z = (b.1, 0) := fun b hb => hPL b (List.mem_append_left _ hb) z
  have eR : ∀ b ∈ R, P b z = (b.1, 0) := fun b hb => hPL b (List.mem_append_right _ hb) z
  have eB : ∀ b ∈ B, P b z = (b.1 + w.1, w.2) := fun b hb => by
    rw [hPB b hb, ← hw]
    exact Prod.ext rfl (zero_add _)
  have eK : ∀ b ∈ K, P b z = (b.1 - w.1, -w.2) := fun b hb => by
    rw [hPK b hb, ← hw]
    exact Prod.ext (sub_eq_add_neg _ _).symm (zero_add _)
  obtain ⟨sL, sBKR, -⟩ := List.pairwise_append.1 hsort
  obtain ⟨sB, sKR, -⟩ := List.pairwise_append.1 sBKR
  obtain ⟨sK, sR, -⟩ := List.pairwise_append.1 sKR
  simp only [List.pairwise_append, List.mem_append]
  refine ⟨sK.imp_of_mem fun {q q'} hq hq' h e => ?_, ⟨sL.imp_of_mem fun {q q'} hq hq' h e => ?_,
    ⟨sB.imp_of_mem fun {q q'} hq hq' h e => ?_, sR.imp_of_mem fun {q q'} hq hq' h e => ?_,
      fun q hq q' hq' e => ?_⟩, fun q hq q' hq' e => ?_⟩, fun q hq q' hq' e => ?_⟩
  · rw [eK q hq, eK q' hq'] at e
    simp only at e
    linarith
  · rw [eL q hq, eL q' hq'] at e
    exact absurd e h.ne
  · rw [eB q hq, eB q' hq'] at e
    simp only at e
    linarith
  · rw [eR q hq, eR q' hq'] at e
    exact absurd e h.ne
  · rw [eB q hq, eR q' hq'] at e
    simp only at e
    linarith [(hB q hq).2, hR q' hq']
  · rw [eL q hq] at e
    obtain hq' | hq' := hq'
    · rw [eB q' hq'] at e
      simp only at e
      linarith [hL q hq, (hB q' hq').1]
    · rw [eR q' hq'] at e
      simp only at e
      linarith [hL q hq, hR q' hq']
  · rw [eK q hq] at e ⊢
    obtain hq' | hq' | hq' := hq'
    · rw [eL q' hq'] at e
      simp only at e
      linarith [(hK q hq).1, hL q' hq']
    · rw [eB q' hq'] at e ⊢
      simp only at e ⊢
      have h5 : w.2 ≠ 0 := fun h5 => by
        obtain h6 | h6 := hw4 h5 <;> rw [h6] at e <;>
          linarith [(hK q hq).1, (hK q hq).2, (hB q' hq').1, (hB q' hq').2]
      linarith [lt_of_le_of_ne hw3 h5.symm]
    · rw [eR q' hq'] at e
      simp only at e
      linarith [(hK q hq).2, hR q' hq']

end FurtherNotions.KirbySteps

namespace FurtherNotions.RelativeHandlebody

variable {a c s t m : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c}

open FramedHom in
/-- **Exchange of neighbouring handles.**  Let the framed tangle `S` be placed above standing
1-handles.  For two neighbouring handles there is a framed tangle `S'`, in which the strands on the
right one of the two handles of `S` pass in front of those on the left one, such that the relative
2-handlebodies built from `S` with thin bands are isotopic to relative 2-handlebodies built from
`S'`, with the two handles exchanged. -/
theorem exists_exchange (hS : IsPlaced s t m k S) (hw : 2 * ((s : ℝ) + m) ≤ S.width) {i : ℕ}
    (hi : i + 1 < m) :
    ∃ (S' : FramedTangleB a c) (L B K R : List Bool) (ε₀ : ℝ), 0 < ε₀ ∧
      L.length = 2 * (s + ∑ j : Fin i, k j) ∧ B.length = 2 * k i ∧ K.length = 2 * k (i + 1) ∧
      S.botWord = L ++ (B ++ (K ++ R)) ∧
      (∀ (w : List Bool) (f : FramedHom (L ++ (B ++ (K ++ R))) w), f.IsClassOf S →
        (stacking.comp (stacking.wordClass (RibbonCat.braidSlabs L K B R)
          (RibbonCat.isPath_braidSlabs L K B R)) f).IsClassOf S') ∧
      ∀ (W : Handlebody s t) (ε : ℝ), W.IsBuiltFrom m k S → IsThin ε S → ε ≤ ε₀ →
        W.trace = (W.region.outside : Set Space) ∩
          (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε) →
        ∃ W', W.IsIsotopic W' ∧ W'.IsBuiltFrom m (k ∘ Equiv.swap i (i + 1)) S' := by
  obtain ⟨Θ, τ, hτ, h, hfix⟩ := exists_isFootMotion_swap s hi
  obtain ⟨L, B, K, R, ζ, hL, hLi, hBi, hKi, hRi, hL', hB', hK'⟩ := hS.exists_split hi
  obtain ⟨S', hS', hp⟩ := h.exists_isMovedTo hS hL hw
  obtain ⟨ε₀, hε₀, hiso⟩ := h.exists_isIsotopic hS hL hw hS' hp
  have hζ := hL.pos
  have hζH := hL.lt_height
  obtain ⟨O, hO, -⟩ := h.exists_support
  have hcar : ∀ b ∈ L ++ (B ++ (K ++ R)), (b.1, 0, 0) ∈ S.carrier := fun b hb =>
    (hL.mem_iff _ hζ.le).2 ⟨le_rfl, b, hb, rfl⟩
  have hmem : ∀ b, b ∈ K ++ (L ++ (B ++ R)) ↔ b ∈ L ++ (B ++ (K ++ R)) := fun b => by
    simp only [List.mem_append]
    tauto
  -- the motion of the strands
  have eLR : ∀ b ∈ L ++ R, ∀ u, Θ u (b.1, 0) = (b.1, 0) := fun b hb u =>
    hfix u _ ((List.mem_append.1 hb).imp (fun hb => (hLi b hb).le) fun hb => (hRi b hb).le)
  have eB : ∀ b ∈ B, ∀ u, Θ u (b.1, 0) = (b.1, 0) + exchangeWay (τ u) := fun b hb u => by
    rw [hS.apply_eq h (hcar b (by simp [hb])) (by omega) (hBi b hb).1 (hBi b hb).2, exchangeShift,
      if_pos rfl]
  have eK : ∀ b ∈ K, ∀ u, Θ u (b.1, 0) = (b.1, 0) + -exchangeWay (τ u) := fun b hb u => by
    rw [hS.apply_eq h (hcar b (by simp [hb])) hi (by push_cast; linarith [(hKi b hb).1])
      (by push_cast; linarith [(hKi b hb).2]), exchangeShift, if_neg (by omega), if_pos rfl]
  have hτ1 : exchangeWay (τ 1) = (2, 0) := by
    have h1 := h.apply_one i (by omega)
    rw [exchangeShift, if_pos rfl, Equiv.swap_apply_left] at h1
    rw [h1]
    push_cast
    ring_nf
  obtain ⟨sL, sBKR, -⟩ := List.pairwise_append.1 hL.sorted
  obtain ⟨sB, sKR, -⟩ := List.pairwise_append.1 sBKR
  obtain ⟨sK, sR, -⟩ := List.pairwise_append.1 sKR
  have hbot : (L ++ (K ++ (B ++ R))).Pairwise fun b b' => (Θ 1 (b.1, 0)).1 < (Θ 1 (b'.1, 0)).1 := by
    have e1 : ∀ b ∈ L, (Θ 1 (b.1, 0)).1 = b.1 := fun b hb => by
      rw [eLR b (List.mem_append_left _ hb)]
    have e2 : ∀ b ∈ R, (Θ 1 (b.1, 0)).1 = b.1 := fun b hb => by
      rw [eLR b (List.mem_append_right _ hb)]
    have e3 : ∀ b ∈ B, (Θ 1 (b.1, 0)).1 = b.1 + 2 := fun b hb => by rw [eB b hb, hτ1]; rfl
    have e4 : ∀ b ∈ K, (Θ 1 (b.1, 0)).1 = b.1 - 2 := fun b hb => by
      rw [eK b hb, hτ1]
      exact (sub_eq_add_neg _ _).symm
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨sL.imp_of_mem fun hq hq' h => by rwa [e1 _ hq, e1 _ hq'],
      ⟨sK.imp_of_mem fun hq hq' h => by rw [e4 _ hq, e4 _ hq']; linarith,
        ⟨sB.imp_of_mem fun hq hq' h => by rw [e3 _ hq, e3 _ hq']; linarith,
          sR.imp_of_mem fun hq hq' h => by rwa [e2 _ hq, e2 _ hq'], fun q hq q' hq' => ?_⟩,
        fun q hq q' hq' => ?_⟩, fun q hq q' hq' => ?_⟩
    · rw [e3 q hq, e2 q' hq']
      linarith [(hBi q hq).2, hRi q' hq']
    · rw [e4 q hq]
      obtain hq' | hq' := hq'
      · rw [e3 q' hq']
        linarith [(hKi q hq).2, (hBi q' hq').1]
      · rw [e2 q' hq']
        linarith [(hKi q hq).2, hRi q' hq']
    · rw [e1 q hq]
      obtain hq' | hq' | hq' := hq'
      · rw [e4 q' hq']
        linarith [hLi q hq, (hKi q' hq').1]
      · rw [e3 q' hq']
        linarith [hLi q hq, (hBi q' hq').1]
      · rw [e2 q' hq']
        linarith [hLi q hq, hRi q' hq']
  have hmem' : ∀ b, b ∈ L ++ (K ++ (B ++ R)) ↔ b ∈ L ++ (B ++ (K ++ R)) := fun b => by
    simp only [List.mem_append]
    tauto
  have hword := h.botWord_eq hS hL hS' hmem' hbot
  have hwordS : S.botWord = (L ++ (B ++ (K ++ R))).map Prod.snd :=
    S.toTangleB.faceWord_eq_map_snd false hL.sorted fun x s => (hL.mem_arc_iff x s).trans (by simp)
  simp only [List.map_append] at hword hwordS
  refine ⟨S', L.map Prod.snd, B.map Prod.snd, K.map Prod.snd, R.map Prod.snd, ε₀, hε₀, by simpa,
    by simpa, by simpa, hwordS, fun w f hf => ?_, hiso⟩
  have hg := isClassOf_mk S' ⟨hword, (h.topWord_eq hL hS').trans hf.1.2⟩
  have hz : ∀ p, (boxMotion Θ (boxStage ζ) p).2.2 = p.2.2 := fun _ => rfl
  have hid := h.boxMotion_eventuallyEq hζ
  have hΘ0 : ∀ x, Θ 0 x = x := hO.2.1
  have hstage : boxStage ζ (7 * ζ / 8) = 0 := boxStage_of_ge hζ (by linarith)
  have hstage0 : boxStage ζ 0 = 1 := boxStage_of_le hζ (by linarith)
  have hwS : ∀ b ∈ K ++ (L ++ (B ++ R)), 0 < b.1 ∧ b.1 < S.width := fun b hb => by
    obtain ⟨q, hq, e⟩ := S.toTangleB.image_fst_orientedCarrier.symm ▸ hcar b ((hmem b).1 hb)
    have := S.toTangleB.fst_mem_Ioo_of_mem_orientedCarrier hq
    rwa [e] at this
  rwa [← eq_comp_of_isLayered (T := S) (T' := S') (L := L) (K := K) (B := B) (R := R)
    (P := fun b z => Θ (boxStage ζ z) (b.1, 0)) (ζ₀ := 3 * ζ / 4) (ζ := 7 * ζ / 8) (ζ₁ := ζ)
    hS'.width_eq hS'.height_eq (by linarith) (by linarith) (by linarith) (by linarith)
    (fun q hq => hS'.mem_orientedCarrier_iff hz hid hq) (fun q hq => hS'.mem_framing_iff hz hid hq)
    (fun q hq hqz => ?_) (fun q hq hqz => hL.flat q hq hqz.le)
    (hS.hasVerticalEnds.isVerticalAt (Or.inr rfl)) (hS.hasBlackboardEnds.isFlatAt (Or.inr rfl))
    ?_ ?_ ?_ (ε := ζ / 3) (by linarith) ?_ ?_ ?_ hf hg]
  · refine isLayered_exchange S.width_pos (by linarith) hL.sorted hLi hBi hKi hRi
      (v := fun z => τ (boxStage ζ z)) (fun z => hτ _) (fun b hb z => eLR b hb _)
      (fun b hb z => eB b hb _) (fun b hb z => eK b hb _) (fun b _ => ?_) (fun b hb z _ => ?_)
      (fun b hb => ?_) fun b _ => ?_
    · exact hO.1.comp ((contDiff_boxStage ζ).prodMk contDiff_const)
    · obtain ⟨h1, h2, h3⟩ := h.boxMotion_mem hw (χ := boxStage ζ) (p := (b.1, 0, z)) (hwS b hb).1
        (hwS b hb).2 (by simp)
      exact ⟨h1, h2, abs_lt.1 h3⟩
    · simp only [hstage0]
      exact h.apply_one_snd hS hL ((hmem b).1 hb)
    · simp only [hstage, hΘ0]
  · simpa only [hstage0] using hbot
  · simpa only [hstage, hΘ0] using hL.sorted
  · exact fun b _ z hz => by
      simp only [hstage0, boxStage_of_le hζ hz.2.le]
  · refine fun p hp => ?_
    rw [hS'.carrier_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hz] at hp
      obtain ⟨h0, b, hb, e⟩ := (hL.mem_iff q (by linarith)).1 hq
      refine ⟨h0, b, (hmem b).2 hb, ?_⟩
      simp only [boxMotion, e]
    · rintro ⟨h0, b, hb, e⟩
      refine ⟨(b.1, 0, p.2.2), (hL.mem_iff _ (by simp only; linarith)).2
        ⟨h0, b, (hmem b).1 hb, rfl⟩, ?_⟩
      simp only [boxMotion, ← e]
  · intro q hq hqz
    rw [hS'.framing_eq] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    have h1 : q.1.2.2 ≤ ζ := by
      have h2 : q.1.2.2 ≤ 7 * ζ / 8 := hqz
      linarith
    obtain ⟨v, hv⟩ := (exists_mem_framing_iff S).1 ⟨q.2, hq⟩
    obtain ⟨-, b, hb, e⟩ := (hL.mem_iff q.1 h1).1 (by
      rw [← S.toTangleB.image_fst_orientedCarrier]
      exact ⟨_, hv, rfl⟩)
    have e1 : q.1 = (b.1, 0, q.1.2.2) :=
      Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (Prod.ext_iff.1 e).2 rfl)
    show fderiv ℝ _ q.1 q.2 = _
    rw [hL.flat q hq h1, e1]
    exact h.fderiv_boxMotion hS hL (contDiff_boxStage ζ) hb _
  · have h1 : q.1 ∈ S.carrier := by
      rw [← S.toTangleB.image_fst_orientedCarrier]
      exact mem_image_of_mem _ hq
    obtain ⟨-, b, -, e⟩ := (hL.mem_iff q.1 hqz.le).1 h1
    exact ⟨congrArg Prod.snd e, hL.vertical q hq hqz.le⟩

end FurtherNotions.RelativeHandlebody

end
