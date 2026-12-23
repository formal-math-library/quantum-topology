/-
Spheres with three exceptional fibres that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LensFilling
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.TorusKnotCorner
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.TrefoilCable
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeMoves
import Canon.Lemmas.FurtherProofs.GraphManifold.SmallSeifertCorners
import Canon.Lemmas.FurtherProofs.GraphManifold.SmallSlopes

/-!
# Small Seifert manifolds that are no L-spaces

A pair of pants times the circle with three solid tori is no L-space exactly when the meridians of
the solid tori have slopes that fit together.  The surgeries on torus knots and on cables of the
trefoil decide this at the corners.  Everything else follows from the fact that the slopes with
L-spaces form intervals.

## Main results

* `GraphManifold.NoSmallLSpace.mono`: smaller slopes of positive sum.
* `GraphManifold.noLSpace_small_iff`: the small Seifert manifolds that are no L-spaces.
-/

open Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {t t' : Fin 3 → ℚ}

/-- The slopes may be permuted. -/
theorem NoSmallLSpace.comp_perm (h : NoSmallLSpace t) (e : Equiv.Perm (Fin 3)) :
    NoSmallLSpace (t ∘ e) := fun Y _ _ hY =>
  h Y (by simpa [Function.comp_def] using hY.comp_perm e.symm)

/-- Integers with sum zero may be added to the slopes. -/
theorem NoSmallLSpace.add_intCast (h : NoSmallLSpace t) {n : Fin 3 → ℤ} (hn : ∑ j, n j = 0) :
    NoSmallLSpace fun j => t j + n j := fun Y _ _ hY =>
  h Y (by simpa using hY.add_intCast (n := -n) (by simpa using hn))

/-- The slopes may be replaced by their negatives. -/
theorem NoSmallLSpace.neg (h : NoSmallLSpace t) : NoSmallLSpace (-t) := fun Y _ _ hY =>
  h Y (by simpa using hY.neg)

/-- If the slope of a solid torus is no integer, its fibre is exceptional. -/
theorem Gluing.HasSlope.two_le {A : Gluing} {r : ℚ} (h : A.HasSlope r) (hr : r.den ≠ 1) :
    2 ≤ |A.1 0 0| := by
  unfold Gluing.HasSlope at h
  by_contra! h'
  obtain h0 | h0 | h0 : A.1 0 0 = 0 ∨ A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
    rw [abs_lt] at h'
    omega
  · have h1 : A.1 1 0 = 0 := by simpa [h0] using h
    have := A.2
    rw [Matrix.det_fin_two, h0, h1] at this
    simp at this
  · rw [h0, Int.cast_one, one_mul, ← Int.cast_neg] at h
    exact hr (h ▸ Rat.den_intCast _)
  · have h1 : r = (A.1 1 0 : ℤ) := by
      rw [h0] at h
      push_cast at h
      linarith
    exact hr (h1 ▸ Rat.den_intCast _)

section Interval

variable (hI : ∀ {c : Code}, c.IsReduced → c ≠ .solid → ∀ q r : ℚ,
  ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c →
    ((r : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c →
      fillingSlopes ClosedCode.NoLSpace c ⊆ (↑) '' Ioo (q : ℝ) r ∨
        Disjoint (fillingSlopes ClosedCode.NoLSpace c) ((↑) '' Ioo (q : ℝ) r))
include hI

/-- The slopes with L-spaces form intervals: the first slope may be made smaller. -/
theorem NoSmallLSpace.of_le {q q' a b : ℚ} (h : NoSmallLSpace ![q', a, b]) (hs : 0 < q + a + b)
    (hq : q ≤ q') : NoSmallLSpace ![q, a, b] := by
  obtain rfl | hq := hq.eq_or_lt
  · exact h
  by_contra h0
  have ha : a.den ≠ 1 := fun ha => not_noSmallLSpace_of_den_eq_one (t := ![a, b, q'])
    (by simp [Fin.sum_univ_three]; linarith) ha (by
      convert h.comp_perm (finRotate 3) using 1
      ext j
      fin_cases j <;> rfl)
  have hb : b.den ≠ 1 := fun hb => not_noSmallLSpace_of_den_eq_one (t := ![b, q', a])
    (by simp [Fin.sum_univ_three]; linarith) hb (by
      convert h.comp_perm (finRotate 3 * finRotate 3) using 1
      ext j
      fin_cases j <;> rfl)
  obtain ⟨A, hA⟩ := Gluing.exists_hasSlope a
  obtain ⟨B, hB⟩ := Gluing.exists_hasSlope b
  have hF (q : ℚ) : ((q : ℝ) : OnePoint ℝ) ∈ fillingSlopes ClosedCode.NoLSpace
      (.node A .solid B .solid) ↔ NoSmallLSpace ![q, a, b] :=
    coe_mem_fillingSlopes_iff (t := ![q, a, b]) hA hB
  obtain ⟨N, hN⟩ := exists_int_gt q'
  obtain h1 | h1 := hI (c := .node A .solid B .solid)
    ⟨fun _ => hA.two_le ha, trivial, fun _ => hB.two_le hb, trivial⟩ (by simp) q N
    ((hF q).not.2 h0) ((hF N).not.2 (not_noSmallLSpace_of_den_eq_one
      (by simp [Fin.sum_univ_three]; linarith) (Rat.den_intCast N)))
  · obtain ⟨x, hx, hx'⟩ := h1 ((hF (-(a + b))).2
      (noSmallLSpace_of_sum_eq_zero (by simp [Fin.sum_univ_three])))
    have h2 := hx.1.trans_eq (OnePoint.coe_injective hx')
    norm_cast at h2
    linarith
  · refine h1.notMem_of_mem_left ((hF q').2 h) ⟨q', ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast hq
    · exact_mod_cast hN

/-- Smaller slopes of positive sum. -/
theorem NoSmallLSpace.mono (h : NoSmallLSpace t') (hs : 0 < ∑ j, t j) (ht : t ≤ t') :
    NoSmallLSpace t := by
  have he (a b c : ℚ) : ![a, b, c] ∘ finRotate 3 = ![b, c, a] := by
    ext j
    fin_cases j <;> rfl
  have he' (t : Fin 3 → ℚ) : t = ![t 0, t 1, t 2] := by
    ext j
    fin_cases j <;> rfl
  rw [Fin.sum_univ_three] at hs
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  rw [he' t'] at h
  rw [he' t]
  have := h.of_le hI (q := t 0) (by linarith) h0
  have := (he _ _ _ ▸ this.comp_perm (finRotate 3)).of_le hI (q := t 1) (by linarith) h1
  have := (he _ _ _ ▸ this.comp_perm (finRotate 3)).of_le hI (q := t 2) (by linarith) h2
  exact he _ _ _ ▸ this.comp_perm (finRotate 3)

variable (hE : ∀ {s : Code} {A B G : Gluing}, s.IsReduced → s ≠ .solid →
  (Code.node A .solid B .solid).IsReduced →
  (⟨.node A .solid B .solid, G, s⟩ : ClosedCode).NoLSpace →
    ∃ x ∈ closure (fillingSlopes ClosedCode.NoLSpace (.node A .solid B .solid)),
      G.toGL • x ∈ closure (fillingSlopes ClosedCode.NoLSpace s))
include hE

/-- The surgeries on cables of the trefoil decide about slopes near a fraction in lowest terms. -/
theorem noSmallLSpace_cable {x p y m : ℕ} (hm : 0 < m) (hp : 2 ≤ p) (h : y * p = x * m + 1)
    {r s : ℚ} (hr : r < 1 / m) (hs : s < -(y / m)) (hpos : 0 < r + x / p + s) :
    NoSmallLSpace ![r, x / p, s] := by
  have hm0 : (0 : ℚ) < m := Nat.cast_pos.2 hm
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.2 (by omega)
  have hx0 : 0 < x := by
    rcases x.eq_zero_or_pos with rfl | hx
    · have := Nat.eq_one_of_mul_eq_one_left (by simpa using h)
      omega
    · exact hx
  have h1 : (1 : ℚ) / (p * (p + m)) < 1 / m := by
    refine one_div_lt_one_div_of_lt hm0 ?_
    have : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
    nlinarith
  obtain ⟨r', h2, h3⟩ := exists_between (max_lt hr h1)
  obtain ⟨h2, h4⟩ := max_lt_iff.1 h2
  have hr0 : 0 < r' := lt_trans (by positivity) h4
  have h5 : r' * m < 1 := (lt_div_iff₀ hm0).1 h3
  have hr1 : r' < 1 := h3.trans_le ((div_le_one hm0).2 (by exact_mod_cast hm))
  refine NoSmallLSpace.mono hI (t' := ![r', x / p, s]) ?_ (by simpa [Fin.sum_univ_three])
    fun j => ?_
  swap
  · fin_cases j
    exacts [h2.le, le_rfl, le_rfl]
  obtain ⟨c, A, B, G, hc, hc', hA, hB, hN, hcl⟩ := exists_noLSpace_trefoil_cable hm hp h
    ((div_lt_iff₀ (by positivity)).1 h4) h5
  have hF (q : ℚ) : ((q : ℝ) : OnePoint ℝ) ∈ fillingSlopes ClosedCode.NoLSpace
      (.node A .solid B .solid) ↔ NoSmallLSpace ![q, -r', -(x / p)] :=
    coe_mem_fillingSlopes_iff (t := ![q, -r', -(x / p)]) hA hB
  have hA2 : 2 ≤ |A.1 0 0| := hA.two_le fun h' => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = -r' := ⟨_, Rat.coe_int_num_of_den_eq_one h'⟩
    have h6 : (-1 : ℚ) < n := by linarith
    have h7 : (n : ℚ) < 0 := by linarith
    have h6 : -1 < n := by exact_mod_cast h6
    have h7 : n < 0 := by exact_mod_cast h7
    omega
  have hB2 : 2 ≤ |B.1 0 0| := hB.two_le fun h' => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = -(x / p) := ⟨_, Rat.coe_int_num_of_den_eq_one h'⟩
    have h6 : (x : ℚ) = -n * p := by
      rw [hn]
      field_simp
    have h6 : (x : ℤ) = -n * p := by exact_mod_cast h6
    have h7 : (p : ℤ) ∣ 1 := ⟨y + n * m, by
      zify at h
      rw [h6] at h
      linear_combination -h⟩
    have := Int.le_of_dvd one_pos h7
    omega
  have hred : (Code.node A .solid B .solid).IsReduced :=
    ⟨fun _ => hA2, trivial, fun _ => hB2, trivial⟩
  obtain ⟨z, hz, hz'⟩ := hE hc hc' hred hN
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hcl z hz'
  have key : NoSmallLSpace ![-s, -r', -(x / p)] := by
    by_contra h0
    obtain h8 | h8 := hI hred (by simp) 0 (-s) ((hF 0).not.2 (not_noSmallLSpace_of_den_eq_one (by
      have : 0 < x / (p : ℚ) := by positivity
      simp [Fin.sum_univ_three]
      linarith) rfl)) ((hF (-s)).not.2 h0)
    · obtain ⟨u, hu, hu'⟩ := h8 ((hF (r' + x / p)).2
        (noSmallLSpace_of_sum_eq_zero (by simp [Fin.sum_univ_three])))
      have h9 := (OnePoint.coe_injective hu').symm.trans_lt hu.2
      norm_cast at h9
      linarith
    · have h8 := h8.closure_left (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Ioo)
      refine h8.notMem_of_mem_left hz ⟨z, ⟨?_, ?_⟩, rfl⟩
      · rw [Rat.cast_zero]
        exact lt_of_lt_of_le (by positivity) hz1
      · refine hz2.trans_lt ?_
        have h9 := (Rat.cast_lt (K := ℝ)).2 (lt_neg_of_lt_neg hs)
        push_cast at h9 ⊢
        exact h9
  convert (key.comp_perm (finRotate 3)).neg using 1
  ext j
  fin_cases j <;> simp

/-- **Small Seifert manifolds.**  If the slopes with L-spaces form intervals and trees whose slopes
are disjoint make L-spaces, a pair of pants times the circle with three solid tori is no L-space
exactly when the meridians fit together. -/
theorem noLSpace_small_iff {A B C : Gluing} (hA : A.1 0 0 ≠ 0) (hB : B.1 0 0 ≠ 0)
    (hC : C.1 0 0 ≠ 0) :
    (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).NoLSpace ↔
      (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).HasSlopes := by
  have key {A : Gluing} (hA : A.1 0 0 ≠ 0) : A.HasSlope (-A.1 1 0 / A.1 0 0) :=
    mul_div_cancel₀ _ (Int.cast_ne_zero.2 hA)
  have hC := key hC
  have hA := key hA
  have hB := key hB
  rw [← noSmallLSpace_iff (t := ![_, _, _]) hC hA hB,
    hasSlopes_iff_isCoherent (t := ![_, _, _]) hC hA hB]
  exact iff_isCoherent_of_corners (fun _ e h => h.comp_perm e) (fun _ _ hn h => h.add_intCast hn)
    (fun _ h => h.neg) (fun _ h => noSmallLSpace_of_sum_eq_zero h)
    (fun _ h h0 => not_noSmallLSpace_of_den_eq_one h h0) (fun _ _ hs ht h => h.mono hI hs ht)
    (fun _ _ _ _ hx hx' h => not_noSmallLSpace_corner hx hx' h)
    (fun _ _ _ _ hm hp h _ _ hr hs hpos => noSmallLSpace_cable hI hE hm hp h hr hs hpos) _

end Interval

end FurtherProofs.GraphManifold
