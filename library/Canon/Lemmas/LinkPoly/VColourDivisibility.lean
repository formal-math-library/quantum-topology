/-
Multi-brackets with the powers of `z - δ` on the components are highly divisible.
-/
import Canon.Lemmas.Diagram.CableSelect
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.SublinkDivisibility
import Mathlib.Data.Finset.Sort

/-!
# Divisibility of multi-brackets coloured by powers of `z - δ`

Write `δ = -A² - A⁻²`.  The multi-bracket of a diagram with the colour `(z - δ) ^ (j i)` on the
component `i` is, up to a power of `δ`, the alternating sum over sublinks of the cable with `j i`
copies of every component: a choice of copies is a union of closed strands of this cable
(`Diagram.PD.curvesAvoiding_cable`) and the cable with the chosen numbers of copies sits inside it
(`Diagram.PD.exists_cable_select`).  So the multi-bracket is divisible by `η` to the sum of the
exponents for every `η` dividing `1 + A` (`LinkPoly.pow_dvd_multiBracketAt_sub_loop`).
-/

open Finset Polynomial

namespace LinkPoly

open Diagram StateCircles

variable {R : Type*} [CommRing R]

open Classical in
/-- **The bracket of a cable inside a cable with more copies.**  For chosen copies `T i` of every
component, the bracket of the cable with as many copies as are chosen is, up to powers of the
loop value, the state sum of the full cable in which the crossings of two chosen copies are
smoothed and all others are passed through. -/
theorem pow_mul_bracketAt_cable_card (A : Rˣ) (D : PD) (o : D.Orientation)
    {j : D.Component → ℕ} {T : D.Component → Finset ℕ} (hT : ∀ i, T i ⊆ Finset.range (j i)) :
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (∑ i, (j i - (T i).card)) *
        bracketAt A (D.cable fun i => (T i).card) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.cable j).loops *
        stateSumAt A (D.cable j).edge ((D.cable j).smooth fun _ => false)
          ((D.cable j).smooth fun _ => true) Prod.fst (passOn (fun _ => 2) Finset.univ)
          (liveWithin Prod.fst Finset.univ (Finset.univ.filter fun x =>
            D.cableIdx j o x ∈ T (D.componentOf (D.cableCoord j x).1))) := by
  set m : D.Component → ℕ := fun i => (T i).card with hm
  set σ : D.Component → ℕ → ℕ := fun i k =>
    if h : k < (T i).card then (T i).orderEmbOfFin rfl ⟨k, h⟩ else 0 with hσdef
  have hσ : ∀ i k, (h : k < (T i).card) → σ i k = (T i).orderEmbOfFin rfl ⟨k, h⟩ :=
    fun i k h => dif_pos h
  have himage : ∀ i, σ i '' Set.Iio (m i) = (T i : Set ℕ) := fun i => by
    rw [← Finset.range_orderEmbOfFin (T i) rfl]
    ext a
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, (hσ i k hk).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, hσ i k k.2⟩
  obtain ⟨φ, hinj, hrange, hpos, hsmooth, hret⟩ := PD.exists_cable_select D j m o σ
    (fun i a ha b hb hab => by
      rw [hσ i a ha, hσ i b hb]
      exact ((T i).orderEmbOfFin rfl).strictMono hab)
    fun i k hk => Finset.mem_range.1 (hT i (hσ i k hk ▸ Finset.orderEmbOfFin_mem _ _ _))
  simp only [himage] at hrange
  set ι : (D.cable m).Crossing → (D.cable j).Crossing := fun c => (φ (c, 0)).1 with hι
  have hιφ : ∀ x, (φ x).1 = ι x.1 := fun x => by rw [hpos x.1 x.2]
  have hιinj : Function.Injective ι := fun c c' h => by
    have e : φ (c', 0) = φ (c, (φ (c', 0)).2 - (φ (c, 0)).2) := by
      rw [hpos c (_ - _), add_sub_cancel]
      exact Prod.ext h.symm rfl
    exact (congrArg Prod.fst (hinj e)).symm
  have hcross : ∀ x, x ∈ Set.range φ → ∀ i, (x.1, i) ∈ Set.range φ := by
    rintro _ ⟨y, rfl⟩ i
    exact ⟨(y.1, i - (φ (y.1, 0)).2), by
      rw [hpos y.1 (_ - _), add_sub_cancel]
      exact Prod.ext (hιφ y).symm rfl⟩
  have hbase : ∀ x, (D.cableCoord j ((D.cable j).rot x)).1 = D.rot (D.cableCoord j x).1 := by
    intro x
    rw [PD.cableCoord_rot]
    split_ifs <;> rfl
  set U := Finset.univ.filter fun x : (D.cable j).Dart =>
    D.cableIdx j o x ∈ T (D.componentOf (D.cableCoord j x).1) with hU
  have hlive : liveWithin Prod.fst Finset.univ U = Finset.univ.image ι := by
    ext c
    simp only [liveWithin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      have h0 := hc (c, 0) rfl
      have h1 := hc ((D.cable j).rot (c, 0)) rfl
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and, hbase] at h0 h1
      obtain ⟨x, hx⟩ := (hrange (c, 0)).2 ⟨h0, h1⟩
      exact ⟨x.1, by rw [← hιφ x, hx]⟩
    · rintro ⟨x, rfl⟩ ⟨c, i⟩ rfl
      have := (hrange _).1 (hcross (φ (x, 0)) ⟨(x, 0), rfl⟩ i)
      simpa [hU] using this.1
  have hφopp : ∀ x, φ ((D.cable m).opp x) = (D.cable j).opp (φ x) := fun x => by
    rw [← PD.smooth_false_smooth_true, hsmooth, hsmooth, PD.smooth_false_smooth_true]
  rw [hlive, stateSumAt_subdiagram_of_pairing A (D.cable j).isSmoothingPair
    (D.cable m).isSmoothingPair hinj hιinj hιφ (hsmooth false) (hsmooth true) _ (fun _ => 2)
    Finset.univ (fun c hc => absurd (Finset.mem_univ c) hc) ?_ (D.cable j).opp ?_ ?_ hret]
  rotate_left
  · intro x hx hc
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hc
    have := hcross (φ (y, 0)) ⟨(y, 0), rfl⟩ x.2
    exact hx (by rwa [hιφ, hy] at this)
  · exact fun x _ => (D.cable j).triPairing_smooth_two _ x (if_pos (Finset.mem_univ _))
  · rintro _ ⟨x, rfl⟩
    exact ⟨(D.cable m).opp x, hφopp x⟩
  have hcount : StateCircles.numCircles (D.cable j).edge (D.cable j).opp =
      StateCircles.numCircles (D.cable m).edge (D.cable m).opp +
        curvesAvoiding (D.cable j).edge (D.cable j).opp (Set.range φ) := by
    rw [numCircles_subdiagram (a := (D.cable j).opp) (b := id) (D.cable j).edge_edge
      (D.cable m).edge_edge hinj
      (fun x ⟨x', hx'⟩ => ⟨(D.cable m).opp x', by rw [hφopp, hx']; rfl⟩) (D.cable j).opp_opp
      (D.cable m).opp_opp hφopp (fun _ _ => rfl) hret, curvesAvoiding_eq_card_comap]
    congr 1
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun x => ?_) fun _ _ => Iff.rfl)
    exact ⟨fun h y => by obtain ⟨_, x', rfl⟩ := y; exact h x',
      fun h x' => h ⟨φ x', x', rfl⟩⟩
  have hsum : ∑ i, (j i - m i) + ∑ i, m i = ∑ i, j i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
    exact le_of_le_of_eq (Finset.card_le_card (hT i)) (Finset.card_range _)
  have h1 := D.numCircles_cable_add_loops m
  have h2 := D.numCircles_cable_add_loops j
  rw [PD.bracketAt_eq_stateSumAt A (D.cable m) fun _ => 2, ← mul_assoc, ← mul_assoc, ← pow_add,
    ← pow_add, show ∑ i, (j i - (T i).card) + (D.cable m).loops =
      (D.cable j).loops + curvesAvoiding (D.cable j).edge (D.cable j).opp (Set.range φ) by
    change ∑ i, (j i - m i) + _ = _
    omega]

open Classical in
/-- The multi-bracket coloured by powers of `z - δ`, as a sum over the choices of copies. -/
theorem multiBracketAt_sub_loop_eq_sum (A : Rˣ) (D : PD) (o : D.Orientation)
    (j : D.Component → ℕ) :
    multiBracketAt A D
        (fun i => (X - C (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) ^ j i) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.cable j).loops *
        ∑ T ∈ Fintype.piFinset fun i => (Finset.range (j i)).powerset,
          (-1) ^ (∑ i, (j i - (T i).card)) *
            stateSumAt A (D.cable j).edge ((D.cable j).smooth fun _ => false)
              ((D.cable j).smooth fun _ => true) Prod.fst (passOn (fun _ => 2) Finset.univ)
              (liveWithin Prod.fst Finset.univ (Finset.univ.filter fun x =>
                D.cableIdx j o x ∈ T (D.componentOf (D.cableCoord j x).1))) := by
  set δ : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 with hδ
  rw [← multiBracketAt_of_subset A D _ (fun i => Finset.range (j i + 1)) fun i k hk => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    refine Polynomial.mem_support_iff.1 hk ?_
    rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (not_le.1 hlt),
      Nat.cast_zero, mul_zero]]
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
    (t := Fintype.piFinset fun i => Finset.range (j i + 1))
    (g := fun (T : D.Component → Finset ℕ) i => (T i).card) fun T hT => by
      simp only [Fintype.mem_piFinset, Finset.mem_powerset, Finset.mem_range] at hT ⊢
      exact fun i => Nat.lt_succ_of_le
        ((Finset.card_le_card (hT i)).trans (Finset.card_range _).le)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfib : ((Fintype.piFinset fun i => (Finset.range (j i)).powerset).filter
      fun T => (fun i => (T i).card) = m) =
      Fintype.piFinset fun i => (Finset.range (j i)).powersetCard (m i) := by
    ext T
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
      Finset.mem_powersetCard, funext_iff, forall_and]
  rw [hfib, Finset.sum_congr rfl fun T hT => show _ =
    (∏ i, (-δ) ^ (j i - m i)) * bracketAt A (D.cable m) from ?_]
  · rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, ← mul_assoc, Nat.cast_prod,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Finset.card_powersetCard, Finset.card_range,
      mul_comm]
  simp only [Fintype.mem_piFinset, Finset.mem_powersetCard] at hT
  have hm : (fun i => (T i).card) = m := funext fun i => (hT i).2
  subst hm
  rw [mul_left_comm, ← pow_mul_bracketAt_cable_card A D o fun i => (hT i).1, ← mul_assoc,
    Finset.prod_pow_eq_pow_sum, ← mul_pow, neg_one_mul]

open Classical in
/-- **Integrality of `v`-coloured links.**  For a planar diagram and `η` dividing `1 + A` the
multi-bracket with `(z - δ) ^ (j i)` on the component `i`, `δ = -A² - A⁻²`, is divisible by `η`
to the sum of the exponents. -/
theorem pow_dvd_multiBracketAt_sub_loop (A : Rˣ) {η : R} (hA : η ∣ 1 + (A : R)) (D : PD)
    (j : D.Component → ℕ) :
    η ^ (∑ i, j i) ∣ multiBracketAt A D
      (fun i => (X - C (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) ^ j i) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  rw [multiBracketAt_sub_loop_eq_sum A D o j]
  set U : (D.Component → Finset ℕ) → Finset (D.cable j).Dart := fun T =>
    Finset.univ.filter fun x => D.cableIdx j o x ∈ T (D.componentOf (D.cableCoord j x).1)
  by_cases hiso : ∃ i, (∀ d, D.componentOf d = i → ¬ D.InCable j d.1) ∧ 0 < j i
  · -- a circle without crossings: the terms cancel in pairs
    obtain ⟨i, hi, hji⟩ := hiso
    refine (dvd_zero _).trans (dvd_of_eq ?_)
    symm
    refine mul_eq_zero_of_right _ ?_
    refine Finset.sum_involution
      (fun T _ => Function.update T i (if 0 ∈ T i then (T i).erase 0 else insert 0 (T i)))
      ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hT
      set T' := Function.update T i (if 0 ∈ T i then (T i).erase 0 else insert 0 (T i)) with hT'
      have hle : ∀ k, (T k).card ≤ j k := fun k =>
        le_of_le_of_eq (Finset.card_le_card (hT k)) (Finset.card_range _)
      have hUU : U T' = U T := by
        refine Finset.filter_congr fun x _ => ?_
        rw [hT', Function.update_of_ne]
        exact fun h => hi _ h (D.inCable_cableCoord j x)
      change _ * stateSumAt _ _ _ _ _ _ (liveWithin _ _ (U T)) +
        _ * stateSumAt _ _ _ _ _ _ (liveWithin _ _ (U T')) = 0
      rw [hUU, ← add_mul]
      refine mul_eq_zero_of_left ?_ _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k => j k - (T' k).card) (Finset.mem_univ i),
        Finset.sum_congr rfl fun k hk => show j k - (T' k).card = j k - (T k).card by
          rw [hT', Function.update_of_ne (Finset.mem_erase.1 hk).1]]
      rw [hT', Function.update_self]
      by_cases h0 : 0 ∈ T i
      · rw [if_pos h0, Finset.card_erase_of_mem h0]
        have := hle i
        have hpos : 0 < (T i).card := Finset.card_pos.2 ⟨0, h0⟩
        rw [show j i - ((T i).card - 1) = j i - (T i).card + 1 by omega]
        ring
      · rw [if_neg h0, Finset.card_insert_of_notMem h0]
        have hlt : (T i).card < j i := by
          rcases (hle i).lt_or_eq with h | h
          · exact h
          · have e : T i = Finset.range (j i) :=
              Finset.eq_of_subset_of_card_le (hT i) (by rw [Finset.card_range, h])
            exact absurd (e ▸ Finset.mem_range.2 hji) h0
        rw [show j i - (T i).card = j i - ((T i).card + 1) + 1 by omega]
        ring
    · intro T _ _ h
      have := congrFun h i
      rw [Function.update_self] at this
      split_ifs at this with h0
      · exact Finset.notMem_erase 0 (T i) (this.symm ▸ h0)
      · exact h0 (this ▸ Finset.mem_insert_self 0 (T i))
    · intro T hT
      simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hT ⊢
      intro k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        split_ifs
        · exact (Finset.erase_subset _ _).trans (hT k)
        · exact Finset.insert_subset (Finset.mem_range.2 hji) (hT k)
      · rw [Function.update_of_ne hk]
        exact hT k
    · intro T _
      simp only [Function.update_self, Function.update_idem]
      refine funext fun k => ?_
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        by_cases h0 : 0 ∈ T k <;> simp [h0, Finset.insert_erase]
      · rw [Function.update_of_ne hk]
  -- every component that is drawn has a kept crossing
  have hcr : ∀ i, (∀ d, D.componentOf d = i → ¬ D.InCable j d.1) → j i = 0 := fun i h =>
    Nat.eq_zero_of_not_pos fun h0 => hiso ⟨i, h, h0⟩
  have hav : ∀ T : D.Component → Finset ℕ, (∀ i, T i ⊆ Finset.range (j i)) →
      curvesAvoiding (D.cable j).edge (D.cable j).opp (U T : Set (D.cable j).Dart) =
        ∑ i, (j i - (T i).card) := fun T hT => by
    rw [show (U T : Set (D.cable j).Dart) =
      {x | D.cableIdx j o x ∈ T (D.componentOf (D.cableCoord j x).1)} from by ext x; simp [U],
      D.curvesAvoiding_cable j o T hT]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hcr i h, Nat.zero_sub]
    · rfl
  have hN : curvesAvoiding (D.cable j).edge (D.cable j).opp
      ((∅ : Finset (D.cable j).Dart) : Set (D.cable j).Dart) = ∑ i, j i := by
    rw [show (∅ : Finset (D.cable j).Dart) = U fun _ => ∅ by ext x; simp [U],
      hav _ fun i => Finset.empty_subset _]
    simp
  rw [← hN]
  refine Dvd.dvd.mul_left ((pow_dvd_sublinkSum A hA (D.cable j) ∅).trans (dvd_of_eq ?_)) _
  unfold sublinkSum sublinkTerm
  rw [PD.triPairing_smooth_passOn_univ]
  refine (Finset.sum_bij' (fun T _ => U T) (fun V _ i => (Finset.range (j i)).filter fun k =>
    ∃ x ∈ V, D.componentOf (D.cableCoord j x).1 = i ∧ D.cableIdx j o x = k) ?_ ?_ ?_ ?_ ?_).symm
  · intro T _
    refine mem_saturatedOver.2 ⟨Finset.empty_subset _, fun x y hxy hx => ?_⟩
    obtain ⟨h1, h2⟩ := (PD.circleSetoid_cable_iff o x y).1 hxy
    simp only [U, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← h1, ← h2]
    exact hx
  · intro V _
    simp only [Fintype.mem_piFinset, Finset.mem_powerset]
    exact fun i => Finset.filter_subset _ _
  · intro T hT
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hT
    refine funext fun i => Finset.ext fun k => ?_
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨-, x, hx, rfl, rfl⟩
      exact hx
    · intro hk
      have hkj := Finset.mem_range.1 (hT i hk)
      refine ⟨hkj, ?_⟩
      by_cases h : ∀ d, D.componentOf d = i → ¬ D.InCable j d.1
      · rw [hcr i h] at hkj
        omega
      push Not at h
      obtain ⟨d, rfl, hd⟩ := h
      have hpos : 0 < D.strandMult j (D.rot d) := by
        have hall : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
        obtain ⟨c, a⟩ := d
        rcases hall (a + 1) with e | e | e | e <;> unfold PD.rot <;> rw [e]
        · exact hd.1
        · exact hd.2
        · rw [PD.strandMult_two]; exact hd.1
        · rw [PD.strandMult_three]; exact hd.2
      obtain ⟨x, h1, h2, -⟩ := D.exists_cableIdx_depth_eq j o d hkj hpos
      exact ⟨x, by rw [h1, h2]; exact hk, by rw [h1], h2⟩
  · intro V hV
    obtain ⟨-, hsat⟩ := mem_saturatedOver.1 hV
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨-, y, hy, h1, h2⟩
      exact hsat y x ((PD.circleSetoid_cable_iff o y x).2 ⟨h1, h2⟩) hy
    · exact fun hx => ⟨D.cableIdx_lt j o x, x, hx, rfl, rfl⟩
  · intro T hT
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hT
    rw [hav T hT]

end LinkPoly
