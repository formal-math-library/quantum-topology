/-
Positive tuples of flags: translates, subtuples, rotations and reversal.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Coordinate

/-!
# The symmetries of positive tuples of flags

A translate of a positive tuple, a subtuple, the tuple read backwards and the tuple with a cyclic
shift of its indices are positive.  The cyclic shift is the composite of two reflections of the
indices, `k ↦ 1 - k` and `k ↦ -k`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsPositiveTuple.comp_strictMono`: subtuples.
* `GarsideBaxter.HigherTeichmuller.IsPositiveTuple.reverse`: the reversal.
* `GarsideBaxter.HigherTeichmuller.IsPositiveTuple.rotate`: the cyclic shift.
-/

open scoped MatrixGroups
open Matrix FockGoncharov

namespace GarsideBaxter.HigherTeichmuller

variable {m n : ℕ} {F : Fin n → RealFlag m}

/-! ### Products of segments -/

/-- A product of a non-empty segment of totally positive unitriangular matrices is one. -/
theorem isTotallyPositiveUnipotent_segment {u : ℕ → GL (Fin m) ℝ}
    (hu : ∀ k, IsTotallyPositiveUnipotent (u k)) {a b : ℕ} (hab : a < b) :
    IsTotallyPositiveUnipotent
      (((List.range a).map u).prod⁻¹ * ((List.range b).map u).prod) := by
  induction hab with
  | refl => rw [List.prod_range_succ, inv_mul_cancel_left]; exact hu a
  | step _ ih =>
    rw [List.prod_range_succ, ← mul_assoc]
    exact IsTotallyPositiveUnipotent.mul ih (hu _)

/-- The partial products fix the standard flag. -/
theorem prod_range_map_smul_plusFlag {u : ℕ → GL (Fin m) ℝ}
    (hu : ∀ k, IsTotallyPositiveUnipotent (u k)) (j : ℕ) :
    ((List.range j).map u).prod • plusFlag m = plusFlag m := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.prod_range_succ, mul_smul, (smul_plusFlag_eq_self_iff _).2 (hu j).2.1, ih]

/-- A non-empty partial product is totally positive. -/
theorem isTotallyPositiveUnipotent_prod {u : ℕ → GL (Fin m) ℝ}
    (hu : ∀ k, IsTotallyPositiveUnipotent (u k)) {b : ℕ} (hb : 0 < b) :
    IsTotallyPositiveUnipotent ((List.range b).map u).prod := by
  simpa using isTotallyPositiveUnipotent_segment hu hb

/-- A tuple is positive if a frame carries it to `E⁺, E⁻, v₀ E⁻, v₁ E⁻, …` with `v₀` and all
`v_j⁻¹ v_(j+1)` totally positive. -/
theorem isPositiveTuple_of_coordinates {u₀ : GL (Fin m) ℝ} (hu₀ : IsTotallyPositiveUnipotent u₀)
    (g : GL (Fin m) ℝ) (v : ℕ → GL (Fin m) ℝ)
    (h0 : ∀ k : Fin n, (k : ℕ) = 0 → g • F k = plusFlag m)
    (h1 : ∀ k : Fin n, (k : ℕ) = 1 → g • F k = minusFlag m)
    (h2 : ∀ (k : Fin n) (j : ℕ), (k : ℕ) = j + 2 → g • F k = v j • minusFlag m)
    (hv0 : 2 < n → IsTotallyPositiveUnipotent (v 0))
    (hv : ∀ j, j + 3 < n → IsTotallyPositiveUnipotent ((v j)⁻¹ * v (j + 1))) :
    IsPositiveTuple F := by
  set u : ℕ → GL (Fin m) ℝ := fun j =>
    if j + 2 < n then (if j = 0 then v 0 else (v (j - 1))⁻¹ * v j) else u₀ with hu'
  have hprod : ∀ j, j + 2 < n → ((List.range (j + 1)).map u).prod = v j := fun j => by
    induction j with
    | zero => intro h; simp [hu', h]
    | succ j ih =>
      intro h
      rw [List.prod_range_succ, ih (by omega), hu']
      simp [h]
  refine ⟨g, u, fun j => ?_, fun k => ?_⟩
  · simp only [hu']
    split_ifs with h h'
    · exact hv0 (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact hv i (by omega)
    · exact hu₀
  · rcases hk : (k : ℕ) with _ | _ | j
    · simpa using h0 k hk
    · simpa using h1 k hk
    · rw [if_neg (by omega), show j + 1 + 1 - 1 = j + 1 from rfl, hprod j (by omega), h2 k j hk]

/-- A translate of a positive tuple is positive. -/
theorem IsPositiveTuple.smul (hF : IsPositiveTuple F) (g : GL (Fin m) ℝ) :
    IsPositiveTuple fun k => g • F k := by
  obtain ⟨h, u, hu, hF⟩ := hF
  exact ⟨h * g⁻¹, u, hu, fun k => by rw [mul_smul, inv_smul_smul, hF]⟩

/-- A subtuple containing the first flag is positive. -/
theorem comp_strictMono_of_zero (hF : IsPositiveTuple F) {l : ℕ} {f : Fin l → Fin n}
    (hf : StrictMono f) (h0 : ∀ i : Fin l, (i : ℕ) = 0 → (f i : ℕ) = 0) :
    IsPositiveTuple (F ∘ f) := by
  obtain ⟨g, u, hu, hF⟩ := hF
  set Q : ℕ → GL (Fin m) ℝ := fun j => ((List.range j).map u).prod
  set a : ℕ := if h : 1 < l then (f ⟨1, h⟩ : ℕ) - 1 else 0 with ha
  set b : ℕ → ℕ := fun j => if h : j + 2 < l then (f ⟨j + 2, h⟩ : ℕ) - 1 else 0 with hb
  have hlt : ∀ {i j : ℕ} (hi : i < l) (hj : j < l), i < j → (f ⟨i, hi⟩ : ℕ) < f ⟨j, hj⟩ :=
    fun hi hj hij => hf (by simpa [Fin.lt_def] using hij)
  refine isPositiveTuple_of_coordinates (hu 0) ((Q a)⁻¹ * g) (fun j => (Q a)⁻¹ * Q (b j))
    (fun k hk => ?_) (fun k hk => ?_) (fun k j hk => ?_) (fun hl => ?_) fun j hj => ?_
  · rw [Function.comp_apply, mul_smul, hF, if_pos (h0 k hk), inv_smul_eq_iff,
      prod_range_map_smul_plusFlag hu]
  · have h : (f ⟨0, k.pos⟩ : ℕ) < f k := hlt k.pos k.2 (by omega)
    rw [Function.comp_apply, mul_smul, hF, if_neg (by omega), inv_smul_eq_iff, ha,
      dif_pos (by omega), show (⟨1, by omega⟩ : Fin l) = k from Fin.ext hk.symm]
  · have h : (f ⟨0, k.pos⟩ : ℕ) < f k := hlt k.pos k.2 (by omega)
    rw [Function.comp_apply, mul_smul, hF, if_neg (by omega), mul_smul, hb]
    simp only [dif_pos (show j + 2 < l by omega),
      show (⟨j + 2, by omega⟩ : Fin l) = k from Fin.ext hk.symm]
    rfl
  · have h := hlt (i := 0) (j := 1) (by omega) (by omega) (by omega)
    have h' := hlt (i := 1) (j := 2) (by omega) (by omega) (by omega)
    refine isTotallyPositiveUnipotent_segment hu ?_
    rw [ha, hb]
    simp only [dif_pos (show 0 + 2 < l by omega), dif_pos (show 1 < l by omega)]
    exact Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.2 (by omega)) h'
  · have h := hlt (i := 0) (j := j + 2) (by omega) (by omega) (by omega)
    have h' := hlt (i := j + 2) (j := j + 1 + 2) (by omega) (by omega) (by omega)
    rw [show ((Q a)⁻¹ * Q (b j))⁻¹ * ((Q a)⁻¹ * Q (b (j + 1))) =
      (Q (b j))⁻¹ * Q (b (j + 1)) by group]
    refine isTotallyPositiveUnipotent_segment hu ?_
    rw [hb]
    simp only [dif_pos (show j + 2 < l by omega), dif_pos (show j + 1 + 2 < l by omega)]
    omega

/-- The reflection `k ↦ -k` of the indices keeps positivity. -/
theorem comp_neg (hF : IsPositiveTuple F) :
    IsPositiveTuple fun k : Fin n => F ⟨(n - k) % n, Nat.mod_lt _ k.pos⟩ := by
  obtain ⟨g, u, hu, hF⟩ := hF
  obtain ⟨s, hs, hs'⟩ := exists_alternating m
  set Q : ℕ → GL (Fin m) ℝ := fun j => ((List.range j).map u).prod
  refine isPositiveTuple_of_coordinates (hu 0) (s * ((Q (n - 2))⁻¹ * g))
    (fun j => s * ((Q (n - 2))⁻¹ * Q (n - 3 - j)) * s⁻¹)
    (fun k hk => ?_) (fun k hk => ?_) (fun k j hk => ?_) (fun hl => ?_) fun j hj => ?_
  · rw [mul_smul, mul_smul, hF, if_pos (by simp [hk]),
      show (Q (n - 2))⁻¹ • plusFlag m = plusFlag m from
        inv_smul_eq_iff.2 (prod_range_map_smul_plusFlag hu _).symm, smul_plusFlag_of_isDiag hs]
  · have := k.2
    have e : (n - (k : ℕ)) % n = n - 1 := by rw [hk, Nat.mod_eq_of_lt (by omega)]
    rw [mul_smul, mul_smul, hF]
    simp only [e]
    rw [if_neg (by omega), show n - 1 - 1 = n - 2 by omega, inv_smul_smul,
      smul_minusFlag_of_isDiag hs]
  · have := k.2
    have e : (n - (k : ℕ)) % n = n - 2 - j := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [mul_smul, mul_smul, hF]
    simp only [e]
    rw [if_neg (by omega), show n - 2 - j - 1 = n - 3 - j by omega, smul_smul (Q (n - 2))⁻¹,
      smul_smul_minusFlag_of_isDiag hs]
  · rw [show (Q (n - 2))⁻¹ * Q (n - 3 - 0) = ((Q (n - 3))⁻¹ * Q (n - 2))⁻¹ by
      rw [Nat.sub_zero]; group]
    exact isTotallyPositiveUnipotent_sign_conj_inv hs hs'
      (isTotallyPositiveUnipotent_segment hu (by omega))
  · rw [show (s * ((Q (n - 2))⁻¹ * Q (n - 3 - j)) * s⁻¹)⁻¹ *
        (s * ((Q (n - 2))⁻¹ * Q (n - 3 - (j + 1))) * s⁻¹) =
        s * ((Q (n - 3 - (j + 1)))⁻¹ * Q (n - 3 - j))⁻¹ * s⁻¹ by group]
    exact isTotallyPositiveUnipotent_sign_conj_inv hs hs'
      (isTotallyPositiveUnipotent_segment hu (by omega))

/-- The reflection `k ↦ 1 - k` of the indices keeps positivity. -/
theorem comp_one_sub (hF : IsPositiveTuple F) :
    IsPositiveTuple fun k : Fin n => F ⟨(n + 1 - k) % n, Nat.mod_lt _ k.pos⟩ := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rwa [show (fun k : Fin n => F ⟨(n + 1 - k) % n, Nat.mod_lt _ k.pos⟩) = F from
      funext fun k => congrArg F (Fin.ext (by
        have := k.2
        obtain rfl : n = 1 := by omega
        simp))]
  obtain ⟨g, u, hu, hF⟩ := hF
  set w : GL (Fin m) ℝ := revFrame
  set Q : ℕ → GL (Fin m) ℝ := fun j => ((List.range j).map u).prod
  have hv : ∀ j, ∃ v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent v ∧
      (0 < j → (w * Q j) • minusFlag m = v • minusFlag m) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨u 0, hu 0, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨v, hv, hv'⟩ := exists_coordinate_rev (isTotallyPositiveUnipotent_prod hu hj)
      exact ⟨v, hv, fun _ => hv'⟩
  choose v hvt hvf using hv
  have hwp : w • plusFlag m = minusFlag m := minusFlag_eq_smul_plusFlag.symm
  have hwn : w • minusFlag m = plusFlag m := by
    rw [← hwp, smul_smul, revFrame_mul_self, one_smul]
  refine isPositiveTuple_of_coordinates (hu 0) (w * g) (fun j => v (n - 2 - j))
    (fun k hk => ?_) (fun k hk => ?_) (fun k j hk => ?_) (fun _ => hvt _) fun j hj => ?_
  · have e : (n + 1 - (k : ℕ)) % n = 1 := by
      rw [hk, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hn]
    rw [mul_smul, hF]
    simp only [e]
    simpa using hwn
  · have e : (n + 1 - (k : ℕ)) % n = 0 := by rw [hk, Nat.add_sub_cancel, Nat.mod_self]
    rw [mul_smul, hF]
    simp only [e]
    simpa using hwp
  · have := k.2
    have e : (n + 1 - (k : ℕ)) % n = n - 1 - j := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [mul_smul, hF]
    simp only [e]
    rw [if_neg (by omega), show n - 1 - j - 1 = n - 2 - j by omega, smul_smul]
    exact hvf _ (by omega)
  · obtain ⟨i, hi⟩ : ∃ i, n - 2 - j = i + 1 := ⟨n - 3 - j, by omega⟩
    rw [hi, show n - 2 - (j + 1) = i by omega]
    refine isTotallyPositiveUnipotent_coordinate_step
      (isTotallyPositiveUnipotent_prod hu (b := i) (by omega)) (hu i) (hvt _) (hvt _)
      (hvf _ (by omega)) ?_
    rw [← List.prod_range_succ u i]
    exact hvf _ (Nat.succ_pos i)

/-- A cyclic shift of a positive tuple is positive. -/
theorem IsPositiveTuple.rotate (hF : IsPositiveTuple F) :
    IsPositiveTuple (F ∘ finRotate n) := by
  rw [show F ∘ finRotate n = fun k : Fin n => F ⟨(n + 1 - ((n - k) % n)) % n,
    Nat.mod_lt _ k.pos⟩ from funext fun k => congrArg F (Fin.ext ?_)]
  · exact comp_neg (comp_one_sub hF)
  have h := val_finRotate_pow 1 k
  rw [pow_one] at h
  rw [h]
  have := k.2
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
  · simp [hk]
  · rw [Nat.mod_eq_of_lt (show n - (k : ℕ) < n by omega),
      show n + 1 - (n - (k : ℕ)) = k + 1 by omega]

/-- An iterated cyclic shift of a positive tuple is positive. -/
theorem IsPositiveTuple.rotate_pow (hF : IsPositiveTuple F) (a : ℕ) :
    IsPositiveTuple (F ∘ ⇑((finRotate n) ^ a)) := by
  induction a with
  | zero => simpa using hF
  | succ a ih =>
    rw [pow_succ, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    exact IsPositiveTuple.rotate ih

/-- A positive tuple read backwards is positive. -/
theorem IsPositiveTuple.reverse (hF : IsPositiveTuple F) :
    IsPositiveTuple (F ∘ Fin.rev) := by
  rw [show F ∘ Fin.rev = (fun k : Fin n => F ⟨(n - k) % n, Nat.mod_lt _ k.pos⟩) ∘ finRotate n from
    funext fun k => congrArg F (Fin.ext ?_)]
  · exact IsPositiveTuple.rotate (comp_neg hF)
  have h := val_finRotate_pow 1 k
  rw [pow_one] at h
  simp only [h, Fin.val_rev]
  have := k.2
  rcases Nat.lt_or_ge ((k : ℕ) + 1) n with hk | hk
  · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
  · rw [show (k : ℕ) + 1 = n by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]

/-- A subtuple of a positive tuple is positive. -/
theorem IsPositiveTuple.comp_strictMono (hF : IsPositiveTuple F) {l : ℕ}
    {f : Fin l → Fin n} (hf : StrictMono f) : IsPositiveTuple (F ∘ f) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨g, u, hu, -⟩ := hF
    exact ⟨g, u, hu, fun k => k.elim0⟩
  set a : ℕ := (f ⟨0, hl⟩ : ℕ)
  have ha : ∀ i, a ≤ (f i : ℕ) := fun i => Fin.le_def.1 (hf.monotone (Fin.le_def.2 (Nat.zero_le _)))
  set f' : Fin l → Fin n := fun i => ⟨f i - a, (Nat.sub_le _ _).trans_lt (f i).2⟩
  rw [show F ∘ f = (F ∘ ⇑((finRotate n) ^ a)) ∘ f' from funext fun i => congrArg F (Fin.ext (by
    have := ha i
    rw [val_finRotate_pow]
    simp only [f']
    rw [Nat.sub_add_cancel this, Nat.mod_eq_of_lt (f i).2]))]
  refine comp_strictMono_of_zero (IsPositiveTuple.rotate_pow hF a) (fun i j hij => ?_)
    fun i hi => ?_
  · have := hf hij
    have := ha i
    simp only [f', Fin.lt_def] at *
    omega
  · simp only [f', show i = ⟨0, hl⟩ from Fin.ext hi]
    exact Nat.sub_self a

end GarsideBaxter.HigherTeichmuller
