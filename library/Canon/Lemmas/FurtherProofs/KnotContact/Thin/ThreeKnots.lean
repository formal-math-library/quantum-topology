/-
The letters of braid words respect the half turns over static strands.
-/
import Canon.Lemmas.Braid.StrandLayer
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage
import Mathlib.Data.List.ReduceOption

/-!
# Three knots

For braid words that close up to knots, the twists respect the half turns over the static strands.
A single letter is got from three such words: two of them differ by the letter, and the third one
shows that the rest respects the half turns.

## Main results

* `NgDGA.Twist.IsValid.of_mul_left`, `NgDGA.Twist.IsValid.of_mul_right`: valid units may be left
  out of a product.
* `KnotContact.Thin.isValid_blockTwist`: the letters.
-/

noncomputable section

namespace NgDGA.Twist.IsValid

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι}
  {t u : Twist R ι}

/-- The inverse of a valid twist is valid. -/
private theorem inv {t : (Twist R ι)ˣ} (ht : t.val.IsValid w) : (t⁻¹).val.IsValid w := by
  set u : Twist R ι := (t⁻¹).val
  have h' : u * t.val = 1 := t.inv_mul
  have h : t.val * u = 1 := t.mul_inv
  have hφ (M : Matrix ι ι (CordAlg R ι)) : (M.map t.val.φ).map u.φ = M := by
    rw [Matrix.map_map]
    ext i j
    exact congrArg (fun f : CordAlg R ι →ₐ[R] CordAlg R ι => f (M i j)) (congrArg φ h')
  have hL : u.L * t.val.L.map u.φ = 1 := by
    have h2 := congrArg (fun M : Matrix ι ι (CordAlg R ι) => M.map u.φ) (congrArg L h)
    simpa [mul_L, Matrix.map_mul, hφ] using h2
  have hR : t.val.R'.map u.φ * u.R' = 1 := by
    have h2 := congrArg (fun M : Matrix ι ι (CordAlg R ι) => M.map u.φ) (congrArg R' h)
    simpa [mul_R', Matrix.map_mul, hφ] using h2
  have key (M : Matrix ι ι (CordAlg R ι)) (hM : M.map t.val.φ = t.val.L * M * t.val.R') :
      M.map u.φ = u.L * M * u.R' := by
    have h1 := congrArg (fun M : Matrix ι ι (CordAlg R ι) => M.map u.φ) hM
    simp only [Matrix.map_mul, hφ] at h1
    calc M.map u.φ = u.L * t.val.L.map u.φ * M.map u.φ * (t.val.R'.map u.φ * u.R') := by
          rw [hL, hR, one_mul, mul_one]
      _ = u.L * (t.val.L.map u.φ * M.map u.φ * t.val.R'.map u.φ) * u.R' := by
          simp only [Matrix.mul_assoc]
      _ = u.L * M * u.R' := by rw [← h1]
  exact ⟨key _ ht.mapA, key _ ht.mapH⟩

/-- A valid unit may be left out on the left. -/
theorem of_mul_left (h : (t * u).IsValid w) (ht : t.IsValid w) (ht' : IsUnit t) : u.IsValid w := by
  obtain ⟨t, rfl⟩ := ht'
  simpa using (inv ht).mul h

/-- A valid unit may be left out on the right. -/
theorem of_mul_right (h : (t * u).IsValid w) (hu : u.IsValid w) (hu' : IsUnit u) :
    t.IsValid w := by
  obtain ⟨u, rfl⟩ := hu'
  simpa using h.mul (inv hu)

end NgDGA.Twist.IsValid

namespace KnotContact.Thin

open Braid NgDGA

variable {n : ℕ}

/-! ### Words that close up to knots -/

/-- A word that moves the first strand over all others. -/
private theorem exists_word {m : ℕ} (hm : m < n) : ∃ z : List (Fin (n - 1) × Bool), z.length = m ∧
    ∀ i : Fin n, (strandPerm z i).val = if i.val = 0 then m else if i.val ≤ m then i.val - 1
      else i.val := by
  induction m with
  | zero =>
    refine ⟨[], rfl, fun i => ?_⟩
    rw [strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    obtain ⟨z, hz, hz'⟩ := ih (by omega)
    refine ⟨z ++ [(⟨m, by omega⟩, true)], by simp [hz], fun i => ?_⟩
    rw [strandPerm_append, strandPerm_cons, strandPerm_nil, one_mul, Equiv.Perm.mul_apply,
      adjSwap_val, hz']
    dsimp only
    split_ifs <;> omega

/-- A permutation that moves all points one step down is a cycle. -/
private theorem sameCycle_of_val {ζ : Equiv.Perm (Fin n)}
    (hζ : ∀ i : Fin n, (ζ i).val = if i.val = 0 then n - 1 else i.val - 1) (i j : Fin n) :
    ζ.SameCycle i j := by
  have key (k : ℕ) (i : Fin n) (hi : i.val = k) : ζ.SameCycle i ⟨0, i.pos⟩ := by
    induction k generalizing i with
    | zero => exact (Fin.ext hi : i = ⟨0, i.pos⟩).sameCycle ζ
    | succ k ih =>
      exact .trans ⟨1, zpow_one ζ ▸ rfl⟩ (ih (ζ i) (by rw [hζ, if_neg (by omega)]; omega))
  exact (key _ i rfl).trans (key _ j rfl).symm

/-- The square of such a permutation for even `n` has two cycles, which a letter joins. -/
private theorem sameCycle_mul_adjSwap_mul (hn : Even n) {ζ : Equiv.Perm (Fin n)}
    (hζ : ∀ i : Fin n, (ζ i).val = if i.val = 0 then n - 1 else i.val - 1) (k : Fin (n - 1))
    (i j : Fin n) : (ζ * BraidGroup.adjSwap n k * ζ).SameCycle i j := by
  obtain ⟨x, hx⟩ : ∃ x : Fin n, x.val = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
  have hs : BraidGroup.adjSwap n k = Equiv.swap x y := by
    rw [BraidGroup.adjSwap]
    congr 1 <;> exact Fin.ext (by simp [hx, hy])
  set f := ζ * ζ with hf
  have hfv (u : Fin n) : (f u).val = if u.val = 0 then n - 2 else if u.val = 1 then n - 1 else
      u.val - 2 := by
    have := u.2
    rw [hf, Equiv.Perm.mul_apply, hζ, hζ]
    split_ifs <;> omega
  obtain ⟨m, rfl⟩ := hn
  have h1 : ¬f.SameCycle x y := fun h => by
    have h2 : x.val % 2 = y.val % 2 := Equiv.Perm.sameCycle_setoid_le_of_step f
      (Setoid.ker fun i : Fin (m + m) => i.val % 2) (fun u => by
        have := u.2
        change u.val % 2 = (f u).val % 2
        rw [hfv]
        split_ifs <;> omega) h
    omega
  have h2 := Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle f h1
  have h3 (u v : Fin (m + m)) (h : f.SameCycle u v) : (Equiv.swap x y * f).SameCycle u v := by
    refine Equiv.Perm.sameCycle_setoid_le_of_step f
      (Equiv.Perm.SameCycle.setoid (Equiv.swap x y * f)) (fun u => ?_) h
    have h4 : (Equiv.swap x y * f).SameCycle u (Equiv.swap x y (f u)) := ⟨1, by simp⟩
    by_cases hux : f u = x
    · rw [hux, Equiv.swap_apply_left] at h4
      exact hux ▸ h4.trans h2.symm
    by_cases huy : f u = y
    · rw [huy, Equiv.swap_apply_right] at h4
      exact huy ▸ h4.trans h2
    · rwa [Equiv.swap_apply_of_ne_of_ne hux huy] at h4
  have h4 (k : ℕ) : ∀ u v : Fin (m + m), u.val = k → v.val = k % 2 → f.SameCycle u v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u v hu hv
      rcases lt_or_ge k 2 with h | h
      · exact (Fin.ext (by omega) : u = v).sameCycle f
      · exact .trans ⟨1, zpow_one f ▸ rfl⟩ (ih (k - 2) (by omega) (f u) v
          (by rw [hfv, if_neg (by omega), if_neg (by omega), hu]) (by omega))
  have h5 (u : Fin (m + m)) : (Equiv.swap x y * f).SameCycle u x := by
    have hu := h4 _ u ⟨u.val % 2, by omega⟩ rfl rfl
    by_cases h : u.val % 2 = x.val % 2
    · exact h3 _ _ (hu.trans (h4 _ x _ rfl h).symm)
    · exact (h3 _ _ (hu.trans (h4 _ y _ rfl (by dsimp only; omega)).symm)).trans h2.symm
  rw [hs, show ζ * Equiv.swap x y * ζ = ζ * (Equiv.swap x y * f) * ζ⁻¹ by
    rw [hf]; group, Equiv.Perm.sameCycle_conj]
  exact (h5 _).trans (h5 _).symm

/-! ### The twists of the words -/

variable {τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)} {q : ℕ}

/-- The twist of blocks that begin with the block `s`. -/
private def twistFrom (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (q s : ℕ) (β : Blocks n) :
    Twist ℤ (Fin n) :=
  (β.mapIdx fun j x => x.elim 1 (blockTwist τ q (s + j))).reverse.prod

private theorem twist_eq (β : Blocks n) : β.twist τ q = twistFrom τ q 0 β := by
  simp [Blocks.twist, twistFrom]

private theorem twistFrom_append (s : ℕ) (β β' : Blocks n) : twistFrom τ q s (β ++ β') =
    twistFrom τ q (s + β.length) β' * twistFrom τ q s β := by
  rw [twistFrom, List.mapIdx_append, List.reverse_append, List.prod_append]
  simp only [twistFrom, add_assoc, add_comm β.length]

private theorem twistFrom_replicate (s k : ℕ) : twistFrom τ q s (.replicate k none) = 1 := by
  refine List.prod_eq_one fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 (List.mem_reverse.1 ht)
  simp

private theorem isUnit_blockTwist (hτ : ∀ k g, IsUnit (τ k g)) (j : ℕ) (g : Fin (n - 1) × Bool) :
    IsUnit (blockTwist τ q j g) := by
  refine ((Group.isUnit _).map (permTwist ℤ)).mul (List.prod_isUnit fun t ht => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
  exact hτ _ _

private theorem isUnit_twistFrom (hτ : ∀ k g, IsUnit (τ k g)) (s : ℕ) (β : Blocks n) :
    IsUnit (twistFrom τ q s β) := by
  refine List.prod_isUnit fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 (List.mem_reverse.1 ht)
  cases β[i] with
  | none => exact isUnit_one
  | some g => exact isUnit_blockTwist hτ _ g

/-- **Three knots.**  If the twists of all words that close up to knots respect a weight, then so do
the twists of their letters.  The first `K` blocks and the last `K` ones are empty. -/
theorem isValid_blockTwist (hn : Even n) {w : Weight ℤ (Fin n)} (hτ : ∀ k g, IsUnit (τ k g))
    {K M : ℕ} (h : ∀ β : Blocks n, β.length = M →
      (∀ k, k < K ∨ M ≤ k + K → β.getD k none = none) → (∀ i j, (β.slot M).SameCycle i j) →
      (β.twist τ q).IsValid w) {j : ℕ} (hj : K + n ≤ j + 1) (hj' : j + n + K < M)
    (g : Fin (n - 1) × Bool) : (blockTwist τ q j g).IsValid w := by
  have hg := g.1.2
  have key (a b c : ℕ) (β β' : Blocks n) (ha : K ≤ a) (hb : a + β.length = b) (hc : K ≤ c)
      (hM : b + β'.length + c = M)
      (hβ : ∀ i j, (strandPerm β'.reduceOption * strandPerm β.reduceOption).SameCycle i j) :
      (twistFrom τ q b β' * twistFrom τ q a β).IsValid w := by
    subst hb
    have h1 := h (.replicate a none ++ (β ++ (β' ++ .replicate c none))) (by simp; omega) ?_ ?_
    · rwa [twist_eq, twistFrom_append, twistFrom_append, twistFrom_append, twistFrom_replicate,
        twistFrom_replicate, one_mul, mul_one, List.length_replicate, zero_add] at h1
    · rintro k (hk | hk)
      · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate _ (by omega)]
      · rw [← List.append_assoc, ← List.append_assoc,
          List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_replicate]
        split_ifs <;> rfl
    · intro i k
      rw [Blocks.slot, List.take_of_length_le (by simp; omega)]
      simpa [List.reduceOption_append, strandPerm_append] using hβ i k
  obtain ⟨z, hz, hz'⟩ := exists_word (n := n) (m := n - 1) (by omega)
  have hz' (i : Fin n) : (strandPerm z i).val = if i.val = 0 then n - 1 else i.val - 1 := by
    rw [hz', if_pos (by omega : i.val ≤ n - 1)]
  have hr : (z.map some).reduceOption = z := by simp [List.reduceOption, List.filterMap_map]
  have hW := key (j - (n - 1)) (j + 1) (M - j - 1 - n) (z.map some ++ [none]) (some g :: z.map some)
    (by omega) (by simp [hz]; omega) (by omega) (by simp [hz]; omega) (by
      simpa [hr, List.reduceOption_append] using sameCycle_mul_adjSwap_mul hn hz' g.1)
  have hZ := key (j - (n - 1)) (j + 1) (M - j - 1) (z.map some ++ [none]) []
    (by omega) (by simp [hz]; omega) (by omega) (by simp; omega) (by
      simpa [hr, List.reduceOption_append] using sameCycle_of_val hz')
  have hG := key j (j + 1) (M - j - 1 - n) [some g] (some g :: z.map some)
    (by omega) rfl (by omega) (by simp [hz]; omega) (by
      have h1 : BraidGroup.adjSwap n g.1 * BraidGroup.adjSwap n g.1 = 1 := Equiv.swap_mul_self _ _
      simpa [hr, mul_assoc, h1] using sameCycle_of_val hz')
  rw [← List.replicate_zero (a := none), twistFrom_replicate, one_mul] at hZ
  have h1 := hG.of_mul_left (hW.of_mul_right hZ (isUnit_twistFrom hτ _ _)) (isUnit_twistFrom hτ _ _)
  simpa [twistFrom] using h1

end KnotContact.Thin
