/-
Rows of spins held fixed in the random-bond Ising model on the Nishimori line.
-/
import Canon.Lemmas.Checks.ToricThreshold
import Canon.Lemmas.FurtherNotions.ToricCode.FixedSpins
import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation

/-!
# Fixed rows of spins on the Nishimori line

Two rows of spins of the `L × L` torus are held fixed, each with parallel spins. Where the
random-bond Ising model is ordered, in the sense that the free energy of every domain wall around
the torus diverges in probability, the two rows are parallel: the partition function with opposite
rows, divided by the partition function with parallel rows, tends to zero in probability, at
whatever distance the rows are. So the mean correlation of the two rows tends to one.

## Main definitions

* `FurtherNotions.ToricCode.fixedRowsPartition`: the partition function with two rows of fixed spins.
* `FurtherNotions.ToricCode.rowCorrelation`: the correlation of two fixed rows.
* `FurtherNotions.ToricCode.meanRowCorrelation`: its mean over the bonds, on the Nishimori line.

## Main results

* `FurtherNotions.ToricCode.tendsto_fixedRowsPartition`: fixed rows are parallel in an ordered model.
* `FurtherNotions.ToricCode.tendsto_meanRowCorrelation`: their mean correlation tends to one.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Finset Filter Topology Checks.ToricThreshold
open scoped Classical

namespace FurtherNotions.ToricCode

variable (L : ℕ) [NeZero L]

/-- The partition function of the random-bond Ising model with two rows of spins held fixed: the
spins of the row `0` are up, and those of the row `k` are equal to `s`. -/
noncomputable def fixedRowsPartition (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (k : ZMod L)
    (s : ℤˣ) : ℝ :=
  ∑ σ : ZMod L × ZMod L → ℤˣ with ∀ x, σ (x, 0) = 1 ∧ σ (x, k) = s, Real.exp (β * ∑ e,
    (((τ e * σ (ToricCode.edgeFaces L e).1 * σ (ToricCode.edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ))

/-- The correlation of two fixed rows of spins: the thermal mean of the product of a spin of the row
`0` and a spin of the row `k`, when the spins of each of the two rows are held parallel to each
other. -/
noncomputable def rowCorrelation (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (k : ZMod L) : ℝ :=
  (fixedRowsPartition L β τ k 1 - fixedRowsPartition L β τ k (-1)) /
    (fixedRowsPartition L β τ k 1 + fixedRowsPartition L β τ k (-1))

/-- The correlation of two fixed rows of spins on the Nishimori line, averaged over independent
bonds that are negative with probability `p`. -/
noncomputable def meanRowCorrelation (p : ℝ) (k : ZMod L) : ℝ :=
  ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
    rowCorrelation L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) k

variable {L}

/-- The bonds between the two sides of a set of faces, as a homomorphism. -/
def bonds : (ZMod L × ZMod L → ZMod 2) →+ (ZMod L × ZMod L × Fin 2 → ZMod 2) where
  toFun x e := x (ToricCode.edgeFaces L e).1 + x (ToricCode.edgeFaces L e).2
  map_zero' := funext fun _ => add_zero 0
  map_add' _ _ := funext fun _ => add_add_add_comm _ _ _ _

/-- The sets of faces without faces in the rows `0` and `k`. -/
def offRows (k : ZMod L) : AddSubgroup (ZMod L × ZMod L → ZMod 2) where
  carrier := {x | ∀ a, x (a, 0) = 0 ∧ x (a, k) = 0}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' hx hy a := by simp [hx a, hy a]
  neg_mem' hx a := by simp [hx a]

/-- A partition function is not negative. -/
theorem fixedRowsPartition_nonneg {β : ℝ} {τ : ZMod L × ZMod L × Fin 2 → ℤˣ} (k : ZMod L) (s : ℤˣ) :
    0 ≤ fixedRowsPartition L β τ k s :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- The partition function with parallel rows is positive. -/
theorem fixedRowsPartition_one_pos {β : ℝ} {τ : ZMod L × ZMod L × Fin 2 → ℤˣ} (k : ZMod L) :
    0 < fixedRowsPartition L β τ k 1 :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨1, by simp⟩

/-- The Boltzmann weight of a chain of negative bonds with all spins up. -/
noncomputable def boltzmann (β : ℝ) (c : ZMod L × ZMod L × Fin 2 → ZMod 2) : ℝ :=
  Real.exp (β * ∑ e, ((ToricCode.bondSigns L c e : ℤ) : ℝ))

/-- The set of the faces in the rows from `k` on. -/
def upperRows (k : ZMod L) (f : ZMod L × ZMod L) : ZMod 2 := if k.val ≤ f.2.val then 1 else 0

omit [NeZero L] in
/-- The row `0` is not among the rows from `k` on. -/
theorem upperRows_zero {k : ZMod L} (hk : k ≠ 0) (a : ZMod L) : upperRows k (a, 0) = 0 :=
  if_neg (by simpa using hk)

omit [NeZero L] in
/-- The row `k` is the first of the rows from `k` on. -/
theorem upperRows_self (k a : ZMod L) : upperRows k (a, k) = 1 := if_pos le_rfl

variable {β : ℝ} (c : ZMod L × ZMod L × Fin 2 → ZMod 2)

/-- Reversing spins is reversing the bonds at their sides. -/
theorem exp_eq_boltzmann (x : ZMod L × ZMod L → ZMod 2) :
    Real.exp (β * ∑ e, (((ToricCode.bondSigns L c e * sgn (x (ToricCode.edgeFaces L e).1) *
      sgn (x (ToricCode.edgeFaces L e).2) : ℤˣ) : ℤ) : ℝ)) = boltzmann β (c + bonds x) := by
  have h : ∀ a u v : ZMod 2, sgn a * sgn u * sgn v = sgn (a + (u + v)) := by decide
  simp only [boltzmann]
  congr 2
  exact sum_congr rfl fun e _ => congrArg (fun a : ℤˣ => ((a : ℤ) : ℝ)) (h _ _ _)

/-- The partition function is the weight of a class. -/
theorem randomBondPartition_eq :
    ToricCode.randomBondPartition L β (ToricCode.bondSigns L c) =
      orbitWeight (boltzmann β) bonds ⊤ c := by
  rw [ToricCode.randomBondPartition, orbitWeight, ← Equiv.sum_comp spinEquiv]
  simp only [AddSubgroup.mem_top, filter_true]
  exact sum_congr rfl fun x _ => exp_eq_boltzmann c x

/-- The partition function with parallel rows is the weight of a smaller class. -/
theorem fixedRowsPartition_one (k : ZMod L) :
    fixedRowsPartition L β (ToricCode.bondSigns L c) k 1 =
      orbitWeight (boltzmann β) bonds (offRows k) c := by
  have h : ∀ a : ZMod 2, a = 0 ↔ sgn a = 1 := by decide
  refine (sum_equiv spinEquiv (fun x => ?_) fun x _ => (exp_eq_boltzmann c x).symm).symm
  simp only [mem_filter, mem_univ, true_and]
  exact forall_congr' fun a => and_congr (h _) (h _)

/-- The partition function with opposite rows is that with parallel rows and the bonds at the sides
of the rows between them reversed. -/
theorem fixedRowsPartition_neg_one {k : ZMod L} (hk : k ≠ 0) :
    fixedRowsPartition L β (ToricCode.bondSigns L c) k (-1) =
      orbitWeight (boltzmann β) bonds (offRows k) (c + bonds (upperRows k)) := by
  have h : ∀ a : ZMod 2, a = 0 ↔ sgn (1 + a) = -1 := by decide
  have h' : ∀ a : ZMod 2, a = 0 ↔ sgn (0 + a) = 1 := by decide
  refine (sum_equiv ((Equiv.addLeft (upperRows k)).trans spinEquiv) (fun x => ?_)
    fun x _ => ?_).symm
  · simp only [mem_filter, mem_univ, true_and]
    refine forall_congr' fun a => and_congr ?_ ?_
    · refine (h' (x (a, 0))).trans ?_
      change _ ↔ sgn (upperRows k (a, 0) + x (a, 0)) = 1
      rw [upperRows_zero hk]
    · refine (h (x (a, k))).trans ?_
      change _ ↔ sgn (upperRows k (a, k) + x (a, k)) = -1
      rw [upperRows_self]
  · rw [add_assoc, ← map_add]
    exact (exp_eq_boltzmann c _).symm

/-- The row below a row, and its place. -/
theorem upperRows_sub_one {k b : ZMod L} (hk : k ≠ 0) (a : ZMod L) :
    (b = 0 ∧ upperRows k (a, b) = 0 ∧ upperRows k (a, b - 1) = 1) ∨
      b ≠ 0 ∧ (upperRows k (a, b) = upperRows k (a, b - 1) ∨
        b = k ∧ upperRows k (a, b) = 1 ∧ upperRows k (a, b - 1) = 0) := by
  have hL : L ≠ 1 := by
    rintro rfl
    exact hk (Subsingleton.elim _ _)
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero (by simpa using hk)
  have hkL := k.val_lt
  simp only [upperRows]
  rcases eq_or_ne b 0 with rfl | hb
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    refine Or.inl ⟨rfl, if_neg (by simpa using hk), if_pos ?_⟩
    rw [zero_sub, ZMod.val_neg_one]
    omega
  · have hb0 : 0 < b.val := Nat.pos_of_ne_zero (by simpa using hb)
    have h1 : (b - 1).val = b.val - 1 := by
      rw [ZMod.val_sub (by rw [ZMod.val_one'' hL]; exact hb0), ZMod.val_one'' hL]
    refine Or.inr ⟨hb, ?_⟩
    rw [h1]
    rcases lt_trichotomy b.val k.val with h | h | h
    · exact Or.inl (by rw [if_neg (by omega), if_neg (by omega)])
    · exact Or.inr ⟨ZMod.val_injective L h, if_pos h.ge, if_neg (by omega)⟩
    · exact Or.inl (by rw [if_pos (by omega), if_pos (by omega)])

/-- **The two sides of the rows are independent**: with both rows held fixed, the weight with the
rows opposite is determined by those with one wall on either side. -/
theorem orbitWeight_mul {k : ZMod L} (hk : k ≠ 0) :
    orbitWeight (boltzmann β) bonds (offRows k) (c + bonds (upperRows k)) *
        orbitWeight (boltzmann β) bonds (offRows k) c =
      orbitWeight (boltzmann β) bonds (offRows k) (c + ToricCode.horizontalCycle L) *
        orbitWeight (boltzmann β) bonds (offRows k)
          (c + (ToricCode.horizontalCycle L + bonds (upperRows k))) := by
  set s := upperRows k with hs
  simp only [orbitWeight, sum_mul_sum, ← sum_product']
  let F : (ZMod L × ZMod L → ZMod 2) × (ZMod L × ZMod L → ZMod 2) →
      (ZMod L × ZMod L → ZMod 2) × (ZMod L × ZMod L → ZMod 2) := fun x =>
    (fun f => if s f = 1 then x.1 f else x.2 f, fun f => if s f = 1 then x.2 f else x.1 f)
  have hF : Function.Involutive F := fun x => by
    refine Prod.ext (funext fun f => ?_) (funext fun f => ?_) <;> simp only [F] <;> split_ifs <;>
      rfl
  have h0 : ∀ a, s (a, 0) = 0 := upperRows_zero hk
  have h1 : ∀ a, s (a, k) = 1 := upperRows_self k
  refine sum_equiv hF.toPerm (fun x => ?_) fun x hx => ?_
  · have h : ∀ y : ZMod L × ZMod L → ZMod 2, y ∈ offRows k ↔ ∀ a, y (a, 0) = 0 ∧ y (a, k) = 0 :=
      fun y => Iff.rfl
    simp only [mem_product, mem_filter, mem_univ, true_and, h, Function.Involutive.coe_toPerm, F,
      h0, h1, zero_ne_one, if_false, if_true, ← forall_and]
    exact forall_congr' fun a => by tauto
  · obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    replace hx1 : ∀ a, x.1 (a, 0) = 0 ∧ x.1 (a, k) = 0 := (mem_filter.1 hx1).2
    replace hx2 : ∀ a, x.2 (a, 0) = 0 ∧ x.2 (a, k) = 0 := (mem_filter.1 hx2).2
    simp only [boltzmann, ← Real.exp_add, ← mul_add, ← sum_add_distrib]
    congr 2
    have key : ∀ (p q r t : ZMod L × ZMod L × Fin 2 → ZMod 2) (e : ZMod L × ZMod L × Fin 2),
        p e = r e ∧ q e = t e ∨ p e = t e ∧ q e = r e →
          ((ToricCode.bondSigns L p e : ℤ) : ℝ) + ((ToricCode.bondSigns L q e : ℤ) : ℝ) =
            ((ToricCode.bondSigns L r e : ℤ) : ℝ) + ((ToricCode.bondSigns L t e : ℤ) : ℝ) := by
      rintro p q r t e (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp only [ToricCode.bondSigns, h, h']
      exact add_comm _ _
    refine sum_congr rfl fun e he => key _ _ _ _ _ ?_
    clear he
    obtain ⟨a, b, d⟩ := e
    have hb : ∀ y : ZMod L × ZMod L → ZMod 2, bonds y (a, b, 0) = y (a, b) + y (a, b - 1) ∧
        bonds y (a, b, 1) = y (a, b) + y (a - 1, b) := fun y => ⟨rfl, rfl⟩
    have hst : s (a - 1, b) = s (a, b) := rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    revert d
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [Pi.add_apply, hb, ToricCode.horizontalCycle, Function.Involutive.coe_toPerm, F]
      rcases upperRows_sub_one (b := b) hk a with ⟨rfl, h, h'⟩ | ⟨hb0, h | ⟨rfl, h, h'⟩⟩
      · rw [zero_sub] at h'
        exact Or.inl (by simp [hs, h, h', hx1, hx2, h2])
      · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (s (a, b - 1)) with h' | h'
        · exact Or.inr (by simp [hs ▸ h, h', hb0])
        · exact Or.inl (by simp [hs ▸ h, h', hb0, h2])
      · exact Or.inr (by simp [hs, h, h', hx1, hx2, hb0])
    · simp only [Pi.add_apply, hb, ToricCode.horizontalCycle, Function.Involutive.coe_toPerm, F,
        hst]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (s (a, b)) with h | h <;> simp [h, h2]

/-- The share of opposite rows is at most that of one wall on either side. -/
theorem share_le {a b d m : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : m * a = b * d) :
    m / (a + m) ≤ b / (a + b) + d / (a + d) := by
  have hm' : m = b * d / a := (eq_div_iff ha.ne').2 hm
  rw [hm', div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  rw [show a + b * d / a = (a ^ 2 + b * d) / a by field_simp, div_mul_eq_mul_div, mul_div_assoc',
    div_le_div_iff_of_pos_right ha]
  nlinarith [mul_pos ha hb, mul_pos ha hd, mul_pos hb hd, mul_pos (mul_pos ha hb) hd,
    mul_pos (pow_pos ha 3) hb, mul_pos (pow_pos ha 3) hd, sq_nonneg (b * d)]

omit [NeZero L] in
/-- The signs of a sum of chains are the products of the signs. -/
theorem bondSigns_add (c z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ToricCode.bondSigns L (c + z) = ToricCode.bondSigns L c * ToricCode.bondSigns L z :=
  funext fun e => (by decide : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b) (c e) (z e)

/-- On the Nishimori line the probability of a chain is its Boltzmann weight up to a constant. -/
theorem exists_bernoulliWeight_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ K > 0, ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
      ToricCode.bernoulliWeight p c = K * boltzmann (ToricCode.nishimoriCoupling p) c := by
  obtain ⟨hplus, hminus⟩ := exp_nishimoriCoupling_mul h0 h1
  refine ⟨Real.sqrt (p * (1 - p)) ^ Fintype.card (ZMod L × ZMod L × Fin 2),
    pow_pos (Real.sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))) _, fun c => ?_⟩
  rw [boltzmann, mul_sum, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rcases eq_or_ne (c e) 0 with h | h
  · simpa [h, ToricCode.bondSigns, mul_comm] using hplus.symm
  · simpa [h, ToricCode.bondSigns, mul_comm] using hminus.symm

/-- Where the model is ordered the class of a wall around the torus has a negligible share. -/
theorem tendsto_wallShare {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (h : ToricCode.IsNishimoriOrdered p) :
    Tendsto (fun n : ℕ => ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2,
      ToricCode.bernoulliWeight p c *
        (orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤
            (c + ToricCode.horizontalCycle (n + 2)) /
          (orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤ c +
            orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤
              (c + ToricCode.horizontalCycle (n + 2))))) atTop (𝓝 0) := by
  set W : (n : ℕ) → (ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2) → ℝ :=
    fun n => orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤ with hW
  have hpos : ∀ n c, 0 < W n c := fun n => orbitWeight_pos _ _ fun _ => Real.exp_pos _
  have hw : ∀ (n : ℕ) (c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2),
      0 ≤ ToricCode.bernoulliWeight p c := fun n => bernoulliWeight_nonneg h0.le h1.le
  refine (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le ?_,
    fun ε hε => ?_⟩)
  · exact sum_nonneg fun c _ => mul_nonneg (hw n c) (div_pos (hpos _ _)
      (add_pos (hpos _ _) (hpos _ _))).le
  set M := -Real.log (ε / 3) with hM
  filter_upwards [(h.2 ⟨h0, h1⟩ M).2.eventually
    (eventually_gt_nhds (show 1 - ε / 3 < 1 by linarith))] with n hn
  have hterm : ∀ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2,
      ToricCode.bernoulliWeight p c * (W n (c + ToricCode.horizontalCycle (n + 2)) /
        (W n c + W n (c + ToricCode.horizontalCycle (n + 2)))) ≤
      ToricCode.bernoulliWeight p c * (ε / 3) + (ToricCode.bernoulliWeight p c -
        if M < ToricCode.cheapestDomainWall (n + 2) p (ToricCode.bondSigns (n + 2) c) then
          ToricCode.bernoulliWeight p c else 0) := fun c => by
    have hsum := add_pos (hpos n c) (hpos n (c + ToricCode.horizontalCycle (n + 2)))
    split_ifs with hc
    · rw [sub_self, add_zero]
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hsum).2 ?_) (hw n c)
      have h1 := hc.trans_le (min_le_left _ _)
      rw [ToricCode.domainWallFreeEnergy, ← bondSigns_add, randomBondPartition_eq,
        randomBondPartition_eq, ← Real.log_div (hpos n _).ne' (hpos n _).ne',
        Real.lt_log_iff_exp_lt (div_pos (hpos n _) (hpos n _)), lt_div_iff₀ (hpos n _), hM,
        Real.exp_neg, Real.exp_log (by linarith), inv_mul_lt_iff₀ (by linarith)] at h1
      have := mul_pos (show 0 < ε / 3 by linarith) (hpos n (c + ToricCode.horizontalCycle (n + 2)))
      rw [mul_add]
      exact (h1.trans (lt_add_of_pos_right _ this)).le
    · rw [sub_zero]
      have h1 : W n (c + ToricCode.horizontalCycle (n + 2)) /
          (W n c + W n (c + ToricCode.horizontalCycle (n + 2))) ≤ 1 :=
        (div_le_one hsum).2 (le_add_of_nonneg_left (hpos n c).le)
      have := mul_le_mul_of_nonneg_left h1 (hw n c)
      have := mul_nonneg (hw n c) (show 0 ≤ ε / 3 by linarith)
      linarith
  refine (sum_le_sum fun c _ => hterm c).trans_lt ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_bernoulliWeight, ← sum_filter]
  linarith

/-- The mean share of opposite rows is at most twice the mean share of the class of a wall. -/
theorem sum_opposite_le {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (k : ZMod L) :
    ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
      (fixedRowsPartition L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) k (-1) /
        (fixedRowsPartition L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) k 1 +
          fixedRowsPartition L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) k (-1))) ≤
    2 * ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
      (orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤
          (c + ToricCode.horizontalCycle L) /
        (orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤ c +
          orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds ⊤
            (c + ToricCode.horizontalCycle L))) := by
  set W := orbitWeight (boltzmann (L := L) (ToricCode.nishimoriCoupling p)) bonds with hW
  set u := ToricCode.horizontalCycle L with hu
  have hω : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
      0 < boltzmann (ToricCode.nishimoriCoupling p) c := fun _ => Real.exp_pos _
  have hpos : ∀ H c, 0 < W H c := fun H => orbitWeight_pos _ H hω
  have hw : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, 0 ≤ ToricCode.bernoulliWeight p c :=
    bernoulliWeight_nonneg h0.le h1.le
  rcases eq_or_ne k 0 with rfl | hk
  · refine (sum_eq_zero fun c _ => ?_).trans_le (mul_nonneg two_pos.le (sum_nonneg fun c _ =>
      mul_nonneg (hw c) (div_pos (hpos _ _) (add_pos (hpos _ _) (hpos _ _))).le))
    rw [fixedRowsPartition, filter_eq_empty_iff.2 fun σ _ hσ =>
      (by decide : (1 : ℤˣ) ≠ -1) ((hσ 0).1.symm.trans (hσ 0).2), sum_empty, zero_div, mul_zero]
  obtain ⟨K, hK, hKω⟩ := exists_bernoulliWeight_eq (L := L) h0 h1
  -- one wall on either side is as unlikely as in the model without fixed spins
  have hmean : ∀ z, ∑ c, ToricCode.bernoulliWeight p c *
      (W (offRows k) (c + z) / (W (offRows k) c + W (offRows k) (c + z))) ≤
        ∑ c, ToricCode.bernoulliWeight p c * (W ⊤ (c + z) / (W ⊤ c + W ⊤ (c + z))) := fun z => by
    simp only [hKω, mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_share_le bonds (offRows k) hω z) hK.le
  have hv : ∀ c, W ⊤ (c + (u + bonds (upperRows k))) = W ⊤ (c + u) := fun c => by
    rw [← add_assoc]
    exact orbitWeight_add _ _ _ (AddSubgroup.mem_top _)
  have hsum := add_le_add (hmean u) (hmean (u + bonds (upperRows k)))
  simp only [hv] at hsum
  rw [← two_mul, ← sum_add_distrib] at hsum
  refine le_trans (sum_le_sum fun c _ => ?_) hsum
  rw [fixedRowsPartition_one, fixedRowsPartition_neg_one c hk, ← mul_add]
  exact mul_le_mul_of_nonneg_left (share_le (hpos _ _) (hpos _ _) (hpos _ _) (orbitWeight_mul c hk))
    (hw c)

/-- Where the model is ordered, the mean share of opposite rows tends to zero. -/
theorem tendsto_opposite {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (h : ToricCode.IsNishimoriOrdered p)
    (k : (n : ℕ) → ZMod (n + 2)) :
    Tendsto (fun n : ℕ => ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2,
      ToricCode.bernoulliWeight p c * (fixedRowsPartition (n + 2) (ToricCode.nishimoriCoupling p)
          (ToricCode.bondSigns (n + 2) c) (k n) (-1) /
        (fixedRowsPartition (n + 2) (ToricCode.nishimoriCoupling p)
            (ToricCode.bondSigns (n + 2) c) (k n) 1 +
          fixedRowsPartition (n + 2) (ToricCode.nishimoriCoupling p)
            (ToricCode.bondSigns (n + 2) c) (k n) (-1)))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => sum_nonneg fun c _ => mul_nonneg (bernoulliWeight_nonneg h0.le h1.le c)
      (div_nonneg (fixedRowsPartition_nonneg _ _) (add_nonneg (fixedRowsPartition_nonneg _ _)
        (fixedRowsPartition_nonneg _ _))))
    (fun n => sum_opposite_le h0 h1 (k n)) (by simpa using (tendsto_wallShare h0 h1 h).const_mul 2)

/-- **Fixed rows are parallel in an ordered model.** Where the random-bond Ising model is ordered,
the partition function with two rows of spins held opposite is negligible against that with the rows
held parallel: the probability that their ratio is at least `ε` tends to zero as the torus grows,
wherever the second row is. -/
theorem tendsto_fixedRowsPartition {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (h : ToricCode.IsNishimoriOrdered p) {ε : ℝ} (hε : 0 < ε) (k : (n : ℕ) → ZMod (n + 2)) :
    Tendsto (fun n : ℕ => ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2
      with ε * fixedRowsPartition (n + 2) (ToricCode.nishimoriCoupling p)
          (ToricCode.bondSigns (n + 2) c) (k n) 1 ≤
        fixedRowsPartition (n + 2) (ToricCode.nishimoriCoupling p)
          (ToricCode.bondSigns (n + 2) c) (k n) (-1),
      ToricCode.bernoulliWeight p c) atTop (𝓝 0) := by
  have hw : ∀ (n : ℕ) (c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2),
      0 ≤ ToricCode.bernoulliWeight p c := fun n => bernoulliWeight_nonneg h0.le h1.le
  refine squeeze_zero (fun _ => sum_nonneg fun c _ => hw _ c) (fun n => ?_)
    (by simpa using (tendsto_opposite h0 h1 h k).const_mul ((1 + ε) / ε))
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun c _ => ?_
  have hpos := fixedRowsPartition_one_pos (β := ToricCode.nishimoriCoupling p)
    (τ := ToricCode.bondSigns (n + 2) c) (k n)
  have hnn := fixedRowsPartition_nonneg (β := ToricCode.nishimoriCoupling p)
    (τ := ToricCode.bondSigns (n + 2) c) (k n) (-1)
  rw [mul_left_comm]
  split_ifs with hc
  · refine le_mul_of_one_le_right (hw n c) ?_
    rw [div_mul_div_comm, one_le_div (mul_pos hε (add_pos_of_pos_of_nonneg hpos hnn))]
    linarith
  · exact mul_nonneg (hw n c) (mul_nonneg (by positivity) (div_nonneg hnn (add_nonneg hpos.le hnn)))

/-- **Long-range order of the rows.** Where the random-bond Ising model is ordered, the correlation
of two fixed rows of spins, averaged over the bonds, tends to one, wherever the second row is. -/
theorem tendsto_meanRowCorrelation {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (h : ToricCode.IsNishimoriOrdered p) (k : (n : ℕ) → ZMod (n + 2)) :
    Tendsto (fun n : ℕ => meanRowCorrelation (n + 2) p (k n)) atTop (𝓝 1) := by
  have hlim := ((tendsto_opposite h0 h1 h k).const_mul 2).const_sub 1
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [meanRowCorrelation, ← sum_bernoulliWeight (ι := ZMod (n + 2) × ZMod (n + 2) × Fin 2) p,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  have hpos := fixedRowsPartition_one_pos (β := ToricCode.nishimoriCoupling p)
    (τ := ToricCode.bondSigns (n + 2) c) (k n)
  have hnn := fixedRowsPartition_nonneg (β := ToricCode.nishimoriCoupling p)
    (τ := ToricCode.bondSigns (n + 2) c) (k n) (-1)
  have := (add_pos_of_pos_of_nonneg hpos hnn).ne'
  rw [rowCorrelation]
  field_simp
  ring

end FurtherNotions.ToricCode
