/-
The corner entry of three maps round a triangle.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Closing

/-!
# The corner entry round a triangle

The corner entry of the composite of three maps of modules `V_n` round a triangle is a sum over one
index times the corner entries of the maps.

## Main results

* `FurtherTheory.QuantumSixJ.triangle_eq`
* `FurtherTheory.QuantumSixJ.tab_bend`: the corner entry of a bent vector.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB Finset

open scoped Kronecker

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ} {a b m d e n : ℕ}

/-- The weights of the indices of an entry. -/
theorem entry_wt {x y z : ℕ} (P : vermaQuotient q z ⟶ vermaQuotient q x ⊗ vermaQuotient q y)
    {i : Fin (x + 1)} {j : Fin (y + 1)} {l : Fin (z + 1)} (h : P.1 (i, j) l ≠ 0) :
    2 * (((i : ℕ) : ℤ) + (j : ℕ)) + z = 2 * (l : ℕ) + x + y := by
  have hw : ((x : ℤ) - 2 * ((i : ℕ) : ℤ)) + ((y : ℤ) - 2 * ((j : ℕ) : ℤ)) =
    (z : ℤ) - 2 * ((l : ℕ) : ℤ) := hom_wt P h
  omega

/-- The corner entry of a composite round a triangle. -/
theorem triangle_entry (c : vermaQuotient q d ⊗ vermaQuotient q d ⟶ 𝟙_ (WeightModuleB q))
    (p : vermaQuotient q m ⟶ vermaQuotient q d ⊗ vermaQuotient q e)
    (r : vermaQuotient q e ⟶ vermaQuotient q n ⊗ vermaQuotient q a)
    (t : vermaQuotient q n ⟶ vermaQuotient q d ⊗ vermaQuotient q b) {bc cd ce de ea ef fa : ℕ}
    (hb : bc ≤ b) (hm : cd + ce = m) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e)
    (hn : ef + fa = n) (ha : fa + ea = a) :
    tab (triangle c p r t) bc a m = ∑ i ∈ range (de + 1), capTab c (cd + i) (d - (cd + i)) *
      (tab t (de - i) bc (ef - i) * tab r (ef - i) a (e - i) * tab p (cd + i) (e - i) m) := by
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Fin (b + 1), (bc : ℤ) = (b₁ : ℕ) := exists_fin_eq (by omega)
  have hm' : (m : ℤ) = ((Fin.last m : Fin (m + 1)) : ℕ) := rfl
  have ha' : (a : ℤ) = ((Fin.last a : Fin (a + 1)) : ℕ) := rfl
  have h (i : Fin (d + 1)) : ∑ j : Fin (d + 1), c.1 () (i, j) * ∑ l : Fin (e + 1),
      (∑ s : Fin (n + 1), t.1 (j, b₁) s * r.1 (s, Fin.last a) l) * p.1 (i, l) (Fin.last m) =
      capTab c (i : ℕ) (d - (i : ℕ)) * (tab t (d - (i : ℕ)) bc (ef + cd - (i : ℕ)) *
        tab r (ef + cd - (i : ℕ)) a (e + cd - (i : ℕ)) * tab p (i : ℕ) (e + cd - (i : ℕ)) m) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), (d : ℤ) - (i : ℕ) = (j : ℕ) := exists_fin_eq (by omega)
    rw [Finset.sum_eq_single j]
    · refine congrArg₂ (· * ·) (by rw [hj, capTab, ext₂_val]) ?_
      have h0 (l : Fin (e + 1)) (hl : (e : ℤ) + cd - (i : ℕ) ≠ (l : ℕ)) :
          p.1 (i, l) (Fin.last m) = 0 := by
        by_contra h0
        have := entry_wt p h0
        rw [← hm'] at this
        omega
      by_cases hl : 0 ≤ (e : ℤ) + cd - (i : ℕ) ∧ (e : ℤ) + cd - (i : ℕ) ≤ e
      · obtain ⟨l, hl⟩ := exists_fin_eq hl
        rw [Finset.sum_eq_single l (fun l' _ hl' => by
          rw [h0 l' fun e => hl' (Fin.ext (by omega)), mul_zero]) (by simp)]
        refine congrArg₂ (· * ·) ((sum_mul_eq_ext (fun s => t.1 (j, b₁) s)
          (fun s => r.1 (s, Fin.last a) l) (ef + cd - (i : ℕ)) fun s hs => ?_).trans ?_) ?_
        · by_contra h0
          have := entry_wt r (right_ne_zero_of_mul h0)
          rw [← ha'] at this
          omega
        · rw [hl, hj, hb₁, ha']
          simp only [tab, ext₂, ext_val]
        · rw [hl, hm']
          simp only [tab, ext₂, ext_val]
      · rw [Finset.sum_eq_zero fun l _ => by rw [h0 l (by omega), mul_zero],
          tab_of_not p (by omega), mul_zero]
    · intro j' _ hj'
      have := capTab_eq_zero c (i := (i : ℕ)) (j := (j' : ℕ)) fun e => hj' (Fin.ext (by omega))
      rw [capTab, ext₂_val] at this
      rw [this, zero_mul]
    · simp
  have e1 : tab (triangle c p r t) bc a m = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c.1 () (i, j) *
      ∑ l : Fin (e + 1), (∑ s : Fin (n + 1), t.1 (j, b₁) s * r.1 (s, Fin.last a) l) *
        p.1 (i, l) (Fin.last m) := by
    refine Eq.trans ?_ (triangle_val c p r t b₁ (Fin.last a) (Fin.last m))
    rw [hb₁, ha', hm']
    simp only [tab, ext₂, ext_val]
  rw [e1, Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    capTab c i (d - i) * (tab t (d - i) bc (ef + cd - i) * tab r (ef + cd - i) a (e + cd - i) *
      tab p i (e + cd - i) m)) (d + 1),
    show d + 1 = cd + (de + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, show (d : ℤ) - (cd + i) = de - i by omega,
      show (ef : ℤ) + cd - (cd + i) = ef - i by ring, show (e : ℤ) + cd - (cd + i) = e - i by ring]
  · intro i hi
    have := mem_range.1 hi
    rw [tab_of_not p (by omega), mul_zero, mul_zero]

/-- **The corner entry round a triangle** as a sum over one index. -/
theorem triangle_eq (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (c : vermaQuotient q d ⊗ vermaQuotient q d ⟶ 𝟙_ (WeightModuleB q))
    (p : vermaQuotient q m ⟶ vermaQuotient q d ⊗ vermaQuotient q e)
    (r : vermaQuotient q e ⟶ vermaQuotient q n ⊗ vermaQuotient q a)
    (t : vermaQuotient q n ⟶ vermaQuotient q d ⊗ vermaQuotient q b)
    {ab bc cd ce de ea ef fa bd bf df : ℕ}
    (hm : cd + ce = m) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e) (hn : ef + fa = n)
    (ha : fa + ea = a) (hn' : df + bf = n) (hd' : df + bd = d) (hb : bd + bf = b)
    (hab : ef + ab = bf + de) (hbc : bc + de = bd + ef) :
    tab (triangle c p r t) bc a m =
      (-1) ^ cd * ((q ^ (-(d : ℤ) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) *
        (fac q ef * fac q (e + fa + 1) * (ifac q e * ifac q n)) *
        (∑ x ∈ range (bd + 1), (-1) ^ x * (fac q (bf + x) * fac q (ce + x) * fac q (bd + df - x) *
          (ifac q x * ifac q (bd - x) * ifac q (de - x) * ifac q (ef - de + x) *
            ifac q (ce + fa + 1 + x)))) *
        (capTab c 0 d * tab p cd e m * tab r ef a e * tab t df b n) := by
  have hP : IsTable q (cd + de) (de + ce) (cd + ce) (tab p) := by
    have h := isTable_tab p
    generalize tab p = T at h ⊢
    rwa [← hm, ← hd, ← he] at h
  have hR : IsTable q (ef + fa) (fa + ea) (ef + ea) (tab r) := by
    have h := isTable_tab r
    generalize tab r = T at h ⊢
    rwa [← he', ← hn, ← ha] at h
  have hT : IsTable q (df + bd) (bd + bf) (df + bf) (tab t) := by
    have h := isTable_tab t
    generalize tab t = T at h ⊢
    rwa [← hn', ← hd', ← hb] at h
  have h := sum_triangle hq hP hR hT (he'.trans he.symm) (hn'.trans hn.symm) (hd'.trans hd.symm) hab
  have h1 : ∀ i ∈ range (de + 1), capTab c (cd + i) (d - (cd + i)) *
      (tab t (de - i) bc (ef - i) * tab r (ef - i) a (e - i) * tab p (cd + i) (e - i) m) =
      (-1) ^ i * ((q ^ (((cd : ℤ) + i) * (cd + i - 1) - (cd + de) * (cd + i)) : kˣ) : k) *
        (tab t (de - i) (bd + ef - de) (ef - i) * tab r (ef - i) (fa + ea) (ef + ea - i) *
          tab p (cd + i) (de + ce - i) (cd + ce)) * ((-1) ^ cd * capTab c 0 d) := by
    intro i hi
    have hi' := mem_range.1 hi
    have h2 := capTab_sub c (i := cd + i) (by omega)
    rw [Nat.cast_add] at h2
    rw [h2, show (bc : ℤ) = bd + ef - de by omega, show (a : ℤ) = fa + ea by omega,
      show (e : ℤ) - i = ef + ea - i by omega, show (m : ℤ) = cd + ce by omega,
      show (d : ℤ) = cd + de by omega, show (de : ℤ) + ce - i = ef + ea - i by omega, pow_add]
    ring
  rw [triangle_entry c p r t (by omega) hm hd he he' hn ha, sum_congr rfl h1, ← sum_mul, h,
    show (a : ℤ) = fa + ea by omega, show (m : ℤ) = cd + ce by omega,
    show (d : ℤ) = cd + de by omega, show (n : ℤ) = df + bf by omega,
    show (b : ℤ) = bd + bf by omega, show (de : ℤ) + ce = ef + ea by omega,
    show (e : ℤ) = ef + ea by omega]
  ring

/-- The entries of a bent vector at the lowest weight of the source. -/
theorem tab_bend {x y z : ℕ} (c : vermaQuotient q x ⊗ vermaQuotient q x ⟶ 𝟙_ (WeightModuleB q))
    (g : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q x ⊗ (vermaQuotient q y ⊗ vermaQuotient q z))
    {i j : ℕ} (hi : i ≤ y) (hj : j ≤ z) :
    tab (bend c g) i j x =
      (-1) ^ x * ((q ^ (-(x : ℤ)) : kˣ) : k) * (capTab c 0 x * slice g i j) := by
  obtain ⟨i, hi⟩ : ∃ i' : Fin (y + 1), (i : ℤ) = (i' : ℕ) := exists_fin_eq (by omega)
  obtain ⟨j, hj⟩ : ∃ j' : Fin (z + 1), (j : ℤ) = (j' : ℕ) := exists_fin_eq (by omega)
  have hx : (x : ℤ) = ((Fin.last x : Fin (x + 1)) : ℕ) := rfl
  have h1 : tab (bend c g) i j x =
      ∑ i' : Fin (x + 1), c.1 () (Fin.last x, i') * g.1 (i', (i, j)) () := by
    refine Eq.trans ?_ (bend_val c g (i, j) (Fin.last x))
    rw [hx]
    simp only [tab, ext₂, ext_val]
  have h2 := capTab_sub c le_rfl
  rw [hi, hj, h1, Finset.sum_eq_single (0 : Fin (x + 1))]
  · rw [sub_self, show (x : ℤ) * (x - 1) - x * x = -x by ring] at h2
    rw [← mul_assoc, ← h2, slice, ext₂_val]
    congr 1
    have h3 := ext₂_val (fun i' j' => c.1 () (i', j')) (Fin.last x) (0 : Fin (x + 1))
    exact h3.symm
  · intro l _ hl
    have := capTab_eq_zero c (i := x) (j := (l : ℕ)) fun e => hl (Fin.ext (by
      rw [Fin.val_zero]; omega))
    rw [capTab, hx, ext₂_val] at this
    rw [this, zero_mul]
  · simp

end FurtherTheory.QuantumSixJ
