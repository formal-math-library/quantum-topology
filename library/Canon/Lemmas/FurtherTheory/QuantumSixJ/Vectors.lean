/-
The vectors at a node of modules `V_n` of quantum `sl₂`.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Weyl
import Canon.Lemmas.QuantumSl2.ClebschGordan

/-!
# Vectors at a node

For `q` not a root of unity, three modules `V_n` have an invariant vector in their product exactly
when their highest weights have an even sum and satisfy the triangle inequalities, and then there
are vectors at the node and at the opposite one whose pairing is `1`.  The module `V_n` is
isomorphic to the Weyl module of highest weight `n` here, for which the Clebsch–Gordan rule is
stated.

## Main results

* `FurtherTheory.QuantumSixJ.multiplicitySpace_eq_zero`
* `FurtherTheory.QuantumSixJ.exists_multiplicityPairing_eq_one`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB TensorCat

noncomputable section

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ}

/-- Maps between a module `V_n` and a product of two outside the Clebsch–Gordan rule vanish. -/
theorem hom_tensor_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt q n ≠ 0) {x y z : ℕ}
    (P : vermaQuotient q x ⟶ vermaQuotient q y ⊗ vermaQuotient q z)
    (h : ¬∃ i j l : ℕ, i + l = x ∧ i + j = y ∧ j + l = z) : P = 0 := by
  have hiso (n : ℕ) : IsIso (vermaQuotientHom q n) :=
    isIso_vermaQuotientHom fun j hj _ => hq j (by omega)
  obtain ⟨u, v, -, -, hsum⟩ := exists_clebschGordan_decomposition hq y z
  rw [← cancel_epi (inv (vermaQuotientHom q x)),
    ← cancel_mono (vermaQuotientHom q y ⊗ₘ vermaQuotientHom q z), Limits.comp_zero,
    Limits.zero_comp, ← Category.comp_id (_ ≫ (vermaQuotientHom q y ⊗ₘ vermaQuotientHom q z)),
    ← hsum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl := l.2
  rw [← Category.assoc, hom_weylModule_eq_zero
    (fun e => h ⟨y - l, l, z - l, by omega, by omega, by omega⟩) (fun j hj _ => hq j (by omega))
    (fun j hj _ => hq j (by omega)) (_ ≫ u l), Limits.zero_comp]

/-- Bending a leg loses nothing. -/
theorem eq_zero_of_bend_eq_zero {x : ℕ} {T : WeightModuleB q}
    (c : vermaQuotient q x ⊗ vermaQuotient q x ⟶ 𝟙_ (WeightModuleB q)) (hc : capTab c 0 x ≠ 0)
    (g : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q x ⊗ T) (h : bend c g = 0) : g = 0 := by
  apply hom_ext
  refine Matrix.ext fun ⟨i, t⟩ ⟨⟩ => ?_
  change Fin (x + 1) at i
  obtain ⟨j, hj⟩ : ∃ j : Fin (x + 1), (x : ℤ) - (i : ℕ) = (j : ℕ) := exists_fin_eq (by omega)
  have e1 := (bend_val c g t j).symm.trans (congrFun (congrFun (congrArg (fun m => m.1) h) t) j)
  have e2 : ∑ i' : Fin (x + 1), c.1 () (j, i') * g.1 (i', t) () =
      c.1 () (j, i) * g.1 (i, t) () := by
    refine Finset.sum_eq_single i (fun i' _ hi' => ?_) (by simp)
    have := capTab_eq_zero c (i := (j : ℕ)) (j := (i' : ℕ)) fun e => hi' (Fin.ext (by omega))
    rw [capTab, ext₂_val] at this
    exact mul_eq_zero_of_left this _
  have e3 := capTab_sub c (i := (j : ℕ)) (by omega)
  rw [show (x : ℤ) - (j : ℕ) = (i : ℕ) by omega] at e3
  have e4 : capTab c (j : ℕ) (i : ℕ) ≠ 0 := by
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Units.ne_zero _)) hc
  rw [capTab, ext₂_val] at e4
  exact (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left e4

/-- A table with a zero corner is zero. -/
theorem IsTable.eq_zero (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt q n ≠ 0) {p : ℤ → ℤ → ℤ → k}
    {r s t : ℕ} (h : IsTable q (r + s) (s + t) (r + t) p) (h0 : p r (s + t) (r + t) = 0)
    (i j l : ℤ) :
    p i j l = 0 := by
  by_cases hl : l ≤ r + t
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hl)
    induction n generalizing i j l with
    | zero =>
      by_cases hw : 2 * (i + j) + (r + t : ℕ) = 2 * l + (r + s : ℕ) + (s + t : ℕ)
      · by_cases hi : (r : ℤ) ≤ i ∧ i ≤ r + s
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi.1)
          have h1 := h.lowest (i := m) (by omega)
          rwa [h0, mul_zero, show (r : ℤ) + m = i by omega,
            show (s : ℤ) + t - m = j by push_cast at hw; omega, show (r : ℤ) + t = l by omega] at h1
        · exact h.supp _ _ _ (by push_cast at hw ⊢; omega)
      · exact h.wt _ _ _ hw
    | succ n ih =>
      by_cases hs : (0 ≤ i ∧ i ≤ (r + s : ℕ)) ∧ (0 ≤ j ∧ j ≤ (s + t : ℕ)) ∧ 0 ≤ l ∧ l ≤ (r + t : ℕ)
      · have h1 := h.e i j (l + 1) hs.1 hs.2.1 (by push_cast; omega)
        rw [ih (i + 1) j (l + 1) (by omega) (by omega), ih i (j + 1) (l + 1) (by omega) (by omega),
          mul_zero, mul_zero, mul_zero, add_zero, add_sub_cancel_right] at h1
        exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (qInt_ne_zero hq (by omega))
          (qInt_ne_zero hq (by push_cast; omega)))
      · exact h.supp _ _ _ hs
  · exact h.supp _ _ _ (by push_cast; omega)

/-- A vector with a zero corner is zero. -/
theorem eq_zero_of_slice_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt q n ≠ 0)
    {x y z xy yz xz : ℕ} (c : vermaQuotient q x ⊗ vermaQuotient q x ⟶ 𝟙_ (WeightModuleB q))
    (hc : capTab c 0 x ≠ 0)
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q x ⊗ (vermaQuotient q y ⊗ vermaQuotient q z))
    (hx : xy + xz = x) (hy : xy + yz = y) (hz : yz + xz = z) (h0 : slice f xy z = 0) : f = 0 := by
  refine eq_zero_of_bend_eq_zero c hc f ?_
  have hT : IsTable q (xy + yz) (yz + xz) (xy + xz) (tab (bend c f)) := by
    have h := isTable_tab (bend c f)
    generalize tab (bend c f) = T at h ⊢
    rwa [← hx, ← hy, ← hz] at h
  have h1 := tab_bend c f (i := xy) (j := z) (by omega) le_rfl
  rw [h0, mul_zero, mul_zero] at h1
  have h2 := hT.eq_zero hq (by
    rwa [show (yz : ℤ) + xz = z by omega, show (xy : ℤ) + xz = x by omega])
  apply hom_ext
  refine Matrix.ext fun ⟨i, j⟩ l => ?_
  change Fin (y + 1) at i
  change Fin (z + 1) at j
  change Fin (x + 1) at l
  have h3 := h2 (i : ℕ) (j : ℕ) (l : ℕ)
  simp only [tab, ext₂, ext_val] at h3
  exact h3

/-- An admissible node has a vector. -/
theorem exists_vector_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt q n ≠ 0) {x y z xy yz xz : ℕ}
    (hx : xy + xz = x) (hy : xy + yz = y) (hz : yz + xz = z) :
    ∃ f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q x ⊗ (vermaQuotient q y ⊗ vermaQuotient q z),
      f ≠ 0 := by
  have hiso (n : ℕ) : IsIso (vermaQuotientHom q n) :=
    isIso_vermaQuotientHom fun j hj _ => hq j (by omega)
  obtain ⟨u, v, huv, -, -⟩ := exists_clebschGordan_decomposition hq y z
  have hl : y + z - 2 * yz = x := by omega
  have h1 : v ⟨yz, by omega⟩ ≠ 0 := by
    intro h0
    have h2 := huv ⟨yz, by omega⟩
    rw [h0, Limits.zero_comp] at h2
    have h3 := congrFun (congrFun (congrArg (fun m => m.1) h2) (0 : Fin (_ + 1))) (0 : Fin (_ + 1))
    exact zero_ne_one (h3.trans (Matrix.one_apply_eq _))
  obtain ⟨w, hw⟩ : ∃ w : vermaQuotient q x ⟶ vermaQuotient q y ⊗ vermaQuotient q z, w ≠ 0 := by
    have h2 : ∃ w : weylModule q (y + z - 2 * yz) ⟶ weylModule q y ⊗ weylModule q z, w ≠ 0 :=
      ⟨_, h1⟩
    rw [hl] at h2
    obtain ⟨w, hw⟩ := h2
    refine ⟨vermaQuotientHom q x ≫ w ≫ (inv (vermaQuotientHom q y) ⊗ₘ inv (vermaQuotientHom q z)),
      fun h0 => hw ?_⟩
    rwa [← Limits.comp_zero (f := vermaQuotientHom q x), cancel_epi,
      ← Limits.zero_comp (f := inv (vermaQuotientHom q y) ⊗ₘ inv (vermaQuotientHom q z)),
      cancel_mono] at h0
  let e := tensorLeftHomEquiv (𝟙_ (WeightModuleB q)) (vermaQuotient q x)
    ((vermaQuotient q x)ᘁ : WeightModuleB q) (vermaQuotient q y ⊗ vermaQuotient q z)
  refine ⟨e ((ρ_ _).hom ≫ (dualIso q x).inv ≫ w), fun h0 => hw ?_⟩
  have h2 : e 0 = 0 := by
    simp [e, tensorLeftHomEquiv]
  have h3 := e.injective (h0.trans h2.symm)
  exact (cancel_epi (dualIso q x).inv).1 ((cancel_epi (ρ_ _).hom).1 (h3.trans
    (by rw [Limits.comp_zero, Limits.comp_zero])))

variable {s : kˣ} (h : ∀ n, IsFundamentalSummand (s ^ 2) (vermaQuotient (s ^ 2) n))

/-- **Vectors at an inadmissible node vanish.** -/
theorem multiplicitySpace_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)
    {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z)
    (hxyz : ¬∃ i j l : ℕ, i + l = x.1 ∧ i + j = y.1 ∧ j + l = z.1) : f = 0 := by
  obtain ⟨x, b⟩ := x
  have h1 := hom_tensor_eq_zero hq (x := x) (y := y.1) (z := z.1)
    (bend (C := WeightModuleB (s ^ 2)) (legCap h (x, false)).hom (hat h f).hom) hxyz
  have h2 : (hat h f).hom = 0 := eq_zero_of_bend_eq_zero (x := x) _ (by
    rw [capTab_legCap_false]; exact one_ne_zero) _ h1
  have h3 : hat h f = 0 := ObjectProperty.hom_ext _ h2
  rw [← hat_comp h f, h3, Limits.zero_comp]

/-- A leg vector with given entries. -/
theorem exists_hat_eq {x y z : ℕ × Bool} (v : 𝟙_ (WeightModuleB (s ^ 2)) ⟶
      vermaQuotient (s ^ 2) x.1 ⊗ (vermaQuotient (s ^ 2) y.1 ⊗ vermaQuotient (s ^ 2) z.1)) :
    ∃ f : multiplicitySpace (colour h) x y z, (hat h f).hom = v := by
  let w : 𝟙_ (FundamentalCat (s ^ 2)) ⟶ colour h x.1 ⊗ (colour h y.1 ⊗ colour h z.1) :=
    ObjectProperty.homMk v
  refine ⟨w ≫ ((legIso h x).hom ⊗ₘ ((legIso h y).hom ⊗ₘ (legIso h z).hom)), ?_⟩
  have h1 : hat h (w ≫ ((legIso h x).hom ⊗ₘ ((legIso h y).hom ⊗ₘ (legIso h z).hom))) = w := by
    rw [hat, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, id_tensorHom_id, Category.comp_id]
  rw [h1]
  rfl

/-- **Dual vectors at an admissible node.** -/
theorem exists_multiplicityPairing_eq_one (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)
    {x y z : ℕ × Bool} {xy yz xz : ℕ} (hx : xy + xz = x.1) (hy : xy + yz = y.1)
    (hz : yz + xz = z.1) :
    ∃ (f : multiplicitySpace (colour h) x y z)
      (g : multiplicitySpace (colour h) (negLeg z) (negLeg y) (negLeg x)),
      multiplicityPairing k (FundamentalCat.twist s) (colour h) f g = 1 := by
  have hc (n : ℕ) : capTab (q := s ^ 2) (n := n) (legCap h (n, false)).hom 0 n ≠ 0 := by
    rw [capTab_legCap_false]
    exact one_ne_zero
  obtain ⟨v, hv⟩ := exists_vector_ne_zero hq hx hy hz
  obtain ⟨w, hw⟩ := exists_vector_ne_zero hq (x := z.1) (y := y.1) (z := x.1) (xy := yz) (yz := xy)
    (xz := xz) hz (by omega) hx
  have hv' := mt (eq_zero_of_slice_eq_zero hq _ (hc x.1) v hx hy hz) hv
  have hw' := mt (eq_zero_of_slice_eq_zero hq _ (hc z.1) w hz (by omega) hx) hw
  obtain ⟨g, hg⟩ := exists_hat_eq h (x := negLeg z) (y := negLeg y) (z := negLeg x) w
  have hS (x : ℕ × Bool) : legSign x ≠ (0 : k) := by
    rw [legSign]
    split_ifs
    exacts [pow_ne_zero _ (neg_ne_zero.2 one_ne_zero), one_ne_zero]
  have key (c : k) : ∃ f : multiplicitySpace (colour h) x y z,
      multiplicityPairing k (FundamentalCat.twist s) (colour h) f g =
        c * ((-1) ^ (xy + z.1) * (((s ^ 2) ^ (-(x.1 : ℤ) - y.1 - z.1 - 2 * (xy * yz)) : kˣ) : k) *
        (fac (s ^ 2) xz * fac (s ^ 2) (xy + yz + xz + 1) * (ifac (s ^ 2) z.1 * ifac (s ^ 2) x.1)) *
          (legSign x * legSign y * legSign z * slice v xy z.1 * slice w yz x.1)) := by
    obtain ⟨f, hf⟩ := exists_hat_eq h (x := x) (y := y) (z := z) (c • v)
    refine ⟨f, ?_⟩
    have h1 : slice (c • v) xy z.1 = c * slice v xy z.1 := by
      simp only [slice, ext₂, ext]
      split_ifs
      · rfl
      · rw [mul_zero]
      · rw [mul_zero]
    rw [multiplicityPairing_weyl hq h f g hx hy hz, corner, corner, hf, hg, h1]
    ring
  have hi (n : ℕ) : ifac (s ^ 2) (n : ℤ) ≠ 0 :=
    right_ne_zero_of_mul (a := fac (s ^ 2) n) (by
      rw [fac_mul_ifac hq (Int.natCast_nonneg n)]
      exact one_ne_zero)
  obtain ⟨f, hf⟩ := key _⁻¹
  exact ⟨f, g, hf.trans (inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Units.ne_zero _))
      (mul_ne_zero (mul_ne_zero (fac_ne_zero hq _) (fac_ne_zero hq _)) (mul_ne_zero (hi _) (hi _))))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hS x) (hS y)) (hS z)) hv') hw')))⟩

end FurtherTheory.QuantumSixJ
