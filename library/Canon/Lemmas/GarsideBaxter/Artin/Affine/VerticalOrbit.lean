import Canon.Lemmas.GarsideBaxter.Artin.Affine.RootClasses
import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Canon.Lemmas.GarsideBaxter.Artin.Inversion

/-!
# The orbits of the vertical roots under an affine Coxeter element

Let `c` be the product of an ordering `l` of the indices of an irreducible affine Coxeter matrix
and let the defect of a vector `x` be `E δ x` for the Euler form `E` of `l`. The roots of positive
defect are the translates `c ^ m β_s` of the projective roots, each in one way only, and such a
root is positive exactly when `0 ≤ m`. Positive roots of defect zero stay positive under every
power of `c`. The order of the pairs `(m, s)` makes `E` of an earlier root against a later one
nonpositive, and of a later against an earlier one nonnegative.

* `GarsideBaxter.orbitRoot`: the translates of the projective roots.
* `GarsideBaxter.exists_orbitRoot_eq`, `GarsideBaxter.orbitRoot_inj`: the parametrisation.
* `GarsideBaxter.eulerForm_orbitRoot_of_lt`, `GarsideBaxter.eulerForm_orbitRoot_of_horizontal`:
  the signs of the Euler form.
-/

namespace GarsideBaxter

open CoxeterSystem Module

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The translate by the `m`-th power of the Coxeter element of the projective root of `s`. -/
noncomputable def orbitRoot (l : List B) (m : ℤ) (s : B) : B → ℝ :=
  M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) (projectiveRoot M l s)

/-- The translates are roots. -/
theorem isRoot_orbitRoot (l : List B) (m : ℤ) (s : B) : IsRoot M (orbitRoot M l m s) :=
  (isRoot_projectiveRoot M l s).apply _

/-- Translating a translate adds the exponents. -/
theorem titsRepresentation_zpow_orbitRoot (l : List B) (k m : ℤ) (s : B) :
    M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ k) (orbitRoot M l m s) =
      orbitRoot M l (k + m) s := by
  simp [orbitRoot, zpow_add, map_mul]

variable {M} {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hmem in
/-- The Euler form of `δ` with itself vanishes. -/
theorem eulerForm_nullVector_self :
    eulerForm M l (nullVector M) (nullVector M) = 0 := by
  linarith [eulerForm_add_flip M hmem (nullVector M) (nullVector M),
    cartanForm_nullVector_right (M := M) (nullVector M)]

include hmem in
/-- A value against `δ` on the right is minus the value against it on the left. -/
theorem eulerForm_nullVector_right (x : B → ℝ) :
    eulerForm M l x (nullVector M) = -eulerForm M l (nullVector M) x := by
  linarith [eulerForm_add_flip M hmem x (nullVector M), cartanForm_nullVector_right (M := M) x]

include hl hmem in
/-- The powers of the Coxeter element preserve the Euler form. -/
theorem eulerForm_coxeter_zpow (m : ℤ) (x y : B → ℝ) :
    eulerForm M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) x)
      (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) y) = eulerForm M l x y := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, map_mul, End.mul_apply, End.mul_apply, ih, eulerForm_coxeter M hl hmem]
  | pred m ih =>
    rw [zpow_sub_one, map_mul, End.mul_apply, End.mul_apply, ih]
    conv_rhs => rw [← M.titsRepresentation.self_inv_apply (M.toCoxeterSystem.wordProd l) x,
      ← M.titsRepresentation.self_inv_apply (M.toCoxeterSystem.wordProd l) y,
      eulerForm_coxeter M hl hmem]

include hl hmem in
/-- The powers of the Coxeter element preserve the defect. -/
theorem defect_coxeter_zpow (m : ℤ) (x : B → ℝ) :
    eulerForm M l (nullVector M) (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) x) =
      eulerForm M l (nullVector M) x := by
  conv_lhs => rw [← titsRepresentation_nullVector (M := M) (M.toCoxeterSystem.wordProd l ^ m)]
  exact eulerForm_coxeter_zpow hl hmem m _ x

include hM hl hmem in
/-- The translates have positive defect. -/
theorem defect_orbitRoot_pos (m : ℤ) (s : B) :
    0 < eulerForm M l (nullVector M) (orbitRoot M l m s) := by
  rw [orbitRoot, defect_coxeter_zpow hl hmem, eulerForm_projectiveRoot M hl hmem]
  exact nullVector_pos hM s

include hM hl hmem in
/-- The Coxeter element keeps the positive roots of nonnegative defect positive. -/
theorem nonneg_coxeter_apply {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : 0 ≤ eulerForm M l (nullVector M) x) :
    0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l) x := by
  refine (hx.apply _).nonneg_or_nonpos.resolve_right fun h => ?_
  obtain ⟨s, hs⟩ := exists_eq_projectiveRoot M hl ((hx.apply (M.toCoxeterSystem.wordProd l)).neg)
    (neg_nonneg.2 h) (by simpa using hp)
  have h1 := congrArg (eulerForm M l (nullVector M)) hs
  rw [eulerForm_projectiveRoot M hl hmem, map_neg] at h1
  have h2 := defect_coxeter_zpow (M := M) hl hmem 1 x
  rw [zpow_one] at h2
  linarith [nullVector_pos hM s]

include hM hl hmem in
/-- The inverse Coxeter element keeps the positive roots of nonpositive defect positive. -/
theorem nonneg_coxeter_inv_apply {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x ≤ 0) :
    0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ x := by
  refine (hx.apply _).nonneg_or_nonpos.resolve_right fun h => ?_
  obtain ⟨s, hs⟩ := exists_eq_projectiveRoot M hl hx hp h
  rw [hs, eulerForm_projectiveRoot M hl hmem] at hd
  linarith [nullVector_pos hM s]

include hM hl hmem in
/-- The positive roots of defect zero stay positive under every power of the Coxeter element. -/
theorem nonneg_coxeter_zpow_apply {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x = 0) (m : ℤ) :
    0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) x := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul, End.mul_apply]
    exact nonneg_coxeter_apply hM hl hmem (hx.apply _) ih
      (by rw [defect_coxeter_zpow hl hmem, hd])
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, map_mul, End.mul_apply]
    exact nonneg_coxeter_inv_apply hM hl hmem (hx.apply _) ih
      (by rw [defect_coxeter_zpow hl hmem, hd])

include hM hl hmem in
/-- A translate is positive exactly when the exponent is not negative. -/
theorem orbitRoot_nonneg_iff {m : ℤ} {s : B} : 0 ≤ orbitRoot M l m s ↔ 0 ≤ m := by
  have hpos : ∀ k : ℕ, 0 ≤ orbitRoot M l k s := by
    intro k
    induction k with
    | zero => simpa [orbitRoot] using projectiveRoot_nonneg M hl hmem s
    | succ k ih =>
      rw [Nat.cast_succ, add_comm, ← titsRepresentation_zpow_orbitRoot, zpow_one]
      exact nonneg_coxeter_apply hM hl hmem (isRoot_orbitRoot M l _ s) ih
        (defect_orbitRoot_pos hM hl hmem _ s).le
  have hneg : ∀ k : ℕ, orbitRoot M l (-(k + 1 : ℕ)) s ≤ 0 := by
    intro k
    induction k with
    | zero => simpa [orbitRoot] using coxeter_inv_projectiveRoot_nonpos M hl hmem s
    | succ k ih =>
      have h := nonneg_coxeter_inv_apply hM hl hmem (isRoot_orbitRoot M l (-(k + 1 : ℕ)) s).neg
        (neg_nonneg.2 ih)
        (by simpa using (defect_orbitRoot_pos hM hl hmem (-(k + 1 : ℕ)) s).le)
      rw [map_neg, neg_nonneg, ← zpow_neg_one, titsRepresentation_zpow_orbitRoot] at h
      convert h using 2
      push_cast
      ring
  constructor
  · intro h
    by_contra hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k + 1 : ℕ) := ⟨(-m - 1).toNat, by omega⟩
    exact (isRoot_orbitRoot M l _ s).not_nonpos h (hneg k)
  · intro h
    lift m to ℕ using h
    exact hpos m

include hM hl hmem in
/-- A translate determines the exponent and the index. -/
theorem orbitRoot_inj {m m' : ℤ} {s s' : B} (h : orbitRoot M l m s = orbitRoot M l m' s') :
    m = m' ∧ s = s' := by
  have key : ∀ {m m' : ℤ} {s s' : B}, orbitRoot M l m s = orbitRoot M l m' s' → m ≤ m' := by
    intro m m' s s' h
    have h1 : orbitRoot M l (m' - m) s' = orbitRoot M l 0 s := by
      rw [show m' - m = -m + m' by ring, ← titsRepresentation_zpow_orbitRoot, ← h,
        titsRepresentation_zpow_orbitRoot, neg_add_cancel]
    have h2 := (orbitRoot_nonneg_iff hM hl hmem (m := m' - m) (s := s')).1
      (h1 ▸ (orbitRoot_nonneg_iff hM hl hmem).2 le_rfl)
    omega
  obtain rfl := le_antisymm (key h) (key h.symm)
  refine ⟨rfl, ?_⟩
  have h1 : projectiveRoot M l s = projectiveRoot M l s' := by
    simpa [orbitRoot] using
      congrArg (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m)⁻¹) h
  have h2 := eulerForm_projectiveRoot M hl hmem (Pi.single s 1) s
  rw [h1, eulerForm_projectiveRoot M hl hmem] at h2
  by_contra hne
  simp [Pi.single_eq_of_ne (Ne.symm hne)] at h2

include hM hl hmem in
/-- Every root of positive defect is a translate of a projective root. -/
theorem exists_orbitRoot_eq {α : B → ℝ} (hα : IsRoot M α)
    (hd : 0 < eulerForm M l (nullVector M) α) : ∃ m s, orbitRoot M l m s = α := by
  set c := M.toCoxeterSystem.wordProd l with hc
  set δ := nullVector M with hδ
  obtain ⟨h, hh, hsub⟩ := exists_pow_sub_mem hM c
  have shift : ∀ x, ∃ a : ℝ, M.titsRepresentation (c ^ h) x = x + a • δ := fun x => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hsub x)
    exact ⟨a, by rw [hδ, ha]; abel⟩
  obtain ⟨a, ha⟩ := shift α
  have hne : Nonempty B := by
    rcases isEmpty_or_nonempty B with hB | hB
    · exact absurd (funext fun b => hB.elim b) hα.ne_zero
    · exact hB
  obtain ⟨s₀⟩ := hne
  set β := projectiveRoot M l s₀ with hβ
  obtain ⟨b, hb⟩ := shift β
  have iter : ∀ (x : B → ℝ) (t : ℝ), M.titsRepresentation (c ^ h) x = x + t • δ →
      ∀ n : ℕ, M.titsRepresentation (c ^ (h * n)) x = x + (n * t) • δ := by
    intro x t hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, map_mul, End.mul_apply, hx, map_add, map_smul, ih,
        hδ, titsRepresentation_nullVector, Nat.cast_succ]
      module
  have hflip : ∀ x, eulerForm M l x δ = -eulerForm M l δ x := eulerForm_nullVector_right hmem
  have hδδ : eulerForm M l δ δ = 0 := eulerForm_nullVector_self hmem
  have hβd : eulerForm M l δ β = δ s₀ := eulerForm_projectiveRoot M hl hmem δ s₀
  have hδ0 := nullVector_pos hM s₀
  -- the increments are proportional to the defects
  have hprop : a * eulerForm M l δ β = b * eulerForm M l δ α := by
    have := eulerForm_coxeter_zpow (M := M) hl hmem (h : ℤ) α β
    rw [zpow_natCast, ← hc, ha, hb] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hδδ,
      hflip] at this
    linarith
  have hb0 : 0 < b := by
    have hnn : ∀ k : ℕ, 0 ≤ M.titsRepresentation (c ^ k) β := fun k => by
      have := (orbitRoot_nonneg_iff hM hl hmem (s := s₀)).2 (Int.natCast_nonneg k)
      rwa [orbitRoot, zpow_natCast] at this
    rcases lt_trichotomy 0 b with hb0 | hb0 | hb0
    · exact hb0
    · exfalso
      refine (isRoot_projectiveRoot M l s₀).apply c⁻¹ |>.not_nonpos ?_
        (coxeter_inv_projectiveRoot_nonpos M hl hmem s₀)
      have e : M.titsRepresentation (c ^ (h - 1)) β = M.titsRepresentation c⁻¹ β := by
        conv_rhs => rw [show β = M.titsRepresentation (c ^ h) β by rw [hb, ← hb0]; simp]
        rw [← End.mul_apply, ← map_mul]
        congr 2
        rw [← Nat.succ_pred_eq_of_pos hh, pow_succ']
        simp [hc]
      exact e ▸ hnn (h - 1)
    · exfalso
      obtain ⟨n, hn⟩ := exists_nat_gt (β s₀ / (-b * δ s₀))
      have := hnn (h * n) s₀
      rw [iter β b hb n] at this
      rw [div_lt_iff₀ (mul_pos (neg_pos.2 hb0) hδ0)] at hn
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      nlinarith
  have ha0 : 0 < a := by
    rw [hβd] at hprop
    nlinarith [mul_pos hb0 hd]
  obtain ⟨n, hn⟩ := exists_nat_gt (|α s₀| / (a * δ s₀))
  rw [div_lt_iff₀ (mul_pos ha0 hδ0)] at hn
  have hup : 0 ≤ M.titsRepresentation (c ^ ((h * n : ℕ) : ℤ)) α := by
    rw [zpow_natCast]
    refine (hα.apply _).nonneg_or_nonpos.resolve_right fun hle => ?_
    have := hle s₀
    rw [iter α a ha n] at this
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith [neg_abs_le (α s₀)]
  have hdown : ¬ 0 ≤ M.titsRepresentation (c ^ (-((h * n : ℕ) : ℤ))) α := by
    intro hge
    have e : M.titsRepresentation (c ^ (-((h * n : ℕ) : ℤ))) α = α - (n * a) • δ := by
      rw [zpow_neg, zpow_natCast]
      have := congrArg (M.titsRepresentation (c ^ (h * n))⁻¹) (iter α a ha n)
      rw [Representation.inv_self_apply, map_add, map_smul, hδ,
        titsRepresentation_nullVector] at this
      rw [eq_sub_iff_add_eq, hδ]
      exact this.symm
    have := hge s₀
    rw [e] at this
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith [le_abs_self (α s₀)]
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, ¬ 0 ≤ M.titsRepresentation (c ^ k) α ∧
      0 ≤ M.titsRepresentation (c ^ (k + 1)) α := by
    by_contra hcon
    push Not at hcon
    have : ∀ j : ℕ, ¬ 0 ≤ M.titsRepresentation (c ^ (-((h * n : ℕ) : ℤ) + j)) α := by
      intro j
      induction j with
      | zero => simpa using hdown
      | succ j ih => rw [Nat.cast_succ, ← add_assoc]; exact hcon _ ih
    refine this (2 * (h * n)) ?_
    convert hup using 3
    push_cast
    ring_nf
  have hy : IsRoot M (M.titsRepresentation (c ^ (k + 1)) α) := hα.apply _
  obtain ⟨s, hs⟩ := exists_eq_projectiveRoot M hl hy hk' (by
    rw [← End.mul_apply, ← map_mul, add_comm, zpow_add, zpow_one, ← hc, inv_mul_cancel_left]
    exact (hα.apply _).nonneg_or_nonpos.resolve_left hk)
  refine ⟨-(k + 1), s, ?_⟩
  rw [orbitRoot, ← hs, ← hc, zpow_neg, Representation.inv_self_apply]

include hM hl hmem in
/-- The Euler form against a positive root of defect zero. -/
theorem eulerForm_orbitRoot_of_horizontal {z : B → ℝ} (hz : IsRoot M z) (hp : 0 ≤ z)
    (hd : eulerForm M l (nullVector M) z = 0) (m : ℤ) (s : B) :
    eulerForm M l (orbitRoot M l m s) z ≤ 0 ∧ 0 ≤ eulerForm M l z (orbitRoot M l m s) := by
  have key : ∀ k : ℤ, eulerForm M l z (orbitRoot M l k s) =
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (-k)) z s := fun k => by
    rw [← eulerForm_coxeter_zpow hl hmem (-k) z, titsRepresentation_zpow_orbitRoot,
      neg_add_cancel, ← eulerForm_projectiveRoot M hl hmem
        (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (-k)) z) s]
    simp [orbitRoot]
  refine ⟨?_, key m ▸ nonneg_coxeter_zpow_apply hM hl hmem hz hp hd (-m) s⟩
  have h := eulerForm_coxeter_right M hl hmem z (orbitRoot M l m s)
  have e := titsRepresentation_zpow_orbitRoot M l 1 m s
  rw [zpow_one] at e
  rw [e, key] at h
  have hnn : 0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (-(1 + m))) z s :=
    nonneg_coxeter_zpow_apply hM hl hmem hz hp hd _ s
  linarith

include hM hl hmem in
/-- The Euler form of two translates, the first pair of exponent and position being smaller. -/
theorem eulerForm_orbitRoot_of_lt {m m' : ℤ} {s s' : B}
    (h : m < m' ∨ m = m' ∧ l.idxOf s < l.idxOf s') :
    eulerForm M l (orbitRoot M l m s) (orbitRoot M l m' s') ≤ 0 ∧
      0 ≤ eulerForm M l (orbitRoot M l m' s') (orbitRoot M l m s) := by
  have key : ∀ k : ℤ, eulerForm M l (orbitRoot M l m' s') (orbitRoot M l k s) =
      orbitRoot M l (m' - k) s' s := fun k => by
    rw [← eulerForm_coxeter_zpow hl hmem (-k), titsRepresentation_zpow_orbitRoot,
      titsRepresentation_zpow_orbitRoot, neg_add_cancel, neg_add_eq_sub,
      ← eulerForm_projectiveRoot M hl hmem (orbitRoot M l (m' - k) s') s]
    simp [orbitRoot]
  refine ⟨?_, key m ▸ (orbitRoot_nonneg_iff hM hl hmem).2 (by omega) s⟩
  rcases lt_or_eq_of_le (show m ≤ m' by omega) with hlt | rfl
  · have h1 := eulerForm_coxeter_right M hl hmem (orbitRoot M l m' s') (orbitRoot M l m s)
    have e := titsRepresentation_zpow_orbitRoot M l 1 m s
    rw [zpow_one] at e
    rw [e, key] at h1
    have hnn : 0 ≤ orbitRoot M l (m' - (1 + m)) s' s :=
      (orbitRoot_nonneg_iff hM hl hmem).2 (by omega) s
    linarith
  · have hidx := h.resolve_left (lt_irrefl _)
    have hne : s' ≠ s := fun e => hidx.2.ne (by rw [e])
    rw [← eulerForm_coxeter_zpow hl hmem (-m), titsRepresentation_zpow_orbitRoot,
      titsRepresentation_zpow_orbitRoot, neg_add_cancel]
    simp only [orbitRoot, zpow_zero, map_one, End.one_apply]
    rw [eulerForm_projectiveRoot M hl hmem, projectiveRoot,
      titsRepresentation_wordProd_apply_of_notMem, Pi.single_eq_of_ne hne]
    intro hs'
    obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hs'
    rw [List.getElem_take] at hjs
    have hjl : j < l.length := lt_of_lt_of_le hj (by simp)
    have : l.idxOf s' = j := hjs ▸ hl.idxOf_getElem j hjl
    simp only [List.length_take] at hj
    omega

end GarsideBaxter
