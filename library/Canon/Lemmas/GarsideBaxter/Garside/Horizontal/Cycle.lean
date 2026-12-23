import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Basic

/-!
# Orbits of obtuse horizontal roots are cycles

On horizontal roots `A (x, y) = E x y - E x (c y)` for the Coxeter element `c`, so a set of
horizontal roots, stable under `c` and with nonpositive products between distinct members, has
`n ↦ E f (c^n e)` nondecreasing except where `c^n e = f`. As it is periodic, different orbits are
orthogonal and an orbit is a cycle `e, c e, …`, up to crossing pairs, which are excluded by their
product being at most `-2`.

* `GarsideBaxter.eulerForm_eq_zero_of_forall_pow_ne`: different orbits are orthogonal.
* `GarsideBaxter.eulerForm_eq_of_obtuse`: the Euler form of such a set.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
  {G : Finset (B → ℝ)} (hhor : ∀ g ∈ G, IsHorizontalRoot M l g)
  (hmap : ∀ g ∈ G, M.titsRepresentation (M.toCoxeterSystem.wordProd l) g ∈ G)
  (hobt : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → cartanForm M g h ≤ 0)

omit [DecidableEq B] in
include hmap in
/-- The translates of a member by powers of the Coxeter element are members. -/
theorem titsRepresentation_pow_mem {g : B → ℝ} (hg : g ∈ G) (n : ℕ) :
    M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) g ∈ G := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [pow_succ', map_mul]
    exact hmap _ ih

include hl hmem hmap hobt in
/-- The Euler form against the translates does not drop, except at a hit. -/
theorem eulerForm_pow_le_succ {e f : B → ℝ} (he : e ∈ G) (hf : f ∈ G) {n : ℕ}
    (hne : M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) e ≠ f) :
    eulerForm M l f (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) e) ≤
      eulerForm M l f (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (n + 1)) e) := by
  rw [pow_succ', map_mul, Module.End.mul_apply]
  have h := eulerForm_coxeter_sub M hl hmem f
    (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) e)
  rw [map_sub] at h
  linarith [hobt f hf _ (titsRepresentation_pow_mem hmap he n) (Ne.symm hne)]

include hM hl hmem hhor hmap hobt in
/-- Members of different orbits are orthogonal. -/
theorem eulerForm_eq_zero_of_forall_pow_ne {e f : B → ℝ} (he : e ∈ G) (hf : f ∈ G)
    (hne : ∀ n : ℕ, M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) e ≠ f) :
    eulerForm M l f e = 0 := by
  set c := M.toCoxeterSystem.wordProd l
  obtain ⟨p, hp, hfix⟩ := exists_pow_coxeter_eq_self hM hl hmem
  set u : ℕ → ℝ := fun n => eulerForm M l f (M.titsRepresentation (c ^ n) e) with hu
  have hmono : Monotone u :=
    monotone_nat_of_le_succ fun n => eulerForm_pow_le_succ hl hmem hmap hobt he hf (hne n)
  have hper : M.titsRepresentation (c ^ p) e = e := hfix e (hhor e he).2.2
  have hconst : ∀ n ∈ Finset.range p, u n = u 0 := fun n hn =>
    le_antisymm ((hmono (Finset.mem_range.1 hn).le).trans_eq (by
      simp only [hu, hper, pow_zero, map_one,
      Module.End.one_apply]))
      (hmono (Nat.zero_le n))
  -- the sum over a period is fixed, hence a multiple of `δ`
  set S : B → ℝ := ∑ n ∈ Finset.range p, M.titsRepresentation (c ^ n) e with hS
  have hcS : M.titsRepresentation c S = S := by
    refine sub_eq_zero.1 ?_
    rw [hS, map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun n _ => show
      M.titsRepresentation c (M.titsRepresentation (c ^ n) e) - M.titsRepresentation (c ^ n) e =
        M.titsRepresentation (c ^ (n + 1)) e - M.titsRepresentation (c ^ n) e by
        rw [pow_succ', map_mul, Module.End.mul_apply],
      Finset.sum_range_sub fun n => M.titsRepresentation (c ^ n) e, hper]
    simp
  obtain ⟨t, ht⟩ := (cartanForm_self_eq_zero_iff hM (x := S)).1 <| by
    have h := eulerForm_coxeter_sub M hl hmem S S
    rw [hcS, sub_self, map_zero] at h
    linarith
  have hE : eulerForm M l f S = 0 := by
    rw [ht, map_smul, eulerForm_nullVector_right hmem,
      show eulerForm M l (nullVector M) f = 0 from (hhor f hf).2.2, neg_zero, smul_zero]
  rw [hS, map_sum, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range] at hE
  simpa [hu, hp.ne'] using hE

include hM hl hmem hhor hmap hobt in
/-- Between the members of a set of horizontal roots that is stable under the Coxeter element,
obtuse, and in which crossing pairs have product at most `-2`, the Euler form is that of disjoint
oriented cycles. -/
theorem eulerForm_eq_of_obtuse
    (hcross : ∀ e ∈ G, ∀ f ∈ G, eulerForm M l e f < 0 → 0 < eulerForm M l f e →
      cartanForm M e f ≤ -2) :
    ∀ f ∈ G, ∀ g ∈ G, eulerForm M l f g = (if g = f then 1 else 0) -
      if g = M.titsRepresentation (M.toCoxeterSystem.wordProd l) f then 1 else 0 := by
  classical
  intro f hf g hg
  set c := M.toCoxeterSystem.wordProd l
  set v : ℕ → B → ℝ := fun n => M.titsRepresentation (c ^ n) f with hv
  have hv0 : v 0 = f := by simp [hv]
  have hv1 : v 1 = M.titsRepresentation c f := by simp [hv]
  have hvs : ∀ n, v (n + 1) = M.titsRepresentation c (v n) := fun n => by
    simp only [hv, pow_succ', map_mul, Module.End.mul_apply]
  obtain ⟨p, hp, hfix⟩ := exists_pow_coxeter_eq_self hM hl hmem
  have hex : ∃ r, 0 < r ∧ v r = f := ⟨p, hp, hfix f (hhor f hf).2.2⟩
  set r := Nat.find hex with hr
  obtain ⟨hr0, hvr⟩ := Nat.find_spec hex
  rw [← hr] at hr0 hvr
  have hmin : ∀ n, 0 < n → n < r → v n ≠ f := fun n h0 hn h =>
    Nat.find_min hex hn ⟨h0, h⟩
  have hvmod : ∀ n, v n = v (n % r) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n r with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_mod_left, ← ih d (by omega), add_comm r d]
        change M.titsRepresentation (c ^ (d + r)) f = _
        rw [pow_add, map_mul, Module.End.mul_apply,
          show M.titsRepresentation (c ^ r) f = f from hvr]
  set q : ℕ → ℝ := fun n => eulerForm M l f (v n) with hq
  have hq0 : q 0 = 1 := by simp [hq, hv0, (hhor f hf).1.eulerForm_self M hmem]
  have hq1 : q 1 = -1 := by
    simp [hq, hv1, c, eulerForm_coxeter_right M hl hmem, (hhor f hf).1.eulerForm_self M hmem]
  have hqr : q r = 1 := by simp only [hq, hvr, (hhor f hf).1.eulerForm_self M hmem]
  have hinv : ∀ a b k, eulerForm M l (v (a + k)) (v (b + k)) = eulerForm M l (v a) (v b) :=
    fun a b k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, ← add_assoc, hvs, hvs, eulerForm_coxeter M hl hmem, ih]
  have hsym : ∀ n, n ≤ r → q (n + 1) = -q (r - n) := fun n hn => by
    simp only [hq]
    rw [hvs, eulerForm_coxeter_right M hl hmem]
    have h := hinv 0 (r - n) n
    rw [zero_add, Nat.sub_add_cancel hn, hvr, hv0] at h
    rw [h]
  have hle : ∀ a b, 0 < a → a ≤ b → b ≤ r → q a ≤ q b := fun a b ha hab hb => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      exact (ih (by omega)).trans
        (eulerForm_pow_le_succ hl hmem hmap hobt hf hf (hmin b (by omega) (by omega)))
  have hr2 : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    rw [this, hq1] at hqr
    norm_num at hqr
  have hq2 : 0 ≤ q 2 := by
    by_contra h
    push Not at h
    have h12 : eulerForm M l f (v 1) < 0 := by
      have : q 1 < 0 := by rw [hq1]; norm_num
      exact this
    have h21 : 0 < eulerForm M l (v 1) f := by
      have : q 2 = -eulerForm M l (v 1) f := by
        simp only [hq]
        rw [hvs, eulerForm_coxeter_right M hl hmem]
      linarith
    have hA := hcross f hf (v 1) (titsRepresentation_pow_mem hmap hf 1) h12 h21
    have hsub := eulerForm_coxeter_sub M hl hmem f (v 1)
    rw [← hvs, map_sub] at hsub
    have : q 2 - q 1 = -cartanForm M f (v 1) := hsub
    linarith
  have hmid : ∀ n, 2 ≤ n → n < r → q n = 0 := fun n h2 hn => by
    refine le_antisymm ?_ (hq2.trans (hle 2 n (by omega) h2 hn.le))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hsym m (by omega)]
    exact neg_nonpos.2 (hq2.trans (hle 2 (r - m) (by omega) (by omega) (Nat.sub_le r m)))
  by_cases horb : ∃ n, v n = g
  · obtain ⟨n, rfl⟩ := horb
    rw [hvmod n, ← hv1]
    have hlt : n % r < r := Nat.mod_lt _ hr0
    change q (n % r) = _
    rcases Nat.lt_or_ge (n % r) 2 with h | h
    · have hne : v 1 ≠ f := hmin 1 (by omega) (by omega)
      interval_cases hn : n % r
      · simp [hq0, hv0, Ne.symm hne]
      · simp [hq1, hne]
    · have hne0 : v (n % r) ≠ f := hmin _ (by omega) hlt
      have hne1 : v (n % r) ≠ v 1 := fun he => by
        have hqq : q (n % r) = q 1 := by simp only [hq, he]
        rw [hmid _ h hlt, hq1] at hqq
        norm_num at hqq
      simp [hmid _ h hlt, hne0, hne1]
  · push Not at horb
    have h0 := eulerForm_eq_zero_of_forall_pow_ne hM hl hmem hhor hmap hobt
      (hmap f hf) hg fun n => by
        rw [← Module.End.mul_apply, ← map_mul, ← pow_succ]
        exact horb (n + 1)
    rw [eulerForm_coxeter_right M hl hmem, neg_eq_zero] at h0
    rw [h0, if_neg fun h : g = f => horb 0 (hv0.trans h.symm),
      if_neg fun h : g = M.titsRepresentation c f => horb 1 (hv1.trans h.symm), sub_zero]

end GarsideBaxter
