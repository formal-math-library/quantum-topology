/-
The ends of a covering and the permutations along the chosen loops.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Labels

/-!
# Ends and cycles

The loop round a critical value moves as many labels as belong to ends there on which the covering
is not bijective.  If the large circle rotates the labels in cycles of the lengths `w i`, the
covering has one end at infinity for each `i` and is there a power of order `w i`.

## Main results

* `GromovWitten.IsPowerEnds.card_support_loop`
* `GromovWitten.IsPowerEnds.exists_equiv_of_rotation`
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Real

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ} {B : Anchor b w}

/-- **The labels that a chosen loop moves.** -/
theorem IsPowerEnds.card_support_loop {Y : Type*} [TopologicalSpace Y] {q : Y → ↥(range b)ᶜ}
    (cov : IsCoveringMap q) {ι : Type*} [Fintype ι] {k : ι → ℕ} {A : ι → ℂ → Y} {j : Fin r} {ρ : ℝ}
    (P : IsPowerEnds q (fun v => b j + ρ * v) k A) (hρ : 0 < ρ)
    (hρb : ∀ l, b l ∈ ball (b j) ρ → l = j) {S : Type*} [Fintype S] [DecidableEq S]
    (ε : S ≃ q ⁻¹' {B.base}) {τ : Equiv.Perm S}
    (hτ : ∀ s, cov.monodromy (B.loop j) (ε s) = ε (τ s)) :
    τ.support.card = ∑ a with k a ≠ 1, k a := by
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨η, y, δ, hη, hηρ, hy, hloop⟩ := B.exists_circle j ρ hρ
  have hmem : ∀ t : ℝ, b j + η * Complex.exp (2 * π * t * Complex.I) ∈ (range b)ᶜ := by
    rintro t ⟨l, hl⟩
    have hn : ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * π * t)
    obtain rfl := hρb l (by rw [hl, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hn, mul_one]
                            exact hηρ)
    exact mul_ne_zero hη (Complex.exp_ne_zero _) (left_eq_add.1 hl)
  let c : Path y y :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [hy])
      target' := Subtype.ext (by simp [hy]) }
  have hc : ∀ t, (c t : ℂ) = b j + η * Complex.exp (2 * π * t * Complex.I) := fun t => rfl
  refine P.card_support cov (w₀ := η / ρ) ?_ ?_ ?_ (s := 2 * π) (Or.inl rfl) (δ := δ) (c := c)
    (fun t => ?_) ε fun x => ?_
  · rw [ring, mem_ofPred, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact ⟨div_pos (norm_pos_iff.2 hη) hρ, (div_lt_one hρ).2 hηρ⟩
  · exact fun u _ v _ h => mul_left_cancel₀ hρC (add_left_cancel h)
  · rw [hy, mul_div_cancel₀ _ hρC]
  · rw [hc]
    push_cast
    field_simp
  · rw [← hτ, hloop c hc]

/-- **The ends at infinity.** -/
theorem IsPowerEnds.exists_equiv_of_rotation {Y : Type*} [TopologicalSpace Y]
    {q : Y → ↥(range b)ᶜ} (cov : IsCoveringMap q) {ι : Type*} {k : ι → ℕ} {A : ι → ℂ → Y}
    (P : IsPowerEnds q (fun v => B.radius / v) k A) (hw : ∀ i, 0 < w i)
    {ε : (Σ i, Fin (w i)) ≃ q ⁻¹' {B.base}} {c : Path B.base B.base}
    (hc : ∀ t, (c t : ℂ) = B.base * Complex.exp (2 * π * t * Complex.I))
    (hε : ∀ s, cov.monodromy (.mk c) (ε s) = ε (rotation w s)) :
    ∃ (e : Fin n ≃ ι) (u : Fin n → ℂ), (∀ i, k (e i) = w i) ∧
      (∀ i, u i ^ w i = B.radius / B.base) ∧
      ∀ i (m : Fin (w i)), (ε ⟨i, m⟩ : Y) = A (e i) (u i * turn (w i) ^ (m : ℕ)) := by
  have hR : (B.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 B.radius_pos.ne'
  have hbase := B.radius_div_base_mem_ring
  obtain ⟨G, hG⟩ := P.exists_equiv hbase
    (fun u hu v hv h => by
      rw [div_eq_div_iff (ne_zero_of_mem_ring le_rfl hu) (ne_zero_of_mem_ring le_rfl hv)] at h
      exact (mul_left_cancel₀ hR h).symm) (y := B.base) (div_div_cancel₀ hR).symm
  let x : Fin n → Σ a, {u : ℂ // u ^ k a = B.radius / B.base} := fun i => G.symm (ε ⟨i, ⟨0, hw i⟩⟩)
  have hxr : ∀ y : Σ a, {u : ℂ // u ^ k a = B.radius / B.base}, (y.2 : ℂ) ∈ ring 0 1 := fun y =>
    (pow_mem_ring_iff (P.pos y.1)).1 (by rw [y.2.2]; exact hbase)
  have hrot : ∀ i (m : ℕ), rotation w ⟨i, ⟨m % w i, m.mod_lt (hw i)⟩⟩ =
      ⟨i, ⟨(m + 1) % w i, (m + 1).mod_lt (hw i)⟩⟩ := fun i m => by
    have : NeZero (w i) := ⟨(hw i).ne'⟩
    refine congrArg (Sigma.mk i) (Fin.ext ?_)
    simp [Fin.val_add, Nat.add_mod]
  have hturn : ∀ a, turn (k a) ^ k a = 1 := fun a =>
    (isPrimitiveRoot_turn (P.pos a).ne').pow_eq_one
  have hmem : ∀ i (m : ℕ), (x i).2 * turn (k (x i).1) ^ m ∈ ring 0 1 ∧
      ((x i).2 * turn (k (x i).1) ^ m) ^ k (x i).1 = B.radius / B.base := fun i m => by
    have h : ((x i).2 * turn (k (x i).1) ^ m) ^ k (x i).1 = B.radius / B.base := by
      rw [mul_pow, (x i).2.2, ← pow_mul, mul_comm m, pow_mul, hturn, one_pow, mul_one]
    exact ⟨(pow_mem_ring_iff (P.pos _)).1 (h ▸ hbase), h⟩
  have key : ∀ i (m : ℕ), (ε ⟨i, ⟨m % w i, m.mod_lt (hw i)⟩⟩ : Y) =
      A (x i).1 ((x i).2 * turn (k (x i).1) ^ m) := fun i m => by
    induction m with
    | zero =>
      rw [pow_zero, mul_one, ← hG, G.apply_symm_apply]
      simp
    | succ m ih =>
      have hq : q (A (x i).1 ((x i).2 * turn (k (x i).1) ^ m)) = B.base :=
        (congrArg q ih).symm.trans (ε _).2
      rw [← hrot, ← hε, show ε ⟨i, ⟨m % w i, m.mod_lt (hw i)⟩⟩ = ⟨_, hq⟩ from Subtype.ext ih,
        P.monodromy_circle cov c (-(2 * π)) (B.circle_eq hc) (hmem i m).1 (hmem i m).2 hq, pow_succ,
        ← mul_assoc]
      rfl
  have keyG : ∀ i (m : ℕ), G ⟨(x i).1, ⟨_, (hmem i m).2⟩⟩ = ε ⟨i, ⟨m % w i, m.mod_lt (hw i)⟩⟩ :=
    fun i m => Subtype.ext ((hG _).trans (key i m).symm)
  have hx0 : ∀ i, ((x i).2 : ℂ) ≠ 0 := fun i => ne_zero_of_mem_ring le_rfl (hxr (x i))
  have hk : ∀ i, k (x i).1 = w i := fun i => by
    refine Nat.dvd_antisymm ?_ ?_
    · refine (isPrimitiveRoot_turn (P.pos (x i).1).ne').dvd_of_pow_eq_one _ ?_
      have h := (key i (w i)).symm.trans ((by simp : _ = _).trans (key i 0))
      have h1 := P.injOn _ (hmem i _).1 (hmem i _).1 h
      rw [pow_zero] at h1
      exact mul_left_cancel₀ (hx0 i) h1
    · have h := (keyG i (k (x i).1)).symm.trans ((by simp [hturn] : _ = _).trans (keyG i 0))
      exact Nat.dvd_of_mod_eq_zero (by simpa using ε.injective h)
  have hroot : ∀ i (y : Σ a, {u : ℂ // u ^ k a = B.radius / B.base}), y.1 = (x i).1 →
      ∃ m : ℕ, y = ⟨(x i).1, ⟨_, (hmem i m).2⟩⟩ := by
    rintro i ⟨a, u, hu⟩ (rfl : a = (x i).1)
    have : NeZero (k (x i).1) := ⟨(P.pos _).ne'⟩
    obtain ⟨m, -, hm⟩ := (isPrimitiveRoot_turn (P.pos (x i).1).ne').eq_pow_of_pow_eq_one
      (ξ := u / (x i).2) (by
        rw [div_pow, hu, (x i).2.2, div_self (ne_zero_of_mem_ring le_rfl hbase)])
    refine ⟨m, Sigma.ext rfl (heq_of_eq (Subtype.ext (Eq.symm ?_)))⟩
    exact (congrArg (((x i).2 : ℂ) * ·) hm).trans (mul_div_cancel₀ _ (hx0 i))
  have hinj : Injective fun i => (x i).1 := fun i' i h => by
    obtain ⟨m, hm⟩ := hroot i (x i') h
    have h1 := (keyG i m).symm.trans ((congrArg G hm).symm.trans (G.apply_symm_apply _))
    exact (congrArg Sigma.fst (ε.injective h1)).symm
  have hsurj : Surjective fun i => (x i).1 := fun a => by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (B.radius / B.base : ℂ) (P.pos a)
    obtain ⟨⟨i, m⟩, hs⟩ := ε.surjective (G ⟨a, u, hu⟩)
    have h1 := keyG i m
    simp only [Nat.mod_eq_of_lt m.2, Fin.eta] at h1
    exact ⟨i, congrArg Sigma.fst (G.injective (h1.trans hs))⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i => (x i).2, hk, fun i =>
    (congrArg (((x i).2 : ℂ) ^ ·) (hk i)).symm.trans (x i).2.2, fun i m => ?_⟩
  have h := key i m
  simp only [Nat.mod_eq_of_lt m.2, Fin.eta] at h
  exact h.trans (congrArg (fun j => A (x i).1 ((x i).2 * turn j ^ (m : ℕ))) (hk i))

end GromovWitten
