import Canon.Lemmas.QuiverSeries.RationalForm.Closure
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Families in quiver form with phases

At `q = i`, `b = 1` the monomial `(-q) ^ x * b ^ y * q ^ C` is the power `i ^ (C - x)`. A family in
quiver form has phases `φ s` when this exponent is `φ s` modulo `4` at every vertex of the class
`s`. Then no two vertices of a class cancel at `q = i`, `b = 1`, so the value there counts the
vertices. The operations on families in quiver form keep phases.
-/

open Finset QuiverSeries

namespace FurtherTheorems.KnotsQuivers

variable {ι κ σ τ : Type*} {K : Type*} [Field K]

/-- A linear form in class totals is a linear form in the exponent vector. -/
theorem sum_mul_classSum [Fintype ι] [Fintype κ] [DecidableEq κ] (w : ι → κ) (x : κ → ℤ)
    (d : ι → ℕ) : ∑ s, x s * classSum w d s = ∑ i, x (w i) * d i := by
  rw [← Finset.sum_fiberwise univ w]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [classSum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

/-- The fibre of the class totals of a renaming has one element. -/
theorem classFiber_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : κ → ℕ) : classFiber e g = {g ∘ e} := by
  have h (d : ι → ℕ) : classSum e d = d ∘ e.symm := funext fun s => by
    rw [classSum, Finset.sum_filter]
    exact (Finset.sum_eq_single_of_mem (e.symm s) (mem_univ _) fun i _ hi =>
      if_neg fun hs => hi (e.eq_symm_apply.2 hs)).trans (if_pos (e.apply_symm_apply s))
  ext d
  rw [mem_classFiber, mem_singleton, h, Equiv.comp_symm_eq]

/-- A monomial `(-q) ^ (x · d) * b ^ (y · d) * q ^ (d · C d)` with `C` symmetric and the phase
`C i i - x i = φ i` modulo `4` at every vertex `i`. -/
def IsPhaseMonomial [Fintype ι] (q b : K) (φ : ι → ZMod 4) (μ : (ι → ℕ) → K) : Prop :=
  ∃ (x y : ι → ℤ) (C : Matrix ι ι ℤ), C.IsSymm ∧ (∀ i, ((C i i - x i : ℤ) : ZMod 4) = φ i) ∧
    ∀ d : ι → ℕ, μ d = (-q) ^ (∑ i, x i * d i) * b ^ (∑ i, y i * d i) *
      q ^ (∑ i, ∑ j, C i j * d i * d j)

/-- Products of monomials add the phases. -/
theorem IsPhaseMonomial.mul [Fintype ι] {q b : K} (hq : q ≠ 0) (hb : b ≠ 0) {φ ψ : ι → ZMod 4}
    {μ ν : (ι → ℕ) → K} (hμ : IsPhaseMonomial q b φ μ) (hν : IsPhaseMonomial q b ψ ν) :
    IsPhaseMonomial q b (φ + ψ) fun d => μ d * ν d := by
  obtain ⟨x, y, C, hC, hφ, hμ⟩ := hμ; obtain ⟨x', y', C', hC', hψ, hν⟩ := hν
  refine ⟨x + x', y + y', C + C', hC.add hC', fun i => ?_, fun d => ?_⟩
  · rw [Matrix.add_apply, Pi.add_apply, Pi.add_apply, ← hφ, ← hψ, ← Int.cast_add,
      add_sub_add_comm]
  · simp only [hμ, hν, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [zpow_add₀ (neg_ne_zero.2 hq), zpow_add₀ hb, zpow_add₀ hq]
    ring

/-- A monomial in class totals is a monomial with the phases of the classes. -/
theorem IsPhaseMonomial.comp [Fintype ι] [Fintype κ] [DecidableEq κ] {q b : K} {φ : κ → ZMod 4}
    {μ : (κ → ℕ) → K} (hμ : IsPhaseMonomial q b φ μ) (w : ι → κ) :
    IsPhaseMonomial q b (φ ∘ w) fun d => μ (classSum w d) := by
  obtain ⟨x, y, C, hC, hφ, hμ⟩ := hμ
  refine ⟨x ∘ w, y ∘ w, C.submatrix w w, hC.submatrix w, fun i => hφ (w i), fun d => ?_⟩
  have h : ∑ s, ∑ t, C s t * classSum w d s * classSum w d t =
      ∑ s, (∑ j, C s (w j) * d j) * classSum w d s := Finset.sum_congr rfl fun s _ => by
    rw [← sum_mul_classSum w (C s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => mul_right_comm _ _ _
  simp only [hμ, h, sum_mul_classSum w x, sum_mul_classSum w y,
    sum_mul_classSum w fun s => ∑ j, C s (w j) * d j]
  exact congrArg (_ * q ^ ·) (Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _)

/-- Inverting the parameters changes the signs of the phases. -/
theorem IsPhaseMonomial.inv [Fintype ι] {q b : K} {φ : ι → ZMod 4} {μ : (ι → ℕ) → K}
    (hμ : IsPhaseMonomial q⁻¹ b⁻¹ (-φ) μ) : IsPhaseMonomial q b φ μ := by
  obtain ⟨x, y, C, hC, hφ, hμ⟩ := hμ
  refine ⟨-x, -y, -C, hC.neg, fun i => ?_, fun d => ?_⟩
  · rw [Matrix.neg_apply, Pi.neg_apply, ← neg_sub', Int.cast_neg, hφ, Pi.neg_apply, neg_neg]
  · simp only [hμ, ← inv_neg, inv_zpow', Pi.neg_apply, Matrix.neg_apply, neg_mul,
      Finset.sum_neg_distrib]

/-- A family in quiver form with the phase `φ s` at the vertices of the class `s`. -/
def IsPhaseFamily [Fintype σ] [DecidableEq σ] (q b : K) (φ : σ → ZMod 4) (F : (σ → ℕ) → K) :
    Prop :=
  ∃ (m : ℕ) (w : Fin m → σ) (μ : (Fin m → ℕ) → K), IsPhaseMonomial q b (φ ∘ w) μ ∧
    ∀ g, F g = ∑ d ∈ classFiber w g, μ d * quiverWeight q d

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q b : K} {φ : σ → ZMod 4}
  {F : (σ → ℕ) → K}

/-- A sum over any finite type of vertices is in quiver form. -/
theorem IsPhaseFamily.of_fintype [Fintype ι] [DecidableEq ι] (w : ι → σ) {μ : (ι → ℕ) → K}
    (hμ : IsPhaseMonomial q b (φ ∘ w) μ)
    (h : ∀ g, F g = ∑ d ∈ classFiber w g, μ d * quiverWeight q d) :
    IsPhaseFamily q b φ F := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, w ∘ e, _, hμ.comp e, fun g => ?_⟩
  refine (h g).trans (Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (sum_classFiber_comp e w g _))
  rw [classFiber_equiv, sum_singleton,
    mem_classFiber.1 ((classFiber_equiv e d).symm ▸ mem_singleton_self (d ∘ e))]
  exact congrArg (μ d * ·) (Equiv.prod_comp e fun i => (qPochhammerSelf (q ^ 2) (d i))⁻¹).symm

/-- Multiplication by a monomial in the class totals adds its phases. -/
theorem IsPhaseFamily.monomial_mul (hq : q ≠ 0) (hb : b ≠ 0) (hF : IsPhaseFamily q b φ F)
    {ψ : σ → ZMod 4} {ν : (σ → ℕ) → K} (hν : IsPhaseMonomial q b ψ ν) :
    IsPhaseFamily q b (φ + ψ) fun g => ν g * F g := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  refine ⟨m, w, _, hμ.mul hq hb (hν.comp w), fun g => ?_⟩
  simp only [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mem_classFiber.1 hd]
  ring

/-- Classes with equal phases can be merged. -/
theorem IsPhaseFamily.push (f : σ → τ) {ψ : τ → ZMod 4} (hF : IsPhaseFamily q b (ψ ∘ f) F) :
    IsPhaseFamily q b ψ fun g => ∑ g' ∈ classFiber f g, F g' := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  refine ⟨m, fun i => f (w i), μ, hμ, fun g => ?_⟩
  simp only [h]
  exact sum_classFiber_comp w f g _

/-- Splitting the class `s₀`, weighted by the Gaussian binomial coefficient, keeps the phase. -/
theorem IsPhaseFamily.split (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0)
    (hF : IsPhaseFamily q b φ F) (s₀ : σ) :
    IsPhaseFamily q b (fun o : Option σ => o.elim (φ s₀) φ) fun g' : Option σ → ℕ =>
      F (classSum (mergeInto s₀) g') *
        (qPochhammerSelf (q ^ 2) (g' none + g' (some s₀)) /
          (qPochhammerSelf (q ^ 2) (g' none) * qPochhammerSelf (q ^ 2) (g' (some s₀)))) := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  let A : Matrix (Fin m) {i // w i = s₀} ℤ := fun l x => if l < x ∧ w l = s₀ then 1 else 0
  have hA : IsPhaseMonomial q b 0 fun D : Fin m ⊕ {i // w i = s₀} → ℕ =>
      q ^ (2 * ∑ x : {i // w i = s₀},
        D (.inr x) * ∑ l with l < (x : Fin m) ∧ w l = s₀, D (.inl l)) := by
    refine ⟨0, 0, Matrix.fromBlocks 0 A A.transpose 0, ?_, fun i => ?_, fun D => ?_⟩
    · exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero rfl Matrix.isSymm_zero
    · rcases i with i | i <;> simp
    · have hsum : ∑ i, ∑ j, Matrix.fromBlocks 0 A A.transpose 0 i j * D i * D j =
          ((2 * ∑ x : {i // w i = s₀},
            D (.inr x) * ∑ l with l < (x : Fin m) ∧ w l = s₀, D (.inl l) : ℕ) : ℤ) := by
        have h (x : {i // w i = s₀}) : ∑ l, A l x * D (.inl l) =
            ∑ l with l < (x : Fin m) ∧ w l = s₀, (D (.inl l) : ℤ) := by
          simp [A, Finset.sum_filter]
        simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        push_cast
        simp only [← h, Finset.mul_sum, two_mul, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp only [hsum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zpow_zero, one_mul,
        zpow_natCast]
  convert IsPhaseFamily.of_fintype (copyClass w s₀) (φ := fun o : Option σ => o.elim (φ s₀) φ)
    (μ := _) ?_ fun g' => sum_classFiber_mul_gauss hq hq0 w s₀ μ g' using 2 with g'
  · rw [h]
  · convert (hμ.comp (Sum.elim id (↑))).mul hq0 hb hA using 1
    funext i
    rcases i with i | i
    · simp [copyClass]
    · simp [copyClass, i.2]

/-- Multiplication by `(X; q²)_n`, for `n` the total of a class and `X` of the right phase. -/
theorem IsPhaseFamily.mul_qPochhammer (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0)
    (hF : IsPhaseFamily q b φ F) (s₀ : σ) (c A : ℤ) (L : σ → ℤ)
    (h : ((2 + 2 * L s₀ - c : ℤ) : ZMod 4) = 0) :
    IsPhaseFamily q b φ fun g =>
      F g * Ring.qPochhammer ((-q) ^ c * b ^ A * q ^ (2 * ∑ s, L s * g s)) (q ^ 2) (g s₀) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]; exact hq _ (by omega)
  have hν : IsPhaseMonomial q b 0 fun g' : Option σ → ℕ =>
      (-1) ^ (g' none : ℤ) * q ^ ((g' none : ℤ) * g' none - g' none) *
        ((-q) ^ c * b ^ A * q ^ (2 * ∑ s, L s * classSum (mergeInto s₀) g' s)) ^ g' none := by
    let C : Matrix (Option σ) (Option σ) ℤ := fun o o' =>
      o.elim (o'.elim (1 + 2 * L s₀) L) fun s => o'.elim (L s) 0
    refine ⟨fun o => o.elim (c - 1) 0, fun o => o.elim A 0, C, ?_, fun o => ?_, fun g' => ?_⟩
    · ext o o'
      rcases o with _ | s <;> rcases o' with _ | s' <;> rfl
    · rcases o with _ | s
      · rw [Pi.zero_apply, ← h]
        exact congrArg _ (show 1 + 2 * L s₀ - (c - 1) = _ by ring)
      · simp [C]
    · have hC : ∑ o, ∑ o', C o o' * g' o * g' o' = g' none * g' none +
          2 * (∑ s, L s * classSum (mergeInto s₀) g' s) * g' none := by
        have h1 : ∑ s, L s * g' none * g' (some s) = (∑ s, L s * g' (some s)) * g' none := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _
        simp only [sum_mul_classSum, Fintype.sum_option, C, Option.elim_none, Option.elim_some,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, h1, mergeInto,
          Option.getD_none, Option.getD_some, ← Finset.sum_mul]
        ring
      have hx (n : ℤ) : ∑ o : Option σ, o.elim n 0 * g' o = n * g' none := by
        simp [Fintype.sum_option]
      have h2 : ((-q) ^ (g' none : ℤ))⁻¹ = (-1) ^ (g' none : ℤ) * (q ^ (g' none : ℤ))⁻¹ := by
        rw [← inv_zpow, ← inv_zpow, ← mul_zpow, neg_one_mul, inv_neg]
      simp only [hC, hx]
      rw [← zpow_natCast, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, sub_mul,
        zpow_sub₀ (neg_ne_zero.2 hq0), zpow_sub₀ hq0, zpow_add₀ hq0, one_mul, div_eq_mul_inv,
        div_eq_mul_inv, h2]
      ring
  have hφ : (fun o : Option σ => o.elim (φ s₀) φ) + 0 = φ ∘ mergeInto s₀ := by
    funext o
    rcases o with _ | s <;> simp [mergeInto]
  have key := IsPhaseFamily.push (mergeInto s₀) (ψ := φ)
    (hφ ▸ (hF.split hq hq0 hb s₀).monomial_mul hq0 hb hν)
  simp only [sum_classFiber_mergeInto] at key
  convert key using 1
  funext g
  have hp' := qPochhammer_eq_sum_pochCoeff hp (A := K)
    ((-q) ^ c * b ^ A * q ^ (2 * ∑ s, L s * g s)) (g s₀)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hp'
  rw [hp', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hm : classSum (mergeInto s₀) (moveOut s₀ g u) = g := funext fun s => by
    have := mem_range.1 hu
    rw [classSum_mergeInto]
    by_cases hs : s = s₀
    · subst hs; simp [moveOut]; omega
    · simp [moveOut, hs]
  have hn : u + moveOut s₀ g u (some s₀) = g s₀ := by
    have := mem_range.1 hu
    simp [moveOut]; omega
  rw [hm, ← hn, pochCoeff_add, show moveOut s₀ g u none = u from rfl]
  ring

/-- The parameters may be inverted; this changes the signs of the phases. -/
theorem IsPhaseFamily.inv (hq0 : q ≠ 0) (hF : IsPhaseFamily q⁻¹ b⁻¹ (-φ) F) :
    IsPhaseFamily q b φ F := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  have hn (n : ℕ) : qPochhammerSelf (q⁻¹ ^ 2) n * ((-q) ^ n * q ^ (n * n)) =
      qPochhammerSelf (q ^ 2) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hQ : (q ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
      rw [qPochhammerSelf_succ', qPochhammerSelf_succ', ← ih, inv_pow, inv_pow,
        show (-q) ^ (n + 1) * q ^ ((n + 1) * (n + 1)) =
          (-q) ^ n * q ^ (n * n) * -(q ^ 2) ^ (n + 1) by ring]
      field_simp
      ring
  have hw (d : Fin m → ℕ) : quiverWeight q⁻¹ d =
      (-q) ^ (∑ i, d i) * q ^ (∑ i, d i * d i) * quiverWeight q d := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, quiverWeight, quiverWeight,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := pow_ne_zero (d i) (neg_ne_zero.2 hq0)
    have := pow_ne_zero (d i * d i) hq0
    rw [← hn (d i), mul_inv]
    field_simp
  obtain ⟨x, y, C, hC, hφ, hμ⟩ := IsPhaseMonomial.inv hμ
  refine ⟨m, w, _, ⟨1 + x, y, 1 + C, Matrix.isSymm_one.add hC, fun i => ?_, fun d => rfl⟩,
    fun g => (h g).trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  · rw [Matrix.add_apply, Matrix.one_apply_eq, Pi.add_apply, Pi.one_apply, add_sub_add_left_eq_sub,
      hφ]
    rfl
  · have h1 : ∑ i, ∑ j, (1 : Matrix (Fin m) (Fin m) ℤ) i j * d i * d j =
        ((∑ i, d i * d i : ℕ) : ℤ) := by simp [Matrix.one_apply]
    simp only [hw, hμ, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib, h1,
      Pi.one_apply, one_mul, ← Nat.cast_sum]
    rw [zpow_add₀ (neg_ne_zero.2 hq0), zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    ring

/-- Renaming the classes renames the phases. -/
theorem IsPhaseFamily.comp_equiv (e : σ ≃ τ) (hF : IsPhaseFamily q b φ F) :
    IsPhaseFamily q b (φ ∘ e.symm) fun g : τ → ℕ => F (g ∘ e) := by
  have h := IsPhaseFamily.push e (ψ := φ ∘ e.symm) (by rwa [Function.comp_assoc, e.symm_comp_self])
  simpa only [classFiber_equiv, sum_singleton] using h

/-- A family with one class, written out: a sum over the exponent vectors of given total. -/
theorem IsPhaseFamily.exists_sum {c : ZMod 4} {R : ℕ → K}
    (hR : IsPhaseFamily q b (fun _ : Fin 1 => c) fun g => R (g 0)) :
    ∃ (m : ℕ) (x y : Fin m → ℤ) (C : Matrix (Fin m) (Fin m) ℤ), C.IsSymm ∧
      (∀ i, ((C i i - x i : ℤ) : ZMod 4) = c) ∧
      ∀ r, R r = ∑ d ∈ piAntidiag univ r, (-q) ^ (∑ i, x i * d i) * b ^ (∑ i, y i * d i) *
        q ^ (∑ i, ∑ j, C i j * d i * d j) * quiverWeight q d := by
  obtain ⟨m, w, μ, ⟨x, y, C, hC, hφ, hμ⟩, h⟩ := hR
  refine ⟨m, x, y, C, hC, hφ, fun r => (h fun _ => r).trans ?_⟩
  refine Finset.sum_congr (Finset.ext fun d => ?_) fun d _ => by rw [hμ]
  rw [mem_classFiber, mem_piAntidiag]
  simp [funext_iff, classSum, Subsingleton.elim _ (0 : Fin 1)]

end FurtherTheorems.KnotsQuivers
