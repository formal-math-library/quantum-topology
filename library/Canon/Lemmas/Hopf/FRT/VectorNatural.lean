/-
The blocks of a classical vector datum are natural for the gauged vector representation.
-/
import Canon.Lemmas.Hopf.FRT.VectorBlocks

/-!
# Naturality for the gauged vector representation

The slices of the two blocks next to the diagonal are, up to a diagonal factor and a scalar, the
gauged matrices of `F i` and of `E i`, and the simple roots separate the weights of words, as `q`
is not a root of unity. So the blocks are natural for the coefficients of the gauged vector
representation of a series other than `A`.

## Main results

* `ClassicalSeries.isNatural_blocks`.
-/

open scoped TensorProduct

open Finset Matrix Coalgebra Bialgebra.FRT BMW.Datum QuantumGroup

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A) {n : ℕ}
include hS

/-- The simple roots separate the weights. -/
theorem eq_zero_of_simpleRoot_dotProduct (hn : S.minParam ≤ n) {v : Fin n → ℤ}
    (h : ∀ i, S.simpleRoot n i ⬝ᵥ v = 0) : v = 0 := by
  have hsum : ∀ x : ℕ, ∀ hx : x < n,
      ∑ l : Fin n, (if (l : ℕ) = x then (1 : ℤ) else 0) * v l = v ⟨x, hx⟩ := fun x hx => by
    rw [Finset.sum_eq_single ⟨x, hx⟩ (fun l _ hl => by
      rw [if_neg fun e => hl (Fin.ext e), zero_mul]) (by simp)]
    simp
  have hrank : S.rank n = n := by
    rcases S with _ | ⟨_ | _⟩ | _ <;> first | exact absurd rfl hS | rfl
  have hstep : ∀ i (hi : i + 1 < n), v ⟨i, by omega⟩ = v ⟨i + 1, hi⟩ := fun i hi => by
    have e := h ⟨i, by omega⟩
    simp only [dotProduct, simpleRoot, if_pos hi, sub_mul, Finset.sum_sub_distrib,
      hsum i (by omega), hsum (i + 1) hi] at e
    omega
  have hconst : ∀ i (hi : i < n), v ⟨i, hi⟩ = v ⟨n - 1, by omega⟩ := fun i hi => by
    obtain ⟨j, hj⟩ : ∃ j, i + j + 1 = n := ⟨n - i - 1, by omega⟩
    induction j generalizing i with
    | zero => congr 2; omega
    | succ j ih => rw [hstep i (by omega)]; exact ih (i + 1) (by omega) (by omega)
  suffices h0 : n = 0 ∨ ∃ hn0 : n - 1 < n, v ⟨n - 1, hn0⟩ = 0 by
    funext l
    rcases h0 with h0 | ⟨_, h0⟩
    · exact absurd l.2 (by omega)
    · exact (hconst l l.2).trans h0
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact Or.inl h0
  refine Or.inr ⟨by omega, ?_⟩
  have e := h ⟨n - 1, by omega⟩
  have hlast : ¬(n - 1 + 1 < n) := by omega
  rcases S with _ | ⟨_ | _⟩ | _
  · exact absurd rfl hS
  · simp only [minParam] at hn
    have hd : ∀ l : Fin n, (if n ≤ (l : ℕ) + 2 then (1 : ℤ) else 0) =
        (if (l : ℕ) = n - 2 then 1 else 0) + (if (l : ℕ) = n - 1 then 1 else 0) := fun l => by
      have := l.isLt
      split_ifs <;> omega
    simp only [dotProduct, simpleRoot, if_neg hlast, hd, add_mul, Finset.sum_add_distrib,
      hsum (n - 2) (by omega), hsum (n - 1) (by omega)] at e
    have := hconst (n - 2) (by omega)
    omega
  · have hd : ∀ l : Fin n, ((l : ℕ) + 1 = n) = ((l : ℕ) = n - 1) := fun l => propext (by omega)
    simp only [dotProduct, simpleRoot, if_neg hlast, hd, hsum (n - 1) (by omega)] at e
    exact e
  · have hd : ∀ l : Fin n, (if (l : ℕ) + 1 = n then (2 : ℤ) else 0) =
        2 * (if (l : ℕ) = n - 1 then 1 else 0) := fun l => by
      have := l.isLt
      split_ifs <;> omega
    simp only [dotProduct, simpleRoot, if_neg hlast, hd, mul_assoc, ← Finset.mul_sum,
      hsum (n - 1) (by omega)] at e
    omega

variable {t : kˣ}

/-- The product of the diagonal entries of the blocks at a word. -/
theorem prod_blockDiag (s : Fin (S.dim n)) {a : ℕ} (I : Fin a → Fin (S.dim n)) :
    ∏ l, BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s (I l) =
      ((t ^ ((S.scale : ℤ) *
        (S.vectorWeight n s ⬝ᵥ ∑ l, S.vectorWeight n (I l))) : kˣ) : k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, blockDiag_eq_zpow hS, ← Units.val_mul,
      ← zpow_add, dotProduct_add, mul_add]

omit hS in
/-- The first entry of a root pair in a block. -/
theorem blockDiag_apply_of_ne {q : k} {s u : Fin (S.dim n)} (h : u ≠ s) (h' : u ≠ Fin.rev s) :
    BMW.Datum.blockDiag q u s = 1 := by
  simp [BMW.Datum.blockDiag, h, h']

omit hS in
/-- The diagonal of the blocks at the opposite index. -/
theorem blockDiag_apply_rev (q : k) (s : Fin (S.dim n)) :
    BMW.Datum.blockDiag q s (Fin.rev s) = if s = Fin.rev s then 1 else q⁻¹ := by
  unfold BMW.Datum.blockDiag
  rw [Fin.rev_rev]
  by_cases h : s = Fin.rev s
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_pos rfl]

variable {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)
include hd

omit hS in
/-- The slices of the lower block above the diagonal. -/
theorem sliceOne_downBlock_eq_single {s u : Fin (S.dim n)} (hsu : s < u) :
    sliceOne d.downBlock s u =
      Matrix.single s u (((t ^ S.scale : kˣ) : k) - ((t ^ S.scale : kˣ) : k)⁻¹) +
      Matrix.single (Fin.rev u) (Fin.rev s)
        (-((((t ^ S.scale : kˣ) : k) - ((t ^ S.scale : kˣ) : k)⁻¹) *
          (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) u /
            YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) s))) := by
  ext I J
  simp only [sliceOne, downBlock, of_apply, hd.X_eq, YangBaxter.vectorBraiding, Matrix.add_apply,
    Matrix.single_apply, Prod.mk.injEq]
  rw [if_neg fun e => hsu.ne' e.2, zero_add, sub_eq_add_neg]
  congr 1
  · by_cases h : s = I ∧ u = J
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsu]
    · rw [if_neg h, if_neg fun e => h ⟨e.1.1.symm, e.1.2⟩]
  · by_cases h : Fin.rev u = I ∧ Fin.rev s = J
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsu]
    · rw [if_neg h, if_neg fun e => h ⟨e.2.1.symm, e.1.symm⟩, neg_zero]

omit hS in
/-- The slices of the upper block above the diagonal. -/
theorem sliceOne_upBlock_eq_single {s u : Fin (S.dim n)} (hsu : s < u) :
    sliceOne d.upBlock s u =
      Matrix.single u s (((t ^ S.scale : kˣ) : k) - ((t ^ S.scale : kˣ) : k)⁻¹) +
      Matrix.single (Fin.rev s) (Fin.rev u)
        (-((((t ^ S.scale : kˣ) : k) - ((t ^ S.scale : kˣ) : k)⁻¹) *
          (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) (Fin.rev s) /
            YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k)
              (Fin.rev u)))) := by
  ext I J
  simp only [sliceOne, upBlock, of_apply, hd.X_eq, YangBaxter.vectorBraiding, Matrix.add_apply,
    Matrix.single_apply, Prod.mk.injEq]
  rw [if_neg fun e => hsu.ne e.1, zero_add, sub_eq_add_neg]
  congr 1
  · by_cases h : u = I ∧ s = J
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsu]
    · rw [if_neg h, if_neg fun e => h ⟨e.1.2.symm, e.1.1⟩]
  · by_cases h : Fin.rev s = I ∧ Fin.rev u = J
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsu]
    · rw [if_neg h, if_neg fun e => h ⟨by rw [e.2.1, Fin.rev_rev], by rw [e.1, Fin.rev_rev]⟩,
        neg_zero]

omit hd hS in
/-- A diagonal matrix times a matrix with one entry. -/
theorem diagonal_mul_single_eq {N : ℕ} (D : Fin N → k) (x y : Fin N) (a : k) :
    diagonal D * Matrix.single x y a = Matrix.single x y (D x * a) := by
  ext i j
  rw [diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  by_cases h : x = i ∧ y = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

omit hd hS in
/-- A matrix with two entries is a multiple of another one with a diagonal factor in front. -/
theorem exists_smul_diagonal_mul {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N} {α β γ δ : k} (D : Fin N → k)
    (h : (x₁ = x₂ ∧ y₁ = y₂ ∧ D x₁ * (α + β) ≠ 0) ∨
      (D x₁ * α ≠ 0 ∧ γ * (D x₂ * β) = δ * (D x₁ * α))) :
    ∃ c : k, Matrix.single x₁ y₁ γ + Matrix.single x₂ y₂ δ =
      diagonal D * (c • (Matrix.single x₁ y₁ α + Matrix.single x₂ y₂ β)) := by
  rcases h with ⟨rfl, rfl, h⟩ | ⟨h, e⟩
  · obtain ⟨hD, hαβ⟩ := mul_ne_zero_iff.1 h
    refine ⟨(γ + δ) / (D x₁ * (α + β)), ?_⟩
    rw [← Matrix.single_add, ← Matrix.single_add, Matrix.smul_single, diagonal_mul_single_eq,
      smul_eq_mul]
    congr 1
    field_simp
  · obtain ⟨hD, hα⟩ := mul_ne_zero_iff.1 h
    refine ⟨γ / (D x₁ * α), ?_⟩
    rw [smul_add, Matrix.mul_add, Matrix.smul_single, Matrix.smul_single,
      diagonal_mul_single_eq, diagonal_mul_single_eq, smul_eq_mul, smul_eq_mul]
    congr 2
    · field_simp
    · field_simp
      linear_combination -e

omit hd in
/-- The gauge cancels in the ratio of the weights of the cup. -/
theorem weight_ratio_gauge (s u : Fin (S.dim n)) :
    YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) u /
        YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) s =
      -S.pairSign n t s u * (S.gauge n t s * S.gauge n t (Fin.rev s)) /
        (S.gauge n t u * S.gauge n t (Fin.rev u)) := by
  have e₁ := gauge_mul_vectorWeight hS n t u
  have e₂ := gauge_mul_vectorWeight hS n t s
  have g := S.gauge_ne_zero n t
  have hsq : S.formSign (k := k) n s * S.formSign n s = 1 := by
    unfold formSign
    split_ifs <;> simp
  have hs : S.formSign (k := k) n s ≠ 0 := left_ne_zero_of_mul_eq_one hsq
  have hw : YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) s ≠ 0 :=
    fun h0 => by
      rw [h0, mul_zero, eq_comm] at e₂
      exact mul_ne_zero hs (Units.ne_zero _) e₂
  rw [pairSign, neg_neg, zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
  have := Units.ne_zero (t ^ S.rhoExponent n s)
  field_simp [g u, g s, g (Fin.rev u), g (Fin.rev s)]
  linear_combination ((t ^ S.rhoExponent n s : kˣ) : k) * e₁ -
    (((t ^ S.rhoExponent n u : kˣ) : k) * S.formSign n u * S.formSign n s) * e₂ -
    (((t ^ S.rhoExponent n s : kˣ) : k) * ((t ^ S.rhoExponent n u : kˣ) : k) *
      S.formSign n u) * hsq

omit hd in
/-- The scalar identity behind a root pair. -/
theorem rootPair_scalar (s u : Fin (S.dim n)) (z e α β : k)
    (hβ : β * e = S.pairSign n t s u * α) :
    z * (e * ((S.gauge n t (Fin.rev u))⁻¹ * S.gauge n t (Fin.rev s) * β)) =
      -(z * (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) u /
          YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) s)) *
        (1 * ((S.gauge n t s)⁻¹ * S.gauge n t u * α)) := by
  have g := S.gauge_ne_zero n t
  rw [weight_ratio_gauge hS s u]
  have h₁ := g s
  have h₂ := g u
  have h₃ := g (Fin.rev u)
  rw [show -(z * (-S.pairSign n t s u * (S.gauge n t s * S.gauge n t (Fin.rev s)) /
      (S.gauge n t u * S.gauge n t (Fin.rev u)))) * (1 * ((S.gauge n t s)⁻¹ * S.gauge n t u * α)) =
      z * S.gauge n t (Fin.rev s) / S.gauge n t (Fin.rev u) * (S.pairSign n t s u * α) by
    field_simp, ← hβ]
  ring

omit hd in
/-- The scalar identity behind a root pair in the upper block. -/
theorem rootPair_scalar_rev (s u : Fin (S.dim n)) (z e α β : k)
    (hβ : β * e = S.pairSign n t (Fin.rev u) (Fin.rev s) * α) :
    z * (e * ((S.gauge n t (Fin.rev s))⁻¹ * S.gauge n t (Fin.rev u) * β)) =
      -(z * (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) (Fin.rev s) /
          YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) (Fin.rev u))) *
        (1 * ((S.gauge n t u)⁻¹ * S.gauge n t s * α)) := by
  have g := S.gauge_ne_zero n t
  rw [weight_ratio_gauge hS (Fin.rev u) (Fin.rev s), Fin.rev_rev, Fin.rev_rev]
  have h₁ := g s
  have h₂ := g u
  have h₃ := g (Fin.rev s)
  rw [show -(z * (-S.pairSign n t (Fin.rev u) (Fin.rev s) *
      (S.gauge n t (Fin.rev u) * S.gauge n t u) / (S.gauge n t (Fin.rev s) * S.gauge n t s))) *
      (1 * ((S.gauge n t u)⁻¹ * S.gauge n t s * α)) =
      z * S.gauge n t (Fin.rev u) / S.gauge n t (Fin.rev s) *
        (S.pairSign n t (Fin.rev u) (Fin.rev s) * α) by field_simp, ← hβ]
  ring

omit hd hS in
/-- Rescaling leaves diagonal matrices alone. -/
theorem rescale_gauge_diagonal (D : Fin (S.dim n) → k) :
    rescale (S.gauge n t) (diagonal D) = diagonal D := by
  ext a b
  rw [rescale_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h
    rw [inv_mul_cancel₀ (S.gauge_ne_zero n t a), one_mul]
  · simp [diagonal_apply_ne _ h]

omit hd hS in
/-- The rescaling of a matrix with two entries. -/
theorem rescale_gauge_single_add (x y x' y' : Fin (S.dim n)) (a a' : k) :
    rescale (S.gauge n t) (Matrix.single x y a + Matrix.single x' y' a') =
      Matrix.single x y ((S.gauge n t x)⁻¹ * S.gauge n t y * a) +
        Matrix.single x' y' ((S.gauge n t x')⁻¹ * S.gauge n t y' * a') := by
  have h : ∀ (i j x y : Fin (S.dim n)) (a : k), (S.gauge n t i)⁻¹ * S.gauge n t j *
      Matrix.single x y a i j =
        Matrix.single x y ((S.gauge n t x)⁻¹ * S.gauge n t y * a) i j := fun i j x y a => by
    rw [Matrix.single_apply, Matrix.single_apply]
    by_cases h : x = i ∧ y = j
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  ext i j
  simp [rescale_apply, mul_add, h]

omit hd in
/-- The diagonal of the blocks has no zero. -/
theorem blockDiag_ne_zero (s a : Fin (S.dim n)) :
    BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s a ≠ 0 := by
  rw [blockDiag_eq_zpow hS]
  exact Units.ne_zero _

/-- The slices of both blocks at a root pair are the gauged matrices of `F i` and `E i`, up to
diagonal factors and scalars. -/
theorem IsRootPair.exists_slices {i : Fin (S.rank n)} {s u : Fin (S.dim n)} (hlt : s < u)
    (h : S.IsRootPair n t i s u) :
    (∃ c : k, sliceOne d.downBlock s u =
      diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) u) *
        (c • rescale (S.gauge n t) (S.vectorF n t i))) ∧
    ∃ c : k, sliceOne d.upBlock s u =
      diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s) *
        (c • rescale (S.gauge n t) (S.vectorE n t i)) := by
  obtain ⟨-, α, β, α', β', hF, hE, hab⟩ := h
  have g := S.gauge_ne_zero n t
  have hne' : ∀ (s a : Fin (S.dim n)) {x y : Fin (S.dim n)} {z : k}, z ≠ 0 →
      BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s a *
        ((S.gauge n t x)⁻¹ * S.gauge n t y * z) ≠ 0 := fun s a {x y z} hz =>
    mul_ne_zero (blockDiag_ne_zero hS s a)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (g _)) (g _)) hz)
  constructor
  · rw [sliceOne_downBlock_eq_single hd hlt, hF, rescale_gauge_single_add]
    refine exists_smul_diagonal_mul _ ?_
    rcases hab with ⟨e, hαβ, -⟩ | ⟨e, hα, -, hβ, -⟩
    · subst e
      refine Or.inl ⟨(Fin.rev_rev s).symm, rfl, ?_⟩
      rw [Fin.rev_rev, ← mul_add]
      exact hne' _ _ hαβ
    · refine Or.inr ⟨hne' _ _ hα, ?_⟩
      rw [blockDiag_apply_of_ne hlt.ne' e, blockDiag_apply_rev]
      exact rootPair_scalar hS s u _ _ α β hβ
  · rw [sliceOne_upBlock_eq_single hd hlt, hE, rescale_gauge_single_add]
    refine exists_smul_diagonal_mul _ ?_
    rcases hab with ⟨e, -, hαβ⟩ | ⟨e, -, hα, -, hβ⟩
    · subst e
      refine Or.inl ⟨rfl, (Fin.rev_rev s).symm, ?_⟩
      rw [Fin.rev_rev, ← mul_add]
      exact hne' _ _ hαβ
    · refine Or.inr ⟨hne' _ _ hα, ?_⟩
      rw [blockDiag_apply_of_ne hlt.ne fun e' => e (by rw [e', Fin.rev_rev]),
        blockDiag_apply_rev]
      exact rootPair_scalar_rev hS s u _ _ α' β' hβ

omit hd in
/-- The diagonal factor between the two ends of a root. -/
theorem diagonal_blockDiag_mul {i : Fin (S.rank n)} {s u : Fin (S.dim n)}
    (h : ∀ l, S.vectorWeight n u l = S.vectorWeight n s l + S.simpleRoot n i l) :
    diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) u) *
        diagonal (fun a => ((t ^ (-S.rootWeightPairing n i a) : kˣ) : k)) =
      diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s) ∧
    diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s) *
        diagonal (fun a => ((t ^ S.rootWeightPairing n i a : kˣ) : k)) =
      diagonal (BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) u) := by
  have hw : S.vectorWeight n u = S.vectorWeight n s + S.simpleRoot n i := funext h
  constructor <;> rw [diagonal_mul_diagonal] <;> congr 1 <;> funext a <;>
    rw [blockDiag_eq_zpow hS, blockDiag_eq_zpow hS, rootWeightPairing, ← Units.val_mul,
      ← zpow_add, hw, add_dotProduct] <;>
    congr 2 <;> ring

omit hd hS in
/-- The inverse of the Cartan element of a simple root in the vector representation. -/
theorem IsVectorRepresentation.map_K_neg
    {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
    (hπ : S.IsVectorRepresentation n t π) (i : Fin (S.rank n)) :
    π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        (-(RootDatum.rootLattice (S.cartanDatum n)).root i)) =
      diagonal fun a => ((t ^ (-S.rootWeightPairing n i a) : kˣ) : k) := by
  have h1 : π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
      ((RootDatum.rootLattice (S.cartanDatum n)).root i)) *
      π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        (-(RootDatum.rootLattice (S.cartanDatum n)).root i)) = 1 := by
    rw [← map_mul, Uq.K_mul_K_neg, map_one]
  rw [(hπ i).1] at h1
  refine (left_inv_eq_right_inv ?_ h1).symm
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  rw [← Units.val_mul, ← zpow_add]
  simp

variable (hn : S.minParam ≤ n) (hroot : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
include hn hroot

omit hd in
/-- Group-like elements of the simple roots separate the diagonals of the blocks at words. -/
theorem prod_blockDiag_eq {a b : ℕ} (I : Fin a → Fin (S.dim n)) (J : Fin b → Fin (S.dim n))
    (h : ∀ i, ∏ l, ((t ^ S.rootWeightPairing n i (I l) : kˣ) : k) =
      ∏ l, ((t ^ S.rootWeightPairing n i (J l) : kˣ) : k)) (s : Fin (S.dim n)) :
    ∏ l, BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s (I l) =
      ∏ l, BMW.Datum.blockDiag ((t ^ S.scale : kˣ) : k) s (J l) := by
  have hscale : 0 < S.scale := by rcases S with _ | ⟨_ | _⟩ | _ <;> simp [scale]
  have hinj : ∀ {a b : ℤ}, t ^ a = t ^ b → a = b := fun {a b} e => by
    by_contra hne
    have h1 : t ^ (a - b) = 1 := by rw [zpow_sub, e, mul_inv_cancel]
    have htroot : ∀ m : ℕ, 0 < m → t ^ m ≠ 1 := fun m hm e => hroot m hm (by
      rw [← pow_mul, mul_comm, pow_mul, e, one_pow])
    rcases Int.natAbs_eq (a - b) with h' | h'
    · rw [h', zpow_natCast] at h1
      exact htroot _ (by omega) h1
    · rw [h', zpow_neg, zpow_natCast, inv_eq_one] at h1
      exact htroot _ (by omega) h1
  have hzp : ∀ {a : ℕ} (f : Fin a → ℤ), ∏ l, t ^ f l = t ^ ∑ l, f l := fun {a} f => by
    induction a with
    | zero => simp
    | succ a ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, zpow_add]
  rw [prod_blockDiag hS, prod_blockDiag hS]
  have hsum : (∑ l, S.vectorWeight n (I l)) - ∑ l, S.vectorWeight n (J l) = 0 := by
    refine eq_zero_of_simpleRoot_dotProduct hS hn fun i => ?_
    have e := h i
    simp only [← Units.coe_prod, rootWeightPairing] at e
    rw [hzp, hzp, ← Finset.mul_sum, ← Finset.mul_sum] at e
    have e' := mul_left_cancel₀ (Nat.cast_ne_zero.2 hscale.ne') (hinj (Units.ext e))
    rw [dotProduct_sub, dotProduct_sum, dotProduct_sum, e', sub_self]
  rw [sub_eq_zero.1 hsum]

/-- **Naturality.**  The blocks of the datum of the series are natural for the coefficients of the
gauged vector representation, if `q` is not a root of unity. -/
theorem isNatural_blocks
    {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
    (hπ : S.IsVectorRepresentation n t π)
    {ρ : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
    (hρ : ∀ x, ρ x = rescale (S.gauge n t) (π x)) :
    IsNatural (k := k) (coordFun ρ) d.downBlock ∧ IsNatural (k := k) (coordFun ρ) d.upBlock := by
  obtain ⟨hHK, hHEF⟩ :=
    (Uq.uniqueHopfAlgebra k t (RootDatum.rootLattice (S.cartanDatum n))).default.2.2
  have hq : ((t ^ S.scale : kˣ) : k) ^ 2 + 1 ≠ 0 := fun h => by
    refine hroot 4 (by omega) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination (((t ^ S.scale : kˣ) : k) ^ 2 - 1) * h
  have hT : (t : k) + ↑t⁻¹ ≠ 0 := fun h => by
    refine hroot 4 (by omega) ?_
    have h4 : t ^ 4 = 1 := Units.ext (by
      rw [Units.val_inv_eq_inv_val] at h
      have := t.ne_zero
      field_simp at h
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      linear_combination ((t : k) ^ 2 - 1) * h)
    rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
  refine isNatural_blocks_of_rep hd hq
    (P := fun i a => ((t ^ S.rootWeightPairing n i a : kˣ) : k))
    (fun i => (hHK _).1) (fun i => (hHK _).2.1)
    (fun i => by rw [hρ, (hπ i).1, rescale_gauge_diagonal])
    (fun a b I J => prod_blockDiag_eq hS hn hroot I J) (fun L hL s u hsu => ?_)
  have hlt : s < u := Fin.lt_def.2 (by rcases hsu with e | ⟨-, e, -⟩ <;> omega)
  rcases exists_isRootPair hS hn t hT hsu with ⟨hε, h1, h2⟩ | ⟨i, hi⟩
  · refine Or.inl ?_
    rcases hL with rfl | rfl
    · exact (sliceOne_middle_eq_zero hd hε h1 h2).1
    · exact (sliceOne_middle_eq_zero hd hε h1 h2).2
  refine Or.inr ?_
  obtain ⟨hu, hs⟩ := diagonal_blockDiag_mul hS (t := t) hi.1
  obtain ⟨⟨c, hc⟩, c', hc'⟩ := hi.exists_slices hS hd hlt
  rcases hL with rfl | rfl
  · refine ⟨u, c • Uq.F k t (RootDatum.rootLattice (S.cartanDatum n)) i, 1,
      Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        (-(RootDatum.rootLattice (S.cartanDatum n)).root i), ?_, ?_,
      by simp [Algebra.TensorProduct.one_def], by simp, ?_, ?_, by simp⟩
    · rw [map_smul, (hHEF i).2.1, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · rw [map_smul, (hHEF i).2.2.2.1, smul_zero]
    · rw [map_smul, hρ, (hπ i).2.2, hc]
    · rw [hρ, hπ.map_K_neg, rescale_gauge_diagonal, hu]
  · refine ⟨s, c' • Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i,
      Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        ((RootDatum.rootLattice (S.cartanDatum n)).root i), 1, ?_, ?_,
      (hHK _).1, (hHK _).2.1, ?_, by simp, ?_⟩
    · rw [map_smul, (hHEF i).1, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · rw [map_smul, (hHEF i).2.2.1, smul_zero]
    · rw [map_smul, hρ, (hπ i).2.1, hc']
    · rw [hρ, (hπ i).1, rescale_gauge_diagonal, hs]

end ClassicalSeries
