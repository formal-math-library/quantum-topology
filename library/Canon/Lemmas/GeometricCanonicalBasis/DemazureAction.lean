import Canon.Lemmas.Soergel.Demazure
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Demazure operators on the cohomology of spaces of lines

The polynomials in the classes of several lines give morphisms to an object `P`, for instance the
direct image of the constant sheaf of a space of flags. If two of the lines are forgotten and only
their plane is kept, `P` becomes the sum of two shifted copies of an object `S`, and the projection
to the second copy acts on the polynomials as a Demazure operator. Such operators show that the
polynomials act faithfully up to a certain degree.

## Main results

* `exists_demazure`: a morphism of `P` that acts as a Demazure operator.
* `eq_zero_of_demazure`: a linear map on the polynomials that is compatible with the Demazure
  operators is injective in small degrees.
-/

universe v

open CategoryTheory MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

section Injective

variable {K : Type v} [Field K]

/-- Demazure operators commute with injections of the sets of variables. -/
theorem demazure_rename {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {ι : σ → τ}
    (hι : Function.Injective ι) {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ K) :
    Soergel.demazure (ι a) (ι b) (rename ι f) = rename ι (Soergel.demazure a b f) := by
  refine Soergel.demazure_eq_of_mul_eq (hι.ne hab) ?_
  rw [← rename_X, ← rename_X, ← map_sub, ← map_mul, Soergel.demazure_spec, map_sub, rename_rename,
    rename_rename]
  congr 2
  ext x
  simp [hι.swap_comp]

/-- A polynomial in all variables but the last one is constant if it does not change when
neighbouring variables are exchanged. -/
theorem eq_C_of_rename_swap {m : ℕ} {f : MvPolynomial (Fin m) K}
    (h : ∀ a : Fin m, rename (Equiv.swap a.castSucc a.succ) (rename Fin.castSucc f) =
      rename Fin.castSucc f) : ∃ c, f = C c := by
  have h1 (i : Fin (m + 1)) : i ∉ (rename Fin.castSucc f).vars := by
    induction i using Fin.reverseInduction with
    | last =>
      intro hi
      obtain ⟨a, -, ha⟩ := mem_vars_rename _ _ hi
      exact (Fin.castSucc_lt_last a).ne ha
    | cast a ih =>
      intro hi
      rw [← h a] at hi
      obtain ⟨b, hb, hab⟩ := mem_vars_rename _ _ hi
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hab
      exact ih (hab ▸ hb)
  have h2 := vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem h1)
  refine ⟨_, rename_injective _ (Fin.castSucc_injective m) (h2.trans (rename_C _ _).symm)⟩

/-- **Demazure operators detect polynomials.** Let a linear map `φ` on the polynomials in `N`
variables not kill the constants, and let the Demazure operators of neighbouring variables act on
its values. Then `φ` is injective on the polynomials of degree at most `N - n` in the first `n`
variables. -/
theorem eq_zero_of_demazure {V : Type*} [AddCommGroup V] [Module K V] {N n : ℕ}
    (φ : MvPolynomial (Fin N) K →ₗ[K] V) (h₁ : φ 1 ≠ 0) (t : Fin N → Fin N → V →ₗ[K] V)
    (ht : ∀ a b : Fin N, a.1 + 1 = b.1 → ∀ f, t a b (φ f) = φ (Soergel.demazure a b f))
    {f : MvPolynomial (Fin n) K} (hn : n + f.totalDegree ≤ N)
    (hf : φ (rename (Fin.castLE ((Nat.le_add_right _ _).trans hn)) f) = 0) : f = 0 := by
  suffices H : ∀ (D m : ℕ) (h : m + D ≤ N) (g : MvPolynomial (Fin m) K), g.totalDegree ≤ D →
      φ (rename (Fin.castLE ((Nat.le_add_right _ _).trans h)) g) = 0 → g = 0 from
    H _ n hn f le_rfl hf
  have hC {m : ℕ} (h : m ≤ N) {g : MvPolynomial (Fin m) K} (hg : ∃ c, g = C c)
      (hφ : φ (rename (Fin.castLE h) g) = 0) : g = 0 := by
    obtain ⟨c, rfl⟩ := hg
    rw [rename_C, ← mul_one (C c), ← smul_eq_C_mul, map_smul] at hφ
    rw [(smul_eq_zero.1 hφ).resolve_right h₁, C_0]
  intro D
  induction D with
  | zero => exact fun m h g hg hφ => hC _ ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hg)⟩ hφ
  | succ D ih =>
    intro m h g hg hφ
    refine hC _ (eq_C_of_rename_swap fun a => ?_) hφ
    have hab : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ).ne
    have h0 : Soergel.demazure a.castSucc a.succ (rename Fin.castSucc g) = 0 := by
      refine ih (m + 1) (by omega) _ ?_ ?_
      · by_contra! h1
        have h2 : 1 ≤ (X a.castSucc - X a.succ : MvPolynomial (Fin (m + 1)) K).totalDegree := by
          refine (le_totalDegree (s := Finsupp.single a.castSucc 1) ?_).trans' (by simp)
          simp [coeff_X, Finsupp.single_left_inj, hab.symm]
        have h3 := totalDegree_mul_of_isDomain (f := (X a.castSucc - X a.succ))
          (g := Soergel.demazure a.castSucc a.succ (rename Fin.castSucc g))
          (fun h => by simp [h] at h2) (fun h => by simp [h] at h1)
        rw [Soergel.demazure_spec] at h3
        have h4 := (totalDegree_sub (rename Fin.castSucc g)
          (rename (Equiv.swap a.castSucc a.succ) (rename Fin.castSucc g))).trans
            (max_le_iff.2 ⟨totalDegree_rename_le _ _, (totalDegree_rename_le _ _).trans
              (totalDegree_rename_le _ _)⟩)
        omega
      · have h1 := ht (Fin.castLE (by omega) a.castSucc) (Fin.castLE (by omega) a.succ) rfl
          (rename (Fin.castLE ((Nat.le_add_right _ _).trans h)) g)
        rw [hφ, map_zero] at h1
        rw [h1, ← demazure_rename (Fin.castLE_injective _) hab, rename_rename]
        rfl
    have h2 := Soergel.demazure_spec a.castSucc a.succ (rename Fin.castSucc g)
    rw [h0, mul_zero] at h2
    exact (sub_eq_zero.1 h2.symm).symm

end Injective

variable {K : Type v} [Field K] [CharZero K] {n : ℕ} {C : Type*} [Category* C] [Preadditive C]
  [Linear K C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {E P S : C}

/-- Let polynomials in classes `x` of degree two give morphisms from `E` to the shifts of `P`, and
let `σ` exchange the classes `x a` and `x b`. Let `q : S ⟶ P` be fixed by `σ`, and let `q` and
`q (x a)` decompose `P` into `S` and a shift of `S`, where the sum of the two classes comes from
`S`. Then a morphism of degree `-2` acts on the polynomials as the Demazure operator. -/
theorem exists_demazure (φ : MvPolynomial (Fin n) K →ₗ[K] ∀ m : ℤ, ShiftedHom E P m)
    (x : Fin n → ShiftedHom P P (2 : ℤ))
    (hφ : ∀ a f (m m' : ℤ) (e : 2 + m = m'), (φ f m).comp (x a) e = φ (X a * f) m')
    {a b : Fin n} (hab : a ≠ b) (σ : P ⟶ P)
    (hσ : ∀ f (m : ℤ), φ f m ≫ σ⟦m⟧' = φ (rename (Equiv.swap a b) f) m)
    (q : ShiftedHom S P (0 : ℤ)) (hq : q ≫ σ⟦(0 : ℤ)⟧' = q)
    (hx : q.comp (x a) (add_zero 2) ≫ σ⟦(2 : ℤ)⟧' = q.comp (x b) (add_zero 2))
    (r : ShiftedHom P S (0 : ℤ)) (p : ShiftedHom P S (-2 : ℤ))
    (h₁ : r.comp q (zero_add 0) + p.comp (q.comp (x a) (add_zero 2)) (by norm_num) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 P))
    (h₂ : (q.comp (x a) (add_zero 2)).comp p (by norm_num) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 S))
    (h₃ : q.comp p (add_zero (-2)) = 0) (c : ShiftedHom S S (2 : ℤ))
    (hc : q.comp (x a) (add_zero 2) + q.comp (x b) (add_zero 2) = c.comp q (zero_add 2)) :
    ∃ t : ShiftedHom P P (-2 : ℤ), ∀ f (m m' : ℤ) (e : -2 + m = m'),
      (φ f m).comp t e = φ (Soergel.demazure a b f) m' := by
  -- the exchange changes the sign of the second projection
  have hp : σ ≫ p = -p := by
    have h6 : (q.comp (x b) (add_zero 2)).comp p (by norm_num) =
        -ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 S) := by
      rw [eq_sub_of_add_eq' hc, sub_eq_add_neg, ShiftedHom.add_comp, ShiftedHom.neg_comp, h₂,
        ShiftedHom.comp_assoc _ _ _ (zero_add 2) (add_zero (-2)) (by norm_num), h₃,
        ShiftedHom.comp_zero, zero_add]
    have h7 : r.comp q (zero_add 0) + p.comp (q.comp (x b) (add_zero 2)) (by norm_num) =
        ShiftedHom.mk₀ (0 : ℤ) rfl σ := by
      have h := congr(ShiftedHom.comp $h₁ (ShiftedHom.mk₀ (0 : ℤ) rfl σ) (zero_add 0))
      rw [ShiftedHom.add_comp, ShiftedHom.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by norm_num),
        ShiftedHom.comp_assoc _ _ _ (by norm_num) (zero_add 2) (by norm_num), ShiftedHom.comp_mk₀,
        ShiftedHom.comp_mk₀, hq, hx, ShiftedHom.mk₀_id_comp] at h
      exact h
    rw [← ShiftedHom.mk₀_comp (0 : ℤ) rfl, ← h7, ShiftedHom.add_comp,
      ShiftedHom.comp_assoc _ _ _ (zero_add 0) (add_zero (-2)) (by norm_num), h₃,
      ShiftedHom.comp_zero, zero_add,
      ShiftedHom.comp_assoc _ _ _ (by norm_num) (neg_add_cancel (2 : ℤ)) (by norm_num), h6,
      ShiftedHom.comp_neg, ShiftedHom.comp_mk₀_id]
  -- the projection is zero on symmetric polynomials
  have hsymm {g : MvPolynomial (Fin n) K} (hg : rename (Equiv.swap a b) g = g) (m m' : ℤ)
      (e : -2 + m = m') : (φ g m).comp p e = 0 := by
    have h6 : (φ g m).comp p e = -(φ g m).comp p e := by
      conv_lhs => rw [← hg, ← hσ, ← ShiftedHom.comp_mk₀ _ 0 rfl,
        ShiftedHom.comp_assoc _ _ _ (zero_add m) (add_zero (-2)) (by lia), ShiftedHom.mk₀_comp, hp,
        ShiftedHom.comp_neg]
    have h7 : (2 : K) • (φ g m).comp p e = 0 := by
      rw [two_smul]
      nth_rw 1 [h6]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h7).resolve_left two_ne_zero
  refine ⟨p.comp q (zero_add (-2)), fun f m m' e => ?_⟩
  have hh := Soergel.rename_swap_demazure hab f
  have hd := Soergel.demazure_spec a b f
  generalize Soergel.demazure a b f = h at hh hd ⊢
  have hg : rename (Equiv.swap a b) (f - X a * h) = f - X a * h := by
    rw [map_sub, map_mul, rename_X, Equiv.swap_apply_left, hh]
    linear_combination hd
  -- a symmetric polynomial comes from the first summand
  have hh' : ((φ h m').comp r (zero_add m')).comp q (zero_add m') = φ h m' := by
    have h6 := congr((φ h m').comp $h₁ (zero_add m'))
    rw [ShiftedHom.comp_add, ShiftedHom.comp_mk₀_id,
      ← ShiftedHom.comp_assoc _ _ _ (zero_add m') (zero_add 0) (by omega),
      ← ShiftedHom.comp_assoc _ _ _ rfl (by norm_num) (by omega), hsymm hh, ShiftedHom.zero_comp,
      add_zero] at h6
    exact h6
  have hf : φ f m = φ (f - X a * h) m + φ (X a * h) m := by
    rw [← Pi.add_apply, ← map_add, sub_add_cancel]
  rw [hf, ShiftedHom.add_comp, ← ShiftedHom.comp_assoc _ _ _ e (zero_add (-2)) (by omega), hsymm hg,
    ShiftedHom.zero_comp, zero_add, ← hφ a h m' m (by omega), ← hh']
  generalize (φ h m').comp r (zero_add m') = u
  rw [ShiftedHom.comp_assoc u q (x a) (zero_add m') (add_zero 2) (by omega),
    ← ShiftedHom.comp_assoc _ p q e (zero_add (-2)) (by omega),
    ShiftedHom.comp_assoc u _ p (by omega) (neg_add_cancel (2 : ℤ)) (by omega), h₂,
    ShiftedHom.comp_mk₀_id]

end ComparisonTheorems.GeometricCanonicalBasis
