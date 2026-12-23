/-
The trace of the elementary symmetric functions of two alphabets over those of their union.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.RootSubstitution
import Canon.Lemmas.FoamCategories.SymModel.SylvesterSum
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The trace of a split alphabet

In the roots, the trace of `f` is the sum of the quotients of `f` by the product of the
differences over all the ways to split the roots.  The dual Cauchy identity says that the
Jacobi–Trudi determinants of the complementary minors of the Sylvester matrix are dual bases for
it, so the elementary functions of the two alphabets are free over those of the union, with these
bases.

## Main results

* `FoamCat.prod_sub_dvd_of_antisymmetric`: antisymmetric polynomials are divisible by products of
  differences of variables.
* `FoamCat.exists_splitTrace`: **the trace and its dual bases**.
-/

open MvPolynomial Finset JacobiTrudi

namespace FoamCat

variable {k : Type*} [Field k]

section Dvd

variable {σ : Type*} [DecidableEq σ]

/-- A polynomial that changes sign under all exchanges of two variables is divisible by every
product of differences of distinct pairs of variables. -/
theorem prod_sub_dvd_of_antisymmetric [CharZero k] {G : MvPolynomial σ k}
    (hG : ∀ x y : σ, x ≠ y → rename (Equiv.swap x y) G = -G) (s : Finset (σ × σ))
    (hs : ∀ p ∈ s, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ s) :
    (∏ p ∈ s, (X p.1 - X p.2)) ∣ G := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    obtain ⟨hne, hsw⟩ := hs p (mem_insert_self p s)
    obtain ⟨H, hH⟩ := ih fun q hq => ⟨(hs q (mem_insert_of_mem hq)).1,
      fun h => (hs q (mem_insert_of_mem hq)).2 (mem_insert_of_mem h)⟩
    have hdG : (X p.1 - X p.2 : MvPolynomial σ k) ∣ G := by
      obtain ⟨g, hg⟩ := Soergel.exists_mul_eq_sub_rename_swap (k := k) p.1 p.2 G
      rw [hG _ _ hne, sub_neg_eq_add, ← two_mul] at hg
      refine ⟨C ((2 : k)⁻¹) * g, ?_⟩
      rw [mul_left_comm, hg, ← mul_assoc, show (2 : MvPolynomial σ k) = C (2 : k) from
        (map_ofNat C 2).symm, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    have hprime := LinkPoly.FoamEvaluation.prime_diagonal (R := k) hne
    have hdH : (X p.1 - X p.2 : MvPolynomial σ k) ∣ H := by
      refine (hprime.dvd_mul.1 (hH ▸ hdG)).resolve_left fun h => ?_
      obtain ⟨q, hq, hdq⟩ := hprime.exists_mem_finset_dvd h
      refine LinkPoly.FoamEvaluation.not_X_sub_X_dvd_X_sub_X
        (hs q (mem_insert_of_mem hq)).1 (fun e => hp ?_) (fun e => hsw ?_) hdq
      · rwa [show p = q from e.symm]
      · rw [show (p.2, p.1) = q from e.symm]
        exact mem_insert_of_mem hq
    obtain ⟨H', rfl⟩ := hdH
    exact ⟨H', by rw [prod_insert hp, hH]; ring⟩

end Dvd

section Generating

variable {A : Type*} [CommRing A] {ι : Type*} (x : ι → A)

/-- The elementary functions of a set are the coefficients of its generating polynomial. -/
theorem coeff_prod_one_add_C_mul_X (S : Finset ι) (j : ℕ) :
    (∏ i ∈ S, (1 + Polynomial.C (x i) * Polynomial.X)).coeff j = SymModel.elemOn x S j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rcases j with _ | j
    · simp
    · rw [SymModel.elemOn_eq_zero x ∅ (by simp)]
      simp [Polynomial.coeff_one]
  | insert i S hi ih =>
    rw [prod_insert hi, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
      Polynomial.coeff_C_mul, ih]
    rcases j with _ | j
    · simp
    · rw [Polynomial.coeff_X_mul, ih, SymModel.elemOn, SymModel.elemOn, SymModel.elemOn,
        SymModel.signedElemOn_insert x hi, pow_succ]
      ring

/-- A map of commutative rings takes elementary functions to those of the images. -/
theorem map_elemOn_ringHom {B : Type*} [CommRing B] (f : A →+* B) (S : Finset ι) (j : ℕ) :
    f (SymModel.elemOn x S j) = SymModel.elemOn (fun i => f (x i)) S j := by
  rw [← coeff_prod_one_add_C_mul_X, ← coeff_prod_one_add_C_mul_X, ← Polynomial.coeff_map,
    Polynomial.map_prod]
  simp

/-- The elementary functions of the image of a set. -/
theorem elemOn_map {κ : Type*} (e : κ ↪ ι) (S : Finset κ) (j : ℕ) :
    SymModel.elemOn x (S.map e) j = SymModel.elemOn (fun i => x (e i)) S j := by
  rw [← coeff_prod_one_add_C_mul_X, ← coeff_prod_one_add_C_mul_X, prod_map]

end Generating

variable {a b : ℕ}

/-- Renaming the roots moves a minor in the elementary functions of a set to that of its image. -/
theorem rename_jtDet_elemOn {n N : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (d : Fin N → ℕ) :
    rename π (jtDet (SymModel.elemOn (X : Fin n → MvPolynomial (Fin n) k) S) d) =
      jtDet (SymModel.elemOn X (S.map π.toEmbedding)) d := by
  rw [← AlgHom.coe_toRingHom, map_jtDet]
  congr 1
  funext p
  rw [map_elemOn_ringHom, elemOn_map]
  simp

/-- Dual bases for a linear functional of a commutative algebra give freeness and an element of
the tensor square that commutes with the algebra and that the functional contracts to one. -/
theorem exists_casimir_of_dualBases {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (ε : S →ₗ[R] R) (u v : ι → S)
    (hrec : ∀ f, ∑ T, ε (f * u T) • v T = f)
    (hdual : ∀ T T', ε (u T * v T') = if T = T' then 1 else 0) :
    Module.Free R S ∧ ∃ D : TensorProduct R S S,
      (∀ f, TensorProduct.map (LinearMap.mulLeft R f) LinearMap.id D =
        TensorProduct.map LinearMap.id (LinearMap.mulLeft R f) D) ∧
      TensorProduct.lid R S (TensorProduct.map ε LinearMap.id D) = 1 ∧
      TensorProduct.rid R S (TensorProduct.map LinearMap.id ε D) = 1 := by
  have hli : LinearIndependent R v := Fintype.linearIndependent_iff.2 fun g hg T => by
    have h := congrArg (fun f => ε (u T * f)) hg
    simpa [mul_sum, hdual] using h
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := fun f _ => by
    rw [← hrec f]
    exact sum_mem fun T _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
  have hsep : ∀ f g, (∀ T, ε (f * v T) = ε (g * v T)) → f = g := fun f g hfg => by
    have key : ∀ h, ε (f * h) = ε (g * h) := fun h => by
      rw [← hrec h]
      simp only [mul_sum, mul_smul_comm, map_sum, map_smul, hfg]
    rw [← hrec f, ← hrec g]
    exact sum_congr rfl fun T _ => by rw [key]
  have hrec' : ∀ f, ∑ T, ε (f * v T) • u T = f := fun f => hsep _ _ fun T => by
    simp [sum_mul, hdual]
  refine ⟨Module.Free.of_basis (Module.Basis.mk hli hsp), ∑ T, TensorProduct.tmul R (u T) (v T),
    fun f => ?_, ?_, ?_⟩
  · simp only [map_sum, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply]
    calc ∑ T, TensorProduct.tmul R (f * u T) (v T)
        = ∑ T, ∑ T', TensorProduct.tmul R (ε (f * u T * v T') • u T') (v T) :=
          sum_congr rfl fun T _ => by rw [← TensorProduct.sum_tmul, hrec']
      _ = ∑ T', ∑ T, TensorProduct.tmul R (u T') (ε (f * v T' * u T) • v T) := by
          rw [sum_comm]
          exact sum_congr rfl fun T' _ => sum_congr rfl fun T _ => by
            rw [mul_right_comm, TensorProduct.smul_tmul]
      _ = ∑ T, TensorProduct.tmul R (u T) (f * v T) :=
          sum_congr rfl fun T _ => by rw [← TensorProduct.tmul_sum, hrec]
  · simpa using hrec 1
  · simpa using hrec' 1

variable [CharZero k]

/-- **The trace in the roots**: an operator on polynomials that is linear over the symmetric
ones, for which the minors of the Sylvester matrix are dual bases. -/
theorem exists_rootTrace :
    ∃ (L : MvPolynomial (Fin (a + b)) k →+ MvPolynomial (Fin (a + b)) k) (U : Finset (Fin (a + b)))
      (u v : {T : Finset (Fin (a + b)) // T.card = a} → Finset (Fin (a + b)) →
        MvPolynomial (Fin (a + b)) k),
      U = univ.map (Fin.castAddEmb b) ∧ (∀ f, (L f).IsSymmetric) ∧
      (∀ p f, p.IsSymmetric → L (p * f) = p * L f) ∧
      (∀ T, ∀ S, u T S = jtDet (SymModel.elemOn X S) (SymModel.sylvesterPartsCompl T)) ∧
      (∀ T, ∀ S, ∃ c : k, v T S = C c * jtDet (SymModel.elemOn X S) (SymModel.sylvesterParts T)) ∧
      (∀ f, (∀ π : Equiv.Perm (Fin (a + b)), U.map π.toEmbedding = U → rename π f = f) →
        ∑ T, L (f * u T U) * v T Uᶜ = f) ∧
      ∀ T T', L (u T U * v T' Uᶜ) = if T = T' then 1 else 0 := by
  classical
  set x : Fin (a + b) → MvPolynomial (Fin (a + b)) k := X
  set U := univ.map (Fin.castAddEmb (n := a) b) with hU
  have hUa : U.card = a := by simp [hU]
  let u : {T : Finset (Fin (a + b)) // T.card = a} → Finset (Fin (a + b)) →
      MvPolynomial (Fin (a + b)) k :=
    fun T S => jtDet (SymModel.elemOn x S) (SymModel.sylvesterPartsCompl T)
  let v : {T : Finset (Fin (a + b)) // T.card = a} → Finset (Fin (a + b)) →
      MvPolynomial (Fin (a + b)) k :=
    fun T S => C ((-1 : k) ^ (∑ l, ((SymModel.splitColumns T (Sum.inl l) : ℕ) - l) +
      ∑ l, SymModel.sylvesterParts T l + ∑ l, SymModel.sylvesterPartsCompl T l)) *
        jtDet (SymModel.elemOn x S) (SymModel.sylvesterParts T)
  have hu : ∀ (π : Equiv.Perm (Fin (a + b))) T S,
      rename π (u T S) = u T (S.map π.toEmbedding) := fun π T S => rename_jtDet_elemOn π S _
  have hv : ∀ (π : Equiv.Perm (Fin (a + b))) T S,
      rename π (v T S) = v T (S.map π.toEmbedding) := fun π T S => by
    simp [v, x, rename_jtDet_elemOn]
  have hsum : ∀ A B : Finset (Fin (a + b)), A.card = a → B.card = b →
      ∑ T, u T A * v T B = SymModel.discriminant x A B := fun A B hA hB => by
    rw [SymModel.discriminant_eq_sum_elem x hA hB]
    refine sum_congr rfl fun T _ => ?_
    simp only [u, v, map_pow, map_neg, map_one]
    ring
  -- the discriminant of the roots
  set D : MvPolynomial (Fin (a + b)) k := (Matrix.vandermonde x).det
  have hD : ∀ π : Equiv.Perm (Fin (a + b)),
      rename π D = ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) * D := fun π => by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det, ← Matrix.det_permute]
    congr 1
    ext i j
    simp [Matrix.vandermonde, x]
  have hD0 : D ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 X_injective
  -- its part inside the two alphabets
  obtain ⟨W, hW⟩ : SymModel.discriminant x U Uᶜ ∣ D := by
    rw [SymModel.discriminant, ← prod_product']
    refine prod_sub_dvd_of_antisymmetric (fun i j hij => ?_) _ fun p hp => ?_
    · rw [hD, Equiv.Perm.sign_swap hij]
      simp
    · simp only [mem_product, mem_compl] at hp ⊢
      exact ⟨fun e => hp.2 (e ▸ hp.1), fun h => h.2 hp.1⟩
  -- the antisymmetrisation and its quotient
  have hsgn : ∀ π : Equiv.Perm (Fin (a + b)),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) *
        ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) = 1 := fun π => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let G : MvPolynomial (Fin (a + b)) k → MvPolynomial (Fin (a + b)) k := fun f =>
    ∑ π : Equiv.Perm (Fin (a + b)),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) * rename π (f * W)
  have hGρ : ∀ (ρ : Equiv.Perm (Fin (a + b))) f,
      rename ρ (G f) = ((Equiv.Perm.sign ρ : ℤ) : MvPolynomial (Fin (a + b)) k) * G f :=
    fun ρ f => by
      simp only [G, map_sum, mul_sum, map_mul, map_intCast, rename_rename]
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
      simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
        Equiv.Perm.coe_mul]
      linear_combination (-((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) *
        rename (ρ ∘ π) f * rename (ρ ∘ π) W) * hsgn ρ
  have hdvd : ∀ f, D ∣ G f := fun f => by
    have e : D = ∏ p ∈ (univ ×ˢ univ).filter (fun p : Fin (a + b) × Fin (a + b) => p.2 < p.1),
        (x p.1 - x p.2) := by
      simp only [D, Matrix.det_vandermonde, prod_filter, prod_product]
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_filter]
      refine prod_congr ?_ fun _ _ => rfl
      ext j
      simp
    rw [e]
    refine prod_sub_dvd_of_antisymmetric (fun i j hij => ?_) _ fun p hp => ?_
    · rw [hGρ, Equiv.Perm.sign_swap hij]
      simp
    · simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact ⟨hp.ne', fun h => lt_asymm hp h⟩
  choose q hq using hdvd
  -- the permutations that keep the first alphabet
  set H : Finset (Equiv.Perm (Fin (a + b))) :=
    univ.filter fun π => U.map π.toEmbedding = U
  have hH : (H.card : k) ≠ 0 := Nat.cast_ne_zero.2
    (Finset.card_ne_zero.2 ⟨1, by simp [H, Equiv.Perm.one_def]⟩)
  let L : MvPolynomial (Fin (a + b)) k →+ MvPolynomial (Fin (a + b)) k :=
    AddMonoidHom.mk' (fun f => C (H.card : k)⁻¹ * q f) fun f g => by
      rw [← mul_add]
      refine congrArg _ (mul_left_cancel₀ hD0 ?_)
      rw [mul_add, ← hq, ← hq, ← hq]
      simp [G, add_mul, mul_add, sum_add_distrib]
  have hDL : ∀ f, D * L f = C (H.card : k)⁻¹ * G f := fun f => by
    simp only [L, AddMonoidHom.mk'_apply, hq]
    ring
  have hcast : ∀ z : ℕ, C (z : k)⁻¹ * (z : MvPolynomial (Fin (a + b)) k) = C ((z : k)⁻¹ * z) :=
    fun z => by rw [map_mul, map_natCast]
  -- one term of the sum over the roots
  have hterm : ∀ π : Equiv.Perm (Fin (a + b)),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) * rename π W *
        SymModel.discriminant x (U.map π.toEmbedding) ((U.map π.toEmbedding)ᶜ) = D := fun π => by
    have e : rename π (SymModel.discriminant x U Uᶜ) =
        SymModel.discriminant x (U.map π.toEmbedding) ((U.map π.toEmbedding)ᶜ) := by
      rw [show (U.map π.toEmbedding)ᶜ = Uᶜ.map π.toEmbedding by
        ext i; simp [mem_map_equiv]]
      simp [SymModel.discriminant, prod_map, x]
    rw [← e, mul_assoc, ← map_mul, mul_comm W, ← hW, hD, ← mul_assoc, hsgn, one_mul]
  refine ⟨L, U, u, v, rfl, fun f ρ => mul_left_cancel₀ hD0 ?_, fun p f hp => ?_,
    fun T S => rfl, fun T S => ⟨_, rfl⟩, fun f hf => mul_left_cancel₀ hD0 ?_, fun T T' => ?_⟩
  · have h := congrArg (rename ρ) (hDL f)
    rw [map_mul, map_mul, hD, hGρ, rename_C] at h
    calc D * rename ρ (L f) = ((Equiv.Perm.sign ρ : ℤ) : MvPolynomial (Fin (a + b)) k) *
          (((Equiv.Perm.sign ρ : ℤ) : MvPolynomial (Fin (a + b)) k) * D * rename ρ (L f)) := by
            rw [← mul_assoc, ← mul_assoc, hsgn, one_mul]
      _ = C (H.card : k)⁻¹ * G f := by
            rw [h, mul_left_comm, ← mul_assoc _ _ (G f), hsgn, one_mul]
      _ = D * L f := (hDL f).symm
  · refine mul_left_cancel₀ hD0 ?_
    rw [hDL, mul_left_comm, hDL, mul_left_comm p]
    refine congrArg _ ?_
    simp only [G, mul_sum, map_mul, hp _]
    exact sum_congr rfl fun π _ => by ring
  · rw [mul_sum]
    have e₁ : ∀ T, D * (L (f * u T U) * v T Uᶜ) = C (H.card : k)⁻¹ * ∑ π,
        ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) * rename π f * rename π W *
          (u T (U.map π.toEmbedding) * v T Uᶜ) := fun T => by
      rw [← mul_assoc, hDL, mul_assoc]
      refine congrArg _ ?_
      simp only [G, sum_mul, map_mul, hu]
      exact sum_congr rfl fun π _ => by ring
    simp only [e₁, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [← sum_subset (subset_univ H) fun π _ hπ => ?_, sum_congr rfl (g := fun _ => f * D)
      fun π hπ => ?_, sum_const, nsmul_eq_mul, ← mul_assoc, hcast, inv_mul_cancel₀ hH, map_one,
      one_mul, mul_comm]
    · simp only [H, mem_filter, mem_univ, true_and] at hπ
      have h := hterm π
      rw [hπ] at h
      rw [hπ, hsum U Uᶜ hUa (by rw [card_compl, Fintype.card_fin, hUa, Nat.add_sub_cancel_left]),
        hf π hπ]
      linear_combination f * h
    · simp only [H, mem_filter, mem_univ, true_and] at hπ
      rw [hsum _ _ (by rw [card_map, hUa])
        (by rw [card_compl, Fintype.card_fin, hUa, Nat.add_sub_cancel_left])]
      obtain ⟨i, hi, hiU⟩ := not_subset.1 fun h => hπ (eq_of_subset_of_card_le h (by simp))
      rw [SymModel.discriminant, prod_eq_zero hi (prod_eq_zero (mem_compl.2 hiU) (sub_self _)),
        mul_zero]
  · -- the weights of the ways to split the roots
    let w : {T : Finset (Fin (a + b)) // T.card = a} → MvPolynomial (Fin (a + b)) k := fun A =>
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin (a + b)) => U.map π.toEmbedding = A.1),
        ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin (a + b)) k) * rename π W
    have hw : ∀ A : {T : Finset (Fin (a + b)) // T.card = a},
        w A * SymModel.discriminant x A.1 (A.1)ᶜ = (H.card : MvPolynomial (Fin (a + b)) k) * D := by
      intro A
      simp only [w, sum_mul]
      rw [sum_congr rfl (g := fun _ => D) fun π hπ => ?_, sum_const, nsmul_eq_mul]
      · congr 2
        set τ : Equiv.Perm (Fin (a + b)) :=
          finSumFinEquiv.symm.trans (SymModel.splitColumns A) with hτ
        have hτU : U.map τ.toEmbedding = A.1 := by
          refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_map, hUa, A.2])
          simp only [hU, mem_map, Equiv.coe_toEmbedding, mem_univ, true_and] at hi
          obtain ⟨-, ⟨l, rfl⟩, rfl⟩ := hi
          simp [hτ, SymModel.splitColumns]
        refine (card_bij' (fun π _ => τ * π) (fun π _ => τ⁻¹ * π) ?_ ?_ (by simp) (by simp)).symm
        all_goals intro π hπ
        all_goals simp only [H, mem_filter, mem_univ, true_and] at hπ ⊢
        · rw [Equiv.Perm.mul_def, Equiv.trans_toEmbedding, ← map_map, hπ, hτU]
        · rw [Equiv.Perm.mul_def, Equiv.trans_toEmbedding, ← map_map, hπ, ← hτU, map_map,
            ← Equiv.trans_toEmbedding, Equiv.Perm.inv_def, Equiv.self_trans_symm]
          exact map_refl
      · simp only [mem_filter, mem_univ, true_and] at hπ
        have h := hterm π
        rwa [hπ] at h
    -- the two matrices
    let M : Matrix {T : Finset (Fin (a + b)) // T.card = a}
        {T : Finset (Fin (a + b)) // T.card = a} (MvPolynomial (Fin (a + b)) k) :=
      Matrix.of fun T A => v T (A.1)ᶜ
    let N : Matrix {T : Finset (Fin (a + b)) // T.card = a}
        {T : Finset (Fin (a + b)) // T.card = a} (MvPolynomial (Fin (a + b)) k) :=
      Matrix.of fun A T => w A * u T A.1
    set c : MvPolynomial (Fin (a + b)) k := (H.card : MvPolynomial (Fin (a + b)) k) * D with hc
    have hc0 : c ≠ 0 := mul_ne_zero (by
      rw [← map_natCast C, ne_eq, C_eq_zero]
      exact hH) hD0
    have hNM : N * M = c • 1 := by
      ext1 A B
      simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← mul_sum, hsum A.1 (B.1)ᶜ A.2
          (by rw [card_compl, Fintype.card_fin, B.2, Nat.add_sub_cancel_left])]
      rcases eq_or_ne A B with rfl | hAB
      · rw [Matrix.one_apply_eq, mul_one]
        exact hw A
      · obtain ⟨i, hi, hiB⟩ := not_subset.1 fun h => hAB
          (Subtype.ext (eq_of_subset_of_card_le h (by rw [A.2, B.2])))
        rw [Matrix.one_apply_ne hAB, SymModel.discriminant,
          prod_eq_zero hi (prod_eq_zero (mem_compl.2 hiB) (sub_self _)), mul_zero, mul_zero]
    have hdet : N.det ≠ 0 := left_ne_zero_of_mul (b := M.det) (by
      rw [← Matrix.det_mul, hNM, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc0)
    have hMN : M * N = c • 1 := by
      have h : N.det • (M * N) = N.det • (c • 1 : Matrix _ _ _) :=
        calc N.det • (M * N) = N.adjugate * N * (M * N) := by
              rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
          _ = N.adjugate * ((N * M) * N) := by simp only [Matrix.mul_assoc]
          _ = N.det • (c • 1) := by
              rw [hNM, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul,
                smul_comm]
      ext1 i j
      have := congr_fun (congr_fun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
      exact mul_left_cancel₀ hdet this
    have hentry := congr_fun (congr_fun hMN T') T
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    refine mul_left_cancel₀ hD0 ?_
    rw [hDL]
    have eG : G (u T U * v T' Uᶜ) = ∑ A, v T' (A.1)ᶜ * (w A * u T A.1) := by
      simp only [G, w, sum_mul, mul_sum]
      rw [← sum_fiberwise univ (fun π : Equiv.Perm (Fin (a + b)) =>
        (⟨U.map π.toEmbedding, by rw [card_map, hUa]⟩ :
          {T : Finset (Fin (a + b)) // T.card = a}))]
      refine sum_congr rfl fun A _ => sum_congr (by ext π; simp [Subtype.ext_iff]) fun π hπ => ?_
      simp only [mem_filter, mem_univ, true_and] at hπ
      rw [map_mul, map_mul, hu, hv, show Uᶜ.map π.toEmbedding = (U.map π.toEmbedding)ᶜ by
        ext i; simp [mem_map_equiv], hπ]
      ring
    rw [eG, hentry, Matrix.one_apply, hc]
    simp only [eq_comm (a := T')]
    split_ifs
    · rw [mul_one, mul_one, ← mul_assoc, hcast, inv_mul_cancel₀ hH, map_one, one_mul]
    · simp

omit [CharZero k] in
/-- The elementary functions of the two alphabets, in the roots, are independent. -/
theorem injective_aeval_elemOn :
    Function.Injective (aeval (Sum.elim
      (fun l : Fin a => SymModel.elemOn (X : _ → MvPolynomial (Fin (a + b)) k)
        (univ.map (Fin.castAddEmb b)) ((l : ℕ) + 1))
      fun l : Fin b => SymModel.elemOn X (univ.map (Fin.natAddEmb a)) ((l : ℕ) + 1)) :
        MvPolynomial (Fin a ⊕ Fin b) k →ₐ[k] MvPolynomial (Fin (a + b)) k) := by
  set ψ : MvPolynomial (Fin a ⊕ Fin b) k →ₐ[k] MvPolynomial (Fin (a + b)) k := aeval _
  let e : MvPolynomial (Fin (a + b)) k ≃ₐ[k] MvPolynomial (Fin a) (MvPolynomial (Fin b) k) :=
    (renameEquiv k finSumFinEquiv.symm).trans (sumAlgEquiv k _ _)
  let ψb : MvPolynomial (Fin b) k →+* MvPolynomial (Fin b) k :=
    ((symmetricSubalgebra (Fin b) k).val.comp (esymmAlgHom (Fin b) k b)).toRingHom
  let ψa : MvPolynomial (Fin a) (MvPolynomial (Fin b) k) →+*
      MvPolynomial (Fin a) (MvPolynomial (Fin b) k) :=
    ((symmetricSubalgebra (Fin a) (MvPolynomial (Fin b) k)).val.comp
      (esymmAlgHom (Fin a) (MvPolynomial (Fin b) k) a)).toRingHom
  have hinj : Function.Injective
      (fun f => ψa (MvPolynomial.map ψb (sumAlgEquiv k (Fin a) (Fin b) f))) :=
    ((Subtype.val_injective.comp (esymmAlgHom_injective _ (by simp))).comp (map_injective _
      (Subtype.val_injective.comp (esymmAlgHom_injective _ (by simp))))).comp
        (sumAlgEquiv k (Fin a) (Fin b)).injective
  have he : ∀ p : ℕ, e (SymModel.elemOn X (univ.map (Fin.castAddEmb b)) p) =
      esymm (Fin a) _ p := fun p => by
    refine (map_elemOn_ringHom _ e.toAlgHom.toRingHom _ _).trans ?_
    rw [elemOn_map, ← coeff_prod_one_add_C_mul_X, ← coeff_prod_lin_univ]
    simp [e, ElementarySyzygy.lin]
  have he' : ∀ p : ℕ, e (SymModel.elemOn X (univ.map (Fin.natAddEmb a)) p) =
      C (esymm (Fin b) k p) := fun p => by
    refine (map_elemOn_ringHom _ e.toAlgHom.toRingHom _ _).trans ?_
    rw [elemOn_map, ← coeff_prod_one_add_C_mul_X, ← coeff_prod_lin_univ, ← Polynomial.coeff_map,
      Polynomial.map_prod]
    simp [e, ElementarySyzygy.lin]
  refine fun f g hfg => hinj ?_
  have key : ∀ f, ψa (MvPolynomial.map ψb (sumAlgEquiv k (Fin a) (Fin b) f)) = e (ψ f) := fun f =>
    DFunLike.congr_fun (ringHom_ext (f := (ψa.comp (MvPolynomial.map ψb)).comp
        (sumAlgEquiv k (Fin a) (Fin b)).toRingHom) (g := e.toRingHom.comp ψ.toRingHom)
      (fun c => by simp [ψa, ψb, ψ, e])
      fun w => by rcases w with l | l <;> simp [ψa, ψb, ψ, esymmAlgHom, he, he']) f
  simp only [key, hfg]

omit [CharZero k] in
/-- The generating polynomial with given coefficients. -/
theorem coeff_one_add_sum {A : Type*} [CommRing A] {c : ℕ} (z : Fin c → A) (j : ℕ) :
    ((1 : Polynomial A) + ∑ l, Polynomial.C (z l) * Polynomial.X ^ ((l : ℕ) + 1)).coeff j =
      if j = 0 then 1 else if h : j - 1 < c then z ⟨j - 1, h⟩ else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_ne_zero, if_false, zero_add, Nat.add_sub_cancel,
      Nat.add_right_cancel_iff]
    split_ifs with h
    · rw [sum_eq_single (⟨j, h⟩ : Fin c) (fun l _ hl => if_neg fun e => hl (Fin.ext e.symm))
        fun hl => absurd (mem_univ _) hl, if_pos rfl]
    · exact sum_eq_zero fun l _ => if_neg fun e : j = (l : ℕ) => h (e ▸ l.isLt)

/-- **The trace of a split alphabet and its dual bases**: over the elementary functions of a
union, those of the two alphabets have a linear functional and two families dual for it. -/
theorem exists_splitTrace
    {φ : MvPolynomial (Fin (a + b)) k →ₐ[k] MvPolynomial (Fin a ⊕ Fin b) k}
    (hφ : ∀ j : Fin (a + b), φ (X j) =
      ((1 + ∑ l : Fin a, Polynomial.C (X (Sum.inl l)) * Polynomial.X ^ ((l : ℕ) + 1)) *
        (1 + ∑ l : Fin b, Polynomial.C (X (Sum.inr l)) * Polynomial.X ^ ((l : ℕ) + 1))).coeff
          ((j : ℕ) + 1)) :
    ∃ (ε : MvPolynomial (Fin a ⊕ Fin b) k →+ MvPolynomial (Fin (a + b)) k)
      (u v : {T : Finset (Fin (a + b)) // T.card = a} → MvPolynomial (Fin a ⊕ Fin b) k),
      (∀ r f, ε (φ r * f) = r * ε f) ∧ (∀ f, ∑ T, φ (ε (f * u T)) * v T = f) ∧
        ∀ T T', ε (u T * v T') = if T = T' then 1 else 0 := by
  classical
  obtain ⟨L, U, u, v, hU, hsym, hlin, hu, hv, hrec, hdual⟩ := exists_rootTrace (k := k) (a := a)
    (b := b)
  have hUc : Uᶜ = univ.map (Fin.natAddEmb a) := by
    subst hU
    ext i
    induction i using Fin.addCases <;> simp [Fin.ext_iff] <;> omega
  set x : Fin (a + b) → MvPolynomial (Fin (a + b)) k := X
  set ψ : MvPolynomial (Fin a ⊕ Fin b) k →ₐ[k] MvPolynomial (Fin (a + b)) k :=
    aeval (Sum.elim (fun l : Fin a => SymModel.elemOn x U ((l : ℕ) + 1))
      fun l : Fin b => SymModel.elemOn x Uᶜ ((l : ℕ) + 1))
  have hψi : Function.Injective ψ := by
    simp only [ψ, hUc]
    subst hU
    exact injective_aeval_elemOn
  set gA : Polynomial (MvPolynomial (Fin a ⊕ Fin b) k) :=
    1 + ∑ l : Fin a, Polynomial.C (X (Sum.inl l)) * Polynomial.X ^ ((l : ℕ) + 1)
  set gB : Polynomial (MvPolynomial (Fin a ⊕ Fin b) k) :=
    1 + ∑ l : Fin b, Polynomial.C (X (Sum.inr l)) * Polynomial.X ^ ((l : ℕ) + 1)
  have hgen : ∀ {c : ℕ} (z : Fin c → MvPolynomial (Fin a ⊕ Fin b) k) (S : Finset (Fin (a + b))),
      S.card = c → (∀ l : Fin c, ψ (z l) = SymModel.elemOn x S ((l : ℕ) + 1)) → ∀ p,
      ψ (((1 : Polynomial (MvPolynomial (Fin a ⊕ Fin b) k)) +
        ∑ l, Polynomial.C (z l) * Polynomial.X ^ ((l : ℕ) + 1)).coeff p) =
        SymModel.elemOn x S p := fun {c} z S hS hz p => by
    rw [coeff_one_add_sum]
    rcases p with _ | p
    · simp
    · rw [if_neg (Nat.succ_ne_zero p)]
      split_ifs with h
      · exact hz ⟨p, h⟩
      · rw [map_zero, SymModel.elemOn_eq_zero x S (by omega)]
  have hUa : U.card = a := by simp [hU]
  have hUb : Uᶜ.card = b := by simp [hUc]
  have hA : ∀ p, ψ (gA.coeff p) = SymModel.elemOn x U p :=
    hgen _ U hUa fun l => by simp [ψ]
  have hB : ∀ p, ψ (gB.coeff p) = SymModel.elemOn x Uᶜ p :=
    hgen _ Uᶜ hUb fun l => by simp [ψ]
  have hφψ : ∀ r, ψ (φ r) = (symmetricSubalgebra (Fin (a + b)) k).val
      (esymmAlgEquiv (Fin (a + b)) k (Fintype.card_fin _) r) := fun r => by
    refine DFunLike.congr_fun (algHom_ext (f := ψ.comp φ)
      (g := (symmetricSubalgebra (Fin (a + b)) k).val.comp
        (esymmAlgEquiv (Fin (a + b)) k (Fintype.card_fin _)).toAlgHom) fun j => ?_) r
    have e : gA.map ψ.toRingHom * gB.map ψ.toRingHom =
        ∏ i, (1 + Polynomial.C (x i) * Polynomial.X) := by
      have eA : gA.map ψ.toRingHom = ∏ i ∈ U, (1 + Polynomial.C (x i) * Polynomial.X) :=
        Polynomial.ext fun p => by
          rw [Polynomial.coeff_map, coeff_prod_one_add_C_mul_X]
          exact hA p
      have eB : gB.map ψ.toRingHom = ∏ i ∈ Uᶜ, (1 + Polynomial.C (x i) * Polynomial.X) :=
        Polynomial.ext fun p => by
          rw [Polynomial.coeff_map, coeff_prod_one_add_C_mul_X]
          exact hB p
      rw [eA, eB, prod_mul_prod_compl]
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [hφ, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_mul]
    erw [e]
    exact (coeff_prod_lin_univ _ _).trans (by simp [esymmAlgEquiv, esymmAlgHom])
  have hfix : ∀ f, ∀ π : Equiv.Perm (Fin (a + b)), U.map π.toEmbedding = U →
      rename π (ψ f) = ψ f := fun f π hπ => by
    refine DFunLike.congr_fun (algHom_ext (f := (rename π).comp ψ) (g := ψ) fun w => ?_) f
    have hπc : Uᶜ.map π.toEmbedding = Uᶜ := by
      nth_rw 2 [← hπ]
      ext i
      simp [mem_map_equiv]
    rcases w with l | l <;> simp only [AlgHom.comp_apply, ψ, aeval_X, Sum.elim_inl, Sum.elim_inr]
    all_goals
      rw [← AlgHom.coe_toRingHom, map_elemOn_ringHom]
      conv_rhs => first | rw [← hπc] | rw [← hπ]
      rw [elemOn_map]
      simp [x]
  choose c hc using fun T => hv T Uᶜ
  let η := esymmAlgEquiv (Fin (a + b)) k (Fintype.card_fin _)
  let ε : MvPolynomial (Fin a ⊕ Fin b) k →+ MvPolynomial (Fin (a + b)) k :=
    AddMonoidHom.mk' (fun f => η.symm ⟨L (ψ f), hsym _⟩) fun f g => by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (by simp))
  have hε : ∀ f, (η (ε f) : MvPolynomial (Fin (a + b)) k) = L (ψ f) := fun f => by simp [ε]
  have hL : ∀ T, ψ (jtDet gA.coeff (SymModel.sylvesterPartsCompl T)) = u T U := fun T => by
    rw [hu, ← AlgHom.coe_toRingHom, map_jtDet]
    simp [hA, x]
  have hR : ∀ T, ψ (C (c T) * jtDet gB.coeff (SymModel.sylvesterParts T)) = v T Uᶜ := fun T => by
    rw [hc, ← AlgHom.coe_toRingHom, map_mul, map_jtDet]
    simp [hB, x]
  refine ⟨ε, fun T => jtDet gA.coeff (SymModel.sylvesterPartsCompl T),
    fun T => C (c T) * jtDet gB.coeff (SymModel.sylvesterParts T), fun r f => ?_, fun f => ?_,
    fun T T' => ?_⟩
  · refine η.injective (Subtype.ext ?_)
    rw [hε, map_mul ψ, map_mul η, Subalgebra.coe_mul, hε, hφψ]
    exact hlin _ _ (η r).2
  · refine hψi ?_
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun T _ => ?_) (hrec (ψ f) (hfix f))
    rw [map_mul ψ, hR, hφψ, Subalgebra.coe_val, hε, map_mul ψ, hL]
  · refine η.injective (Subtype.ext ?_)
    rw [hε, map_mul, hL, hR, hdual]
    split_ifs <;> simp

end FoamCat
