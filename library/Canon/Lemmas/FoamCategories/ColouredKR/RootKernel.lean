/-
Polynomials that vanish at all orderings of distinct roots.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.RootReduction
import Canon.Lemmas.KhovanovRozansky.ElementarySyzygy
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Lagrange

/-!
# The kernel of evaluation at roots

Adjoin to a ring of polynomials, seen through a set of points, variables `z` whose elementary
symmetric polynomials are prescribed, with values that have distinct roots at every point.  If a
polynomial vanishes at every point with every compatible value of the `z`, it lies in the ideal
of the kernel and of the prescriptions: one root at a time, a remainder of degree less than the
number of roots vanishes at all of them, so all its coefficients vanish.

## Main results

* `FoamCat.rootPoly_prod`: the root polynomial of given roots.
* `FoamCat.mem_span_of_eval_roots`: the kernel.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ElementarySyzygy

/-- The root polynomial of the product of the `1 + r T` has the roots `r`. -/
theorem rootPoly_prod {A : Type*} [CommRing A] : ∀ {m : ℕ} (r : Fin m → A),
    rootPoly (∏ i, (1 + Polynomial.C (r i) * Polynomial.X)).coeff m =
      ∏ i, (Polynomial.X - Polynomial.C (r i))
  | 0, r => by simp [rootPoly_zero]
  | m + 1, r => by
    have h1 : ∀ a : A, (1 + Polynomial.C a * Polynomial.X).natDegree ≤ 1 := fun a =>
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hm : (∏ i : Fin m, (1 + Polynomial.C (r i.succ) * Polynomial.X)).natDegree ≤ m :=
      (Polynomial.natDegree_prod_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => h1 _).trans (by simp))
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    refine (congrArg (rootPoly _) (Nat.add_comm m 1)).trans ((rootPoly_mul (h1 _) hm).trans ?_)
    rw [rootPoly_prod fun i => r i.succ]
    refine congrArg (· * _) ?_
    rw [rootPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sub_eq_add_neg, Polynomial.coeff_one]

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A polynomial free of the other variables only reads their values on the kept ones. -/
theorem aeval_congr_of_supported {V : Set σ} {p q : σ → K} (h : ∀ v ∈ V, q v = p v)
    {f : MvPolynomial σ k} (hf : f ∈ supported k V) : aeval q f = aeval p f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [aeval_X, aeval_X, h v hv]
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- Polynomials over kept variables only read the values on these. -/
theorem map_aeval_congr {V : Set σ} {p q : σ → K} (h : ∀ v ∈ V, q v = p v)
    {Q : Polynomial (MvPolynomial σ k)} (hQ : Q ∈ coeffSub V) :
    Q.map (aeval q).toRingHom = Q.map (aeval p).toRingHom := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact aeval_congr_of_supported h (coeff_mem_of_mem_coeffSub hQ i)

/-- A polynomial in the kept variables and one more is a value of a polynomial over the kept
ones. -/
theorem exists_eval_supported_eq {V : Set σ} {z : σ} {f : MvPolynomial σ k}
    (hf : f ∈ supported k (insert z V)) :
    ∃ P : Polynomial (supported k V), (P.map (supported k V).val.toRingHom).eval (X z) = f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rcases Set.mem_insert_iff.1 hv with rfl | hv
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp⟩
  | algebraMap c => exact ⟨Polynomial.C (algebraMap k _ c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨P', rfl⟩ := hy
    exact ⟨P + P', by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨P', rfl⟩ := hy
    exact ⟨P * P', by simp⟩

/-- **One root adjoined.**  A polynomial in the kept variables and one more that vanishes at
every point and root lies in the ideal of the kernel and the root polynomial at that variable. -/
theorem mem_span_of_eval_root {V : Set σ} {z : σ} (hz : z ∉ V) {G : Set (MvPolynomial σ k)}
    {m : ℕ} {Q : Polynomial (MvPolynomial σ k)} (hQ : Q ∈ coeffSub V) (hQ0 : Q.coeff 0 = 1)
    {P : Set (σ → K)} (hP : ∀ p ∈ P, ∃ r : Fin (m + 1) → K, Function.Injective r ∧
      Q.map (aeval p).toRingHom = ∏ i, (1 + Polynomial.C (r i) * Polynomial.X))
    (hker : ∀ f ∈ supported k V, (∀ p ∈ P, aeval p f = 0) → f ∈ Ideal.span G)
    {f : MvPolynomial σ k} (hf : f ∈ supported k (insert z V))
    (h : ∀ q : σ → K, (∃ p ∈ P, ∀ v ∈ V, q v = p v) →
      aeval q ((rootPoly Q.coeff (m + 1)).eval (X z)) = 0 → aeval q f = 0) :
    f ∈ Ideal.span (insert ((rootPoly Q.coeff (m + 1)).eval (X z)) G) := by
  classical
  obtain ⟨P₀, rfl⟩ := exists_eval_supported_eq hf
  set ι : supported k V →+* MvPolynomial σ k := (supported k V).val.toRingHom with hι
  let e : ℕ → supported k V := fun i => ⟨Q.coeff i, coeff_mem_of_mem_coeffSub hQ i⟩
  have he0 : e 0 = 1 := Subtype.ext hQ0
  set R := rootPoly Q.coeff (m + 1) with hR
  have hmapR : (rootPoly e (m + 1)).map ι = R := map_rootPoly ι e (m + 1)
  have hmon := (monic_rootPoly he0 (m + 1)).1
  set B := P₀ %ₘ rootPoly e (m + 1) with hB
  have hsplit : P₀.map ι = B.map ι + R * (P₀ /ₘ rootPoly e (m + 1)).map ι := by
    rw [← hmapR, ← Polynomial.map_mul, ← Polynomial.map_add, Polynomial.modByMonic_add_div]
  have hdeg : B.degree < (m + 1 : ℕ) := lt_of_lt_of_le
    (Polynomial.degree_modByMonic_lt _ hmon) (monic_rootPoly he0 (m + 1)).2
  have hcoeff : ∀ i, (B.coeff i : MvPolynomial σ k) ∈ Ideal.span G := fun i => by
    refine hker _ (B.coeff i).2 fun p hp => ?_
    obtain ⟨r, hr, hQr⟩ := hP p hp
    let φ : supported k V →+* K := (aeval p).toRingHom.comp ι
    have hroot : ∀ j, (B.map φ).eval (r j) = 0 := fun j => by
      let q := Function.update p z (r j)
      have hq : ∀ v ∈ V, q v = p v := fun v hv =>
        Function.update_of_ne (fun (e : v = z) => hz (e ▸ hv)) _ _
      have hφ : (aeval q).toRingHom.comp ι = φ :=
        RingHom.ext fun c => aeval_congr_of_supported hq c.2
      have heval : ∀ S : Polynomial (supported k V),
          aeval q ((S.map ι).eval (X z)) = (S.map φ).eval (r j) := fun S => by
        rw [← hφ, ← Polynomial.map_map]
        refine (Polynomial.eval_map_apply (aeval q).toRingHom (X z)).symm.trans ?_
        simp [q]
      have hRq : aeval q (R.eval (X z)) = 0 := by
        rw [← hmapR, heval, map_rootPoly,
          show (φ ∘ e) = (Q.map (aeval p).toRingHom).coeff from
            _root_.funext fun i => by simp [φ, e], hQr, rootPoly_prod,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have h0 := h q ⟨p, hp, hq⟩ hRq
      rw [hsplit, Polynomial.eval_add, Polynomial.eval_mul, map_add, map_mul, hRq, zero_mul,
        add_zero, heval] at h0
      exact h0
    have hzero : B.map φ = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (Finset.univ.image r)
        (lt_of_le_of_lt Polynomial.degree_map_le (by
          rwa [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]))
        fun y hy => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
          exact hroot j
    have := congrArg (Polynomial.coeff · i) hzero
    simpa [φ] using this
  rw [hsplit, Polynomial.eval_add, Polynomial.eval_mul]
  refine add_mem ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_right _ _ (Ideal.span_mono (Set.subset_insert _ _) (hcoeff i))

/-- **All roots adjoined.**  A polynomial that vanishes at every point, with every value of the
variables `z` that has the prescribed elementary symmetric functions, lies in the ideal of the
kernel and of these prescriptions. -/
theorem mem_span_of_eval_roots : ∀ {m : ℕ} (z : Fin m → σ), Function.Injective z →
    ∀ {V : Set σ}, (∀ i, z i ∉ V) → ∀ {G : Set (MvPolynomial σ k)}
      {Q : Polynomial (MvPolynomial σ k)}, Q ∈ coeffSub V → Q.coeff 0 = 1 →
    ∀ {P : Set (σ → K)}, (∀ p ∈ P, ∃ r : Fin m → K, Function.Injective r ∧
        Q.map (aeval p).toRingHom = ∏ i, (1 + Polynomial.C (r i) * Polynomial.X)) →
      (∀ f ∈ supported k V, (∀ p ∈ P, aeval p f = 0) → f ∈ Ideal.span G) →
    ∀ {f : MvPolynomial σ k}, f ∈ supported k (V ∪ Set.range z) →
      (∀ q : σ → K, (∃ p ∈ P, ∀ v ∈ V, q v = p v) →
        (∏ i, lin (k := k) (z i)).map (aeval q).toRingHom = Q.map (aeval q).toRingHom →
          aeval q f = 0) →
    f ∈ Ideal.span (G ∪ Set.range fun i : Fin m =>
      ((∏ j, lin (z j)) - Q).coeff ((i : ℕ) + 1)) := by
  intro m
  induction m with
  | zero =>
    intro z _ V _ G Q hQ _ P hP hker f hf h
    rw [Set.range_eq_empty, Set.union_empty] at hf ⊢
    refine hker f hf fun p hp => h p ⟨p, hp, fun _ _ => rfl⟩ ?_
    obtain ⟨r, -, hr⟩ := hP p hp
    rw [hr]
    simp
  | succ m ih =>
    intro z hz V hzV G Q hQ hQ0 P hP hker f hf h
    classical
    set R := (rootPoly Q.coeff (m + 1)).eval (X (z 0)) with hR
    set V' := insert (z 0) V with hV'
    set z' : Fin m → σ := fun i => z i.succ with hz'
    set d := dropRoot (X (z 0) : MvPolynomial σ k) Q.coeff with hd
    set Q' := truncPoly d (m + 1) with hQ'
    have hdV : ∀ i, d i ∈ supported k V' := fun i => by
      induction i with
      | zero => exact supported_mono (Set.subset_insert _ _) (coeff_mem_of_mem_coeffSub hQ 0)
      | succ i ih =>
        exact sub_mem (supported_mono (Set.subset_insert _ _) (coeff_mem_of_mem_coeffSub hQ _))
          (mul_mem (Algebra.subset_adjoin ⟨z 0, Set.mem_insert _ _, rfl⟩) ih)
    have hQ'V : Q' ∈ coeffSub (k := k) V' := sum_mem fun i _ =>
      mul_mem ⟨Polynomial.C ⟨d i, hdV i⟩, by simp⟩ (pow_mem (X_mem_coeffSub V') i)
    have hQ'0 : Q'.coeff 0 = 1 := by
      rw [hQ', truncPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0
        (fun i _ hi => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hi)])
        (fun h0 => absurd (Finset.mem_range.2 (Nat.succ_pos m)) h0)]
      simp [hd, dropRoot, hQ0]
    have htrunc : (1 + Polynomial.C (X (z 0)) * Polynomial.X) * Q' =
        truncPoly Q.coeff (m + 2) - Polynomial.C (d (m + 1)) * Polynomial.X ^ (m + 1) :=
      one_add_mul_truncPoly (X (z 0)) Q.coeff (m + 1)
    have hdR : d (m + 1) = (-1) ^ (m + 1) * R := dropRoot_eq_eval _ _ _
    -- at a point where the root polynomial vanishes the factor `1 + z T` splits off
    have hfactor : ∀ q : σ → K, ∀ p ∈ P, (∀ v ∈ V, q v = p v) → aeval q R = 0 →
        (1 + Polynomial.C (q (z 0)) * Polynomial.X) * Q'.map (aeval q).toRingHom =
          Q.map (aeval q).toRingHom := fun q p hp hq hRq => by
      have h1 := congrArg (Polynomial.map (aeval q).toRingHom) htrunc
      rw [Polynomial.map_mul, Polynomial.map_sub] at h1
      have htq : (truncPoly Q.coeff (m + 2)).map (aeval q).toRingHom =
          Q.map (aeval q).toRingHom := by
        obtain ⟨r, -, hr⟩ := hP p hp
        have hnat : (Q.map (aeval q).toRingHom).natDegree < m + 2 := by
          rw [map_aeval_congr hq hQ, hr]
          refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans
            ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)))
          exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
        conv_rhs => rw [← truncPoly_coeff hnat]
        simp [truncPoly, Polynomial.map_sum]
      have hdq : aeval q (d (m + 1)) = 0 := by rw [hdR, map_mul, hRq, mul_zero]
      rw [htq] at h1
      simpa [hdq] using h1
    have hroots : ∀ q ∈ {q : σ → K | (∃ p ∈ P, ∀ v ∈ V, q v = p v) ∧ aeval q R = 0},
        ∃ r : Fin m → K, Function.Injective r ∧
          Q'.map (aeval q).toRingHom = ∏ i, (1 + Polynomial.C (r i) * Polynomial.X) := by
      rintro q ⟨⟨p, hp, hq⟩, hRq⟩
      obtain ⟨r, hr, hQr⟩ := hP p hp
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, q (z 0) = r i₀ := by
        have h1 : aeval q R =
            ((rootPoly Q.coeff (m + 1)).map (aeval q).toRingHom).eval (q (z 0)) :=
          (Polynomial.eval_map_apply (aeval q).toRingHom (X (z 0))).symm.trans (by simp)
        rw [h1, map_rootPoly, show ((aeval q).toRingHom ∘ Q.coeff) =
            (Q.map (aeval q).toRingHom).coeff from
              _root_.funext fun i => (Polynomial.coeff_map _ _).symm,
          map_aeval_congr hq hQ, hQr, rootPoly_prod, Polynomial.eval_prod,
          Finset.prod_eq_zero_iff] at hRq
        obtain ⟨i₀, -, hi₀⟩ := hRq
        exact ⟨i₀, by simpa [sub_eq_zero] using hi₀⟩
      refine ⟨r ∘ i₀.succAbove, hr.comp Fin.succAbove_right_injective, ?_⟩
      have h1 := hfactor q p hp hq hRq
      rw [map_aeval_congr hq hQ, hQr, Fin.prod_univ_succAbove _ i₀, hi₀, ← sub_eq_zero,
        ← mul_sub] at h1
      exact sub_eq_zero.1 (eq_zero_of_one_add_mul h1)
    have hker' : ∀ g ∈ supported k V',
        (∀ q ∈ {q : σ → K | (∃ p ∈ P, ∀ v ∈ V, q v = p v) ∧ aeval q R = 0}, aeval q g = 0) →
          g ∈ Ideal.span (insert R G) := fun g hg hg0 =>
      mem_span_of_eval_root (hzV 0) hQ hQ0 hP hker hg fun q hq hRq => hg0 q ⟨hq, hRq⟩
    have hzV' : ∀ i, z' i ∉ V' := fun i hi =>
      (Set.mem_insert_iff.1 hi).elim (fun e => Fin.succ_ne_zero i (hz e)) (hzV i.succ)
    have hfV' : f ∈ supported k (V' ∪ Set.range z') := by
      refine supported_mono ?_ hf
      rintro v (hv | ⟨i, rfl⟩)
      · exact Or.inl (Set.mem_insert_of_mem _ hv)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr ⟨j, rfl⟩
    have hmem := ih z' (fun i j e => Fin.succ_injective _ (hz e)) hzV' hQ'V hQ'0 hroots hker' hfV'
      fun q ⟨p', ⟨⟨p, hp, hpv⟩, hRp⟩, hqp⟩ heq => by
        have hq : ∀ v ∈ V, q v = p v := fun v hv =>
          (hqp v (Set.mem_insert_of_mem _ hv)).trans (hpv v hv)
        have hRV : R ∈ supported k V' := by
          rw [show R = (-1) ^ (m + 1) * d (m + 1) by
            rw [hdR, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]]
          exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (hdV _)
        refine h q ⟨p, hp, hq⟩ ?_
        rw [Fin.prod_univ_succ, Polynomial.map_mul, heq, ← hfactor q p hp hq
          (by rw [aeval_congr_of_supported hqp hRV, hRp])]
        simp [lin]
    set I := Ideal.span (G ∪ Set.range fun i : Fin (m + 1) =>
      ((∏ j, lin (k := k) (z j)) - Q).coeff ((i : ℕ) + 1)) with hI
    set D := (∏ j, lin (k := k) (z' j)) - Q' with hD
    have hdeg' : (∏ j, lin (k := k) (z' j)).natDegree ≤ m :=
      (Polynomial.natDegree_prod_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => natDegree_lin_le _).trans (by simp))
    -- multiplying by `1 + z T` gives the prescriptions back
    have hstep : (1 + Polynomial.C (X (z 0)) * Polynomial.X) * D =
        ((∏ j, lin (k := k) (z j)) - truncPoly Q.coeff (m + 2)) +
          Polynomial.C (d (m + 1)) * Polynomial.X ^ (m + 1) := by
      rw [hD, mul_sub, htrunc, Fin.prod_univ_succ]
      simp [lin, hz']
      ring
    have hrow : ∀ i, i ≤ m → ((∏ j, lin (k := k) (z j)) - truncPoly Q.coeff (m + 2)).coeff
        (i + 1) ∈ I := fun i hi => by
      have e : (truncPoly Q.coeff (m + 2)).coeff (i + 1) = Q.coeff (i + 1) := by
        rw [truncPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (i + 1)
          (fun j _ hj => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hj)])
          (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0),
          Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      rw [Polynomial.coeff_sub, e, ← Polynomial.coeff_sub]
      exact Ideal.subset_span (Or.inr ⟨⟨i, by omega⟩, rfl⟩)
    have hDI : ∀ i, i ≤ m → D.coeff i ∈ I := fun i => by
      induction i with
      | zero =>
        intro _
        rw [hD, Polynomial.coeff_sub, hQ'0, Polynomial.coeff_zero_prod,
          Finset.prod_eq_one fun j _ => coeff_zero_lin _, sub_self]
        exact zero_mem _
      | succ i ih =>
        intro hi
        have h1 := congrArg (Polynomial.coeff · (i + 1)) hstep
        simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, mul_zero,
          if_neg (show ¬ i + 1 = m + 1 by omega), add_zero] at h1
        rw [eq_sub_of_add_eq h1]
        exact sub_mem (hrow i (by omega)) (I.mul_mem_left _ (ih (by omega)))
    have hRI : R ∈ I := by
      have h1 := congrArg (Polynomial.coeff · (m + 1)) hstep
      have htop : D.coeff (m + 1) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg' ?_)))
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, mul_one, if_true,
        htop, zero_add] at h1
      have hd1 : d (m + 1) ∈ I := by
        rw [← sub_eq_of_eq_add' h1]
        exact sub_mem (I.mul_mem_left _ (hDI m le_rfl)) (hrow m le_rfl)
      rw [show R = (-1) ^ (m + 1) * d (m + 1) by
        rw [hdR, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]]
      exact I.mul_mem_left _ hd1
    refine Ideal.span_le.2 ?_ hmem
    rintro g ((rfl | hg) | ⟨i, rfl⟩)
    · exact hRI
    · exact Ideal.subset_span (Or.inl hg)
    · exact hDI _ (by omega)

end FoamCat

end
