import Canon.Lemmas.KhovanovRozansky.ElementarySyzygy
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Regularity of triangular systems in any order

If `F i` is monic in the variable `z i`, which occurs in no `F i'` with `i < i'`, then every
member is a non-zero-divisor modulo the members before it and polynomials free of the `z i`, and
not only modulo those after it: a monic polynomial in a variable that a non-zero-divisor does not
involve can be added to the ideal.  The differences `g_j - e_j(z)` of the elementary symmetric
polynomials of the `z i` from polynomials free of them are such a system after a unitriangular
change.

## Main results

* `FoamCat.mem_span_insert_of_monic`: adding a monic polynomial to the ideal.
* `FoamCat.mem_span_of_linear`: variables minus polynomials free of them.
* `FoamCat.mem_span_of_elementary`: elementary symmetric polynomials minus constants.
-/

open MvPolynomial

namespace FoamCat

variable {σ R : Type*} [CommRing R]

/-- Let `f` and the members of `G` be free of the variable `X j` and `h` monic in it.  If `f` is
a non-zero-divisor modulo `G`, it is one modulo `G` and `h`. -/
theorem mem_span_insert_of_monic (j : σ) {G : Set (MvPolynomial σ R)}
    (hG : G ⊆ supported R {i | i ≠ j}) {d : ℕ} {c : Fin d → MvPolynomial σ R}
    (hc : ∀ e, c e ∈ supported R {i | i ≠ j}) {f : MvPolynomial σ R}
    (hf : f ∈ supported R {i | i ≠ j}) (hreg : ∀ q, f * q ∈ Ideal.span G → q ∈ Ideal.span G)
    {q : MvPolynomial σ R}
    (h : f * q ∈ Ideal.span (insert (X j ^ d + ∑ e, c e * X j ^ (e : ℕ)) G)) :
    q ∈ Ideal.span (insert (X j ^ d + ∑ e, c e * X j ^ (e : ℕ)) G) := by
  set Φ : MvPolynomial σ R ≃+* Polynomial (MvPolynomial {i // i ≠ j} R) :=
    (singleOutEquiv R j).toRingEquiv with hΦ
  have hΦX : Φ (X j) = Polynomial.X := singleOutEquiv_X_self j
  have hΦr : ∀ p : MvPolynomial {i // i ≠ j} R, Φ (rename Subtype.val p) = Polynomial.C p :=
    singleOutEquiv_rename_val j
  have hsup : ∀ p ∈ supported R {i | i ≠ j},
      ∃ p₀ : MvPolynomial {i // i ≠ j} R, rename Subtype.val p₀ = p := by
    intro p hp
    rw [supported_eq_range_rename] at hp
    exact hp
  set I : Ideal (MvPolynomial {i // i ≠ j} R) :=
    Ideal.span {g₀ | rename Subtype.val g₀ ∈ G} with hI
  have hIG : ∀ p, p ∈ I → rename Subtype.val p ∈ Ideal.span G := fun p hp => by
    have h' := Ideal.mem_map_of_mem (rename Subtype.val :
      MvPolynomial {i // i ≠ j} R →ₐ[R] MvPolynomial σ R) hp
    rw [hI, Ideal.map_span] at h'
    refine Ideal.span_mono ?_ h'
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  have hGI : (Ideal.span G).map Φ ≤ I.map (Polynomial.C : _ →+* _) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g₀, rfl⟩ := hsup g (hG hg)
    rw [hΦr]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
  have hIG' : ∀ P, P ∈ I.map (Polynomial.C : _ →+* _) → Φ.symm P ∈ Ideal.span G := fun P hP => by
    have hle : (I.map (Polynomial.C : _ →+* _)).map Φ.symm ≤ Ideal.span G := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, ← hΦr, RingEquiv.symm_apply_apply]
      exact hIG p hp
    exact hle (Ideal.mem_map_of_mem _ hP)
  obtain ⟨f₀, hf₀⟩ := hsup f hf
  choose c₀ hc₀ using fun e => hsup (c e) (hc e)
  set H : Polynomial (MvPolynomial {i // i ≠ j} R) :=
    Polynomial.X ^ d + ∑ e : Fin d, Polynomial.C (c₀ e) * Polynomial.X ^ (e : ℕ) with hH
  have hΦh : Φ (X j ^ d + ∑ e, c e * X j ^ (e : ℕ)) = H := by
    simp only [hH, map_add, map_pow, map_sum, map_mul, hΦX, ← hc₀, hΦr]
  have hmonic : H.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c₀)
  obtain ⟨a, z, hz, hfq⟩ := Ideal.mem_span_insert.1 h
  have h1 : Polynomial.C f₀ * Φ q = Φ a * H + Φ z := by
    rw [← hΦr, hf₀, ← map_mul, hfq, map_add, map_mul, hΦh]
  set π := Polynomial.mapRingHom (Ideal.Quotient.mk I) with hπ
  have hker : ∀ P, π P = 0 ↔ P ∈ I.map (Polynomial.C : _ →+* _) := fun P => by
    rw [Ideal.mem_map_C_iff, hπ, Polynomial.coe_mapRingHom, Polynomial.ext_iff]
    simp [Ideal.Quotient.eq_zero_iff_mem]
  have hz0 : π (Φ z) = 0 := (hker _).2 (hGI (Ideal.mem_map_of_mem _ hz))
  have hH' : (π H).Monic := hmonic.map _
  have h2 := congrArg (fun P => π P %ₘ π H) h1
  simp only [map_add, map_mul, hz0, add_zero] at h2
  rw [mul_comm (π (Φ a)), Polynomial.self_mul_modByMonic hH'] at h2
  rw [hπ, Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.smul_eq_C_mul,
    Polynomial.smul_modByMonic] at h2
  set r := Φ q %ₘ H with hr
  have h3 : r ∈ I.map (Polynomial.C : _ →+* _) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    have h4 := congrArg (fun P => Polynomial.coeff P n) h2
    simp only [Polynomial.coeff_smul, ← Polynomial.map_modByMonic _ hmonic, Polynomial.coeff_map,
      smul_eq_mul, Polynomial.coeff_zero, ← map_mul, ← hr, Ideal.Quotient.eq_zero_iff_mem] at h4
    have h5 := hreg (rename Subtype.val (r.coeff n)) (by
      rw [← hf₀, ← map_mul]
      exact hIG _ h4)
    have h6 := hGI (Ideal.mem_map_of_mem Φ h5)
    rw [hΦr, Ideal.mem_map_C_iff] at h6
    simpa using h6 0
  have hdiv : Φ q = H * (Φ q /ₘ H) + r := by
    rw [add_comm]
    exact (Polynomial.modByMonic_add_div (Φ q) H).symm
  have h7 := congrArg Φ.symm hdiv
  rw [map_add, map_mul, RingEquiv.symm_apply_apply, ← hΦh, RingEquiv.symm_apply_apply] at h7
  rw [h7]
  refine add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))) ?_
  exact Ideal.span_mono (Set.subset_insert _ _) (hIG' r h3)

variable {m : ℕ}

/-- **Triangular systems are regular in any order.**  Every member of a triangular monic system is
a non-zero-divisor modulo the members before it and polynomials free of its variables. -/
theorem mem_span_of_triangular (z : Fin m → σ) (F : Fin m → MvPolynomial σ R)
    {G : Set (MvPolynomial σ R)} (hG : ∀ i, G ⊆ supported R {l | l ≠ z i})
    (hmon : ∀ i, ∃ (d : ℕ) (c : Fin d → MvPolynomial σ R),
      (∀ e, c e ∈ supported R {l | l ≠ z i}) ∧ F i = X (z i) ^ d + ∑ e, c e * X (z i) ^ (e : ℕ))
    (hfree : ∀ i i', i < i' → F i' ∈ supported R {l | l ≠ z i}) (j : Fin m)
    (q : MvPolynomial σ R) (h : F j * q ∈ Ideal.span (G ∪ F '' {i | i < j})) :
    q ∈ Ideal.span (G ∪ F '' {i | i < j}) := by
  suffices H : ∀ n ≤ (j : ℕ), ∀ q,
      F j * q ∈ Ideal.span (G ∪ F '' {i | n ≤ (i : ℕ) ∧ i < j}) →
        q ∈ Ideal.span (G ∪ F '' {i | n ≤ (i : ℕ) ∧ i < j}) by
    simpa using H 0 (Nat.zero_le _) q (by simpa using h)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro q hq
    have e : {i : Fin m | (j : ℕ) ≤ (i : ℕ) ∧ i < j} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [e, Set.image_empty, Set.union_empty] at hq ⊢
    obtain ⟨d, c, hc, hF⟩ := hmon j
    rw [hF] at hq
    exact MvPolynomial.mem_span_of_monic_mul_mem (z j) (hG j) hc hq
  | of_succ n hn ih =>
    intro q hq
    set s : Fin m := ⟨n, by omega⟩ with hs
    have e : {i : Fin m | n ≤ (i : ℕ) ∧ i < j} =
        insert s {i : Fin m | n + 1 ≤ (i : ℕ) ∧ i < j} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hs, Fin.ext_iff, Fin.lt_def]
      omega
    rw [e, Set.image_insert_eq, Set.union_insert] at hq ⊢
    obtain ⟨d, c, hc, hF⟩ := hmon s
    rw [hF] at hq ⊢
    refine mem_span_insert_of_monic (z s) (Set.union_subset (hG s) ?_) hc ?_ ih hq
    · rintro _ ⟨i, ⟨hi, -⟩, rfl⟩
      exact hfree s i (by simp only [hs, Fin.lt_def]; omega)
    · exact hfree s j (by simp only [hs, Fin.lt_def]; omega)

/-- The variables minus polynomials free of them are regular modulo polynomials free of them. -/
theorem mem_span_of_linear {z : Fin m → σ} (hz : Function.Injective z)
    {g : Fin m → MvPolynomial σ R} (hg : ∀ i, g i ∈ supported R (Set.range z)ᶜ)
    {G : Set (MvPolynomial σ R)} (hG : G ⊆ supported R (Set.range z)ᶜ) (j : Fin m)
    (q : MvPolynomial σ R)
    (h : (X (z j) - g j) * q ∈ Ideal.span (G ∪ (fun i => X (z i) - g i) '' {i | i < j})) :
    q ∈ Ideal.span (G ∪ (fun i => X (z i) - g i) '' {i | i < j}) := by
  have hsub : ∀ i, supported R (Set.range z)ᶜ ≤ supported R {l | l ≠ z i} := fun i =>
    supported_mono fun l hl e => hl ⟨i, e.symm⟩
  refine mem_span_of_triangular z (fun i => X (z i) - g i) (fun i => hG.trans (hsub i))
    (fun i => ⟨1, fun _ => -g i, fun _ => neg_mem (hsub i (hg i)), by simp [sub_eq_add_neg]⟩)
    (fun i i' hii' => ?_) j q h
  refine sub_mem ?_ (hsub i (hg i'))
  exact Algebra.subset_adjoin ⟨z i', fun e => hii'.ne' (hz e), rfl⟩

open ElementarySyzygy in
/-- The differences `g_j - e_j(z)` of the elementary symmetric polynomials of variables from
polynomials free of them are regular modulo polynomials free of them. -/
theorem mem_span_of_elementary {z : Fin m → σ} (hz : Function.Injective z)
    {Q : Polynomial (MvPolynomial σ R)} (hQ0 : Q.coeff 0 = 1)
    (hQ : ∀ n, Q.coeff n ∈ supported R (Set.range z)ᶜ)
    {G : Set (MvPolynomial σ R)} (hG : G ⊆ supported R (Set.range z)ᶜ) (j : Fin m)
    (q : MvPolynomial σ R) :
    let D : Fin m → MvPolynomial σ R :=
      fun i => (Q - ∏ l : Fin m, lin (z l)).coeff ((i : ℕ) + 1)
    D j * q ∈ Ideal.span (G ∪ D '' {i | i < j}) → q ∈ Ideal.span (G ∪ D '' {i | i < j}) := by
  intro D
  set P : Polynomial (MvPolynomial σ R) := Q - ∏ l : Fin m, lin (z l) with hP
  have hD : ∀ i, D i = P.coeff ((i : ℕ) + 1) := fun i => rfl
  have hP0 : P.coeff 0 = 0 := by
    rw [hP, Polynomial.coeff_sub, hQ0, Polynomial.coeff_zero_prod,
      Finset.prod_eq_one fun i _ => coeff_zero_lin _, sub_self]
  let T : Fin m → MvPolynomial σ R :=
    fun i => (num (k := R) z i * Q).coeff ((i : ℕ) + 1)
  have hTD : ∀ i, T i - D i ∈ Ideal.span (D '' {l | l < i}) := by
    intro i
    have e : T i = (P * num z i).coeff ((i : ℕ) + 1) := by
      rw [mul_comm, hP, mul_sub, Polynomial.coeff_sub, coeff_num_mul_prod, sub_zero]
    have e₂ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => P.coeff a * (num (k := R) z i).coeff b) ((i : ℕ) + 1)
    rw [e, Polynomial.coeff_mul, e₂, Finset.sum_range_succ, Nat.sub_self, coeff_zero_num,
      mul_one, hD, add_sub_cancel_right]
    refine sum_mem fun a ha => ?_
    rcases a with _ | a
    · simp [hP0]
    · have ha' : a < (i : ℕ) := by
        have := Finset.mem_range.1 ha
        omega
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨a, by omega⟩, ?_, rfl⟩)
      exact Fin.lt_def.2 ha'
  have hsup : ∀ i, supported R (Set.range z)ᶜ ≤ supported R {l | l ≠ z i} := fun i =>
    supported_mono fun l hl e => hl ⟨i, e.symm⟩
  let F : Fin m → MvPolynomial σ R := fun i => (-1) ^ ((i : ℕ) + 1) * T i
  have hu : ∀ (n : ℕ) (x : MvPolynomial σ R), (-1 : MvPolynomial σ R) ^ n * ((-1) ^ n * x) = x :=
    fun n x => by
    rw [← mul_assoc, ← mul_pow]
    simp
  have hcoeff : ∀ (W : Set σ), (∀ n, Q.coeff n ∈ supported R W) → Q ∈ coeffSub W := fun W hW => by
    rw [← Q.sum_monomial_eq]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    exact ⟨Polynomial.monomial n ⟨Q.coeff n, hW n⟩, by simp⟩
  have hF : ∀ i i', i < i' → F i' ∈ supported R {l | l ≠ z i} := fun i i' hii' => by
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (coeff_mem_of_mem_coeffSub (mul_mem
      (prod_mem fun l hl => geo_mem_coeffSub _ ?_) (hcoeff _ fun n => hsup i (hQ n))) _)
    have hl' : i' ≤ l := (Finset.mem_filter.1 hl).2
    exact fun e => absurd (hz e) (ne_of_gt (lt_of_lt_of_le hii' hl'))
  have hmon : ∀ i, ∃ (d : ℕ) (c : Fin d → MvPolynomial σ R),
      (∀ e, c e ∈ supported R {l | l ≠ z i}) ∧
        F i = X (z i) ^ d + ∑ e, c e * X (z i) ^ (e : ℕ) := by
    intro i
    set M : Polynomial (MvPolynomial σ R) :=
      (∏ l ∈ Finset.univ.filter (fun l : Fin m => i < l), geo ((i : ℕ) + 1) (z l)) * Q with hM
    have hMmem : M ∈ coeffSub (k := R) {l | l ≠ z i} :=
      mul_mem (prod_mem fun l hl => geo_mem_coeffSub _
        (fun e => absurd (hz e) (ne_of_gt (Finset.mem_filter.1 hl).2)))
        (hcoeff _ fun n => hsup i (hQ n))
    have hM0 : M.coeff 0 = 1 := by
      rw [hM, Polynomial.mul_coeff_zero, Polynomial.coeff_zero_prod,
        Finset.prod_eq_one (fun l _ => coeff_zero_geo _ _), hQ0, one_mul]
    have hnum : num (k := R) z i * Q = geo ((i : ℕ) + 1) (z i) * M := by
      have e : Finset.univ.filter (fun l : Fin m => i ≤ l) =
          insert i (Finset.univ.filter fun l : Fin m => i < l) := by
        ext l
        simp [le_iff_eq_or_lt, eq_comm]
      rw [num, e, Finset.prod_insert (by simp), hM, mul_assoc]
    refine ⟨(i : ℕ) + 1,
      fun e => (-1) ^ ((i : ℕ) + 1) * (-1) ^ (e : ℕ) * M.coeff ((i : ℕ) + 1 - e),
      fun e => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (neg_mem (one_mem _)) _))
        (coeff_mem_of_mem_coeffSub hMmem _), ?_⟩
    have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (geo (k := R) ((i : ℕ) + 1) (z i)).coeff a * M.coeff b) ((i : ℕ) + 1)
    have h4 := Fin.sum_univ_eq_sum_range (fun a : ℕ => (-1) ^ ((i : ℕ) + 1) * (-1) ^ a *
      M.coeff ((i : ℕ) + 1 - a) * X (z i) ^ a) ((i : ℕ) + 1)
    have htri : T i = ∑ a ∈ Finset.range ((i : ℕ) + 1 + 1),
        (-X (z i)) ^ a * M.coeff ((i : ℕ) + 1 - a) := by
      show (num (k := R) z i * Q).coeff ((i : ℕ) + 1) = _
      rw [hnum, Polynomial.coeff_mul, h2]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [coeff_geo, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
    show (-1 : MvPolynomial σ R) ^ ((i : ℕ) + 1) * T i = _
    rw [htri, Finset.sum_range_succ, Nat.sub_self, hM0, mul_one, mul_add, ← mul_pow,
      neg_one_mul, neg_neg, add_comm, Finset.mul_sum, h4]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [neg_pow (X (z i) : MvPolynomial σ R)]
    ring
  -- the two systems span the same ideals
  have hFD : ∀ i, F i ∈ Ideal.span (D '' {l | l ≤ i}) := fun i => by
    refine Ideal.mul_mem_left _ _ ?_
    rw [← sub_add_cancel (T i) (D i)]
    exact add_mem (Ideal.span_mono (Set.image_mono fun l (hl : l < i) => hl.le) (hTD i))
      (Ideal.subset_span ⟨i, Set.mem_ofPred.2 le_rfl, rfl⟩)
  have hDF : ∀ i, D i ∈ Ideal.span (F '' {l | l ≤ i}) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hlt : Ideal.span (D '' {l | l < i}) ≤ Ideal.span (F '' {l | l ≤ i}) := by
        rw [Ideal.span_le]
        rintro _ ⟨l, hl, rfl⟩
        exact Ideal.span_mono (Set.image_mono fun l' (h' : l' ≤ l) => h'.trans hl.le) (ih l hl)
      rw [show D i = (-1) ^ ((i : ℕ) + 1) * F i - (T i - D i) by simp only [F, hu]; ring]
      exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, Set.mem_ofPred.2 le_rfl, rfl⟩))
        (hlt (hTD i))
  have hspan : Ideal.span (G ∪ D '' {l | l < j}) = Ideal.span (G ∪ F '' {l | l < j}) := by
    refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro x (hx | ⟨l, hl, rfl⟩)
    · exact Ideal.subset_span (Or.inl hx)
    · exact Ideal.span_mono ((Set.image_mono fun l' (h' : l' ≤ l) => lt_of_le_of_lt h' hl).trans
        Set.subset_union_right) (hDF l)
    · exact Ideal.subset_span (Or.inl hx)
    · exact Ideal.span_mono ((Set.image_mono fun l' (h' : l' ≤ l) => lt_of_le_of_lt h' hl).trans
        Set.subset_union_right) (hFD l)
  intro hq
  have hle : Ideal.span (D '' {l | l < j}) ≤ Ideal.span (G ∪ D '' {l | l < j}) :=
    Ideal.span_mono Set.subset_union_right
  have h1 : T j * q ∈ Ideal.span (G ∪ D '' {l | l < j}) := by
    rw [← sub_add_cancel (T j) (D j), add_mul]
    exact add_mem (Ideal.mul_mem_right _ _ (hle (hTD j))) hq
  rw [hspan] at h1 ⊢
  refine mem_span_of_triangular z F (fun i => hG.trans (hsup i)) hmon hF j q ?_
  simp only [F, mul_assoc]
  exact Ideal.mul_mem_left _ _ h1

end FoamCat
