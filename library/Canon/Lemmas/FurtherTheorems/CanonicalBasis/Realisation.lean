import Canon.Lemmas.KLR.Gamma.Bar
import Canon.Lemmas.KLR.Gamma.IntegralHom
import Canon.Lemmas.KLR.K0.Adjoint
import Canon.Lemmas.KacMoody.Canonical.Gamma.PositiveSigns
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.IntegralForm

/-!
# Recognising the canonical basis

Lusztig found the canonical basis in the Grothendieck ring of a category of perverse sheaves. Here a
ring over `ℤ[T, T⁻¹]` has a pairing, an involution, divided powers and a basis like those of that
ring: the pairing of words is Lusztig's form, and the basis is almost orthonormal and fixed by the
involution. Then the ring is the integral form of `f`, and its basis is the canonical basis up to
signs. If products with divided powers are positive, it is the canonical basis itself.

## Main results

* `FurtherTheorems.CanonicalBasis.exists_ringEquiv_isCanonicalBasisUpToSign`: the isomorphism, and the
  basis up to signs.
* `FurtherTheorems.CanonicalBasis.mem_canonicalBasis_iff`: the basis, for a given isomorphism.
* `FurtherTheorems.CanonicalBasis.exists_ringEquiv_canonicalBasis`: the isomorphism and the basis.
-/

open scoped LaurentPolynomial RatFunc

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB KLRAlgebra LaurentPolynomial

section Pairing

variable {K : Type*} [AddCommGroup K] [Module ℤ[T;T⁻¹] K]

/-- An additive map to the Laurent series that turns `T` into `q` turns every Laurent polynomial
in `T` into its expansion. -/
theorem mapRingHom_apply_smul {ψ : K →+ LaurentSeries ℤ}
    (h : ∀ (n : ℤ) (x : K), ψ ((T n : ℤ[T;T⁻¹]) • x) = HahnSeries.single n 1 * ψ x)
    (f : ℤ[T;T⁻¹]) (x : K) : HahnSeries.mapRingHom (Int.castRingHom ℚ) (ψ (f • x)) =
      K0.expansion f * HahnSeries.mapRingHom (Int.castRingHom ℚ) (ψ x) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, map_add, hp, hq, map_add, add_mul]
  | C_mul_T n a =>
    have hT : K0.expansion (T n) =
        HahnSeries.mapRingHom (Int.castRingHom ℚ) (HahnSeries.single n 1) := by
      rw [K0.expansion_T, map_zpow₀, show algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X =
        HahnSeries.single 1 1 from RatFunc.coe_X, ← RatFunc.single_zpow]
      simp
    rw [← smul_eq_C_mul, smul_assoc, map_zsmul, h, map_zsmul, map_mul, map_zsmul, hT,
      smul_mul_assoc]

/-- The coefficients of the value at a multiple by a Laurent polynomial of an additive map to the
Laurent series that turns `T` into the variable. -/
theorem coeff_apply_smul {ψ : K →+ LaurentSeries ℤ}
    (h : ∀ (n : ℤ) (x : K), ψ ((T n : ℤ[T;T⁻¹]) • x) = HahnSeries.single n 1 * ψ x)
    (f : ℤ[T;T⁻¹]) (x : K) (N : ℤ) :
    (ψ (f • x)).coeff N = f.coeff.sum fun m r => r * (ψ x).coeff (N - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
      single_eq_C_mul_T, ← smul_eq_C_mul, smul_assoc, map_zsmul, h, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]

open Classical in
/-- **An almost orthonormal family that spans makes the pairing nondegenerate.** -/
theorem eq_zero_of_pairing_eq_zero {B : K →+ K →+ LaurentSeries ℤ}
    (hB : ∀ (n : ℤ) (x y : K), B ((T n : ℤ[T;T⁻¹]) • x) y = HahnSeries.single n 1 * B x y)
    {P : Set K} (hP : Submodule.span ℤ[T;T⁻¹] P = ⊤)
    (horth : ∀ p ∈ P, ∀ p' ∈ P, (∀ N < 0, (B p p').coeff N = 0) ∧
      (B p p').coeff 0 = if p = p' then 1 else 0)
    {x : K} (hx : ∀ p ∈ P, B x p = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := (Finsupp.mem_span_iff_linearCombination ℤ[T;T⁻¹] P x).1 (hP ▸ trivial)
  by_contra h0
  -- the smallest exponent that occurs in a coefficient
  let S : Finset ℤ := f.support.biUnion fun p => (f p).coeff.support
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 fun h : f = 0 => h0 (by rw [h, map_zero])
    have h1 : (f p).coeff ≠ 0 := fun h => Finsupp.mem_support_iff.1 hp (by ext m; simp [h])
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 h1
    exact ⟨m, Finset.mem_biUnion.2 ⟨p, hp, hm⟩⟩
  obtain ⟨p₀, hp₀, hm₀⟩ := Finset.mem_biUnion.1 (S.min'_mem hS)
  have hle : ∀ p ∈ f.support, ∀ m ∈ (f p).coeff.support, S.min' hS ≤ m := fun p hp m hm =>
    S.min'_le m (Finset.mem_biUnion.2 ⟨p, hp, hm⟩)
  -- only the member `p₀` contributes to the coefficient of this exponent
  have hterm : ∀ p ∈ f.support, (B (f p • (p : K)) p₀).coeff (S.min' hS) =
      if p = p₀ then (f p₀).coeff (S.min' hS) else 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := horth p p.2 p₀ p₀.2
    refine (coeff_apply_smul (ψ := B.flip (p₀ : K)) (fun n x => hB n x p₀) (f p) p _).trans ?_
    rw [Finsupp.sum, Finset.sum_eq_single (S.min' hS)]
    · rw [sub_self, AddMonoidHom.flip_apply, h2]
      rcases eq_or_ne p p₀ with rfl | h
      · rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg h, if_neg fun e => h (Subtype.ext e), mul_zero]
    · exact fun m hm hne => by
        rw [AddMonoidHom.flip_apply, h1 _ (sub_neg.2 ((hle p hp m hm).lt_of_ne hne.symm)), mul_zero]
    · exact fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  have key := congrArg (fun s => HahnSeries.coeff s (S.min' hS)) (hx p₀ p₀.2)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AddMonoidHom.finsetSum_apply,
    HahnSeries.coeff_sum, HahnSeries.coeff_zero] at key
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ p₀, if_pos hp₀] at key
  exact Finsupp.mem_support_iff.1 hm₀ key

end Pairing

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Ring K] [Algebra ℤ[T;T⁻¹] K]
  {γ : integralForm C ≃+* K} {b : K →+* K}

/-- An isomorphism of the integral form onto a ring takes the bar involution to every endomorphism
of the ring that inverts `T` and fixes the divided powers. -/
theorem apply_bar (hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x)
    (hb : ∀ (f : ℤ[T;T⁻¹]) (x), b (f • x) = invert f • b x)
    (hD : ∀ p, b (γ (dividedPower C p)) = γ (dividedPower C p)) (x : integralForm C) :
    γ ⟨bar C x, bar_mem_integralForm C _ (fun _ h => ratFuncBar_mem_laurentSubalgebra_int h) x.2⟩ =
      b (γ x) := by
  have hx : x ∈ Algebra.adjoin (laurentSubalgebra ℤ ℚ) (Set.range (dividedPower C)) :=
    adjoin_range_dividedPower C ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [hD]
    exact congrArg γ (Subtype.ext (bar_dividedPower_theta C p.1 p.2))
  | algebraMap r =>
    have hr : ratFuncBar (r : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
      ratFuncBar_mem_laurentSubalgebra_int r.2
    rw [Algebra.algebraMap_eq_smul_one, hγ, hb, map_one, map_one,
      ← laurentEquiv_symm_ratFuncBar r hr, ← map_one γ, ← hγ]
    refine congrArg γ (Subtype.ext ?_)
    change bar C ((r : RatFunc ℚ) • (1 : LusztigAlgebraB C)) = ratFuncBar (r : RatFunc ℚ) • 1
    rw [bar_smul, map_one]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, ← hx, ← hy, ← map_add]
    exact congrArg γ (Subtype.ext (map_add (bar C) (x : LusztigAlgebraB C) y))
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, ← hx, ← hy, ← map_mul]
    exact congrArg γ (Subtype.ext (map_mul (bar C) (x : LusztigAlgebraB C) y))

/-- The inverse of an isomorphism of the integral form onto a ring takes sums of elements `T^n p` to
sums of elements `q^n z`. -/
theorem symm_apply_mem_positiveSpan
    (hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) {P : Set K}
    {u : K} (hu : u ∈ AddSubmonoid.closure {v | ∃ n : ℤ, ∃ p ∈ P, v = (T n : ℤ[T;T⁻¹]) • p}) :
    (γ.symm u : LusztigAlgebraB C) ∈
      positiveSpan {z : LusztigAlgebraB C | ∃ p ∈ P, (γ.symm p : LusztigAlgebraB C) = z} := by
  induction hu using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨n, p, hp, rfl⟩ := hu
    refine AddSubmonoid.subset_closure ⟨n, _, ⟨p, hp, rfl⟩, ?_⟩
    have h : γ.symm ((T n : ℤ[T;T⁻¹]) • p) = laurentEquiv (T n) • γ.symm p := by
      rw [RingEquiv.symm_apply_eq, hγ, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    rw [h, ← coe_laurentEquiv_T]
    rfl
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb

open Classical in
/-- **Recognition of the canonical basis up to signs.** Let `γ` be an isomorphism of the integral
form onto a ring `K` over `ℤ[T, T⁻¹]` that takes Lusztig's form to a pairing `B`, and `b` an
endomorphism of `K` that inverts `T` and fixes the divided powers. If `P` spans `K`, is fixed by `b`
and almost orthonormal, then `γ` takes a canonical basis up to signs onto `P`. -/
theorem isCanonicalBasisUpToSign_image_symm
    (hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x)
    {B : K →+ K →+ LaurentSeries ℤ} (hB : ∀ x y : integralForm C,
      HahnSeries.mapRingHom (Int.castRingHom ℚ) (B (γ x) (γ y)) =
        algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C)))
    (hb : ∀ (f : ℤ[T;T⁻¹]) (x), b (f • x) = invert f • b x)
    (hD : ∀ p, b (γ (dividedPower C p)) = γ (dividedPower C p)) {P : Set K}
    (hspan : Submodule.span ℤ[T;T⁻¹] P = ⊤) (hfix : ∀ p ∈ P, b p = p)
    (horth : ∀ p ∈ P, ∀ p' ∈ P, (∀ N < 0, (B p p').coeff N = 0) ∧
      (B p p').coeff 0 = if p = p' then 1 else 0) :
    IsCanonicalBasisUpToSign C ((fun p => (γ.symm p : LusztigAlgebraB C)) '' P) := by
  have hort : IsAlmostOrthonormal C ((fun p => (γ.symm p : LusztigAlgebraB C)) '' P) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
    obtain ⟨hneg, hzero⟩ := horth p hp p' hp'
    have h := hB (γ.symm p) (γ.symm p')
    rw [γ.apply_symm_apply, γ.apply_symm_apply] at h
    refine ⟨PowerSeries.mk fun n => (B p p').coeff ((n : ℤ) + 1), ?_⟩
    rw [← h]
    ext N
    have hiff : (γ.symm p : LusztigAlgebraB C) = γ.symm p' ↔ p = p' := by
      rw [← Subtype.ext_iff, γ.symm.injective.eq_iff]
    change ((B p p').coeff N : ℚ) = _
    rw [HahnSeries.coeff_add, PowerSeries.coeff_coe, if_congr hiff rfl rfl]
    rcases lt_trichotomy N 0 with hN | rfl | hN
    · rw [hneg N hN, if_pos hN, Int.cast_zero, add_zero]
      split_ifs
      · rw [HahnSeries.coeff_one, if_neg hN.ne]
      · rw [HahnSeries.coeff_zero]
    · rw [if_neg (lt_irrefl 0), Int.natAbs_zero, PowerSeries.coeff_zero_X_mul, add_zero, hzero]
      split_ifs
      · rw [HahnSeries.coeff_one, if_pos rfl, Int.cast_one]
      · rw [HahnSeries.coeff_zero, Int.cast_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
      rw [if_neg (show ¬ ((n : ℤ) + 1 < 0) by omega), show ((n : ℤ) + 1).natAbs = n + 1 by omega,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
      split_ifs
      · rw [HahnSeries.coeff_one, if_neg (by omega), zero_add]
      · rw [HahnSeries.coeff_zero, zero_add]
  refine ⟨hort.linearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ), ?_, ?_, hort⟩
  · refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
    · rintro _ ⟨p, -, rfl⟩
      exact (γ.symm p).2
    · suffices H : ∀ u ∈ Submodule.span ℤ[T;T⁻¹] P,
          (γ.symm u : LusztigAlgebraB C) ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
            ((fun p => (γ.symm p : LusztigAlgebraB C)) '' P) by
        simpa using H (γ ⟨z, hz⟩) (hspan ▸ trivial)
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add a b _ _ ha hb =>
        rw [map_add]
        exact add_mem ha hb
      | smul f a _ ha =>
        have h : γ.symm (f • a) = laurentEquiv f • γ.symm a := by
          rw [RingEquiv.symm_apply_eq, hγ, RingEquiv.symm_apply_apply,
            RingEquiv.apply_symm_apply]
        rw [h]
        exact Submodule.smul_mem _ (laurentEquiv f) ha
  · rintro _ ⟨p, hp, rfl⟩
    have h := apply_bar hγ hb hD (γ.symm p)
    rw [γ.apply_symm_apply, hfix p hp, ← RingEquiv.eq_symm_apply] at h
    exact congrArg Subtype.val h

open Classical in
/-- **A ring with a basis like Lusztig's is the integral form.** Let a ring `K` over `ℤ[T, T⁻¹]`
have a pairing `B`, an endomorphism `b` inverting `T`, and generators `D (i, n)` fixed by `b` with
`[n]! D (i, n) = D (i, 1)^n`, and let Lusztig's form be the pairing of words in the `D (i, 1)`. If
`P` spans `K`, is fixed by `b` and almost orthonormal, then `K` is the integral form of `f` and `P`
a canonical basis up to signs. -/
theorem exists_ringEquiv_isCanonicalBasisUpToSign {B : K →+ K →+ LaurentSeries ℤ} {D : I × ℕ → K}
    {P : Set K}
    (hl : ∀ (n : ℤ) (x y : K), B ((T n : ℤ[T;T⁻¹]) • x) y = HahnSeries.single n 1 * B x y)
    (hr : ∀ (n : ℤ) (x y : K), B x ((T n : ℤ[T;T⁻¹]) • y) = HahnSeries.single n 1 * B x y)
    (hb : ∀ (f : ℤ[T;T⁻¹]) (x : K), b (f • x) = invert f • b x)
    (hfac : ∀ i n, (qFactorial ((isUnit_T 1).unit ^ C.d i) n : ℤ[T;T⁻¹]) • D (i, n) = D (i, 1) ^ n)
    (hgen : Algebra.adjoin ℤ[T;T⁻¹] (Set.range D) = ⊤)
    (hform : ∀ u v : List I, HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (B (u.map fun i => D (i, 1)).prod (v.map fun i => D (i, 1)).prod) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)))
    (hD : ∀ p, b (D p) = D p) (hfix : ∀ p ∈ P, b p = p) (hspan : Submodule.span ℤ[T;T⁻¹] P = ⊤)
    (horth : ∀ p ∈ P, ∀ p' ∈ P, (∀ N < 0, (B p p').coeff N = 0) ∧
      (B p p').coeff 0 = if p = p' then 1 else 0) :
    ∃ γ : integralForm C ≃+* K,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = D p) ∧
      IsCanonicalBasisUpToSign C ((fun p => (γ.symm p : LusztigAlgebraB C)) '' P) := by
  let _ : Algebra (laurentSubalgebra ℤ ℚ) K :=
    Algebra.compHom K (laurentEquiv.symm : laurentSubalgebra ℤ ℚ →+* ℤ[T;T⁻¹])
  let Ψ : K →+ K →+ LaurentSeries ℚ :=
    (AddMonoidHom.compHom (HahnSeries.mapRingHom (Int.castRingHom ℚ)).toAddMonoidHom).comp B
  have hexp : ∀ s : laurentSubalgebra ℤ ℚ,
      K0.expansion (laurentEquiv.symm s) = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) s := fun s =>
    congrArg (fun s : laurentSubalgebra ℤ ℚ => algebraMap (RatFunc ℚ) (LaurentSeries ℚ) s)
      (laurentEquiv.apply_symm_apply s)
  obtain ⟨γ, h1, h2⟩ := exists_algEquiv_of_pairing (C := C) (ι := algebraMap _ _) (Ψ := Ψ) (D := D)
    (fun s x y => hexp s ▸ mapRingHom_apply_smul (ψ := B.flip y) (fun n x => hl n x y) _ x)
    (fun s x y => hexp s ▸ mapRingHom_apply_smul (ψ := B x) (fun n y => hr n x y) _ y)
    (fun i n => ⟨laurentEquiv (qFactorial ((isUnit_T 1).unit ^ C.d i) n),
      coe_laurentEquiv_qFactorial _ _, by
        rw [← hfac]
        exact congrArg (· • D (i, n)) (laurentEquiv.symm_apply_apply _)⟩)
    hform
    (fun x hx => eq_zero_of_pairing_eq_zero hl hspan horth fun p hp => by
      ext N
      exact Int.cast_eq_zero.1 (congrArg (fun s => HahnSeries.coeff s N) (hx p)))
    (eq_top_iff.2 fun y _ => by
      have hy : y ∈ Algebra.adjoin ℤ[T;T⁻¹] (Set.range D) := hgen ▸ trivial
      induction hy using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin hy
      | algebraMap r =>
        have h := Subalgebra.algebraMap_mem
          (Algebra.adjoin (laurentSubalgebra ℤ ℚ) (Set.range D)) (laurentEquiv r)
        rwa [show algebraMap (laurentSubalgebra ℤ ℚ) K (laurentEquiv r) =
          algebraMap ℤ[T;T⁻¹] K r from
            congrArg (algebraMap ℤ[T;T⁻¹] K) (laurentEquiv.symm_apply_apply r)] at h
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial))
  have hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x :=
    fun s x => map_smul γ s x
  exact ⟨γ, hγ, h1, isCanonicalBasisUpToSign_image_symm (γ := γ.toRingEquiv) hγ h2 hb
    (fun p => by
      change b (γ _) = γ _
      rw [h1, hD]) hspan hfix horth⟩

/-- **Recognition of the canonical basis by positivity.** If an isomorphism of the integral form
onto a ring `K` over `ℤ[T, T⁻¹]` takes a canonical basis up to signs onto `P`, and `1` and all
products of divided powers with elements of `P` are sums of elements `T^n p`, then it takes the
canonical basis onto `P`. -/
theorem mem_canonicalBasis_iff
    (hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) {P : Set K}
    (hS : IsCanonicalBasisUpToSign C ((fun p => (γ.symm p : LusztigAlgebraB C)) '' P))
    (hone : 1 ∈ AddSubmonoid.closure {v | ∃ n : ℤ, ∃ p ∈ P, v = (T n : ℤ[T;T⁻¹]) • p})
    (hmul : ∀ i n, ∀ p ∈ P, γ (dividedPower C (i, n)) * p ∈
      AddSubmonoid.closure {v | ∃ n : ℤ, ∃ p ∈ P, v = (T n : ℤ[T;T⁻¹]) • p})
    (x : integralForm C) : (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔ γ x ∈ P := by
  have h1 := symm_apply_mem_positiveSpan hγ hone
  rw [map_one] at h1
  rw [hS.canonicalBasis_eq_of_positive h1 fun i n z hz => ?_]
  · exact ⟨fun ⟨p, hp, h⟩ => (γ.symm_apply_eq.1 (Subtype.ext h)) ▸ hp,
      fun h => ⟨γ x, h, congrArg Subtype.val (γ.symm_apply_apply x)⟩⟩
  · obtain ⟨p, hp, rfl⟩ := hz
    have h := symm_apply_mem_positiveSpan hγ (hmul i n p hp)
    rwa [map_mul, γ.symm_apply_apply] at h

open Classical in
/-- **A ring with a positive basis like Lusztig's has the canonical basis**, for a ring `K` with the
data of `exists_ringEquiv_isCanonicalBasisUpToSign`: if `1` and all `D (i, n) p` are sums of
elements `T^m p'`, then `K` is the integral form of `f` and `P` its canonical basis. -/
theorem exists_ringEquiv_canonicalBasis {B : K →+ K →+ LaurentSeries ℤ} {D : I × ℕ → K} {P : Set K}
    (hl : ∀ (n : ℤ) (x y : K), B ((T n : ℤ[T;T⁻¹]) • x) y = HahnSeries.single n 1 * B x y)
    (hr : ∀ (n : ℤ) (x y : K), B x ((T n : ℤ[T;T⁻¹]) • y) = HahnSeries.single n 1 * B x y)
    (hb : ∀ (f : ℤ[T;T⁻¹]) (x : K), b (f • x) = invert f • b x)
    (hfac : ∀ i n, (qFactorial ((isUnit_T 1).unit ^ C.d i) n : ℤ[T;T⁻¹]) • D (i, n) = D (i, 1) ^ n)
    (hgen : Algebra.adjoin ℤ[T;T⁻¹] (Set.range D) = ⊤)
    (hform : ∀ u v : List I, HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (B (u.map fun i => D (i, 1)).prod (v.map fun i => D (i, 1)).prod) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)))
    (hD : ∀ p, b (D p) = D p) (hfix : ∀ p ∈ P, b p = p) (hspan : Submodule.span ℤ[T;T⁻¹] P = ⊤)
    (horth : ∀ p ∈ P, ∀ p' ∈ P, (∀ N < 0, (B p p').coeff N = 0) ∧
      (B p p').coeff 0 = if p = p' then 1 else 0)
    (hone : 1 ∈ AddSubmonoid.closure {v | ∃ n : ℤ, ∃ p ∈ P, v = (T n : ℤ[T;T⁻¹]) • p})
    (hmul : ∀ q, ∀ p ∈ P, D q * p ∈
      AddSubmonoid.closure {v | ∃ n : ℤ, ∃ p ∈ P, v = (T n : ℤ[T;T⁻¹]) • p}) :
    ∃ γ : integralForm C ≃+* K,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = D p) ∧
      ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔ γ x ∈ P := by
  obtain ⟨γ, hγ, h1, hS⟩ :=
    exists_ringEquiv_isCanonicalBasisUpToSign hl hr hb hfac hgen hform hD hfix hspan horth
  exact ⟨γ, hγ, h1, mem_canonicalBasis_iff hγ hS hone fun i n p hp => h1 (i, n) ▸ hmul _ p hp⟩

end FurtherTheorems.CanonicalBasis
