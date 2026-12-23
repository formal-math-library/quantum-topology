/-
The infinity homology of a graded complex from its folding modulo the variable.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# The infinity homology from the folded complex

Counts on finitely many generators that lower the degree by one make each degree of `CF^∞` a copy
of the generators of one parity, by `[x, i] ↦ x`, and the differential becomes the *folded* one,
with the coefficient `∑ₙ c x y n` from `x` to `y`.  So `HF^∞` is one copy of the Laurent
polynomials as soon as the folded complex, which is finite, has homology generated freely by one
class.

## Main results

* `FloerAnalysis.GradedTower.mapDomain_fst_levelDifferential`: folding is a chain map.
* `FloerAnalysis.GradedTower.eq_zero_of_smul_lift`: a free class from a folded one.
* `FloerAnalysis.GradedTower.nonempty_infinity_equiv_laurent`: the tower from the folded complex.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

variable {R : Type*} [CommRing R] {G : Type*} [Finite G]

/-- The differential of the folded complex: `x ↦ ∑ (∑ₙ c x y n) • y`. -/
def foldedDifferential (c : G → G → ℤ → R) : Module.End R (G →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (∑ᶠ n, c x y n)

/-- A coordinate of the folded differential. -/
theorem foldedDifferential_single_apply (c : G → G → ℤ → R) (x y : G) (r : R) :
    foldedDifferential c (Finsupp.single x r) y = r * ∑ᶠ n, c x y n := by
  classical
  have := Fintype.ofFinite G
  simp [foldedDifferential, finsum_eq_sum_of_fintype, Finsupp.single_apply]

variable {c : G → G → ℤ → R} {M : G → ℤ}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {L : Set ℤ}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

omit [Finite G] in
/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- The combination of degree `k` above one of generators of the parity of `k`. -/
def liftDegree (M : G → ℤ) (k : ℤ) : (G →₀ R) →ₗ[R] (G × Flavour.infinity.levels →₀ R) :=
  Finsupp.lmapDomain R R fun x => (x, ⟨(k - M x) / 2, trivial⟩)

variable (H : IsGradedBy c M)
include H

/-- **Folding is a chain map.** -/
theorem mapDomain_fst_levelDifferential (v : G × Flavour.infinity.levels →₀ R) :
    (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) ((levelDifferential c
        Flavour.infinity.levels) v) = foldedDifferential c ((Finsupp.lmapDomain R R (Prod.fst : G ×
            Flavour.infinity.levels → G)) v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    ext y
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      foldedDifferential_single_apply]
    have hfin : ∀ x y, ∀ i ∈ Flavour.infinity.levels,
        {k | k ∈ Flavour.infinity.levels ∧ c x y (i - k) ≠ 0}.Finite :=
      fun x y i _ => finite_of_finite H.finite _ x y i
    set w := (levelDifferential c Flavour.infinity.levels) (Finsupp.single (x, i) r) with hw
    -- the one multiplicity between `x` and `y`
    let n₀ : ℤ := (1 - M x + M y) / 2
    have hn : ∀ n, n ≠ n₀ → c x y n = 0 := fun n hne => by
      by_contra h
      have := H.degree_eq x y n h
      simp only [n₀] at hne
      omega
    rw [finsum_eq_single _ n₀ hn]
    let j₀ : Flavour.infinity.levels := ⟨(i : ℤ) - n₀, trivial⟩
    have hwy : ∀ j, w (y, j) = r * c x y ((i : ℤ) - j) := fun j =>
      levelDifferential_single_apply hfin x i r y j
    rw [← sub_sub_cancel (i : ℤ) n₀, ← hwy j₀, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum, Finset.sum_eq_single (y, j₀)]
    · exact Finsupp.single_eq_same
    · rintro ⟨y', j⟩ hj hne
      rw [Finsupp.single_apply]
      split_ifs with h
      · obtain rfl : y' = y := h
        refine (hwy j).trans (mul_eq_zero_of_right r (hn _ fun e => hne (Prod.ext rfl ?_)))
        exact Subtype.ext (show (j : ℤ) = i - n₀ by omega)
      · rfl
    · intro h
      rw [Finsupp.notMem_support_iff.1 h]
      simp

omit H [Finite G] in
/-- Lifting to a degree is a section of folding. -/
theorem fold_lift (k : ℤ) (v : G →₀ R) : (Finsupp.lmapDomain R R (Prod.fst : G ×
    Flavour.infinity.levels → G)) ((liftDegree M k) v) = v := by
  simp only [liftDegree, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

omit H [Finite G] in
/-- On one degree lifting undoes folding. -/
theorem lift_fold {k : ℤ} {z : G × Flavour.infinity.levels →₀ R}
    (hz : z ∈ Finsupp.supported R R {b | levelDegree M b = k}) : (liftDegree M
        k) ((Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) z) = z := by
  simp only [liftDegree, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  conv_rhs => rw [← Finsupp.mapDomain_id (v := z)]
  refine Finsupp.mapDomain_congr fun p hp => ?_
  have : levelDegree M p = k := hz hp
  simp only [levelDegree] at this
  exact Prod.ext rfl (Subtype.ext (show (k - M p.1) / 2 = p.2 by omega))

omit H [Finite G] in
/-- A combination of generators of the parity of `k` lifts to degree `k`. -/
theorem lift_mem {k : ℤ} {v : G →₀ R} (hv : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x}) :
    (liftDegree M k) v ∈ Finsupp.supported R R {b | levelDegree M b = k} := by
  classical
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by simpa [liftDegree] using hp))
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k - M x := hv hx
  simp only [Set.mem_ofPred_eq, levelDegree]
  omega

omit H [Finite G] in
/-- Folding takes degree `k` to the parity of `k`. -/
theorem fold_mem {k : ℤ} {z : G × Flavour.infinity.levels →₀ R}
    (hz : z ∈ Finsupp.supported R R {b | levelDegree M b = k}) :
    (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels →
        G)) z ∈ Finsupp.supported R R {x | 2 ∣ k - M x} := by
  classical
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨p.2, by have : levelDegree M p = k := hz hp; simp only [levelDegree] at this; omega⟩

omit H [Finite G] in
/-- On one degree folding is injective. -/
theorem eq_of_fold_eq {k : ℤ} {z z' : G × Flavour.infinity.levels →₀ R}
    (hz : z ∈ Finsupp.supported R R {b | levelDegree M b = k})
    (hz' : z' ∈ Finsupp.supported R R {b | levelDegree M b = k}) (h : (Finsupp.lmapDomain R R
        (Prod.fst : G × Flavour.infinity.levels → G)) z = (Finsupp.lmapDomain R R (Prod.fst : G ×
            Flavour.infinity.levels → G)) z') :
    z = z' := by
  rw [← lift_fold hz, h, lift_fold hz']

omit H [Finite G] in
/-- Lifting turns `U` into lowering the degree by two. -/
theorem lowerLevel_lift (k : ℤ) (v : G →₀ R) :
    (lowerLevel R G Flavour.infinity.levels) ((liftDegree M k) v) = (liftDegree M (k - 2)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    simp only [liftDegree, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, lowerLevel,
      Finsupp.linearCombination_single]
    rw [dif_pos (show (k - M x) / 2 - 1 ∈ Flavour.infinity.levels from trivial),
      Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 2
    exact Subtype.ext (show (k - M x) / 2 - 1 = (k - 2 - M x) / 2 by omega)

/-- The differential lowers the degree of a combination of degree `k`. -/
theorem differential_mem {k : ℤ} {z : G × Flavour.infinity.levels →₀ R}
    (hz : z ∈ Finsupp.supported R R {b | levelDegree M b = k}) :
    (levelDifferential c Flavour.infinity.levels) z ∈ Finsupp.supported R R {b | levelDegree M b =
        k - 1} := by
  classical
  rw [← (Finsupp.filter_eq_self_iff (fun b => levelDegree M b = k) z).2
    fun b hb => hz (Finsupp.mem_support_iff.2 hb), (H.lowersByOne _).map_filter]
  exact filter_mem_supported _ _

/-- The folded differential changes the parity. -/
theorem folded_mem {k : ℤ} {v : G →₀ R} (hv : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x}) :
    foldedDifferential c v ∈ Finsupp.supported R R {x | 2 ∣ k - 1 - M x} := by
  rw [← fold_lift (M := M) k v, ← mapDomain_fst_levelDifferential H]
  exact fold_mem (differential_mem H (lift_mem hv))

open Classical in
/-- The folded differential of the part of one parity. -/
theorem folded_filter (k : ℤ) (v : G →₀ R) :
    foldedDifferential c (v.filter fun x => 2 ∣ k - M x) =
      (foldedDifferential c v).filter fun x => 2 ∣ k - 1 - M x := by
  have h₁ : foldedDifferential c (v.filter fun x => 2 ∣ k - M x) ∈
      Finsupp.supported R R {x | 2 ∣ k - 1 - M x} :=
    folded_mem H ((Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx)
  have h₂ : foldedDifferential c (v.filter fun x => ¬ 2 ∣ k - M x) ∈
      Finsupp.supported R R {x | 2 ∣ k + 1 - 1 - M x} :=
    folded_mem H ((Finsupp.mem_supported' R _).2 fun x hx =>
      Finsupp.filter_apply_neg _ _ fun h => hx (show (2 : ℤ) ∣ k + 1 - M x by omega))
  conv_rhs => rw [← Finsupp.filter_add_filter_not v fun x => 2 ∣ k - M x, map_add,
    Finsupp.filter_add]
  rw [(Finsupp.filter_eq_self_iff (fun x => 2 ∣ k - 1 - M x) _).2 fun x hx => h₁ (Finsupp.mem_support_iff.2 hx),
    (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => (Finsupp.mem_supported' R _).1 h₂ x
      (fun e : (2 : ℤ) ∣ k + 1 - 1 - M x => absurd e (by omega)), add_zero]

omit H [Finite G] in
/-- A combination of generators of the parity of `p` is one of the parity of `k` when these
agree. -/
theorem mem_of_parity {p k : ℤ} {v : G →₀ R} (hp : v ∈ Finsupp.supported R R {x | 2 ∣ p - M x})
    (hk : (2 : ℤ) ∣ k - p) : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x} := fun x hx => by
  have : (2 : ℤ) ∣ p - M x := hp hx
  simp only [Set.mem_ofPred_eq]
  omega

/-- The lift of a folded cycle is a cycle. -/
theorem differential_lift {k : ℤ} {v : G →₀ R}
    (hk : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x}) (hv : foldedDifferential c v = 0) :
    (levelDifferential c Flavour.infinity.levels) ((liftDegree M k) v) = 0 := by
  refine eq_of_fold_eq (differential_mem H (lift_mem hk)) (zero_mem _) ?_
  rw [mapDomain_fst_levelDifferential H, fold_lift, hv, map_zero]

/-- **The lift of a folded class that no scalar turns into a boundary is killed by no
polynomial.** -/
theorem eq_zero_of_smul_lift {p : ℤ} {v : G →₀ R}
    (hp : v ∈ Finsupp.supported R R {x | 2 ∣ p - M x}) (hv : foldedDifferential c v = 0)
    (hne : ∀ r : R, r • v ∈ LinearMap.range (foldedDifferential c) → r = 0) {P : R[X]}
    (h0 : P • cycleClass (H.commute Flavour.infinity) ((liftDegree M p) v)
      (differential_lift H hp hv) = 0) : P = 0 := by
  classical
  have hC := H.commute (R := R) Flavour.infinity
  let e : ℕ → polynomialHomology (lowerLevel R G Flavour.infinity.levels) (levelDifferential c
      Flavour.infinity.levels) := fun i =>
    cycleClass hC ((liftDegree M (p - 2 * i)) v)
      (differential_lift H (mem_of_parity hp ⟨-i, by ring⟩) hv)
  have hpow : ∀ i : ℕ, (X : R[X]) ^ i • cycleClass hC ((liftDegree M p) v)
      (differential_lift H hp hv) = e i := by
    intro i
    induction i with
    | zero => simp [e]
    | succ i ih =>
      rw [pow_succ', mul_smul, ih]
      simp only [e]
      rw [X_smul_cycleClass hC]
      exact cycleClass_eq hC ⟨0, by
        rw [map_zero, lowerLevel_lift,
          show p - 2 * (i : ℤ) - 2 = p - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring, sub_self]⟩
  ext j
  rw [coeff_zero]
  by_contra hj
  have hsum : ∑ k ∈ P.support.image (fun i : ℕ => p - 2 * (i : ℤ)),
      (C (P.coeff ((p - k) / 2).toNat) • e ((p - k) / 2).toNat) = 0 := by
    rw [Finset.sum_image fun a _ b _ h => by omega, ← h0]
    conv_rhs => rw [P.as_sum_support, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (p - (p - 2 * (i : ℤ))) / 2 = i by omega, Int.toNat_natCast,
      ← C_mul_X_pow_eq_monomial, mul_smul, hpow]
  have := eq_zero_of_sum_eq_zero hC (H.lowersByOne _)
    (fun k hk => C_smul_mem_piece hC _ (cycleClass_mem_piece hC (by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      rw [show (p - (p - 2 * (i : ℤ))) / 2 = i by omega, Int.toNat_natCast]
      exact lift_mem (mem_of_parity hp ⟨-i, by ring⟩)))) hsum (k := p - 2 * j)
    (Finset.mem_image.2 ⟨j, mem_support_iff.2 hj, rfl⟩)
  rw [show (p - (p - 2 * (j : ℤ))) / 2 = j by omega, Int.toNat_natCast, C_smul_cycleClass hC,
    cycleClass_eq_zero hC] at this
  obtain ⟨u, hu⟩ := this
  refine hj (hne _ ⟨(Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) u, ?_⟩)
  rw [← mapDomain_fst_levelDifferential H, hu, map_smul, fold_lift]

/-- **`HF^∞` is one tower when the folded complex has one class**: a cycle `v` of parity `p` that
no non-zero scalar turns into a boundary, such that every folded cycle is a multiple of it up to a
boundary. -/
theorem nonempty_infinity_equiv_laurent {p : ℤ} {v : G →₀ R}
    (hp : v ∈ Finsupp.supported R R {x | 2 ∣ p - M x}) (hv : foldedDifferential c v = 0)
    (hne : ∀ r : R, r • v ∈ LinearMap.range (foldedDifferential c) → r = 0)
    (hgen : ∀ w, foldedDifferential c w = 0 →
      ∃ r : R, w - r • v ∈ LinearMap.range (foldedDifferential c)) :
    Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[R[X]] R[T;T⁻¹]) := by
  classical
  have hC := H.commute (R := R) Flavour.infinity
  have hcyc : ∀ k, (2 : ℤ) ∣ k - p → (levelDifferential c Flavour.infinity.levels) ((liftDegree M
      k) v) = 0 := fun k hk =>
    differential_lift H (mem_of_parity hp hk) hv
  have hdeg : ∀ k, (2 : ℤ) ∣ k - p →
      (liftDegree M k) v ∈ Finsupp.supported R R {b | levelDegree M b = k} := fun k hk =>
    lift_mem (mem_of_parity hp hk)
  let e : ℤ → polynomialHomology (lowerLevel R G Flavour.infinity.levels) (levelDifferential c
      Flavour.infinity.levels) := fun j =>
    cycleClass hC ((liftDegree M (p - 2 * j)) v) (hcyc _ ⟨-j, by ring⟩)
  have heX : ∀ j, (X : R[X]) • e j = e (j + 1) := fun j => by
    simp only [e]
    rw [X_smul_cycleClass hC]
    exact cycleClass_eq hC ⟨0, by
      rw [map_zero, lowerLevel_lift, show p - 2 * j - 2 = p - 2 * (j + 1) by ring, sub_self]⟩
  have heXn : ∀ (n : ℕ) j, (X : R[X]) ^ n • e j = e (j + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro j; rw [pow_succ', mul_smul, ih, heX]; push_cast; ring_nf
  have hbij := X_smul_bijective_infinity H.finite H.eq_zero_of_neg
  have hbijn : ∀ n : ℕ, Function.Bijective fun z : levelHomology c Flavour.infinity.levels =>
      (X : R[X]) ^ n • z := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
    | succ n ih =>
      simp only [pow_succ, mul_smul]
      exact ih.comp hbij
  let ψ : R[X] →ₗ[R[X]] levelHomology c Flavour.infinity.levels :=
    LinearMap.toSpanSingleton R[X] _ (e 0)
  have hunits : ∀ s : Submonoid.powers (X : R[X]), IsUnit (algebraMap R[X]
      (Module.End R[X] (levelHomology c Flavour.infinity.levels)) s) := by
    rintro ⟨_, n, rfl⟩
    exact (Module.End.isUnit_iff _).2 (hbijn n)
  let φ : R[T;T⁻¹] →ₗ[R[X]] levelHomology c Flavour.infinity.levels :=
    IsLocalizedModule.lift (Submonoid.powers (X : R[X])) (Algebra.linearMap R[X] R[T;T⁻¹]) ψ hunits
  have hφ : ∀ P : R[X], φ (toLaurent P) = P • e 0 := fun P =>
    IsLocalizedModule.lift_apply (Submonoid.powers (X : R[X])) (Algebra.linearMap R[X] R[T;T⁻¹])
      ψ hunits P
  have hsmulT : ∀ (f : R[T;T⁻¹]) (n : ℕ), (X : R[X]) ^ n • f = f * LaurentPolynomial.T n :=
    fun f n => by
      rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_X_pow, mul_comm]
  refine ⟨(LinearEquiv.ofBijective φ ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow f
    have h0 : P • e 0 = 0 :=
      (hφ P).symm.trans (by rw [hP, ← hsmulT, map_smul, hf, smul_zero]; rfl)
    suffices P = 0 by
      rw [this, map_zero] at hP
      exact ((LaurentPolynomial.isUnit_T n).mul_left_eq_zero).1 hP.symm
    exact eq_zero_of_smul_lift H (mem_of_parity hp ⟨0, by ring⟩) hv hne h0
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    intro x _
    obtain ⟨s, y, hy, rfl⟩ := exists_sum_homogeneous hC (H.lowersByOne _) x
    refine sum_mem fun k _ => ?_
    obtain ⟨z, hz, hzs, hzy⟩ := exists_of_mem_piece hC (hy k)
    rw [← hzy]
    obtain ⟨r, u, hu⟩ := hgen ((Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels →
        G)) z) (by rw [← mapDomain_fst_levelDifferential H, hz, map_zero])
    -- the part of `u` of the parity of `k + 1`
    have hu' := congrArg (fun w : G →₀ R => w.filter fun x => (2 : ℤ) ∣ k - M x) hu
    simp only [Finsupp.filter_sub, Finsupp.filter_smul] at hu'
    rw [(Finsupp.filter_eq_self_iff (fun x => (2 : ℤ) ∣ k - M x) ((Finsupp.lmapDomain R R (Prod.fst
        : G × Flavour.infinity.levels → G)) z)).2 fun x hx => fold_mem hzs
      (Finsupp.mem_support_iff.2 hx)] at hu'
    rw [show (foldedDifferential c u).filter (fun x => (2 : ℤ) ∣ k - M x) =
      foldedDifferential c (u.filter fun x => (2 : ℤ) ∣ k + 1 - M x) by
        rw [folded_filter H, add_sub_cancel_right]] at hu'
    have hlift : (levelDifferential c Flavour.infinity.levels) ((liftDegree M (k + 1)) (u.filter
        fun x => (2 : ℤ) ∣ k + 1 - M x)) ∈
        Finsupp.supported R R {b | levelDegree M b = k} := by
      have := differential_mem H (lift_mem (M := M) (k := k + 1)
        ((Finsupp.mem_supported' R (u.filter fun x => (2 : ℤ) ∣ k + 1 - M x)).2
          fun x hx => Finsupp.filter_apply_neg _ _ hx))
      rwa [add_sub_cancel_right] at this
    by_cases hk : (2 : ℤ) ∣ k - p
    · rw [(Finsupp.filter_eq_self_iff _ v).2 fun x hx => by
        have : (2 : ℤ) ∣ p - M x := hp (Finsupp.mem_support_iff.2 hx)
        omega] at hu'
      have hj : p - 2 * ((p - k) / 2) = k := by omega
      have he : cycleClass hC z hz = C r • e ((p - k) / 2) := by
        rw [C_smul_cycleClass hC]
        refine cycleClass_eq hC ⟨(liftDegree M (k + 1)) (u.filter fun x => (2 : ℤ) ∣ k + 1 - M x), ?_⟩
        rw [hj]
        refine eq_of_fold_eq hlift (sub_mem hzs (Submodule.smul_mem _ r (hdeg k hk))) ?_
        rw [mapDomain_fst_levelDifferential H, fold_lift, hu', map_sub, map_smul, fold_lift]
      rw [he]
      refine Submodule.smul_mem _ _ ?_
      rcases Int.eq_nat_or_neg ((p - k) / 2) with ⟨n, hn | hn⟩
      · exact ⟨toLaurent (X ^ n), by rw [hφ, heXn, zero_add, hn]⟩
      · refine ⟨LaurentPolynomial.T (-n), (hbijn n).1 ?_⟩
        change (X : R[X]) ^ n • φ (LaurentPolynomial.T (-n)) = (X : R[X]) ^ n • e ((p - k) / 2)
        rw [heXn, hn, neg_add_cancel, ← map_smul, hsmulT, ← LaurentPolynomial.T_add,
          neg_add_cancel, LaurentPolynomial.T_zero, ← map_one toLaurent, hφ, one_smul]
    · rw [(Finsupp.filter_eq_zero_iff _ v).2 fun x hx => by
        by_contra h
        have : (2 : ℤ) ∣ p - M x := hp (Finsupp.mem_support_iff.2 h)
        omega, smul_zero, sub_zero] at hu'
      rw [(cycleClass_eq_zero hC).2 ⟨(liftDegree M (k + 1)) (u.filter fun x => (2 : ℤ) ∣ k + 1 - M x),
        eq_of_fold_eq hlift hzs (by rw [mapDomain_fst_levelDifferential H, fold_lift, hu'])⟩]
      exact zero_mem _

end FloerAnalysis.GradedTower

end
