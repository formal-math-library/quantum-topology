import Canon.Lemmas.Links.Proofs.QHolonomic.HilbertPolynomial
import Canon.Lemmas.Links.Proofs.QHolonomic.Holonomic
import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.RingTheory.WeylAlgebra.Quantum.Widening.Agreement
import Mathlib.Analysis.Polynomial.Basic

/-!
# q-holonomic functions by the degree of the Hilbert polynomial and by the growth of dimensions

For a function of `r` natural numbers, let `d m` be the dimension of the operators of degree at most
`m` in the q-Weyl algebra modulo the recursion ideal of the function. The predicate `IsQHolonomic`
says that `d` agrees for large arguments with a polynomial of degree at most `r`, and
`Canon.IsQHolonomic` says that `d m` is at most a multiple of `(m + 1) ^ r`. The first is defined
for functions with values in a vector space and the second for functions with values in a module
over `ℤ[q^±1]`. This file proves that `d` always agrees with a polynomial for large arguments and
that the two predicates agree: for functions with values in a vector space over the field of
fractions of `ℤ[q^±1]`, and for functions with values in a submodule of such a vector space.

## Main results

* `Published.Links.QWeyl.isQHolonomic_iff_growth`: `IsQHolonomic` in terms of the growth of `d`.
* `Published.Links.QWeyl.isQHolonomic_comp_iff`, `Published.Links.QWeyl.isQHolonomic_self_iff`:
  the two predicates agree.
-/

noncomputable section

namespace Published.Links.QWeyl

open Filter Polynomial

section Growth

/-- For a function with values in the natural numbers that agrees with a polynomial for large
arguments, the degree of the polynomial is at most `r` if and only if the function is bounded by a
multiple of the `r`-th power. -/
theorem degree_le_iff {h : ℕ → ℕ} {P : ℚ[X]} (hP : ∀ᶠ m : ℕ in atTop, (h m : ℚ) = P.eval (m : ℚ))
    (r : ℕ) : P.degree ≤ r ↔ ∃ C : ℕ, ∀ m, h m ≤ C * (m + 1) ^ r := by
  constructor
  · intro hr
    obtain ⟨N, hN⟩ := eventually_atTop.1 hP
    refine ⟨⌈∑ i ∈ Finset.range (r + 1), |P.coeff i|⌉₊ + ∑ k ∈ Finset.range N, h k, fun m => ?_⟩
    rw [add_mul]
    rcases lt_or_ge m N with hm | hm
    · refine le_add_left ((Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hm)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    · refine le_add_right ?_
      have h1 : (h m : ℚ) ≤ (∑ i ∈ Finset.range (r + 1), |P.coeff i|) * ((m : ℚ) + 1) ^ r := by
        rw [hN m hm, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hr)),
          Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        exact (pow_le_pow_left₀ (by positivity) (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℚ) m]) hi)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      exact_mod_cast h2
  · rintro ⟨C, hC⟩
    by_contra! hr
    have hQ : ((X + 1 : ℚ[X]) ^ r).degree = r := by
      rw [degree_pow, ← C_1, degree_X_add_C, nsmul_one]
    have h1 := (abs_div_tendsto_atTop_atTop_of_degree_gt P ((X + 1) ^ r) (hQ ▸ hr)
      (fun h => by simp [h] at hQ)).comp tendsto_natCast_atTop_atTop
    obtain ⟨m, hm1, hm2⟩ := ((h1.eventually_gt_atTop (C : ℚ)).and hP).exists
    simp only [Function.comp_apply, eval_pow, eval_add, eval_X, eval_one, ← hm2] at hm1
    rw [abs_of_nonneg (by positivity), lt_div_iff₀ (by positivity)] at hm1
    exact absurd (hC m) (not_le.2 (by exact_mod_cast hm1))

/-- The infimum of the degrees of the polynomials that agree with a function for large arguments is
the degree of any such polynomial. -/
theorem iInf_degree_eq {h : ℕ → ℕ} {P : ℚ[X]} (hP : ∀ᶠ m : ℕ in atTop, (h m : ℚ) = P.eval (m : ℚ)) :
    ⨅ (Q : ℚ[X]) (_ : ∀ᶠ m : ℕ in atTop, (h m : ℚ) = Q.eval (m : ℚ)),
      Q.degree.map ((↑) : ℕ → ℕ∞) = P.degree.map ((↑) : ℕ → ℕ∞) := by
  refine le_antisymm (iInf₂_le P hP) (le_iInf₂ fun Q hQ => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
  have h1 : P = Q := eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((N + k : ℕ) : ℚ)) (fun a b h => by simpa using h) fun k =>
      (hN (N + k) (by omega)).1.symm.trans (hN (N + k) (by omega)).2)
  rw [h1]

end Growth

section Localization

/-- An injective linear map from a module over a domain to a vector space over its field of
fractions keeps the rank of the span of every set. -/
theorem finrank_span_image {R K V W : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module K W] [Module R W]
    [IsScalarTower R K W] (j : V →ₗ[R] W) (hj : Function.Injective j) (X : Set V) :
    Module.finrank K (Submodule.span K (j '' X)) = Module.finrank R (Submodule.span R X) := by
  have hmem (x : Submodule.span R X) : j x ∈ Submodule.span K (j '' X) := by
    have h := Submodule.mem_map_of_mem (f := j) x.2
    rw [Submodule.map_span] at h
    exact Submodule.span_le_restrictScalars R K _ h
  let g : Submodule.span R X →ₗ[R] Submodule.span K (j '' X) :=
    { toFun := fun x => ⟨j x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add j (x : V) y)
      map_smul' := fun a x => Subtype.ext (map_smul j a (x : V)) }
  have hg : Function.Injective g := fun x y h => Subtype.ext (hj (congrArg Subtype.val h))
  have htors : Module.rank R (Submodule.span K (j '' X) ⧸ LinearMap.range g) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    suffices h : ∃ a : R, a ≠ 0 ∧ ∃ y ∈ Submodule.span R X, a • x = j y by
      obtain ⟨a, ha, y, hy, h⟩ := h
      refine ⟨a, ha, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨y, hy⟩, Subtype.ext h.symm⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨1, one_ne_zero, y, Submodule.subset_span hy, one_smul _ _⟩
    | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨a, ha, y, hy, h⟩ := hx
      obtain ⟨a', ha', y', hy', h'⟩ := hx'
      refine ⟨a * a', mul_ne_zero ha ha', a' • y + a • y',
        add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy'), ?_⟩
      rw [smul_add, mul_smul, mul_smul, smul_comm a a' x, h, h', map_add, map_smul, map_smul]
    | smul k x _ hx =>
      obtain ⟨a, ha, y, hy, h⟩ := hx
      obtain ⟨⟨b, c⟩, hk⟩ := IsLocalization.surj (nonZeroDivisors R) k
      refine ⟨c * a, mul_ne_zero (nonZeroDivisors.ne_zero c.2) ha, b • y,
        Submodule.smul_mem _ _ hy, ?_⟩
      rw [map_smul, ← h, ← algebraMap_smul K (c * a : R), ← algebraMap_smul K b,
        ← algebraMap_smul K a, smul_smul, smul_smul, ← hk, map_mul]
      congr 1
      ring
  have h1 := rank_quotient_add_rank_of_isDomain (LinearMap.range g)
  rw [htors, zero_add] at h1
  rw [IsFractionRing.finrank_right_eq R K, Module.finrank, ← h1]
  exact LinearMap.finrank_range_of_inj hg

end Localization

section Field

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*} [DecidableEq ι]

/-- The two presentations of the q-Weyl algebra act on functions in the same way. -/
theorem toEnd_presentationEquiv {M : Type*} [AddCommGroup M] [Module R M]
    (P : _root_.QWeylAlgebra R q ι) :
    _root_.QHolonomic.QWeylAlgebra.toEnd M (q : R) (presentationEquiv q ι P) =
      _root_.QWeylAlgebra.actNat M P := by
  have h : (_root_.QHolonomic.QWeylAlgebra.toEnd M (q : R)).comp
      (presentationEquiv q ι : _root_.QWeylAlgebra R q ι →ₐ[R] _) =
        _root_.QWeylAlgebra.actNat M := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · ext f n
      change _root_.QHolonomic.QWeylAlgebra.toEnd M (q : R)
        (presentationEquiv q ι (_root_.QWeylAlgebra.Q i)) f n =
          _root_.QWeylAlgebra.actNat M (_root_.QWeylAlgebra.Q i) f n
      rw [presentationEquiv_Q, _root_.QHolonomic.QWeylAlgebra.toEnd_Q_apply]
      simp [_root_.QWeylAlgebra.actNat, _root_.QWeylAlgebra.actOn, _root_.QWeylAlgebra.Q,
        _root_.QWeylAlgebra.ops]
    · ext f n
      change _root_.QHolonomic.QWeylAlgebra.toEnd M (q : R)
        (presentationEquiv q ι (_root_.QWeylAlgebra.E i)) f n =
          _root_.QWeylAlgebra.actNat M (_root_.QWeylAlgebra.E i) f n
      rw [presentationEquiv_E, _root_.QHolonomic.QWeylAlgebra.toEnd_E_apply]
      simp [_root_.QWeylAlgebra.actNat, _root_.QWeylAlgebra.actOn, _root_.QWeylAlgebra.E,
        _root_.QWeylAlgebra.ops]
  exact AlgHom.congr_fun h P

variable {K : Type*} [Field K] (q : Kˣ)

/-- The step `QWeylAlgebra.degFiltration` of the filtration by degree corresponds to the step
`QHolonomic.QWeylAlgebra.degreeLE`. -/
theorem map_degFiltration (ι : Type*) (m : ℕ) :
    (_root_.QWeylAlgebra.degFiltration (p := q) (ι := ι) m).map
        (presentationEquiv q ι).toLinearMap =
      _root_.QHolonomic.QWeylAlgebra.degreeLE (q : K) ι m := by
  have hmap (l : List (ι ⊕ ι)) :
      presentationEquiv q ι (l.map (Sum.elim _root_.QWeylAlgebra.Q _root_.QWeylAlgebra.E)).prod =
        (l.map (Sum.elim (_root_.QHolonomic.QWeylAlgebra.Q (q : K))
          (_root_.QHolonomic.QWeylAlgebra.E (q : K)))).prod := by
    rw [map_list_prod, List.map_map]
    congr 2
    funext x
    rcases x with i | i <;> simp
  rw [_root_.QWeylAlgebra.degFiltration_eq_span_listProd, Submodule.map_span,
    _root_.QHolonomic.QWeylAlgebra.degreeLE]
  congr 1
  ext P
  constructor
  · rintro ⟨_, ⟨l, hl, hlS, rfl⟩, rfl⟩
    rw [← Set.Sum.elim_range] at hlS
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (Sum.elim _root_.QWeylAlgebra.Q
      _root_.QWeylAlgebra.E)) := by rwa [Set.range_list_map]
    exact ⟨l, by simpa using hl, hmap l⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨_, ⟨l.map (Sum.elim _root_.QWeylAlgebra.Q _root_.QWeylAlgebra.E), by simpa using hl,
      fun x hx => ?_, rfl⟩, hmap l⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rcases y with i | i
    exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]

variable {r : ℕ} {W : Type*} [AddCommGroup W] [Module K W]

theorem finrank_degFiltration (f : (Fin r → ℕ) → W) (m : ℕ) :
    Module.finrank K ((_root_.QWeylAlgebra.degFiltration m).map
        ((_root_.QWeylAlgebra.annihilatorIdeal (_root_.QWeylAlgebra.actNat (q := q) W)
          f).restrictScalars K).mkQ) =
      Module.finrank K ((Canon.QWeylAlgebra.filtration q r m).map
        ((Canon.recursionIdeal q f).restrictScalars K).mkQ) := by
  refine (mapMkQEquiv (presentationEquiv q (Fin r)).toLinearEquiv (map_degFiltration q (Fin r) m)
    ?_).finrank_eq.trans (filtrationQuotientEquiv q f m).finrank_eq.symm
  have h (P : _root_.QWeylAlgebra K q (Fin r)) :
      P ∈ _root_.QWeylAlgebra.annihilatorIdeal (_root_.QWeylAlgebra.actNat (q := q) W) f ↔
        presentationEquiv q (Fin r) P ∈ _root_.QHolonomic.recursionIdeal (q : K) f := by
    rw [_root_.QHolonomic.mem_recursionIdeal, toEnd_presentationEquiv]
    rfl
  ext P
  refine ⟨?_, fun hP => ⟨(presentationEquiv q (Fin r)).symm P, (h _).2 ?_,
    (presentationEquiv q (Fin r)).apply_symm_apply P⟩⟩
  · rintro ⟨P, hP, rfl⟩
    exact (h P).1 hP
  · rwa [AlgEquiv.apply_symm_apply]

/-- The operators of total degree at most `m` modulo the recursion ideal of a function have a
dimension that is a polynomial in `m` for large `m`. -/
theorem eventuallyPolynomial_filtration (f : (Fin r → ℕ) → W) :
    EventuallyPolynomial fun m => Module.finrank K ((Canon.QWeylAlgebra.filtration q r m).map
        ((Canon.recursionIdeal q f).restrictScalars K).mkQ) := by
  let e : (Fin r → ℕ) × (Fin r → ℕ) ≃ (Fin (r + r) → ℕ) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (finSumFinEquiv.arrowCongr (Equiv.refl ℕ))
  have he (a : Fin (r + r) → ℕ) : (∑ i, (e.symm a).1 i) + ∑ i, (e.symm a).2 i = ∑ i, a i := by
    rw [Fin.sum_univ_add]
    rfl
  let b := (Canon.QWeylAlgebra.monomialBasis q (r := r)).reindex e
  have hb (i : Fin (r + r) → ℕ) :
      b i = Canon.QWeylAlgebra.monomial q (e.symm i).1 (e.symm i).2 := by
    rw [Module.Basis.reindex_apply]
    exact Canon.QWeylAlgebra.monomialBasis_apply q _ _
  have hF (m : ℕ) : Canon.QWeylAlgebra.filtration q r m =
      Submodule.span K (b '' {a | ∑ i, a i ≤ m}) := by
    rw [Canon.QWeylAlgebra.filtration]
    congr 1
    ext P
    constructor
    · rintro ⟨c, d, h, rfl⟩
      refine ⟨e (c, d), ?_, by rw [hb, e.symm_apply_apply]⟩
      rw [Set.mem_ofPred_eq, ← he, e.symm_apply_apply]
      exact h
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e.symm i).1, (e.symm i).2, (he i).trans_le hi, hb i⟩
  obtain ⟨P, hP⟩ := eventuallyPolynomial_finrank b (fun i j => by
    rw [hb, hb, hb, Canon.QWeylAlgebra.monomial_mul_monomial]
    exact ⟨_, pow_ne_zero _ q.ne_zero, rfl⟩) (Canon.recursionIdeal q f)
  exact ⟨P, hP.mono fun m hm => by beta_reduce; rw [← hm, hF]⟩

/-- Over a field, a function of `r` natural numbers is q-holonomic in the sense of `IsQHolonomic` if
and only if the dimension of the operators of total degree at most `m` modulo its recursion ideal is
at most a constant times `(m + 1) ^ r`. -/
theorem isQHolonomic_iff_growth (f : (Fin r → ℕ) → W) :
    _root_.IsQHolonomic q f ↔ ∃ C : ℕ, ∀ m, Module.finrank K
      ((Canon.QWeylAlgebra.filtration q r m).map
        ((Canon.recursionIdeal q f).restrictScalars K).mkQ) ≤ C * (m + 1) ^ r := by
  obtain ⟨P, hP⟩ := eventuallyPolynomial_filtration q f
  rw [_root_.IsQHolonomic, _root_.QWeylAlgebra.homologicalDimension]
  simp only [finrank_degFiltration]
  rw [iInf_degree_eq hP, ← degree_le_iff hP, Nat.card_fin]
  rcases P.degree with - | d
  · exact iff_of_true bot_le bot_le
  · exact WithBot.coe_le_coe.trans (Nat.cast_le.trans WithBot.coe_le_coe.symm)

end Field

section Comparison

open LaurentPolynomial

theorem finrank_map_mkQ_eq {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (φ : A →ₗ[R] B) {N : Submodule R A} (hN : N = LinearMap.ker φ)
    (F : Submodule R A) : Module.finrank R (F.map N.mkQ) = Module.finrank R (F.map φ) := by
  have hinj := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' N φ hN)
  rw [(Submodule.equivMapOfInjective _ hinj (F.map N.mkQ)).finrank_eq, ← Submodule.map_comp,
    Submodule.liftQ_mkQ]

section Domain

variable {R : Type*} [CommRing R] (u : Rˣ) {r : ℕ} {V : Type*} [AddCommGroup V] [Module R V]

/-- The values on a function `f` of the monomials of total degree at most `m` in the q-Weyl algebra:
the functions `n ↦ u ^ (a ⬝ n) • f (n + b)`, where `a` and `b` have total degree at most `m`. -/
def monomialValues (f : (Fin r → ℕ) → V) (m : ℕ) : Set ((Fin r → ℕ) → V) :=
  {g | ∃ a b : Fin r → ℕ, ∑ i, a i + ∑ i, b i ≤ m ∧
    g = fun n => (∏ i, ((u : R) ^ n i) ^ a i) • f (n + b)}

/-- The dimension of the operators of total degree at most `m` modulo the recursion ideal of a
function is that of the span of the values of the monomials on this function. -/
theorem finrank_filtration_eq_span (f : (Fin r → ℕ) → V) (m : ℕ) :
    Module.finrank R ((Canon.QWeylAlgebra.filtration u r m).map
        ((Canon.recursionIdeal u f).restrictScalars R).mkQ) =
      Module.finrank R (Submodule.span R (monomialValues u f m)) := by
  let φ : Canon.QWeylAlgebra R u r →ₗ[R] ((Fin r → ℕ) → V) :=
    (LinearMap.applyₗ f).comp (actHom u V).toLinearMap
  have hφ (a b : Fin r → ℕ) : φ (Canon.QWeylAlgebra.monomial u a b) =
      fun n => (∏ i, ((u : R) ^ n i) ^ a i) • f (n + b) := funext fun n => by
    refine (Canon.QWeylAlgebra.act_term u _ b f n).trans ?_
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  have hspan : (Canon.QWeylAlgebra.filtration u r m).map φ =
      Submodule.span R (monomialValues u f m) := by
    rw [Canon.QWeylAlgebra.filtration, Submodule.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact ⟨a, b, h, hφ a b⟩
    · rintro ⟨a, b, h, rfl⟩
      exact ⟨_, ⟨a, b, h, rfl⟩, hφ a b⟩
  have hker : (Canon.recursionIdeal u f).restrictScalars R = LinearMap.ker φ :=
    Submodule.ext fun _ => Iff.rfl
  rw [finrank_map_mkQ_eq φ hker, hspan]

end Domain

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] {r : ℕ}
  {V W : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] [AddCommGroup W] [Module K W]
  [Module ℤ[T;T⁻¹] W] [IsScalarTower ℤ[T;T⁻¹] K W]

/-- The predicates `Canon.IsQHolonomic` and `IsQHolonomic` agree on the functions with values in a
module over `ℤ[q^±1]` that embeds in a vector space over the field of fractions: such a function has
the first property if and only if its composite with the embedding has the second. -/
theorem isQHolonomic_comp_iff (j : V →ₗ[ℤ[T;T⁻¹]] W) (hj : Function.Injective j)
    (f : (Fin r → ℕ) → V) :
    _root_.IsQHolonomic (Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) Canon.laurentVariable)
      (fun n => j (f n)) ↔ Canon.IsQHolonomic f := by
  rw [isQHolonomic_iff_growth, Canon.IsQHolonomic]
  refine exists_congr fun C => forall_congr' fun m => ?_
  rw [Canon.holonomicDimension, finrank_filtration_eq_span, finrank_filtration_eq_span,
    ← finrank_span_image (K := K) (j.compLeft (Fin r → ℕ)) (fun g g' h => funext fun n =>
      hj (congrFun h n))]
  have h : j.compLeft (Fin r → ℕ) '' monomialValues Canon.laurentVariable f m =
      monomialValues (Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) Canon.laurentVariable)
        (fun n => j (f n)) m := by
    have h (a b : Fin r → ℕ) : j.compLeft (Fin r → ℕ)
        (fun n => (∏ i, ((Canon.laurentVariable : ℤ[T;T⁻¹]) ^ n i) ^ a i) • f (n + b)) =
          fun n => (∏ i, ((Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K)
            Canon.laurentVariable : K) ^ n i) ^ a i) • j (f (n + b)) := funext fun n => by
      simp [← algebraMap_smul K]
    ext g
    constructor
    · rintro ⟨_, ⟨a, b, hm, rfl⟩, rfl⟩
      exact ⟨a, b, hm, h a b⟩
    · rintro ⟨a, b, hm, rfl⟩
      exact ⟨_, ⟨a, b, hm, rfl⟩, h a b⟩
  rw [h]

/-- The predicates `Canon.IsQHolonomic` and `IsQHolonomic` agree on the functions of `r` natural
numbers with values in a vector space over the field of fractions of `ℤ[q^±1]`. -/
theorem isQHolonomic_self_iff (f : (Fin r → ℕ) → W) :
    _root_.IsQHolonomic (Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) Canon.laurentVariable)
      f ↔ Canon.IsQHolonomic f :=
  isQHolonomic_comp_iff LinearMap.id Function.injective_id f

end Comparison

end Published.Links.QWeyl
