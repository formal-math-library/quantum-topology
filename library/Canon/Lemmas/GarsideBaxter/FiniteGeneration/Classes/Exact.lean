import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Complex
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Exactness of the complex of all directions

In characteristic `p` the complex of the operators of the `r` directions is exact in positive
degrees, and its cycles of degree zero are the `p ^ r`th powers of the polynomials in the
`x(i, 0)`.  The first direction is exact outside its weight zero, where its homology is the
complex of one direction less on `p`th powers; so a cycle is moved there and the statement follows
by induction.

## Main definitions

* `GarsideBaxter.FiniteGeneration.frobeniusPower`: `x i ↦ x(i, 0) ^ (p ^ r)`.

## Main statements

* `exists_differential_eq`: exactness in positive degrees.
* `exists_eq_frobeniusPower`: the cycles of degree zero.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration

variable {k : Type*} [Field k] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map sending weighted pieces to pieces by an injection of weights commutes with the
projections. -/
theorem weightedHomogeneousComponent_map {σ τ W W' : Type*} [AddCommMonoid W] [AddCommMonoid W']
    {w : σ → W} {w' : τ → W'}
    (T : MvPolynomial σ k →ₗ[k] MvPolynomial τ k) (φ : W → W') (hφ : Function.Injective φ)
    (hT : ∀ {ν q}, IsWeightedHomogeneous w q ν → IsWeightedHomogeneous w' (T q) (φ ν)) :
    (∀ ν q, weightedHomogeneousComponent w' (φ ν) (T q) =
      T (weightedHomogeneousComponent w ν q)) ∧
    ∀ μ, μ ∉ Set.range φ → ∀ q, weightedHomogeneousComponent w' μ (T q) = 0 := by
  classical
  constructor
  · intro ν q
    induction q using MvPolynomial.induction_on' with
    | monomial d a =>
      have hd : IsWeightedHomogeneous w (monomial d a) (Finsupp.weight w d) :=
        isWeightedHomogeneous_monomial w d a rfl
      by_cases h : ν = Finsupp.weight w d
      · subst h
        rw [hd.weightedHomogeneousComponent_same, (hT hd).weightedHomogeneousComponent_same]
      · rw [hd.weightedHomogeneousComponent_ne ν h, map_zero,
          (hT hd).weightedHomogeneousComponent_ne (φ ν) fun e => h (hφ e)]
    | add f g hf hg => simp only [map_add, hf, hg]
  · intro μ hμ q
    induction q using MvPolynomial.induction_on' with
    | monomial d a =>
      exact (hT (isWeightedHomogeneous_monomial w d a rfl)).weightedHomogeneousComponent_ne μ
        fun e => hμ ⟨_, e.symm⟩
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The first weight is the degree. -/
theorem weight_variableWeight_fst (d : ι × (Fin r → Fin p) →₀ ℕ) :
    (Finsupp.weight (variableWeight p ι) d).1 = Finsupp.weight (1 : ι × (Fin r → Fin p) → ℕ) d := by
  simp [Finsupp.weight_apply, Finsupp.sum, variableWeight, Prod.fst_sum]

variable [Fact p.Prime]

variable (k p ι r) in
/-- `x i ↦ x(i, 0) ^ (p ^ r)`. -/
def frobeniusPower : MvPolynomial ι k →ₐ[k] MvPolynomial (ι × (Fin r → Fin p)) k :=
  aeval fun i => X (i, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) ^ p ^ r

omit [Fintype ι] [DecidableEq ι] in
/-- The power of exponent `p ^ r` of a variable. -/
@[simp]
theorem frobeniusPower_X (i : ι) :
    frobeniusPower k p ι r (X i) = X (i, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) ^ p ^ r :=
  aeval_X _ i

omit [Fintype ι] [DecidableEq ι] in
/-- The lifted Frobenius raises the exponent by one. -/
theorem frobeniusSucc_frobeniusPower (q : MvPolynomial ι k) :
    frobeniusSucc k p r ι (frobeniusPower k p ι r q) = frobeniusPower k p ι (r + 1) q := by
  have h : (frobeniusSucc k p r ι).comp (frobeniusPower k p ι r) = frobeniusPower k p ι (r + 1) :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, frobeniusPower_X, map_pow, frobeniusSucc_X, ← pow_mul,
        frobeniusPower_X, ← pow_succ']
      congr
      funext m
      refine Fin.cases ?_ (fun m => ?_) m <;> simp
  exact DFunLike.congr_fun h q

omit [Fintype ι] [DecidableEq ι] in
/-- The lifted Frobenius is injective. -/
theorem frobeniusSucc_injective : Function.Injective (frobeniusSucc k p r ι) := by
  have h : (aeval fun z : (ι × (Fin r → Fin p)) × Fin p => if (z.2 : ℕ) = 0 then X z.1 else 0).comp
      (frobeniusZero k p (ι × (Fin r → Fin p))) = expand p :=
    MvPolynomial.algHom_ext fun i => by simp [frobeniusZero]
  intro f g e
  refine expand_injective (Fact.out : p.Prime).pos ?_
  rw [← DFunLike.congr_fun h f, ← DFunLike.congr_fun h g, AlgHom.comp_apply, AlgHom.comp_apply]
  exact congrArg _ (rename_injective _ (consVariable p ι).injective e)

/-- The weight scaled by Frobenius. -/
def scaleWeight (p : ℕ) (ν : ℕ × (Fin r → ℕ)) : ℕ × (Fin (r + 1) → ℕ) :=
  (p * ν.1, Fin.cons 0 (p • ν.2))

omit [Fintype ι] [DecidableEq ι] in
/-- The scaling of the weights is injective. -/
theorem scaleWeight_injective : Function.Injective (scaleWeight (r := r) p) := by
  intro a b h
  simp only [scaleWeight, Prod.mk.injEq] at h
  refine Prod.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h.1) (funext fun m => ?_)
  have := congrFun h.2 m.succ
  simpa [(Fact.out : p.Prime).ne_zero] using this

omit [Fintype ι] [DecidableEq ι] in
/-- The lifted Frobenius scales the weights. -/
theorem isWeightedHomogeneous_frobeniusSucc {ν : ℕ × (Fin r → ℕ)}
    {q : MvPolynomial (ι × (Fin r → Fin p)) k}
    (hq : IsWeightedHomogeneous (variableWeight p ι) q ν) :
    IsWeightedHomogeneous (variableWeight p ι) (frobeniusSucc k p r ι q) (scaleWeight p ν) := by
  classical
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule k _ _) fun d hd => ?_
  have hν : Finsupp.weight (variableWeight p ι) d = ν := hq (mem_support_iff.1 hd)
  rw [show monomial d (coeff d q) = coeff d q • monomial d (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
  have h := IsWeightedHomogeneous.prod (R := k) (w := variableWeight p ι) d.support
    (fun x => frobeniusSucc k p r ι (X x ^ d x))
    (fun x => d x • scaleWeight p (variableWeight p ι x)) (fun x _ => ?_)
  · have e : ∑ x ∈ d.support, d x • scaleWeight p (variableWeight p ι x) = scaleWeight p ν := by
      rw [← hν, Finsupp.weight_apply, Finsupp.sum]
      refine Prod.ext ?_ (funext fun m => ?_)
      · simp [scaleWeight, Prod.fst_sum, Finset.mul_sum, mul_comm, mul_assoc]
      · refine Fin.cases ?_ (fun m => ?_) m
        · simp [scaleWeight, Prod.snd_sum, Finset.sum_apply]
        · simp [scaleWeight, Prod.snd_sum, Finset.sum_apply, Finset.mul_sum, mul_left_comm]
    rwa [e] at h
  · rw [map_pow, frobeniusSucc_X]
    refine IsWeightedHomogeneous.pow ?_ (d x)
    have e : scaleWeight p (variableWeight p ι x) =
        p • variableWeight p ι (x.1, Fin.cons ⟨0, (Fact.out : p.Prime).pos⟩ x.2) := by
      refine Prod.ext (by simp [scaleWeight, variableWeight]) (funext fun m => ?_)
      refine Fin.cases ?_ (fun m => ?_) m <;> simp [scaleWeight, variableWeight]
    rw [e]
    exact (isWeightedHomogeneous_X k _ _).pow p

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
/-- The weight of a piece with first coordinate zero. -/
theorem pieceWeight_cons_zero (m : ℕ) (a : Fin r → ℕ) :
    pieceWeight p m (Fin.cons 0 a) = scaleWeight p (pieceWeight p m a) := by
  refine Prod.ext (by simp [pieceWeight, scaleWeight, pow_succ', mul_assoc]) (funext fun l => ?_)
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [pieceWeight, scaleWeight, position]
  · simp [pieceWeight, scaleWeight, pow_succ', mul_assoc]

variable [CharP k p]

omit [CharP k p] in
/-- The iterates of direction zero. -/
theorem directionOp_zero_pow_rename (n : ℕ)
    (f : MvPolynomial ((ι × (Fin r → Fin p)) × Fin p) k) :
    (directionOp k p ι 0 ^ n) (rename (consVariable p ι) f) =
      rename (consVariable p ι) ((shiftDerivation k p (ι × (Fin r → Fin p)))^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, directionOp_zero_rename,
      ← Function.iterate_succ_apply' (shiftDerivation k p (ι × (Fin r → Fin p)))]

/-- Direction zero kills Frobenius. -/
theorem directionOp_zero_frobeniusSucc (q : MvPolynomial (ι × (Fin r → Fin p)) k) :
    directionOp k p ι 0 (frobeniusSucc k p r ι q) = 0 := by
  rw [frobeniusSucc, AlgHom.comp_apply, directionOp_zero_rename]
  convert map_zero (rename (consVariable p ι))
  induction q using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f x hf =>
    rw [map_mul, Derivation.leibniz, hf, smul_zero, add_zero,
      show frobeniusZero k p (ι × (Fin r → Fin p)) (X x) = _ from aeval_X _ x,
      derivation_pow_eq_zero p _ _ dvd_rfl, smul_zero]

/-- The steps of the later directions commute with the lifted Frobenius. -/
theorem stepOp_succ_frobeniusSucc (l : Fin r) (a : ℕ)
    (q : MvPolynomial (ι × (Fin r → Fin p)) k) :
    stepOp k p ι l.succ a (frobeniusSucc k p r ι q) =
      frobeniusSucc k p r ι (stepOp k p ι l a q) := by
  have hpow : ∀ n : ℕ, (directionOp k p ι l.succ ^ n) (frobeniusSucc k p r ι q) =
      frobeniusSucc k p r ι ((directionOp k p ι l ^ n) q) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
        directionOp_succ_frobeniusSucc]
  unfold stepOp
  split_ifs
  exacts [directionOp_succ_frobeniusSucc p l q, hpow _]

/-- **A cycle of a step in direction zero** is a boundary of the step before, up to Frobenius at
the first place. -/
theorem exists_eq_stepOp_zero {m : ℕ} (a : ℕ) (a' : Fin r → ℕ)
    {f : MvPolynomial (ι × (Fin (r + 1) → Fin p)) k}
    (hf : IsWeightedHomogeneous (variableWeight p ι) f (pieceWeight p m (Fin.cons a a')))
    (h0 : stepOp k p ι 0 a f = 0) :
    (0 < a → ∃ u, IsWeightedHomogeneous (variableWeight p ι) u
        (pieceWeight p m (Fin.cons (a - 1) a')) ∧ f = stepOp k p ι 0 (a - 1) u) ∧
    (a = 0 → ∃ q, IsWeightedHomogeneous (variableWeight p ι) q (pieceWeight p m a') ∧
        f = frobeniusSucc k p r ι q) := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  let f' := rename (consVariable p ι).symm f
  have hff' : rename (consVariable p ι) f' = f := by
    simp [f', rename_rename]
  have hinj := rename_injective (R := k) _ (consVariable (r := r) p ι).injective
  -- the boundary of the step before, up to Frobenius
  have key : ∃ u q, f = (directionOp k p ι 0 ^ (if Even a then p - 1 else 1)) u +
      frobeniusSucc k p r ι q := by
    unfold stepOp at h0
    split_ifs with ha
    · rw [if_pos ha, ← hff', directionOp_zero_rename] at h0
      obtain ⟨u, q, e⟩ := exists_eq_shiftDerivation_iterate_add p
        (hinj (h0.trans (map_zero (rename (consVariable p ι))).symm))
      exact ⟨rename (consVariable p ι) u, q, by
        rw [directionOp_zero_pow_rename, ← hff', e, map_add]; rfl⟩
    · rw [if_neg ha, ← hff', directionOp_zero_pow_rename] at h0
      obtain ⟨u, q, e⟩ := exists_eq_shiftDerivation_add p
        (hinj (h0.trans (map_zero (rename (consVariable p ι))).symm))
      exact ⟨rename (consVariable p ι) u, q, by
        rw [pow_one, directionOp_zero_rename, ← hff', e, map_add]; rfl⟩
  obtain ⟨u, q, e⟩ := key
  set n := if Even a then p - 1 else 1 with hn
  let φ : ℕ × (Fin (r + 1) → ℕ) → ℕ × (Fin (r + 1) → ℕ) := fun ν => ν + (0, Pi.single 0 n)
  have hφ : Function.Injective φ := add_left_injective _
  have hT := weightedHomogeneousComponent_map (w := variableWeight p ι) (w' := variableWeight p ι)
    (directionOp k p ι (0 : Fin (r + 1)) ^ n) φ hφ (fun {ν q} hq => by
      simpa [φ] using isWeightedHomogeneous_directionOp_pow p (0 : Fin (r + 1)) n hq)
  have hα := weightedHomogeneousComponent_map (w := variableWeight p ι) (w' := variableWeight p ι)
    (frobeniusSucc k p r ι).toLinearMap (scaleWeight p) scaleWeight_injective
    (fun {ν q} hq => isWeightedHomogeneous_frobeniusSucc hq)
  set μ := pieceWeight p m (Fin.cons a a' : Fin (r + 1) → ℕ) with hμ
  have hcomp := congrArg (weightedHomogeneousComponent (variableWeight p ι) μ) e
  rw [hf.weightedHomogeneousComponent_same, map_add] at hcomp
  constructor
  · intro ha
    have hpos : position p (a - 1) + n = position p a := by
      have hs := position_succ (p := p) (a - 1)
      rw [Nat.sub_add_cancel ha] at hs
      rw [hs, hn]
      congr 1
      by_cases h : Even a
      · rw [if_pos h, if_neg (fun h' => by
          have := Nat.even_add_one.1 (Nat.sub_add_cancel ha ▸ h : Even (a - 1 + 1))
          exact this h')]
      · rw [if_neg h, if_pos]
        by_contra h'
        exact h (Nat.sub_add_cancel ha ▸ Nat.even_add_one.2 h')
    have hμφ : μ = φ (pieceWeight p m (Fin.cons (a - 1) a')) := by
      refine Prod.ext (by simp [μ, φ, pieceWeight]) (funext fun l => ?_)
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [μ, φ, pieceWeight, hpos]
      · simp [μ, φ, pieceWeight]
    have hzero : weightedHomogeneousComponent (variableWeight p ι) μ
        (frobeniusSucc k p r ι q) = 0 := by
      refine hα.2 μ ?_ q
      rintro ⟨ν, hν⟩
      have h := congrFun (congrArg Prod.snd hν) 0
      have hn1 : 1 ≤ n := by
        rw [hn]; split_ifs <;> omega
      simp [scaleWeight, μ, pieceWeight] at h
      omega
    refine ⟨weightedHomogeneousComponent (variableWeight p ι)
        (pieceWeight p m (Fin.cons (a - 1) a')) u,
      weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
    rw [hcomp, hzero, add_zero, hμφ, hT.1]
    unfold stepOp
    by_cases h : Even a
    · rw [if_neg (fun h' => Nat.even_add_one.1 (Nat.sub_add_cancel ha ▸ h : Even (a - 1 + 1)) h'),
        hn, if_pos h]
    · rw [if_pos (by_contra fun h' => h (Nat.sub_add_cancel ha ▸ Nat.even_add_one.2 h')), hn,
        if_neg h, pow_one]
  · rintro rfl
    have hzero : weightedHomogeneousComponent (variableWeight p ι) μ
        ((directionOp k p ι (0 : Fin (r + 1)) ^ n) u) = 0 := by
      refine hT.2 μ ?_ u
      rintro ⟨ν, hν⟩
      have h := congrFun (congrArg Prod.snd hν) 0
      simp [φ, μ, pieceWeight, position, hn] at h
      omega
    refine ⟨weightedHomogeneousComponent (variableWeight p ι) (pieceWeight p m a') q,
      weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
    rw [hcomp, hzero, zero_add, hμ, pieceWeight_cons_zero]
    exact hα.1 _ _

omit [Fact p.Prime] [CharP k p] in
/-- The differential of `r + 1` directions, split off the first. -/
theorem differential_cons (f : Forms k p ι (r + 1)) (c : ℕ) (b : Fin r → ℕ) :
    differential k p ι (r + 1) f (Fin.cons c b) =
      (if 0 < c then stepOp k p ι 0 (c - 1) (f (Fin.cons (c - 1) b)) else 0) +
        (-1 : k) ^ c • ∑ l, if 0 < b l then stepSign k l b •
          stepOp k p ι l.succ (b l - 1) (f (Fin.cons c (Function.update b l (b l - 1))))
          else 0 := by
  rw [differential_apply, Fin.sum_univ_succ, Finset.smul_sum]
  congr 1
  · simp [stepSign, Fin.update_cons_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Fin.cons_succ]
    split_ifs with h
    · rw [smul_smul, stepSign, stepSign, ← pow_add, ← Fin.cons_update]
      congr 2
      rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
      simp [Fin.succ_pos]
    · rw [smul_zero]

/-- The Frobenius image of a form, at the first place `0`. -/
def frobeniusForm (h : Forms k p ι r) : Forms k p ι (r + 1) := fun a =>
  if a 0 = 0 then frobeniusSucc k p r ι (h (Fin.tail a)) else 0

/-- The differential commutes with the lift of the forms. -/
theorem differential_frobeniusForm (h : Forms k p ι r) :
    differential k p ι (r + 1) (frobeniusForm h) = frobeniusForm (differential k p ι r h) := by
  funext b
  obtain ⟨c, b, rfl⟩ : ∃ c b', b = Fin.cons c b' := ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
  rw [differential_cons]
  simp only [frobeniusForm, Fin.cons_zero, Fin.tail_cons]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [if_neg (lt_irrefl 0), zero_add, pow_zero, one_smul, if_pos rfl, differential_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : 0 < b l
    · rw [if_pos hl, if_pos hl, if_pos rfl, map_smul, stepOp_succ_frobeniusSucc]
    · rw [if_neg hl, if_neg hl, map_zero]
  · rw [if_pos hc, if_neg hc.ne']
    by_cases h1 : c = 1
    · subst h1
      rw [if_pos rfl]
      unfold stepOp
      rw [if_pos (by simp), directionOp_zero_frobeniusSucc, zero_add]
      simp
    · rw [if_neg (by omega : ¬c - 1 = 0), map_zero, zero_add]
      simp [hc.ne']

omit [Fintype ι] [DecidableEq ι] [CharP k p] in
/-- The lift of the forms keeps the terms. -/
theorem frobeniusForm_mem_term {m N : ℕ} {h : Forms k p ι r} (hh : h ∈ term k p ι r m N) :
    frobeniusForm h ∈ term k p ι (r + 1) m N := by
  intro a
  obtain ⟨c, a, rfl⟩ : ∃ c a', a = Fin.cons c a' := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
  simp only [frobeniusForm, Fin.cons_zero, Fin.tail_cons]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [if_pos rfl]
    refine ⟨?_, fun hN => ?_⟩
    · rw [pieceWeight_cons_zero]
      exact isWeightedHomogeneous_frobeniusSucc (hh a).1
    · rw [(hh a).2 (by simpa [Fin.sum_univ_succ] using hN), map_zero]
  · rw [if_neg hc.ne']
    exact ⟨isWeightedHomogeneous_zero k _ _, fun _ => rfl⟩

/-- Cycles at the first place `0` come from one direction less. -/
theorem exists_eq_frobeniusForm {m N : ℕ} {f : Forms k p ι (r + 1)}
    (hf : f ∈ term k p ι (r + 1) m N) (hsupp : ∀ a, a 0 ≠ 0 → f a = 0)
    (hd : differential k p ι (r + 1) f = 0) :
    ∃ h ∈ term k p ι r m N, differential k p ι r h = 0 ∧ frobeniusForm h = f := by
  have h1 : ∀ b, stepOp k p ι 0 0 (f (Fin.cons 0 b)) = 0 := fun b => by
    have := congrFun hd (Fin.cons 1 b)
    rw [differential_cons, if_pos one_pos, Finset.sum_eq_zero fun l _ => ?_, smul_zero,
      add_zero] at this
    · exact this
    · split_ifs
      · rw [hsupp _ (by simp), map_zero, smul_zero]
      · rfl
  choose h hw he using fun b => (exists_eq_stepOp_zero (m := m) 0 b (hf _).1 (h1 b)).2 rfl
  have hmem : h ∈ term k p ι r m N := fun b => ⟨hw b, fun hb => by
    refine frobeniusSucc_injective ?_
    rw [← he, (hf _).2 (by simpa [Fin.sum_univ_succ] using hb), map_zero]⟩
  have hform : frobeniusForm h = f := by
    funext a
    obtain ⟨c, a, rfl⟩ : ∃ c a', a = Fin.cons c a' :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    simp only [frobeniusForm, Fin.cons_zero, Fin.tail_cons]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [if_pos rfl, ← he]
    · rw [if_neg hc.ne', hsupp _ (by simpa using hc.ne')]
  refine ⟨h, hmem, funext fun b => frobeniusSucc_injective ?_, hform⟩
  have := congrFun (differential_frobeniusForm h) (Fin.cons 0 b)
  rw [hform, hd] at this
  simpa [frobeniusForm] using this.symm

/-- **Exactness in positive degrees.** -/
theorem exists_differential_eq : ∀ {r : ℕ} {m N : ℕ} {f : Forms k p ι r},
    f ∈ term k p ι r m (N + 1) → differential k p ι r f = 0 →
    ∃ g ∈ term k p ι r m N, differential k p ι r g = f := by
  intro r
  induction r with
  | zero =>
    intro m N f hf _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    exact funext fun a => ((hf a).2 (by simp)).symm
  | succ r ih =>
    intro m N f hf hd
    suffices H : ∀ M f, f ∈ term k p ι (r + 1) m (N + 1) → (∀ a, M < a 0 → f a = 0) →
        differential k p ι (r + 1) f = 0 →
        ∃ g ∈ term k p ι (r + 1) m N, differential k p ι (r + 1) g = f by
      refine H (N + 1) f hf (fun a ha => (hf a).2 ?_) hd
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_univ (0 : Fin (r + 1)))
      omega
    intro M
    induction M with
    | zero =>
      intro f hf hsupp hd
      obtain ⟨h, hh, hdh, rfl⟩ :=
        exists_eq_frobeniusForm hf (fun a ha => hsupp a (Nat.pos_of_ne_zero ha)) hd
      obtain ⟨g, hg, rfl⟩ := ih hh hdh
      exact ⟨frobeniusForm g, frobeniusForm_mem_term hg, differential_frobeniusForm g⟩
    | succ M ihM =>
      intro f hf hsupp hd
      have h1 : ∀ b, stepOp k p ι 0 (M + 1) (f (Fin.cons (M + 1) b)) = 0 := fun b => by
        have := congrFun hd (Fin.cons (M + 2) b)
        rw [differential_cons, if_pos (Nat.succ_pos _), Finset.sum_eq_zero fun l _ => ?_,
          smul_zero, add_zero] at this
        · exact this
        · split_ifs
          · rw [hsupp _ (by simp), map_zero, smul_zero]
          · rfl
      choose u hu he using fun b =>
        (exists_eq_stepOp_zero (m := m) (M + 1) b (hf _).1 (h1 b)).1 (Nat.succ_pos M)
      let g : Forms k p ι (r + 1) := fun a =>
        if a 0 = M ∧ ∑ i, a i = N then u (Fin.tail a) else 0
      have hg : g ∈ term k p ι (r + 1) m N := fun a => by
        refine ⟨?_, fun ha => if_neg fun h => ha h.2⟩
        by_cases h : a 0 = M ∧ ∑ i, a i = N
        · rw [show g a = u (Fin.tail a) from if_pos h]
          have := hu (Fin.tail a)
          rwa [Nat.add_sub_cancel, ← h.1, Fin.cons_self_tail] at this
        · rw [show g a = 0 from if_neg h]
          exact isWeightedHomogeneous_zero k _ _
      have hsupp' : ∀ a, M < a 0 → (f - differential k p ι (r + 1) g) a = 0 := fun a ha => by
        obtain ⟨c, b, rfl⟩ : ∃ c b', a = Fin.cons c b' :=
          ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
        rw [Fin.cons_zero] at ha
        rw [Pi.sub_apply, differential_cons, if_pos (by omega), Finset.sum_eq_zero fun l _ => ?_,
          smul_zero, add_zero]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with hc | hc
          · subst hc
            by_cases hs : ∑ i, (Fin.cons M b : Fin (r + 1) → ℕ) i = N
            · rw [show M.succ - 1 = M by omega,
                show g (Fin.cons M b) = u b by simp only [g, Fin.cons_zero, Fin.tail_cons, hs,
                  and_self, if_true]]
              have := he b
              rw [Nat.add_sub_cancel] at this
              exact sub_eq_zero.2 this
            · rw [show M.succ - 1 = M by omega,
                show g (Fin.cons M b) = 0 from if_neg fun h => hs h.2, map_zero, sub_zero]
              refine (hf _).2 fun h => hs ?_
              simp [Fin.sum_univ_succ] at h ⊢
              omega
          · rw [hsupp _ (by simpa using hc), show g (Fin.cons (c - 1) b) = 0 from if_neg fun h => by
              have := h.1; rw [Fin.cons_zero] at this; omega, map_zero, sub_zero]
        · split_ifs with hl
          · rw [show g _ = 0 from if_neg fun h => by
              have := h.1; rw [Fin.cons_zero] at this; omega, map_zero, smul_zero]
          · rfl
      obtain ⟨g', hg', e⟩ := ihM (f - differential k p ι (r + 1) g)
        (Submodule.sub_mem _ hf (differential_mem_term hg)) hsupp'
        (by rw [map_sub, hd, differential_differential, sub_zero])
      exact ⟨g + g', Submodule.add_mem _ hg hg', by rw [map_add, e, add_sub_cancel]⟩

/-- **The cycles of degree zero.** -/
theorem exists_eq_frobeniusPower : ∀ {r : ℕ} {m : ℕ} {f : Forms k p ι r},
    f ∈ term k p ι r m 0 → differential k p ι r f = 0 →
    ∃ q, q.IsHomogeneous m ∧
      f = fun a => if ∑ i, a i = 0 then frobeniusPower k p ι r q else 0 := by
  intro r
  induction r with
  | zero =>
    intro m f hf _
    refine ⟨rename Prod.fst (f 0), IsHomogeneous.rename_isHomogeneous fun d hd => ?_,
      funext fun a => ?_⟩
    · have h := congrArg Prod.fst ((hf 0).1 hd)
      rw [weight_variableWeight_fst] at h
      simpa [pieceWeight] using h
    · rw [Subsingleton.elim a 0, if_pos (by simp)]
      have h : (frobeniusPower k p ι 0).comp (rename Prod.fst) = AlgHom.id k _ :=
        MvPolynomial.algHom_ext fun x => by
          rw [AlgHom.comp_apply, rename_X, frobeniusPower_X, pow_zero, pow_one, AlgHom.id_apply]
          exact congrArg X (Prod.ext rfl (funext fun i => i.elim0))
      exact (DFunLike.congr_fun h (f 0)).symm
  | succ r ih =>
    intro m f hf hd
    obtain ⟨h, hh, hdh, rfl⟩ := exists_eq_frobeniusForm hf (fun a ha => (hf a).2 (by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_univ (0 : Fin (r + 1)))
      omega)) hd
    obtain ⟨q, hq, rfl⟩ := ih hh hdh
    refine ⟨q, hq, funext fun a => ?_⟩
    obtain ⟨c, b, rfl⟩ : ∃ c b', a = Fin.cons c b' := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    simp only [frobeniusForm, Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_succ, Fin.cons_succ]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [if_pos rfl, zero_add, apply_ite (frobeniusSucc k p r ι), map_zero,
        frobeniusSucc_frobeniusPower]
    · rw [if_neg hc.ne', if_neg (by omega)]

end GarsideBaxter.FiniteGeneration
