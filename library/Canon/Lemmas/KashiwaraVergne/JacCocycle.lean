import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.Homogeneous

/-!
# The cocycle condition for `j`

The map `j` of Alekseev and Torossian is a group cocycle on the tangential automorphisms:
`j(g h) = j(g) + g · j(h)` (`KV.jac_of_tanExp_eq_mul`, their Proposition 5.1), for `g = exp u`,
`h = exp v` and `g h = exp w` with tuples in `KV.tder K n`.

The proof integrates the Lie algebra cocycle `div` (`KV.div_bracket`). Adjoin a letter `e` to
the `n` variables. A tangential derivation `u` with tuple `a` extends to the derivation `ũ` of
the series in the `n + 1` letters with `ũ e = ∑ k, x_k (∂_k a_k)`, a series whose class in `tr`
is `div u`, and `exp ũ` sends `e` to `e + J`, where the class of `J` is `j(exp u)`. The operators
that restrict to a tangential derivation `u` on the series without `e` and send `e` to a series
without `e` of class `div u` are closed under commutators, because `div` is a cocycle. Hence the
value `C` of the Campbell–Hausdorff series at `ũ`, `ṽ`, a sum of values of Lie polynomials, is
such an operator, for the derivation `w`. Comparing the values at `e` of
`exp C = exp ũ ∘ exp ṽ` gives the cocycle condition.
-/

open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X Y Z : Type*} {n : ℕ}

/-! ### Sums of series -/

/-- Every series starts in degree zero. -/
private theorem Ass.mem_degreeGE_zero (f : Ass K X) : f ∈ degreeGE (gradedPart K X) 0 := by
  rw [mem_degreeGE_iff]
  intro d hd
  omega

/-- A linear map that keeps starting degrees commutes with the sum of a sequence of series whose
`d`-th member starts in degree `d`. -/
private theorem Ass.map_sum_of_filtered {T : Ass K X →ₗ[K] Ass K Y}
    (hT : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, T f ∈ degreeGE (gradedPart K Y) m)
    {s : ℕ → Ass K X} (hs : ∀ d, s d ∈ degreeGE (gradedPart K X) d) :
    T (Ass.sum s) = Ass.sum fun d => T (s d) := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hT N _ (sum_sub_partial_mem_degreeGE hs N)
  have h2 := sum_sub_partial_mem_degreeGE (s := fun d => T (s d)) (fun d => hT d _ (hs d)) N
  rw [map_sub, map_sum] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- The sum of a sequence of series whose `d`-th member starts in degree `d` is its first member
plus the sum of the others. -/
private theorem Ass.sum_eq_add_sum_succ {s : ℕ → Ass K X}
    (hs : ∀ d, s d ∈ degreeGE (gradedPart K X) d) :
    Ass.sum s = s 0 + Ass.sum fun d => s (d + 1) := by
  apply Ass.ext_component
  intro e
  have h : component (gradedPart K X) e (s (e + 1)) = 0 :=
    (mem_degreeGE_iff.mp (hs (e + 1))) e (Nat.lt_succ_self e)
  rw [map_add, component_sum, component_sum, Finset.sum_range_succ', Finset.sum_range_succ, h,
    add_zero, add_comm]

/-! ### Exponentials of operators -/

/-- The exponential series `1 + T + T ^ 2 / 2! + ⋯` of an operator on series, summed degree by
degree; for an operator that raises degrees this is the infinite sum. -/
private noncomputable def opExp (T : Module.End K (Ass K X)) : Module.End K (Ass K X) :=
  Ass.sum ∘ₗ LinearMap.pi fun k => (k.factorial : K)⁻¹ • T ^ k

/-- The exponential of an operator, applied to a series. -/
private theorem opExp_apply (T : Module.End K (Ass K X)) (f : Ass K X) :
    opExp T f = Ass.sum fun k => (k.factorial : K)⁻¹ • (T ^ k) f :=
  rfl

/-- A tangential automorphism is the exponential of its tangential derivation. -/
private theorem tanExp_eq_opExp (a : Fin n → Ass K (Fin n)) : tanExp a = opExp (tupleDer a) :=
  rfl

/-- The `k`-th power of an operator that raises degrees raises degrees by `k`. -/
private theorem Ass.RaisesDegree.pow {T : Module.End K (Ass K X)} (hT : RaisesDegree T) (k : ℕ) :
    RaisesDegreeBy k (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact raisesDegreeBy_one
  | succ k ih => rw [pow_succ]; exact ih.mul hT

/-- The value of the exponential of a series without constant term at operators that raise
degrees is the exponential of its value. -/
private theorem opEval_exp [CharZero K] {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) {Λ : Ass K Y} (hΛ : coeff [] Λ = 0) :
    opEval (GradedCompletion.exp Λ) N = opExp (opEval Λ N) := by
  refine LinearMap.ext fun f => ?_
  have hpow : ∀ k : ℕ, opEval (Λ ^ k) N = opEval Λ N ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, opEval_one]
    | succ k ih => rw [pow_succ, pow_succ, opEval_mul hN, ih]
  have hraise : RaisesDegree (opEval Λ N) :=
    raisesDegreeBy_opEval hN (mem_degreeGE_one_iff.mpr hΛ)
  apply eq_of_forall_sub_mem_degreeGE
  intro M
  have h1 := opEval_apply_mem_degreeGE_left (exp_sub_sum_mem_degreeGE hΛ M) hN f
  rw [← opEvalApply_apply hN, map_sub, map_sum] at h1
  simp only [map_smul, opEvalApply_apply, hpow] at h1
  have h2 := sum_sub_partial_mem_degreeGE
    (s := fun k => (k.factorial : K)⁻¹ • (opEval Λ N ^ k) f) (fun k => by
      have h := hraise.pow k 0 f (Ass.mem_degreeGE_zero f)
      rw [zero_add] at h
      exact Submodule.smul_mem _ _ h) M
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- The exponential of the value of the Campbell–Hausdorff series at two operators that raise
degrees is the composite of their exponentials. -/
private theorem opExp_opEval_ch [CharZero K] {N : Fin 2 → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) :
    opExp (opEval (ch (gen 0) (gen 1) : Ass K (Fin 2)) N) = opExp (N 0) * opExp (N 1) := by
  have hg : ∀ y : Fin 2, coeff [] (gen y : Ass K (Fin 2)) = 0 := fun y =>
    mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one y)
  rw [← opEval_exp hN (coeff_nil_ch _ _), exp_ch, opEval_mul hN, opEval_exp hN (hg 0),
    opEval_exp hN (hg 1), opEval_gen, opEval_gen]

/-- The exponential is injective on the operators that raise degrees. -/
private theorem opExp_injOn [CharZero K] {U V : Module.End K (Ass K X)} (hU : RaisesDegree U)
    (hV : RaisesDegree V) (h : opExp U = opExp V) : U = V := by
  have key : ∀ d : ℕ, RaisesDegreeBy (d + 1) (U - V) := by
    intro d
    induction d with
    | zero => exact RaisesDegreeBy.sub hU hV
    | succ d ih =>
      have hk : ∀ k : ℕ, RaisesDegreeBy (d + 1 + k) (U ^ (k + 1) - V ^ (k + 1)) := by
        intro k
        induction k with
        | zero => simpa using ih
        | succ k ihk =>
          have e : U ^ (k + 1 + 1) - V ^ (k + 1 + 1) =
              U ^ (k + 1) * (U - V) + (U ^ (k + 1) - V ^ (k + 1)) * V := by
            rw [pow_succ U (k + 1), pow_succ V (k + 1), mul_sub (U ^ (k + 1)) U V,
              sub_mul (U ^ (k + 1)) (V ^ (k + 1)) V]
            abel
          rw [e]
          exact RaisesDegreeBy.add (((hU.pow (k + 1)).mul ih).mono (by omega))
            ((ihk.mul hV).mono (by omega))
      intro m f hf
      let s : ℕ → Ass K X := fun k => (k.factorial : K)⁻¹ • (U ^ k - V ^ k) f
      have hs : ∀ k, s k ∈ degreeGE (gradedPart K X) (m + d + k * 1) := by
        intro k
        cases k with
        | zero => simp [s]
        | succ k =>
          exact Submodule.smul_mem _ _ (degreeGE_antitone (by omega) (hk k m f hf))
      have h2 := sum_sub_partial_mem_degreeGE_add (le_refl 1) hs 2
      have hsum : Ass.sum s = 0 := by
        have e : s = (fun k => (k.factorial : K)⁻¹ • (U ^ k) f) -
            fun k => (k.factorial : K)⁻¹ • (V ^ k) f := by
          funext k
          simp [s, smul_sub]
        rw [e, map_sub, ← opExp_apply, ← opExp_apply, h, sub_self]
      have e2 : ∑ k ∈ Finset.range 2, s k = (U - V) f := by
        simp [s, Finset.sum_range_succ]
      rw [hsum, e2, zero_sub] at h2
      have h3 := Submodule.neg_mem _ h2
      rw [neg_neg] at h3
      exact degreeGE_antitone (by omega) h3
  refine LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 := key N 0 f (Ass.mem_degreeGE_zero f)
  exact degreeGE_antitone (by omega) h1

/-- Evaluation at operators is natural: if a linear map `ι` that keeps starting degrees
intertwines the operators `M y` with the operators `N y`, it intertwines the values of every
series at `M` and at `N`. -/
private theorem opEval_apply_of_intertwine {ι : Ass K Z →ₗ[K] Ass K X}
    (hι : ∀ m, ∀ f ∈ degreeGE (gradedPart K Z) m, ι f ∈ degreeGE (gradedPart K X) m)
    {N : Y → Module.End K (Ass K X)} {M : Y → Module.End K (Ass K Z)}
    (hN : ∀ y, RaisesDegree (N y)) (hM : ∀ y, RaisesDegree (M y))
    (h : ∀ y f, N y (ι f) = ι (M y f)) (Φ : Ass K Y)
    (f : Ass K Z) : opEval Φ N (ι f) = ι (opEval Φ M f) := by
  have hpoly : ∀ (P : FreeAlgebra K Y) (f : Ass K Z),
      FreeAlgebra.lift K N P (ι f) = ι (FreeAlgebra.lift K M P f) := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      intro f
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
    | grade1 y =>
      intro f
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h]
    | mul a b ha hb =>
      intro f
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
    | add a b ha hb =>
      intro f
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]
  rw [opEval_apply hN, opEval_apply hM, Ass.map_sum_of_filtered hι]
  · congr 1
    funext d
    exact hpoly _ f
  · intro d
    have h1 := lift_apply_mem_degreeGE hM (Ass.component_mem d Φ) (Ass.mem_degreeGE_zero f)
    rwa [zero_add] at h1

/-! ### One more letter -/

/-- A generator has no constant term. -/
private theorem Ass.coeff_nil_gen (x : X) : coeff [] (gen x : Ass K X) = 0 :=
  mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one x)

/-- The embedding of the series in `n` variables into the series in these variables and one more
letter, `none`. -/
private noncomputable def addLetter : Ass K (Fin n) →ₗ[K] Ass K (Option (Fin n)) :=
  subst fun k => gen (some k)

/-- The embedding sends the variable `x_k` to the letter `some k`. -/
private theorem addLetter_gen (k : Fin n) :
    addLetter (gen k : Ass K (Fin n)) = gen (some k) :=
  subst_gen_of_coeff_nil (Ass.coeff_nil_gen _)

/-- The embedding is multiplicative. -/
private theorem addLetter_mul (f g : Ass K (Fin n)) :
    addLetter (f * g) = addLetter f * addLetter g :=
  subst_mul _ f g

/-- The embedding sends `1` to `1`. -/
private theorem addLetter_one : addLetter (1 : Ass K (Fin n)) = 1 :=
  subst_one _

/-- The embedding keeps starting degrees. -/
private theorem addLetter_mem_degreeGE {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    addLetter f ∈ degreeGE (gradedPart K (Option (Fin n))) m :=
  subst_mem_degreeGE _ hf

/-- The substitution of zero for the new letter. -/
private noncomputable def dropLetter : Ass K (Option (Fin n)) →ₗ[K] Ass K (Fin n) :=
  subst fun o => o.elim 0 gen

/-- Substituting zero for the new letter is a retraction of the embedding. -/
private theorem dropLetter_addLetter (f : Ass K (Fin n)) : dropLetter (addLetter f) = f := by
  have h : dropLetter ∘ₗ addLetter =
      (LinearMap.id : Ass K (Fin n) →ₗ[K] Ass K (Fin n)) := by
    refine IsFilteredAlgHom.ext_gen ((isFilteredAlgHom_subst _).comp (isFilteredAlgHom_subst _))
      ⟨rfl, fun _ _ => rfl, fun _ _ hf => hf⟩ fun k => ?_
    rw [LinearMap.comp_apply, addLetter_gen, dropLetter,
      subst_gen_of_coeff_nil (b := fun o : Option (Fin n) => o.elim 0 gen) (x := some k)
        (Ass.coeff_nil_gen k)]
    rfl
  exact LinearMap.congr_fun h f

/-- The embedding is injective. -/
private theorem addLetter_injective :
    Function.Injective (addLetter : Ass K (Fin n) → Ass K (Option (Fin n))) :=
  Function.LeftInverse.injective dropLetter_addLetter

/-- The embedding reflects starting degrees. -/
private theorem mem_degreeGE_of_addLetter {f : Ass K (Fin n)} {m : ℕ}
    (hf : addLetter f ∈ degreeGE (gradedPart K (Option (Fin n))) m) :
    f ∈ degreeGE (gradedPart K (Fin n)) m := by
  have h : dropLetter (addLetter f) ∈ degreeGE (gradedPart K (Fin n)) m :=
    subst_mem_degreeGE _ hf
  rwa [dropLetter_addLetter] at h

/-- The derivation of the series in the variables and the new letter that extends the tangential
derivation of the tuple `a` and sends the new letter to the series `P`. -/
private noncomputable def extDer (a : Fin n → Ass K (Fin n)) (P : Ass K (Fin n)) :
    Module.End K (Ass K (Option (Fin n))) :=
  Ass.der fun o => o.elim (addLetter P) fun k =>
    gen (some k) * addLetter (a k) - addLetter (a k) * gen (some k)

/-- The values of the extended derivation on the letters start in degree two, when `P` does. -/
private theorem extDer_aux_mem (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) (o : Option (Fin n)) :
    (o.elim (addLetter P) fun k =>
      gen (some k) * addLetter (a k) - addLetter (a k) * gen (some k)) ∈
        degreeGE (gradedPart K (Option (Fin n))) 2 := by
  cases o with
  | none => exact addLetter_mem_degreeGE hP
  | some k => exact gen_mul_sub_mul_gen_mem_two _ _

/-- The values of the extended derivation on the letters have no constant term. -/
private theorem extDer_aux_mem_one (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) (o : Option (Fin n)) :
    (o.elim (addLetter P) fun k =>
      gen (some k) * addLetter (a k) - addLetter (a k) * gen (some k)) ∈
        degreeGE (gradedPart K (Option (Fin n))) 1 :=
  degreeGE_antitone (by norm_num) (extDer_aux_mem a hP o)

/-- The extended derivation satisfies the Leibniz rule. -/
private theorem extDer_mul (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) (f g : Ass K (Option (Fin n))) :
    extDer a P (f * g) = f * extDer a P g + extDer a P f * g :=
  der_mul (extDer_aux_mem_one a hP) f g

/-- The extended derivation sends the new letter to `P`. -/
private theorem extDer_gen_none (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) : extDer a P (gen none) = addLetter P :=
  der_gen (extDer_aux_mem_one a hP) none

/-- The extended derivation sends the letter `some k` to the commutator with `a k`. -/
private theorem extDer_gen_some (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) (k : Fin n) :
    extDer a P (gen (some k)) =
      gen (some k) * addLetter (a k) - addLetter (a k) * gen (some k) :=
  der_gen (extDer_aux_mem_one a hP) (some k)

/-- The extended derivation raises degrees, when `P` starts in degree two. -/
private theorem raisesDegree_extDer (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) : RaisesDegree (extDer a P) := by
  classical
  refine Ass.mem_degreeGE_add_of_leibniz (extDer a P) (extDer_mul a hP) 1 fun o => ?_
  rw [extDer, der_gen (extDer_aux_mem_one a hP)]
  exact extDer_aux_mem a hP o

/-- The extended derivation restricts to the tangential derivation on the series without the new
letter. -/
private theorem extDer_addLetter (a : Fin n → Ass K (Fin n)) {P : Ass K (Fin n)}
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 2) (f : Ass K (Fin n)) :
    extDer a P (addLetter f) = addLetter (tupleDer a f) := by
  have key : extDer a P ∘ₗ addLetter = addLetter ∘ₗ tupleDer a := by
    refine linearMap_ext_of_lift_gen ?_ ?_ fun q => ?_
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact der_mem_degreeGE _ (addLetter_mem_degreeGE hg)
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact addLetter_mem_degreeGE (tupleDer_mem_degreeGE _ hg)
    induction q using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply,
        LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul, addLetter_one, tupleDer_one,
        map_zero, extDer, der_one (extDer_aux_mem_one a hP)]
    | grade1 l =>
      simp only [FreeAlgebra.lift_ι_apply, LinearMap.comp_apply]
      rw [addLetter_gen, extDer_gen_some a hP, tupleDer_gen, map_sub, addLetter_mul,
        addLetter_mul, addLetter_gen]
    | mul p q hp hq =>
      simp only [LinearMap.comp_apply, map_mul] at hp hq ⊢
      rw [addLetter_mul, extDer_mul a hP, hp, hq, tupleDer_mul, map_add, addLetter_mul,
        addLetter_mul]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  exact LinearMap.congr_fun key f

/-! ### Operators that lift tangential derivations -/

/-- An operator `T` on the series with one more letter lifts the tangential derivation of a tuple
`p` in `tder`, with value `P`, when it restricts to that derivation on the series without the new
letter and sends the new letter to the series `P`, without the new letter, whose class in `tr` is
the divergence of `p`. -/
private def IsLift (T : Module.End K (Ass K (Option (Fin n)))) (p : Fin n → Ass K (Fin n))
    (P : Ass K (Fin n)) : Prop :=
  p ∈ tder K n ∧ (∀ f, T (addLetter f) = addLetter (tupleDer p f)) ∧
    T (gen none) = addLetter P ∧ tr.mk P = div p

/-- The operators that lift tangential derivations form a Lie subalgebra: the value of a Lie
polynomial at such operators is such an operator. -/
private theorem exists_isLift_lift {N : Y → Module.End K (Ass K (Option (Fin n)))}
    (hN : ∀ y, ∃ p P, IsLift (N y) p P) {q : FreeAlgebra K Y}
    (hq : q ∈ LieSubalgebra.lieSpan K (FreeAlgebra K Y) (Set.range (FreeAlgebra.ι K))) :
    ∃ p P, IsLift (FreeAlgebra.lift K N q) p P := by
  induction hq using LieSubalgebra.lieSpan_induction with
  | mem q hq =>
    obtain ⟨y, rfl⟩ := hq
    rw [FreeAlgebra.lift_ι_apply]
    exact hN y
  | zero =>
    refine ⟨0, 0, Submodule.zero_mem _, fun f => ?_, ?_, ?_⟩
    · rw [map_zero, LinearMap.zero_apply, tupleDer_zero, LinearMap.zero_apply, map_zero]
    · rw [map_zero, LinearMap.zero_apply, map_zero]
    · rw [map_zero, map_zero]
  | add q q' _ _ hq hq' =>
    obtain ⟨p, P, hp, h1, h2, h3⟩ := hq
    obtain ⟨p', P', hp', h1', h2', h3'⟩ := hq'
    refine ⟨p + p', P + P', Submodule.add_mem _ hp hp', fun f => ?_, ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply, h1, h1', tupleDer_add, LinearMap.add_apply, map_add]
    · rw [map_add, LinearMap.add_apply, h2, h2', map_add]
    · rw [map_add, map_add, h3, h3']
  | smul c q _ hq =>
    obtain ⟨p, P, hp, h1, h2, h3⟩ := hq
    refine ⟨c • p, c • P, Submodule.smul_mem _ c hp, fun f => ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, h1, tupleDer_smul, LinearMap.smul_apply, map_smul]
    · rw [map_smul, LinearMap.smul_apply, h2, map_smul]
    · rw [map_smul, map_smul, h3]
  | lie q q' _ _ hq hq' =>
    obtain ⟨p, P, hp, h1, h2, h3⟩ := hq
    obtain ⟨p', P', hp', h1', h2', h3'⟩ := hq'
    obtain ⟨U, hU⟩ := tr.exists_tupleDer_lift p
    obtain ⟨U', hU'⟩ := tr.exists_tupleDer_lift p'
    refine ⟨tbr p p', tupleDer p P' - tupleDer p' P, tbr_mem_tder hp hp', fun f => ?_, ?_, ?_⟩
    · rw [Ring.lie_def, map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, h1', h1, h1, h1', tupleDer_tbr, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, map_sub]
    · rw [Ring.lie_def, map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, h2', h2, h1, h1', map_sub]
    · have hd := div_bracket (a := p) (b := p')
        (fun k => coeff_nil_of_mem_lie (mem_tder_iff.mp hp k).1)
        (fun k => coeff_nil_of_mem_lie (mem_tder_iff.mp hp' k).1)
      rw [map_sub, ← hU, ← hU', h3, h3', div_apply p, div_apply p', hU, hU']
      exact hd.symm

/-! ### A Lie series that almost commutes with a letter -/

/-- A Lie series without the term `x` whose commutator with the letter `x` starts in degree
`N + 1` starts in degree `N`. -/
private theorem mem_degreeGE_of_gen_mul_sub_mem [DecidableEq X] {q : Ass K X} (hq : q ∈ lie K X)
    {x : X} (hx : coeff [x] q = 0) {N : ℕ}
    (h : gen x * q - q * gen x ∈ degreeGE (gradedPart K X) (N + 1)) :
    q ∈ degreeGE (gradedPart K X) N := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  have hc : gen x * homComp w.length q = homComp w.length q * gen x := by
    refine Ass.ext fun v => ?_
    rw [coeff_gen_mul, coeff_mul_gen, Ass.coeff_homComp, Ass.coeff_homComp]
    by_cases hv : v.length = w.length + 1
    · have h1 := mem_degreeGE_iff_coeff.mp h v (by omega)
      rw [map_sub, coeff_gen_mul, coeff_mul_gen, sub_eq_zero] at h1
      have ht : v.tail.length = w.length := by rw [List.length_tail, hv]; rfl
      have hl : v.dropLast.length = w.length := by rw [List.length_dropLast, hv]; rfl
      rw [if_pos ht, if_pos hl]
      exact h1
    · have h1 : v.tail.length ≠ w.length ∨ v = [] := by
        cases v with
        | nil => exact Or.inr rfl
        | cons y v => left; simpa using hv
      have h2 : v.dropLast.length ≠ w.length ∨ v = [] := by
        cases v with
        | nil => exact Or.inr rfl
        | cons y v => left; simpa using hv
      rcases h1 with h1 | rfl
      · rcases h2 with h2 | rfl
        · rw [if_neg h1, if_neg h2, ite_self, ite_self]
        · simp
      · simp
  have h3 := (gen_mul_eq_mul_gen_iff_of_mem_lie (Ass.homComp_mem_lie hq w.length) x).mp hc
  have h4 : coeff [x] (homComp w.length q) = 0 := by
    rw [Ass.coeff_homComp]
    split_ifs
    · exact hx
    · rfl
  rw [h4, zero_smul] at h3
  have h5 := Ass.coeff_homComp w.length q w
  rw [if_pos rfl, h3, map_zero] at h5
  exact h5.symm

/-! ### The exponential of an operator that lifts a tangential derivation -/

/-- The series `∑ m, u ^ m P / (m + 1)!` for the tangential derivation `u` of the tuple `p`; for
`P = ∑ k, x_k (∂_k p_k)` its class in `tr` is `jac p`. -/
private noncomputable def jacSeries (p : Fin n → Ass K (Fin n)) (P : Ass K (Fin n)) :
    Ass K (Fin n) :=
  Ass.sum fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer p ^ m) P

/-- The powers of an operator that restricts to a tangential derivation on the series without
the new letter restrict to the powers of that derivation. -/
private theorem pow_apply_addLetter {T : Module.End K (Ass K (Option (Fin n)))}
    {p : Fin n → Ass K (Fin n)} (hT : ∀ f, T (addLetter f) = addLetter (tupleDer p f)) (k : ℕ)
    (f : Ass K (Fin n)) : (T ^ k) (addLetter f) = addLetter ((tupleDer p ^ k) f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, hT, ih, pow_succ, Module.End.mul_apply]

/-- The `k`-th power of a tangential derivation takes its values in the series that start in
degree `k`. -/
private theorem tupleDer_pow_mem (p : Fin n → Ass K (Fin n)) (k : ℕ) (f : Ass K (Fin n)) :
    (tupleDer p ^ k) f ∈ degreeGE (gradedPart K (Fin n)) k := by
  have h := tupleDer_pow_mem_degreeGE p k (Ass.mem_degreeGE_zero f)
  rwa [zero_add] at h

/-- The exponential of an operator that restricts to a tangential derivation on the series
without the new letter restricts to the tangential automorphism. -/
private theorem opExp_apply_addLetter {T : Module.End K (Ass K (Option (Fin n)))}
    {p : Fin n → Ass K (Fin n)} (hT : ∀ f, T (addLetter f) = addLetter (tupleDer p f))
    (f : Ass K (Fin n)) : opExp T (addLetter f) = addLetter (tanExp p f) := by
  have hs : ∀ k, (k.factorial : K)⁻¹ • (tupleDer p ^ k) f ∈
      degreeGE (gradedPart K (Fin n)) k :=
    fun k => Submodule.smul_mem _ _ (tupleDer_pow_mem p k f)
  rw [opExp_apply, tanExp_eq_opExp, opExp_apply,
    Ass.map_sum_of_filtered (fun m g hg => addLetter_mem_degreeGE hg) hs]
  congr 1
  funext k
  rw [pow_apply_addLetter hT, map_smul]

/-- The exponential of an operator that restricts to the tangential derivation `u` of `p` and
sends the new letter `e` to `P` sends `e` to `e + ∑ m, u ^ m P / (m + 1)!`. -/
private theorem opExp_apply_gen_none {T : Module.End K (Ass K (Option (Fin n)))}
    {p : Fin n → Ass K (Fin n)} {P : Ass K (Fin n)}
    (hT : ∀ f, T (addLetter f) = addLetter (tupleDer p f)) (he : T (gen none) = addLetter P)
    (hP : P ∈ degreeGE (gradedPart K (Fin n)) 1) :
    opExp T (gen none) = gen none + addLetter (jacSeries p P) := by
  have hpow : ∀ k, (T ^ (k + 1)) (gen none) = addLetter ((tupleDer p ^ k) P) := fun k => by
    rw [pow_succ, Module.End.mul_apply, he, pow_apply_addLetter hT]
  have hs : ∀ k, ((k + 1).factorial : K)⁻¹ • (tupleDer p ^ k) P ∈
      degreeGE (gradedPart K (Fin n)) k :=
    fun k => Submodule.smul_mem _ _ (tupleDer_pow_mem p k P)
  have hs' : ∀ k, (k.factorial : K)⁻¹ • (T ^ k) (gen none) ∈
      degreeGE (gradedPart K (Option (Fin n))) k := by
    intro k
    cases k with
    | zero => exact Ass.mem_degreeGE_zero _
    | succ k =>
      rw [hpow]
      refine Submodule.smul_mem _ _ (addLetter_mem_degreeGE ?_)
      have h := tupleDer_pow_mem_degreeGE p k hP
      rwa [add_comm] at h
  rw [opExp_apply, Ass.sum_eq_add_sum_succ hs', jacSeries,
    Ass.map_sum_of_filtered (fun m g hg => addLetter_mem_degreeGE hg) hs]
  simp only [hpow, map_smul]
  simp

/-- The class in `tr` of `∑ m, u ^ m P / (m + 1)!` depends only on the class of `P`. -/
private theorem tr.mk_jacSeries_congr [CharZero K] (p : Fin n → Ass K (Fin n))
    {P P' : Ass K (Fin n)} (h : tr.mk P = tr.mk P') :
    tr.mk (jacSeries p P) = tr.mk (jacSeries p P') := by
  obtain ⟨U, hU⟩ := tr.exists_tupleDer_lift p
  have hUm : ∀ (m : ℕ) (f : Ass K (Fin n)), tr.mk ((tupleDer p ^ m) f) = (U ^ m) (tr.mk f) := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hU, ih]
  have hs : ∀ (R : Ass K (Fin n)) (m : ℕ), ((m + 1).factorial : K)⁻¹ • (tupleDer p ^ m) R ∈
      degreeGE (gradedPart K (Fin n)) m :=
    fun R m => Submodule.smul_mem _ _ (tupleDer_pow_mem p m R)
  rw [← sub_eq_zero, ← map_sub]
  apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
  intro N
  refine ⟨_, Submodule.sub_mem _ (sum_sub_partial_mem_degreeGE (hs P) N)
    (sum_sub_partial_mem_degreeGE (hs P') N), ?_⟩
  simp only [jacSeries, map_sub, map_sum, map_smul, hUm, h]
  abel

/-! ### Divergences -/

/-- For a tuple `p` in `tder`, the series `∑ k, x_k (∂_k p_k)` starts in degree two. -/
private theorem sum_gen_mul_partialDeriv_mem_two {p : Fin n → Ass K (Fin n)}
    (hp : p ∈ tder K n) :
    ∑ k, gen k * partialDeriv k (p k) ∈ degreeGE (gradedPart K (Fin n)) 2 := by
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 : partialDeriv k (p k) ∈ degreeGE (gradedPart K (Fin n)) 1 := by
    rw [mem_degreeGE_one_iff, Ass.coeff_partialDeriv]
    exact (mem_tder_iff.mp hp k).2
  have h2 := mul_mem_degreeGE (gen_mem_degreeGE_one k) h1
  exact h2

/-- If the members of a tuple `r` start in degree `N`, so does `∑ k, x_k (∂_k r_k)`. -/
private theorem sum_gen_mul_partialDeriv_mem {r : Fin n → Ass K (Fin n)} {N : ℕ}
    (hr : ∀ k, r k ∈ degreeGE (gradedPart K (Fin n)) N) :
    ∑ k, gen k * partialDeriv k (r k) ∈ degreeGE (gradedPart K (Fin n)) N := by
  refine Submodule.sum_mem _ fun k _ => ?_
  cases N with
  | zero => exact Ass.mem_degreeGE_zero _
  | succ N =>
    exact degreeGE_antitone (by omega)
      (mul_mem_degreeGE (gen_mem_degreeGE_one k) (partialDeriv_mem_degreeGE k (hr k)))

/-! ### The cocycle condition -/

variable [CharZero K]

/-- The cocycle condition `j(g h) = j(g) + g · j(h)`. -/
theorem jac_of_tanExp_eq_mul {a b c : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (hb : b ∈ tder K n) (hc : c ∈ tder K n) (h : tanExp c = tanExp a * tanExp b) :
    jac c = jac a + tr.map (tanExp a) (jac b) := by
  classical
  have hDa := sum_gen_mul_partialDeriv_mem_two ha
  have hDb := sum_gen_mul_partialDeriv_mem_two hb
  generalize hDa' : ∑ k, gen k * partialDeriv k (a k) = Da at hDa
  generalize hDb' : ∑ k, gen k * partialDeriv k (b k) = Db at hDb
  have hja : jac a = tr.mk (jacSeries a Da) := by rw [← hDa']; rfl
  have hjb : jac b = tr.mk (jacSeries b Db) := by rw [← hDb']; rfl
  -- the derivations of `a`, `b` extended to the series with one more letter
  let N : Fin 2 → Module.End K (Ass K (Option (Fin n))) := ![extDer a Da, extDer b Db]
  let M : Fin 2 → Module.End K (Ass K (Fin n)) := ![tupleDer a, tupleDer b]
  have hN : ∀ y, RaisesDegree (N y) := by
    intro y
    fin_cases y
    · exact raisesDegree_extDer a hDa
    · exact raisesDegree_extDer b hDb
  have hM : ∀ y, RaisesDegree (M y) := by
    intro y
    fin_cases y
    · exact raisesDegree_tupleDer a
    · exact raisesDegree_tupleDer b
  have hNM : ∀ y f, N y (addLetter f) = addLetter (M y f) := by
    intro y f
    fin_cases y
    · exact extDer_addLetter a hDa f
    · exact extDer_addLetter b hDb f
  have hlift : ∀ y, ∃ p P, IsLift (N y) p P := by
    intro y
    fin_cases y
    · exact ⟨a, Da, ha, extDer_addLetter a hDa, extDer_gen_none a hDa,
        by rw [div_apply, hDa']⟩
    · exact ⟨b, Db, hb, extDer_addLetter b hDb, extDer_gen_none b hDb,
        by rw [div_apply, hDb']⟩
  -- the Campbell–Hausdorff series
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Ass K (Fin 2), Λ = ch (gen 0) (gen 1) := ⟨_, rfl⟩
  have hΛlie : Λ ∈ lie K (Fin 2) := hΛ ▸ ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hΛ1 : Λ ∈ degreeGE (gradedPart K (Fin 2)) 1 :=
    mem_degreeGE_one_iff.mpr (hΛ ▸ coeff_nil_ch _ _)
  -- its value at the derivations of `a` and `b` is the derivation of `c`
  have hU : opEval Λ M = tupleDer c := by
    refine opExp_injOn (raisesDegreeBy_opEval hM hΛ1) (raisesDegree_tupleDer c) ?_
    rw [hΛ, opExp_opEval_ch hM, ← tanExp_eq_opExp, h]
    rfl
  have hC : ∀ f, opEval Λ N (addLetter f) = addLetter (tupleDer c f) := fun f => by
    rw [opEval_apply_of_intertwine (fun m g hg => addLetter_mem_degreeGE hg) hN hM hNM, hU]
  have hCraise : RaisesDegree (opEval Λ N) := raisesDegreeBy_opEval hN hΛ1
  -- the parts of each degree lift tangential derivations
  choose p P hpP using fun d => exists_isLift_lift hlift (mem_lie_iff.mp hΛlie d)
  have hT : ∀ (d : ℕ) (g : Ass K (Option (Fin n))) {m : ℕ},
      g ∈ degreeGE (gradedPart K (Option (Fin n))) m →
      FreeAlgebra.lift K N (component (gradedPart K (Fin 2)) d Λ) g ∈
        degreeGE (gradedPart K (Option (Fin n))) (m + d) :=
    fun d g m hg => lift_apply_mem_degreeGE hN (Ass.component_mem d Λ) hg
  have hP : ∀ d, P d ∈ degreeGE (gradedPart K (Fin n)) d := fun d => by
    apply mem_degreeGE_of_addLetter
    rw [← (hpP d).2.2.1]
    exact degreeGE_antitone (by omega) (hT d _ (gen_mem_degreeGE_one none))
  have hCe : opEval Λ N (gen none) = addLetter (Ass.sum P) := by
    rw [opEval_apply hN, Ass.map_sum_of_filtered (fun m g hg => addLetter_mem_degreeGE hg) hP]
    congr 1
    funext d
    exact (hpP d).2.2.1
  have hQ2 : Ass.sum P ∈ degreeGE (gradedPart K (Fin n)) 2 := by
    apply mem_degreeGE_of_addLetter
    rw [← hCe]
    exact hCraise 1 _ (gen_mem_degreeGE_one none)
  -- the class of the value at the new letter is the divergence of `c`
  have hQc : tr.mk (Ass.sum P) = tr.mk (∑ k, gen k * partialDeriv k (c k)) := by
    rw [← sub_eq_zero, ← map_sub]
    apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
    intro L
    obtain ⟨r, hr⟩ : ∃ r : Fin n → Ass K (Fin n), r = c - ∑ d ∈ Finset.range L, p d :=
      ⟨_, rfl⟩
    have hrt : r ∈ tder K n :=
      hr ▸ Submodule.sub_mem _ hc (Submodule.sum_mem _ fun d _ => (hpP d).1)
    have hrk : ∀ k, r k ∈ degreeGE (gradedPart K (Fin n)) L := by
      intro k
      refine mem_degreeGE_of_gen_mul_sub_mem (mem_tder_iff.mp hrt k).1
        (mem_tder_iff.mp hrt k).2 ?_
      apply mem_degreeGE_of_addLetter
      have e : gen k * r k - r k * gen k =
          tupleDer c (gen k) - ∑ d ∈ Finset.range L, tupleDer (p d) (gen k) := by
        simp only [hr, tupleDer_gen, Pi.sub_apply, Finset.sum_apply, mul_sub, sub_mul,
          Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
        abel
      rw [e, map_sub, map_sum, ← hC]
      simp only [← (hpP _).2.1]
      rw [opEval_apply hN]
      have h1 := sum_sub_partial_mem_degreeGE_add (le_refl 1)
        (s := fun d => FreeAlgebra.lift K N (component (gradedPart K (Fin 2)) d Λ)
          (addLetter (gen k))) (d := 1)
        (fun d => by
          rw [mul_one]
          exact hT d _ (addLetter_mem_degreeGE (gen_mem_degreeGE_one k))) L
      rwa [mul_one, add_comm] at h1
    refine ⟨(Ass.sum P - ∑ d ∈ Finset.range L, P d) - ∑ k, gen k * partialDeriv k (r k),
      Submodule.sub_mem _ (sum_sub_partial_mem_degreeGE hP L) (sum_gen_mul_partialDeriv_mem hrk),
      ?_⟩
    have e1 : div r = div c - ∑ d ∈ Finset.range L, div (p d) := by rw [hr, map_sub, map_sum]
    have e2 : tr.mk (∑ d ∈ Finset.range L, P d) = ∑ d ∈ Finset.range L, div (p d) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun d _ => (hpP d).2.2.2
    rw [map_sub, map_sub, map_sub, ← div_apply c, ← div_apply r, e1, e2]
    abel
  -- exponentials
  have hexp : opExp (opEval Λ N) = opExp (N 0) * opExp (N 1) := hΛ ▸ opExp_opEval_ch hN
  have h1 := opExp_apply_gen_none hC hCe (degreeGE_antitone (by norm_num) hQ2)
  have h2 := opExp_apply_gen_none (extDer_addLetter b hDb) (extDer_gen_none b hDb)
    (degreeGE_antitone (by norm_num) hDb)
  have h3 := opExp_apply_gen_none (extDer_addLetter a hDa) (extDer_gen_none a hDa)
    (degreeGE_antitone (by norm_num) hDa)
  have h4 := opExp_apply_addLetter (extDer_addLetter a hDa) (jacSeries b Db)
  have key : jacSeries c (Ass.sum P) = jacSeries a Da + tanExp a (jacSeries b Db) := by
    apply addLetter_injective
    have h5 := LinearMap.congr_fun hexp (gen none)
    rw [Module.End.mul_apply, h1] at h5
    change _ = opExp (extDer a Da) (opExp (extDer b Db) (gen none)) at h5
    rw [h2, map_add, h3, h4, add_assoc] at h5
    rw [map_add]
    exact add_left_cancel h5
  -- conclusion
  obtain ⟨E, hE⟩ := tr.exists_tanExp_lift a
  have hker : trKer K (Fin n) ≤ LinearMap.ker (tr.mk ∘ₗ tanExp a) := by
    intro f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hE, tr.mk_eq_zero_iff.mpr hf, map_zero]
  have hjc : jac c = tr.mk (jacSeries c (Ass.sum P)) := (tr.mk_jacSeries_congr c hQc).symm
  rw [hjc, key, map_add, hja, hjb, tr.map_mk hker]

end KV
