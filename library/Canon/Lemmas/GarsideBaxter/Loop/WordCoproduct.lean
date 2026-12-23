/-
Components of the coproduct of a word in the affine raising generators.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineDatum
import Canon.Lemmas.QuantumAffine.TensorCongruence
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The coproduct of a word in the affine raising generators

For operators `E` on `V` and `F`, `K` on a weighted space `W`, put
`M_b a = E a ⊗ K a + b ^ [a = 0] • (1 ⊗ F a)`.  On `v ⊗ u`, `u` a weight vector, the words of `M_b`
have the component `E(T x) v ⊗ u` along `u` and `E(T (derL a x)) v ⊗ F a u` along `F a u`, `T` the
diagonal operator of the weight of `u`.  So if they vanish for every `b`, so do these components.

## Main statements

* `GarsideBaxter.Loop.eval_charTwist_eq_zero`.
* `GarsideBaxter.Loop.eval_charTwist_derL_eq_zero`.
-/

open QuantumGroup Finsupp TensorProduct
open _root_.QuantumAffine (endTensor)

namespace GarsideBaxter.Loop

variable {I : Type}

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The image of the weight of a word in the root lattice of the finite datum. -/
noncomputable def wordRoot (w : List (Option I)) : I → ℤ :=
  (w.map (affineRoot C)).sum

/-- The diagonal operator of a weight `y` on combinations of words. -/
noncomputable def charTwist (y : I → ℤ) :
    (List (Option I) →₀ ℂ) →ₗ[ℂ] (List (Option I) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun w => ((q ^ C.form (wordRoot C w) y : ℂˣ) : ℂ) • single w 1

/-- The diagonal operator on a word. -/
theorem charTwist_single (y : I → ℤ) (w : List (Option I)) (c : ℂ) :
    charTwist C q y (single w c) =
      single w (c * ((q ^ C.form (wordRoot C w) y : ℂˣ) : ℂ)) := by
  simp [charTwist]

/-- The diagonal operator past a letter. -/
theorem charTwist_consL (y : I → ℤ) (a : Option I) (x : List (Option I) →₀ ℂ) :
    charTwist C q y (Words.consL a x) =
      ((q ^ C.form (affineRoot C a) y : ℂˣ) : ℂ) • Words.consL a (charTwist C q y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx', smul_add]
  | single w c =>
    simp only [Words.consL_single, charTwist_single, smul_single, smul_eq_mul, wordRoot,
      List.map_cons, List.sum_cons, C.form_add_left, zpow_add, Units.val_mul]
    congr 1
    ring

/-- The letters of `V ⊗ W`, the second factor scaled by `b` at the node `0`. -/
noncomputable def tensorLetter {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (E : Option I → Module.End ℂ V) (F K : Option I → Module.End ℂ W) (b : ℂ)
    (a : Option I) : Module.End ℂ (V ⊗[ℂ] W) :=
  endTensor ℂ V W (E a) (K a) + b ^ List.count none [a] • endTensor ℂ V W 1 (F a)

variable {C q} {hC : C.IsFiniteType} {hind : C.IsIndecomposable}
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {E : Option I → Module.End ℂ V} {F K : Option I → Module.End ℂ W}
  {Wt : (I → ℤ) → Submodule ℂ W}
  (hF : ∀ a y, ∀ u ∈ Wt y, F a u ∈ Wt (y + C.toWeight (affineRoot C a)))
  (hK : ∀ a y, ∀ u ∈ Wt y, K a u = ((q ^ C.form (affineRoot C a) y : ℂˣ) : ℂ) • u)

omit [DecidableEq I] in
/-- A vector-valued polynomial that vanishes at every unit has all coefficients zero. -/
theorem eq_zero_of_forall_sum_pow_smul_eq_zero {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    {S : Finset ι} (d : ι → ℕ) (hd : Set.InjOn d S) (X : ι → E)
    (h : ∀ a : ℂˣ, ∑ p ∈ S, (a : ℂ) ^ d p • X p = 0) {p : ι} (hp : p ∈ S) : X p = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (X p)).1 fun f => ?_
  set P : Polynomial ℂ := ∑ p ∈ S, Polynomial.C (f (X p)) * Polynomial.X ^ d p
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <| Set.Infinite.mono
    (s := {x : ℂ | x ≠ 0}) (fun x hx => by
      have := congrArg f (h (Units.mk0 x hx))
      simp only [map_sum, map_smul, map_zero, smul_eq_mul, Units.val_mk0] at this
      change P.eval x = 0
      rw [← this, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun r _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm])
    (Set.Finite.infinite_compl (Set.finite_singleton (0 : ℂ)))
  have := congrArg (Polynomial.coeff · (d p)) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rwa [Finset.sum_eq_single p (fun r hr hrp => if_neg fun e => hrp (hd hp hr e).symm)
    (absurd hp ·), if_pos rfl] at this

include hF in
/-- The weight of a word applied to a weight vector. -/
theorem prod_map_mem (z : List (Option I)) {y : I → ℤ} {u : W} (hu : u ∈ Wt y) :
    (z.map F).prod u ∈ Wt (y + C.toWeight (wordRoot C z)) := by
  induction z with
  | nil => simpa [wordRoot, C.toWeight_zero] using hu
  | cons a z ih =>
    have h := hF a _ _ ih
    simpa [wordRoot, C.toWeight_add, add_assoc, add_comm, add_left_comm] using h

variable (hC hind)

/-- What is left of the word coproduct after its first two components. -/
noncomputable def coproductRest (E : Option I → Module.End ℂ V)
    (F K : Option I → Module.End ℂ W) (y : I → ℤ) (v : V) (u : W) :
    (List (Option I) →₀ ℂ) →ₗ[ℂ] (ℂˣ → V ⊗[ℂ] W) where
  toFun x b := Words.eval (tensorLetter E F K b) x (v ⊗ₜ u) -
    (Words.eval E (charTwist C q y x) v ⊗ₜ u +
      ∑ a, (b : ℂ) ^ List.count none [a] •
        (Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a x)) v ⊗ₜ F a u))
  map_add' x x' := funext fun b => by
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, smul_add,
      Finset.sum_add_distrib, Pi.add_apply]
    abel
  map_smul' c x := funext fun b => by
    simp only [map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul', RingHom.id_apply,
      Pi.smul_apply, smul_comm ((b : ℂ) ^ _) c, ← Finset.smul_sum, ← smul_add, ← smul_sub]

variable (F) in
/-- The functions of `b` carried by the words of length at least two in the second factor. -/
noncomputable def longPart (u : W) : Submodule ℂ (ℂˣ → V ⊗[ℂ] W) :=
  Submodule.span ℂ {f | ∃ z : List (Option I), 2 ≤ z.length ∧ ∃ v' : V,
    f = fun b : ℂˣ => (b : ℂ) ^ z.count none • (v' ⊗ₜ (z.map F).prod u)}

include hF hK in
/-- Past the first two components the coproduct of a word has only long words in the second
factor. -/
theorem coproductRest_mem {y : I → ℤ} {u : W} (hu : u ∈ Wt y) (v : V)
    (x : List (Option I) →₀ ℂ) :
    coproductRest (q := q) hC hind E F K y v u x ∈ longPart F u := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add]; exact add_mem hx hx'
  | single w c =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul]
    refine Submodule.smul_mem _ c ?_
    clear c
    induction w with
    | nil =>
      have h : coproductRest (q := q) hC hind E F K y v u (single ([] : List (Option I)) 1) =
          0 := by
        funext b
        simp [coproductRest, Words.eval_single, charTwist_single, wordRoot, Words.derL_single,
          Words.derLWord, C.form_zero_left]
      rw [h]
      exact zero_mem _
    | cons j w ih =>
      have key : (fun b : ℂˣ => tensorLetter E F K (b : ℂ) j
            (coproductRest (q := q) hC hind E F K y v u (single w 1) b)) ∈ longPart F u := by
        generalize coproductRest (q := q) hC hind E F K y v u (single w 1) = f at ih
        induction ih using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨z, hz, v', rfl⟩ := hf
          have h1 : (fun b : ℂˣ => tensorLetter E F K (b : ℂ) j
                ((b : ℂ) ^ z.count none • (v' ⊗ₜ (z.map F).prod u))) =
              ((q ^ C.form (affineRoot C j) (y + C.toWeight (wordRoot C z)) : ℂˣ) : ℂ) •
                  (fun b : ℂˣ => (b : ℂ) ^ z.count none • (E j v' ⊗ₜ (z.map F).prod u)) +
                fun b : ℂˣ => (b : ℂ) ^ (j :: z).count none • (v' ⊗ₜ ((j :: z).map F).prod u) := by
            funext b
            have hc : (j :: z).count none = z.count none + List.count none [j] := by
              rw [← List.singleton_append, List.count_append, add_comm]
            simp only [tensorLetter, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              _root_.QuantumAffine.endTensor_apply, TensorProduct.map_tmul, Module.End.one_apply,
              hK j _ _ (prod_map_mem hF z hu), Pi.add_apply, Pi.smul_apply,
              TensorProduct.tmul_smul, smul_add, smul_smul, hc, pow_add, List.map_cons,
              List.prod_cons, Module.End.mul_apply]
            rw [mul_comm ((b : ℂ) ^ z.count none)]
          rw [h1]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, _, rfl⟩))
            (Submodule.subset_span ⟨j :: z, by simp only [List.length_cons]; omega, _, rfl⟩)
        | zero =>
          convert (longPart (V := V) F u).zero_mem using 1
          funext b; simp
        | add f g _ _ hf hg =>
          convert add_mem hf hg using 1
          funext b; simp
        | smul c f _ hf =>
          convert (longPart (V := V) F u).smul_mem c hf using 1
          funext b; simp
      set x := single w (1 : ℂ)
      rw [show single (j :: w) (1 : ℂ) = Words.consL j x by simp [x]]
      set D := fun a => Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a x)) v
      have hnew : coproductRest (q := q) hC hind E F K y v u (Words.consL j x) =
          (fun b : ℂˣ => tensorLetter E F K (b : ℂ) j
            (coproductRest (q := q) hC hind E F K y v u x b)) +
          ∑ a, fun b : ℂˣ => (b : ℂ) ^ [j, a].count none • (D a ⊗ₜ ([j, a].map F).prod u) := by
        funext b
        have hc : ∀ a, [j, a].count none = List.count none [j] + List.count none [a] := fun a => by
          rw [show [j, a] = [j] ++ [a] from rfl, List.count_append]
        have hKu := hK j y u hu
        have hKa : ∀ a, K j (F a u) = ((q ^ C.form (affineRoot C j) y : ℂˣ) : ℂ) •
            ((q ^ (affineDatum hC hind).pairing a j : ℂˣ) : ℂ) • F a u := fun a => by
          rw [hK j _ _ (hF a y u hu), C.form_add_right, Words.pairing_comm, affineDatum_pairing,
            zpow_add, Units.val_mul, smul_smul]
        set c := ((q ^ C.form (affineRoot C j) y : ℂˣ) : ℂ)
        set X := Words.eval E (charTwist C q y x) v
        have hD : ∀ a, Words.eval E (charTwist C q y
              (Words.derL q (affineDatum hC hind) a (Words.consL j x))) v =
            (if j = a then X else 0) +
              (((q ^ (affineDatum hC hind).pairing a j : ℂˣ) : ℂ) * c) • E j (D a) := fun a => by
          rw [Words.derL_consL]
          split_ifs <;>
            simp [charTwist_consL, Words.eval_consL, Module.End.mul_apply, smul_smul, X, D, c]
        have hX : Words.eval E (charTwist C q y (Words.consL j x)) v = c • E j X := by
          simp [charTwist_consL, Words.eval_consL, Module.End.mul_apply, X, c]
        simp only [coproductRest, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
          hD, hX, Words.eval_consL, Module.End.mul_apply, map_sub, map_add, map_smul, map_sum,
          tensorLetter, LinearMap.add_apply, LinearMap.smul_apply,
          _root_.QuantumAffine.endTensor_apply, TensorProduct.map_tmul, Module.End.one_apply, hKu,
          hKa, TensorProduct.tmul_smul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
          TensorProduct.ite_tmul, smul_ite, smul_zero, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc, pow_add, smul_smul, smul_add,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm,
          D, X]
        abel
      rw [hnew]
      refine add_mem key (sum_mem fun a _ => Submodule.subset_span ⟨[j, a], by simp, _, rfl⟩)

include hC in
/-- The weight and the number of letters `0` determine a word of length at most one. -/
theorem eq_of_wordRoot_eq {z z₀ : List (Option I)} (h₀ : z₀.length ≤ 1)
    (hn : z.count none = z₀.count none)
    (hr : C.toWeight (wordRoot C z) = C.toWeight (wordRoot C z₀)) : z = z₀ := by
  have hlen : ∀ w : List (Option I), (w.length : ℤ) = w.count none +
      ∑ i, (wordRoot C w i + (w.count none : ℤ) * C.highestRoot i) := by
    intro w
    induction w with
    | nil => simp [wordRoot]
    | cons a w ih =>
      simp only [wordRoot] at ih
      cases a with
      | none =>
        have hs : ∀ i, -C.highestRoot i + (List.map (affineRoot C) w).sum i +
            ((w.count none : ℤ) + 1) * C.highestRoot i = (List.map (affineRoot C) w).sum i +
            (w.count none : ℤ) * C.highestRoot i := fun i => by ring
        simp only [wordRoot, affineRoot, List.map_cons, List.sum_cons, List.count_cons_self,
          List.length_cons, Pi.add_apply, Pi.neg_apply, Nat.cast_succ, hs]
        linarith
      | some j =>
        simp only [wordRoot, affineRoot, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_succ, List.count_cons_of_ne (Option.some_ne_none j), Pi.add_apply, add_assoc,
          Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true] at *
        linarith
  have hroot := hC.toWeight_injective hr
  have hl : z.length = z₀.length := by
    have h1 := hlen z
    rw [hn, hroot, ← hlen z₀] at h1
    exact_mod_cast h1
  match z₀, z, h₀, hl with
  | [], [], _, _ => rfl
  | [a], [a'], _, _ =>
    cases a with
    | none => cases a' with
      | none => rfl
      | some j' => simp at hn
    | some j => cases a' with
      | none => simp at hn
      | some j' =>
        simp only [wordRoot, affineRoot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero] at hroot
        by_contra h
        have := congrFun hroot j
        simp [show j ≠ j' by rintro rfl; exact h rfl] at this

variable {hC hind}

include hC hF hK in
/-- Vanishing of all the twisted words kills a component that a functional separates by weight. -/
theorem component_eq_zero {y : I → ℤ} {u : W} (hu : u ∈ Wt y) (v : V) {x : List (Option I) →₀ ℂ}
    (hx : ∀ b : ℂˣ, Words.eval (tensorLetter E F K b) x (v ⊗ₜ u) = 0)
    {z₀ : List (Option I)} (h₀ : z₀.length ≤ 1) {φ : W →ₗ[ℂ] ℂ}
    (hφ : ∀ y' ≠ y + C.toWeight (wordRoot C z₀), ∀ w ∈ Wt y', φ w = 0)
    (hne : φ ((z₀.map F).prod u) = 1) :
    (z₀ = [] → Words.eval E (charTwist C q y x) v = 0) ∧
      ∀ a, z₀ = [a] →
        Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a x)) v = 0 := by
  set n₀ := z₀.count none with hn₀
  set ev : (ℕ →₀ V) →ₗ[ℂ] (ℂˣ → V) :=
    Finsupp.lsum ℂ fun n => LinearMap.pi fun b : ℂˣ => (b : ℂ) ^ n • LinearMap.id with hev
  set T := (Finsupp.supported V ℂ {n : ℕ | n ≠ n₀}).map ev
  set P : (ℂˣ → V ⊗[ℂ] W) →ₗ[ℂ] (ℂˣ → V) := LinearMap.pi fun b =>
    ((TensorProduct.rid ℂ V).toLinearMap ∘ₗ LinearMap.lTensor V φ) ∘ₗ LinearMap.proj b with hP
  have hP' : ∀ (f : ℂˣ → V ⊗[ℂ] W) b, P f b = TensorProduct.rid ℂ V (LinearMap.lTensor V φ (f b)) :=
    fun f b => rfl
  have hzero : ∀ z : List (Option I), z ≠ z₀ → z.count none = n₀ → φ ((z.map F).prod u) = 0 :=
    fun z hz hn => hφ _ (fun he => hz (eq_of_wordRoot_eq hC h₀ hn (add_left_cancel he))) _
      (prod_map_mem hF z hu)
  -- a term of a word other than `z₀`
  have hterm : ∀ z : List (Option I), z ≠ z₀ → ∀ v' : V,
      P (fun b : ℂˣ => (b : ℂ) ^ z.count none • (v' ⊗ₜ (z.map F).prod u)) ∈ T := by
    intro z hz v'
    refine ⟨if z.count none = n₀ then 0 else single (z.count none) (φ ((z.map F).prod u) • v'),
      ?_, ?_⟩
    · split_ifs with h
      · exact zero_mem _
      · exact Finsupp.single_mem_supported ℂ _ h
    · funext b
      split_ifs with h <;> simp [hP', hev, smul_smul, mul_comm]
      simp [hzero z hz h]
  have hR : P (coproductRest (q := q) hC hind E F K y v u x) ∈ T := by
    have h := Submodule.mem_map_of_mem (f := P) (coproductRest_mem hC hind hF hK hu v x (E := E))
    rw [longPart, Submodule.map_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨z, hz, v', rfl⟩, rfl⟩
    exact hterm z (by rintro rfl; omega) v'
  have hsum : coproductRest (q := q) hC hind E F K y v u x =
      -((fun b : ℂˣ => (b : ℂ) ^ ([] : List (Option I)).count none •
          (Words.eval E (charTwist C q y x) v ⊗ₜ (([] : List (Option I)).map F).prod u)) +
        ∑ a, fun b : ℂˣ => (b : ℂ) ^ List.count none [a] •
          (Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a x)) v ⊗ₜ
            ([a].map F).prod u)) := by
    funext b
    simp [coproductRest, hx b]
  rw [hsum, map_neg, Submodule.neg_mem_iff, map_add, map_sum] at hR
  -- the part along `z₀` is a monomial of degree `n₀`
  have hend : ∀ X : V, P (fun b : ℂˣ => (b : ℂ) ^ n₀ • (X ⊗ₜ (z₀.map F).prod u)) ∈ T → X = 0 := by
    rintro X ⟨p, hp, hpX⟩
    have h0 : p - single n₀ X = 0 := Finsupp.ext fun n => by
      by_cases hn : n ∈ (p - single n₀ X).support
      swap
      · exact Finsupp.notMem_support_iff.1 hn
      refine eq_zero_of_forall_sum_pow_smul_eq_zero id Function.injective_id.injOn
        (p - single n₀ X) (fun b => ?_) hn
      have h := congrFun hpX b
      rw [← sub_eq_zero] at h
      change (p - single n₀ X).sum (fun n z => (b : ℂ) ^ n • z) = 0
      refine Eq.trans ?_ h
      rw [Finsupp.sum_sub_index (fun _ _ _ => smul_sub _ _ _),
        show (single n₀ X).sum (fun n z => (b : ℂ) ^ n • z) = (b : ℂ) ^ n₀ • X from
          Finsupp.sum_single_index (smul_zero _)]
      simp [hP', hev, Finsupp.sum, hne, LinearMap.pi_apply, Finset.sum_apply]
    have hpn : p n₀ = 0 := (Finsupp.mem_supported' ℂ p).1 hp n₀ (by simp)
    simpa [hpn] using DFunLike.congr_fun h0 n₀
  refine ⟨fun h => hend _ ?_, fun a h => hend _ ?_⟩
  · subst h
    refine (Submodule.add_mem_iff_left _ (sum_mem fun a _ => hterm [a] (by simp) _)).1 hR
  · have h1 := hterm [] (by rw [h]; simp) (Words.eval E (charTwist C q y x) v)
    rw [Submodule.add_mem_iff_right _ h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hR
    have hrest := fun a' (ha' : a' ∈ Finset.univ.erase a) => hterm [a'] (by
      rw [h]; simpa using Finset.ne_of_mem_erase ha')
      (Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a' x)) v)
    rw [Submodule.add_mem_iff_left _ (sum_mem hrest)] at hR
    subst h
    exact hR

omit [Fintype I] [DecidableEq I] in
/-- A weight vector outside zero has a functional that is `1` on it and zero on the other
weights. -/
theorem exists_weight_functional (hWt : iSupIndep Wt) {y : I → ℤ} {w : W} (hw : w ∈ Wt y)
    (hne : w ≠ 0) : ∃ φ : W →ₗ[ℂ] ℂ, (∀ y' ≠ y, ∀ w' ∈ Wt y', φ w' = 0) ∧ φ w = 1 := by
  have hnot : w ∉ ⨆ (y' : I → ℤ) (_ : y' ≠ y), Wt y' := fun h =>
    hne (Submodule.disjoint_def.1 (hWt y) w hw h)
  obtain ⟨f, hf, hfm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨(f w)⁻¹ • f, fun y' hy' w' hw' => ?_, by simp [hf]⟩
  have h : f w' ∈ Submodule.map f (⨆ (y' : I → ℤ) (_ : y' ≠ y), Wt y') :=
    Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem y' (Submodule.mem_iSup_of_mem hy' hw'))
  rw [hfm, Submodule.mem_bot] at h
  simp [h]

variable (hWt : iSupIndep Wt)
include hWt hF hK

include hC hind in
/-- **The component along `u`.** -/
theorem eval_charTwist_eq_zero {y : I → ℤ} {u : W} (hu : u ∈ Wt y) (hne : u ≠ 0) (v : V)
    {x : List (Option I) →₀ ℂ}
    (hx : ∀ b : ℂˣ, Words.eval (tensorLetter E F K b) x (v ⊗ₜ u) = 0) :
    Words.eval E (charTwist C q y x) v = 0 := by
  obtain ⟨φ, hφ, h1⟩ := exists_weight_functional hWt hu hne
  exact (component_eq_zero (hind := hind) (hC := hC) hF hK hu v hx (z₀ := []) (by simp)
    (by simpa [wordRoot, C.toWeight_zero] using hφ) (by simpa using h1)).1 rfl

/-- **The component along `F a u`.** -/
theorem eval_charTwist_derL_eq_zero {y : I → ℤ} {u : W} (hu : u ∈ Wt y) (a : Option I)
    (hne : F a u ≠ 0) (v : V) {x : List (Option I) →₀ ℂ}
    (hx : ∀ b : ℂˣ, Words.eval (tensorLetter E F K b) x (v ⊗ₜ u) = 0) :
    Words.eval E (charTwist C q y (Words.derL q (affineDatum hC hind) a x)) v = 0 := by
  obtain ⟨φ, hφ, h1⟩ := exists_weight_functional hWt (hF a y u hu) hne
  exact (component_eq_zero hF hK hu v hx (z₀ := [a]) (by simp)
    (by simpa [wordRoot] using hφ) (by simpa using h1)).2 a rfl

end GarsideBaxter.Loop
