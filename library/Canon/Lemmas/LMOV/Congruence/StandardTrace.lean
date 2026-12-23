/-
The trace that reads the coefficient of `1`, and its Casimir sum.
-/
import Canon.Lemmas.LMOV.Congruence.PermCrossing
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook

/-!
# The standard trace and the Casimir sum

The lifts `X_w` of the permutations are a spanning family of the Hecke algebra, dual to the family
`X_(w⁻¹)` under the trace with Markov parameter `0`.  So this trace identifies the algebra with
its linear dual, trace functionals with multiples by central elements, and the Casimir sum
`∑ X_w g X_(w⁻¹)` is central.  At an admissible parameter the trace of `casimir g * h` is the
trace of `x ↦ g x h` on the algebra: the sum over the diagrams of the products of the block
traces of `g` and `h`.

## Main results

* `stdTrace_permCross_mul`: the dual families.
* `casimir_commute`: the Casimir sum is central.
* `map_stdTrace_casimir_mul`: the formula with block traces.
* `exists_central_forall_eq_stdTrace`: trace functionals.
* `exists_forall_center_eq_stdTrace`: functionals on the centre, over a principal ideal domain.
* `exists_forall_trace_eq_mul`: congruences on the centre hold for all traces with one element.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep HeckeAlgebraB.Induced Garside.Perm YoungDiagram

/-! ### Lifts of permutations at a parameter `t` -/

section Lifts

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The lift of a longer product with an adjacent transposition on the left. -/
theorem genT_mul_permT_of_lt (t : Rˣ) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) : genT t i * permT t v = permT t (adjSwap i * v) := by
  simp only [permT]
  rw [permBraid_mul (braidRel_genT t)
    (by rw [invCount_adjSwap_mul_of_lt h, invCount_adjSwap, add_comm]),
    permBraid_adjSwap (braidRel_genT t)]

/-- The lift of a permutation through a descent on the left. -/
theorem genT_mul_permT_of_gt (t : Rˣ) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) :
    genT t i * permT t v =
      ((t : R) - 1) • permT t v + (t : R) • permT t (adjSwap i * v) := by
  have h' : (adjSwap i * v)⁻¹ i.castSucc < (adjSwap i * v)⁻¹ i.succ := by
    simpa [mul_inv_rev] using h
  have e := genT_mul_permT_of_lt t h'
  rw [adjSwap_mul_cancel_left] at e
  rw [← e, ← mul_assoc, genT_mul_self, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- The lift of the identity. -/
theorem permT_one (t : Rˣ) : permT t (1 : Equiv.Perm (Fin (m + 1))) = 1 :=
  permBraid_one (braidRel_genT t)

/-- **The lifts span.** -/
theorem mem_span_permT (t : Rˣ) (x : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    x ∈ Submodule.span R (Set.range (permT t (m := m))) := by
  induction x using induction_left with
  | h1 => exact Submodule.subset_span ⟨1, permT_one t⟩
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx
  | hmul i x hx =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      change genT (m := m) t i * permT t v ∈ _
      rcases lt_trichotomy (v⁻¹ (i : Fin m).castSucc) (v⁻¹ (i : Fin m).succ) with h | h | h
      · rw [genT_mul_permT_of_lt t h]
        exact Submodule.subset_span ⟨_, rfl⟩
      · exact absurd ((v⁻¹).injective h) (Fin.castSucc_lt_succ).ne
      · rw [genT_mul_permT_of_gt t h]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- **The trace with Markov parameter `0` at a product of two lifts.** -/
theorem trGen_zero_permT_mul_permT (t : Rˣ) (x y : Equiv.Perm (Fin (m + 1))) :
    trGen (0 : R) m (permT t x * permT t y) =
      if y = x⁻¹ then (t : R) ^ invCount y else 0 := by
  induction hk : invCount y using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    subst hk
    rcases eq_or_ne y 1 with rfl | hy
    · rw [permT_one, mul_one, trGen_zero_permT, invCount_one, pow_zero]
      exact if_congr ⟨fun h => by rw [h, inv_one], fun h => inv_eq_one.1 h.symm⟩ rfl rfl
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one (inv_ne_one.2 hy)
    have hlen := invCount_adjSwap_mul_of_gt hi
    have hi' : (adjSwap i * y)⁻¹ i.castSucc < (adjSwap i * y)⁻¹ i.succ := by
      simpa [mul_inv_rev] using hi
    have hT : permT t y = genT t i * permT t (adjSwap i * y) := by
      rw [genT_mul_permT_of_lt t hi', adjSwap_mul_cancel_left]
    have hb : ∀ a : Equiv.Perm (Fin (m + 1)),
        adjSwap i * y = (a * adjSwap i)⁻¹ ↔ y = a⁻¹ := fun a => by
      rw [mul_inv_rev, adjSwap_inv, mul_right_inj]
    rw [hT, ← mul_assoc]
    rcases lt_trichotomy (x i.castSucc) (x i.succ) with h | h | h
    · rw [← permT_mul_adjSwap t h, ih _ (by omega) _ _ rfl, if_neg, if_neg]
      · intro e
        rw [e, inv_inv] at hi
        exact lt_asymm h hi
      · intro e
        rw [(hb x).1 e, inv_inv] at hi
        exact lt_asymm h hi
    · exact absurd (x.injective h) (Fin.castSucc_lt_succ).ne
    · have e : permT t x * genT t i =
          ((t : R) - 1) • permT t x + (t : R) • permT t (x * adjSwap i) := by
        rw [permT_eq_mul_genT t h, mul_assoc, genT_mul_self, mul_add, mul_smul_comm,
          mul_smul_comm, mul_one, ← permT_eq_mul_genT t h]
      have hne : adjSwap i * y ≠ x⁻¹ := by
        intro e'
        have ex : x = y⁻¹ * adjSwap i := by rw [← inv_inv x, ← e', mul_inv_rev, adjSwap_inv]
        rw [ex, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_succ, adjSwap_castSucc] at h
        exact lt_asymm hi h
      rw [e, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
        ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl, if_neg hne, smul_zero, zero_add,
        smul_eq_mul, mul_ite, mul_zero, ← pow_succ', hlen]
      exact if_congr (hb x) rfl rfl

/-- **The expansion in lifts.** -/
theorem sum_trGen_smul_permT (t : Rˣ) (x : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    ∑ w : Equiv.Perm (Fin (m + 1)), (((t⁻¹ ^ invCount w : Rˣ) : R) *
      trGen (0 : R) m (x * permT t w⁻¹)) • permT t w = x := by
  induction mem_span_permT t x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [Finset.sum_eq_single v]
    · rw [trGen_zero_permT_mul_permT, if_pos rfl, invCount_inv, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_smul]
    · intro w _ hw
      rw [trGen_zero_permT_mul_permT, if_neg fun e => hw (inv_injective e), mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [add_mul, map_add, mul_add, add_smul, Finset.sum_add_distrib, hy, hz]
  | smul r y _ hy =>
    conv_rhs => rw [← hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, smul_smul, mul_left_comm]

/-- **The Casimir sum at an admissible parameter.** The trace at `(∑ T_w g T_(w⁻¹) / t^ℓ(w)) h` is
the sum over the shapes of the products of the block traces. -/
theorem sum_trGen_permT_mul [DecidableEq YoungDiagram] {t : Rˣ} (ht : Admissible t)
    (g h : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    ∑ w : Equiv.Perm (Fin (m + 1)), ((t⁻¹ ^ invCount w : Rˣ) : R) *
        trGen (0 : R) m (permT t w * g * permT t w⁻¹ * h) =
      ∑ ν ∈ Finset.univ.image (Std.shape (m := m + 1)),
        Matrix.blockTrace (seminormalRep ht (m + 1) g) Std.shape ν *
          Matrix.blockTrace (seminormalRep ht (m + 1) h) Std.shape ν := by
  classical
  set ρ := seminormalRep ht (m + 1) with hρ
  have hterm : ∀ w : Equiv.Perm (Fin (m + 1)),
      ((t⁻¹ ^ invCount w : Rˣ) : R) * trGen (0 : R) m (permT t w * g * permT t w⁻¹ * h) =
        ∑ U, ∑ V, (((t⁻¹ ^ invCount w : Rˣ) : R) *
          trGen (0 : R) m (h * matUnit ht U V * g * permT t w⁻¹)) * ρ (permT t w) U V := by
    intro w
    rw [trGen_comm, ← mul_assoc, ← mul_assoc]
    conv_lhs => rw [eq_sum_matUnit ht (permT t w)]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => by rw [← hρ]; ring
  have hentry : ∀ U V : Std (m + 1), ρ (h * matUnit ht U V * g) U V =
      if U.shape = V.shape then ρ h U U * ρ g V V else 0 := by
    intro U V
    split_ifs with hUV
    · rw [map_mul, map_mul, hρ, seminormalRep_matUnit ht hUV, ← hρ, Matrix.mul_apply,
        Finset.sum_eq_single V]
      · rw [Matrix.mul_single_apply_same, mul_one]
      · intro j _ hj
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [matUnit_of_shape_ne ht hUV, mul_zero, zero_mul, map_zero, Matrix.zero_apply]
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_comm]
  calc ∑ U, ∑ w : Equiv.Perm (Fin (m + 1)), ∑ V, (((t⁻¹ ^ invCount w : Rˣ) : R) *
        trGen (0 : R) m (h * matUnit ht U V * g * permT t w⁻¹)) * ρ (permT t w) U V
      = ∑ U, ∑ V, ρ (h * matUnit ht U V * g) U V := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun V _ => ?_
        conv_rhs => rw [← sum_trGen_smul_permT t (h * matUnit ht U V * g)]
        rw [map_sum, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun w _ => by rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    _ = ∑ U, ∑ V, (if U.shape = V.shape then ρ h U U * ρ g V V else 0) :=
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => hentry U V
    _ = ∑ U, ρ h U U * Matrix.blockTrace (ρ g) Std.shape U.shape := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Matrix.blockTrace, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun V _ => if_congr eq_comm rfl rfl
    _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Std.shape (m := m + 1))
          fun U hU => Finset.mem_image_of_mem _ hU]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Matrix.blockTrace, Matrix.blockTrace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [mul_comm, (Finset.mem_filter.1 hU).2, Matrix.blockTrace]

end Lifts

/-! ### The crossings along permutations -/

section Crossings

variable {R : Type*} [CommRing R] (s : Rˣ) {m : ℕ}

/-- The trace that reads the coefficient of `1` is a trace. -/
theorem stdTrace_comm (N : ℕ) (x y : Hk s N) : stdTrace s N (x * y) = stdTrace s N (y * x) :=
  family_comm 0 N x y

/-- The factors of a crossing and of the crossing along the inverse, in the parameter `t`. -/
theorem inv_pow_mul_inv_pow (w : Equiv.Perm (Fin (m + 1))) :
    s⁻¹ ^ invCount w * s⁻¹ ^ invCount w⁻¹ = (s ^ 2)⁻¹ ^ invCount w := by
  rw [invCount_inv, ← pow_add, ← two_mul, pow_mul, inv_pow s 2]

/-- A crossing, an element and the crossing along the inverse, in lifts. -/
theorem permCross_mul_mul_permCross (w : Equiv.Perm (Fin (m + 1))) (g : Hk s (m + 1)) :
    permCross s w * g * permCross s w⁻¹ =
      (((s ^ 2)⁻¹ ^ invCount w : Rˣ) : R) • (permT (s ^ 2) w * g * permT (s ^ 2) w⁻¹) := by
  rw [permCross, permCross, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Units.val_mul, inv_pow_mul_inv_pow]

/-- **The crossings along permutations are dual to those along the inverse permutations.** -/
theorem stdTrace_permCross_mul (u v : Equiv.Perm (Fin (m + 1))) :
    stdTrace s (m + 1) (permCross s u * permCross s v) = if v = u⁻¹ then 1 else 0 := by
  change trGen (0 : R) m _ = _
  rw [permCross, permCross, smul_mul_smul_comm, map_smul, trGen_zero_permT_mul_permT, smul_eq_mul,
    mul_ite, mul_zero]
  split_ifs with h
  · subst h
    rw [← Units.val_mul, inv_pow_mul_inv_pow, invCount_inv, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  · rfl

/-- **Every element is the combination of the crossings with the pairings as coefficients.** -/
theorem sum_stdTrace_smul_permCross (x : Hk s (m + 1)) :
    ∑ w : Equiv.Perm (Fin (m + 1)), stdTrace s (m + 1) (x * permCross s w⁻¹) • permCross s w =
      x := by
  refine (Finset.sum_congr rfl fun w _ => ?_).trans (sum_trGen_smul_permT (s ^ 2) x)
  change trGen (0 : R) m _ • _ = _
  rw [permCross, permCross, mul_smul_comm, map_smul, smul_eq_mul, smul_smul, mul_right_comm,
    ← Units.val_mul, mul_comm (s⁻¹ ^ invCount w⁻¹), inv_pow_mul_inv_pow]

/-- **The pairing is nondegenerate.** -/
theorem eq_of_forall_stdTrace_mul_eq {x y : Hk s (m + 1)}
    (h : ∀ z, stdTrace s (m + 1) (x * z) = stdTrace s (m + 1) (y * z)) : x = y := by
  rw [← sum_stdTrace_smul_permCross s x, ← sum_stdTrace_smul_permCross s y]
  simp only [h]

/-! ### The Casimir sum -/

/-- **The Casimir sum is central.** -/
theorem casimir_commute (g x : Hk s (m + 1)) : Commute (casimir s g) x := by
  unfold Commute SemiconjBy casimir
  rw [Finset.sum_mul, Finset.mul_sum]
  calc ∑ w, permCross s w * g * permCross s w⁻¹ * x
      = ∑ w, ∑ v, permCross s w * g *
          (stdTrace s (m + 1) (permCross s w⁻¹ * x * permCross s v) • permCross s v⁻¹) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, mul_assoc _ (permCross s w⁻¹) x]
        congr 1
        conv_lhs => rw [← sum_stdTrace_smul_permCross s (permCross s w⁻¹ * x)]
        exact (Fintype.sum_equiv (Equiv.inv _) _ _ fun v => by simp)
    _ = ∑ v, ∑ w, (stdTrace s (m + 1) (x * permCross s v * permCross s w⁻¹) • permCross s w) *
          g * permCross s v⁻¹ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc _ x, stdTrace_comm]
    _ = ∑ v, x * (permCross s v * g * permCross s v⁻¹) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, sum_stdTrace_smul_permCross, mul_assoc x,
          mul_assoc x]

/-- **The Casimir sum through the block traces**, after a change of rings to an admissible
parameter. -/
theorem map_stdTrace_casimir_mul [DecidableEq YoungDiagram] {K : Type*} [CommRing K]
    (f : R →+* K) (ht : Admissible (Units.map (f : R →* K) (s ^ 2))) (g h : Hk s (m + 1)) :
    f (stdTrace s (m + 1) (casimir s g * h)) = ∑ ν ∈ diagramsOfSize (m + 1),
      Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g)) Std.shape ν *
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) h)) Std.shape ν := by
  change f (trGen (0 : R) m _) = _
  rw [← trGen_mapUnit f 0, map_zero, casimir, map_mul, map_sum, Finset.sum_mul, map_sum]
  simp only [permCross_mul_mul_permCross, mapUnit_smul, map_mul, mapUnit_permT, smul_mul_assoc,
    map_smul, smul_eq_mul]
  refine Eq.trans ?_ ((sum_trGen_permT_mul ht _ _).trans (Finset.sum_subset ?_ ?_))
  · refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [← map_inv, ← map_pow]
    rfl
  · intro ν hν
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hν
    exact mem_diagramsOfSize.2 U.card_shape
  · intro ν _ hν
    rw [Matrix.blockTrace, Finset.filter_false_of_mem
      (fun U _ e => hν (Finset.mem_image.2 ⟨U, Finset.mem_univ _, e⟩)), Finset.sum_empty, zero_mul]

/-- **Linear functionals are traces of multiples.** -/
theorem exists_forall_eq_stdTrace (φ : Hk s (m + 1) →ₗ[R] R) :
    ∃ c, ∀ x, φ x = stdTrace s (m + 1) (c * x) := by
  refine ⟨∑ w, φ (permCross s w⁻¹) • permCross s w, fun x => ?_⟩
  conv_lhs => rw [← sum_stdTrace_smul_permCross s x]
  rw [Finset.sum_mul, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun w => ?_
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, Equiv.inv_apply, inv_inv,
    stdTrace_comm, mul_comm]

/-- **Trace functionals are traces of multiples by central elements.** -/
theorem exists_central_forall_eq_stdTrace (φ : Hk s (m + 1) →ₗ[R] R)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    ∃ c, (∀ x, Commute c x) ∧ ∀ x, φ x = stdTrace s (m + 1) (c * x) := by
  obtain ⟨c, hc⟩ := exists_forall_eq_stdTrace s φ
  refine ⟨c, fun x => eq_of_forall_stdTrace_mul_eq s fun z => ?_, hc⟩
  rw [mul_assoc, ← hc, hφ, hc, ← mul_assoc c z x, stdTrace_comm (x := c * z), mul_assoc x c z]

/-! ### The centre -/

variable [IsDomain R] [IsPrincipalIdealRing R]

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- The Hecke algebra is a free module of finite rank. -/
theorem free_finite : Module.Free R (Hk s (m + 1)) ∧ Module.Finite R (Hk s (m + 1)) :=
  ⟨HeckeAlgebraB.free R _ _ (m + 1), HeckeAlgebraB.finite R _ _ (m + 1)⟩

/-- **The centre is a free module.** -/
theorem free_center : Module.Free R (Subalgebra.center R (Hk s (m + 1))) := by
  obtain ⟨_, _⟩ := free_finite s (m := m)
  exact inferInstanceAs (Module.Free R (Subalgebra.center R (Hk s (m + 1))).toSubmodule)

/-- The centre is a direct summand: a functional on it is the restriction of one on the
algebra. -/
theorem exists_extend_center (φ : Subalgebra.center R (Hk s (m + 1)) →ₗ[R] R) :
    ∃ ψ : Hk s (m + 1) →ₗ[R] R, ∀ c : Subalgebra.center R (Hk s (m + 1)), ψ c = φ c := by
  obtain ⟨_, _⟩ := free_finite s (m := m)
  let D : Hk s (m + 1) →ₗ[R] Fin m → Hk s (m + 1) := LinearMap.pi fun i =>
    LinearMap.mulLeft R (genT (s ^ 2) i) - LinearMap.mulRight R (genT (s ^ 2) i)
  have hker : ∀ x, D x = 0 ↔ x ∈ Subalgebra.center R (Hk s (m + 1)) := by
    intro x
    constructor
    · intro hx
      refine Subalgebra.mem_center_iff.2 fun y => ?_
      induction y using induction_left with
      | h1 => rw [one_mul, mul_one]
      | hadd y z hy hz => rw [add_mul, mul_add, hy, hz]
      | hsmul r y hy => rw [smul_mul_assoc, mul_smul_comm, hy]
      | hmul i y hy =>
        have hi : genT (m := m) (s ^ 2) i * x = x * genT (m := m) (s ^ 2) i :=
          sub_eq_zero.1 (by exact congrFun hx i)
        change genT (m := m) (s ^ 2) i * y * x = x * (genT (m := m) (s ^ 2) i * y)
        rw [mul_assoc, hy, ← mul_assoc, hi, mul_assoc]
    · intro hx
      funext i
      exact sub_eq_zero.2 (Subalgebra.mem_center_iff.1 hx _)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property D.rangeRestrict
    (LinearMap.id : LinearMap.range D →ₗ[R] LinearMap.range D) D.surjective_rangeRestrict
  let π : Hk s (m + 1) →ₗ[R] Hk s (m + 1) := LinearMap.id - σ.comp D.rangeRestrict
  have hπ : ∀ x, π x ∈ (Subalgebra.center R (Hk s (m + 1))).toSubmodule := by
    intro x
    refine (hker _).1 ?_
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hσ (D.rangeRestrict x))
    change D (x - σ (D.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact h1.symm
  refine ⟨φ.comp (LinearMap.codRestrict _ π hπ), fun c => ?_⟩
  rw [LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  change (c : Hk s (m + 1)) - σ (D.rangeRestrict c) = c
  rw [show D.rangeRestrict c = 0 from Subtype.ext ((hker _).2 c.2), map_zero, sub_zero]

/-- **The functionals on the centre are traces of multiples.** -/
theorem exists_forall_center_eq_stdTrace (φ : Subalgebra.center R (Hk s (m + 1)) →ₗ[R] R) :
    ∃ y, ∀ c : Subalgebra.center R (Hk s (m + 1)),
      φ c = stdTrace s (m + 1) ((c : Hk s (m + 1)) * y) := by
  obtain ⟨ψ, hψ⟩ := exists_extend_center s φ
  obtain ⟨y, hy⟩ := exists_forall_eq_stdTrace s ψ
  exact ⟨y, fun c => by rw [← hψ, hy, stdTrace_comm]⟩

/-- **One element for all traces.** If `e` divides the trace at `c * D` for every central `c`, the
values of all trace functionals at `D` are `e` times their values at one element. -/
theorem exists_forall_trace_eq_mul (e : R) (D : Hk s (m + 1))
    (h : ∀ c, (∀ g, c * g = g * c) → e ∣ stdTrace s (m + 1) (c * D)) :
    ∃ y, ∀ τ : Hk s (m + 1) →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) → τ D = e * τ y := by
  have := free_center s (m := m)
  let b := Module.Free.chooseBasis R (Subalgebra.center R (Hk s (m + 1)))
  choose r hr using fun i => h (b i : Hk s (m + 1))
    fun g => (Subalgebra.mem_center_iff.1 (b i).2 g).symm
  obtain ⟨y, hy⟩ := exists_forall_center_eq_stdTrace s (b.constr R r)
  refine ⟨y, fun τ hτ => ?_⟩
  obtain ⟨c, hc, hcτ⟩ := exists_central_forall_eq_stdTrace s τ hτ
  let l : Subalgebra.center R (Hk s (m + 1)) →ₗ[R] R :=
    (stdTrace s (m + 1)).comp
      ((LinearMap.mulRight R D).comp (Subalgebra.center R (Hk s (m + 1))).val.toLinearMap)
  have hl : l = e • b.constr R r := b.ext fun i => by
    rw [LinearMap.smul_apply, Module.Basis.constr_basis, smul_eq_mul, ← hr i]
    rfl
  rw [hcτ, hcτ]
  have hcy := hy ⟨c, Subalgebra.mem_center_iff.2 fun g => (hc g).eq.symm⟩
  rw [← hcy]
  exact LinearMap.congr_fun hl ⟨c, Subalgebra.mem_center_iff.2 fun g => (hc g).eq.symm⟩

end Crossings

end LMOV.Congruence

end
