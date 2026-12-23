/-
The decomposition of the Khovanov complex of a diagram with a kink.
-/
import Canon.Khovanov.CircleTensor
import Canon.Lemmas.Khovanov.Kink
import Canon.Lemmas.Khovanov.ReidemeisterIComplex

/-!
# The Khovanov complex of a diagram with a kink: the three parts

Let `D'` be a planar diagram with a kink at its last crossing `a`, as in
`Canon.Lemmas.Khovanov.Kink`, and let `D = D'.resolve a true` be the diagram without the kink.
The chains of `D'` consist of three copies of the chains of `D`: the chains `y ⊗ 1` and `y ⊗ x`
on the `0`-smoothing of `a`, where the small circle is labelled `1` or `x`, and the chains on the
`1`-smoothing of `a`.  This file shows that these three parts and the Khovanov differentials
satisfy the hypotheses of the homological core of the first Reidemeister move in
`Canon.Lemmas.Khovanov.ReidemeisterI`.

## Main definitions and results

* `KhovanovB.kinkChain`, `KhovanovB.kinkIncl`: the chains `y ⊗ p` on the `0`-smoothing of the kink;
  `KhovanovB.resolveIncl_eqRec_circleTensor` expresses them by `KhovanovB.resolveIncl` and
  `KhovanovB.circleTensor`.
* `KhovanovB.kinkCoeff`, `KhovanovB.resolveCoeff`: the coefficients of a chain on the three parts.
* `KhovanovB.bracketPiece_le_map_resolveIncl_sup`: the parts of a chain of height `i` and degree
  `j` on the two smoothings of a crossing have heights and degrees `(i, j)` and `(i - 1, j - 1)`.
* `KhovanovB.isParts_kink`: the chains of `D'` are the direct sum of the three parts.
* `KhovanovB.isKinkDifferential_kink`: the components of the differential of `D'`.
* `KhovanovB.isGraded_kink`: the bidegrees of the three parts.
-/

namespace KhovanovB

open Diagram TensorProduct

section CircleTensor

variable {D : PD} (R : Type*) [CommRing R]

/-- The value of `KhovanovB.circleTensor` on a pure tensor. -/
theorem circleTensor_tmul_apply (y : EnhancedState D → R) (p : DualNumber R)
    (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] p) S =
      y S.removeLoop * if S.loopLabel = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p :=
  rfl

/-- The chain `y ⊗ 1` is `y` on the enhanced states whose added circle is labelled `1`. -/
theorem circleTensor_tmul_one_apply (y : EnhancedState D → R) (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] 1) S = if S.loopLabel = true then 0 else y S.removeLoop := by
  rw [circleTensor_tmul_apply]
  by_cases h : S.loopLabel = true
  · rw [if_pos h, if_pos h, TrivSqZeroExt.snd_one, mul_zero]
  · rw [if_neg h, if_neg h, TrivSqZeroExt.fst_one, mul_one]

/-- The chain `y ⊗ ε` is `y` on the enhanced states whose added circle is labelled `x`. -/
theorem circleTensor_tmul_eps_apply (y : EnhancedState D → R) (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] DualNumber.eps) S =
      if S.loopLabel = true then y S.removeLoop else 0 := by
  rw [circleTensor_tmul_apply]
  by_cases h : S.loopLabel = true
  · rw [if_pos h, if_pos h, DualNumber.snd_eps, mul_one]
  · rw [if_neg h, if_neg h, DualNumber.fst_eps, mul_zero]

/-- Every tensor is `y ⊗ 1 + z ⊗ ε` for two chains `y` and `z`. -/
theorem exists_eq_tmul_one_add_tmul_eps (t : (EnhancedState D → R) ⊗[R] DualNumber R) :
    ∃ y z : EnhancedState D → R, t = y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [zero_tmul, zero_tmul, add_zero]⟩
  | tmul y p =>
    refine ⟨TrivSqZeroExt.fst p • y, TrivSqZeroExt.snd p • y, ?_⟩
    have hp : p = TrivSqZeroExt.fst p • (1 : DualNumber R) +
        TrivSqZeroExt.snd p • (DualNumber.eps : DualNumber R) := by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp
    conv_lhs => rw [hp]
    rw [tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul']
  | add t t' ht ht' =>
    obtain ⟨y, z, rfl⟩ := ht
    obtain ⟨y', z', rfl⟩ := ht'
    exact ⟨y + y', z + z', by rw [add_tmul, add_tmul]; abel⟩

/-- The chain `y ⊗ 1 + z ⊗ ε` at the enhanced state given by `x` and the label `ℓ` of the added
circle. -/
theorem circleTensor_add_apply_addLoop (y z : EnhancedState D → R) (x : EnhancedState D)
    (ℓ : Bool) :
    circleTensor R D (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps) (x.addLoop ℓ) =
      if ℓ = true then z x else y x := by
  rw [map_add, Pi.add_apply, circleTensor_tmul_one_apply, circleTensor_tmul_eps_apply,
    EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop]
  cases ℓ
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      add_zero]
  · rw [if_pos rfl, if_pos rfl, if_pos rfl, zero_add]

/-- The chains of a diagram with a circle added are the tensor product of the chains of the
diagram with the module on `1` and `ε`. -/
theorem circleTensor_bijective (D : PD) : Function.Bijective (circleTensor R D) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun f => ?_⟩
  · obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps R t
    have hy : y = 0 := funext fun x => by
      have h := congrFun ht (x.addLoop false)
      rwa [circleTensor_add_apply_addLoop, if_neg Bool.false_ne_true] at h
    have hz : z = 0 := funext fun x => by
      have h := congrFun ht (x.addLoop true)
      rwa [circleTensor_add_apply_addLoop, if_pos rfl] at h
    rw [hy, hz, zero_tmul, zero_tmul, add_zero]
  · refine ⟨(fun x => f (x.addLoop false)) ⊗ₜ[R] 1 +
      (fun x => f (x.addLoop true)) ⊗ₜ[R] DualNumber.eps, funext fun S => ?_⟩
    rw [← EnhancedState.addLoop_removeLoop S, circleTensor_add_apply_addLoop]
    cases S.loopLabel
    · rw [if_neg Bool.false_ne_true]
    · rw [if_pos rfl]

end CircleTensor

section Resolution

variable (R : Type*) [CommRing R]

omit [CommRing R] in
/-- Transport of chains along an equality of diagrams is bijective. -/
theorem bijective_eqRec {E F : PD} (h : E = F) :
    Function.Bijective fun f : EnhancedState F → R => (h ▸ f : EnhancedState E → R) := by
  subst h
  exact Function.bijective_id

/-- The chains of a diagram are the direct sum of the chains of the two smoothings of a
crossing. -/
theorem isCompl_range_resolveIncl (D : PD) (c : D.Crossing) :
    IsCompl (LinearMap.range (resolveIncl R D c false))
      (LinearMap.range (resolveIncl R D c true)) := by
  refine ⟨Submodule.disjoint_def.2 fun f h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun f => ?_⟩
  · funext S
    by_contra hS
    have e0 := (mem_range_resolveIncl R).1 h0 S hS
    have e1 := (mem_range_resolveIncl R).1 h1 S hS
    rw [e0] at e1
    exact Bool.false_ne_true e1
  · refine ⟨fun S => if S.state c = false then f S else 0,
      fun S => if S.state c = true then f S else 0, ?_, ?_, ?_⟩
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · funext S
      show (if S.state c = false then f S else 0) + (if S.state c = true then f S else 0) = f S
      cases S.state c
      · rw [if_pos rfl, if_neg Bool.false_ne_true, add_zero]
      · rw [if_neg (Bool.false_ne_true ∘ Eq.symm), if_pos rfl, zero_add]

/-- For a planar diagram, the differential of a chain of the `0`-smoothing of a crossing is its
differential in the smoothed diagram plus a chain of the `1`-smoothing. -/
theorem differential_resolveIncl_false_sub_mem {D : PD} (hD : D.IsPlanar) (c : D.Crossing)
    (y : EnhancedState (D.resolve c false) → R) :
    differential R D (resolveIncl R D c false y) -
        resolveIncl R D c false (differential R (D.resolve c false) y) ∈
      LinearMap.range (resolveIncl R D c true) := by
  refine (mem_range_resolveIncl R).2 fun T hT => ?_
  by_contra h
  have hT' : T.state c = false := by
    cases hc : T.state c
    · rfl
    · exact absurd hc h
  refine hT ?_
  rw [Pi.sub_apply, differential_resolveIncl_apply R (isMergeSplit_of_isPlanar hD) 1
    (fun k => if_neg fun hh => Bool.false_ne_true hh.1) y hT', Int.cast_one, one_mul, sub_self]

end Resolution

variable (R : Type*) [CommRing R] {D' : PD} {a : D'.Crossing}
  (h : D'.resolve a false = (D'.resolve a true).addLoop)

/-- The chain of the diagram with the kink that a tensor of a chain of the diagram without the
kink and an element of the algebra of the small circle gives on the `0`-smoothing of the
kink. -/
noncomputable def kinkChain :
    (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R →ₗ[R] (EnhancedState D' → R) :=
  resolveIncl R D' a false ∘ₗ LinearMap.funLeft R R (EnhancedState.cast h) ∘ₗ
    circleTensor R (D'.resolve a true)

/-- The chain `kinkChain R h t` is the image under `KhovanovB.resolveIncl` of the chain
`KhovanovB.circleTensor` of `t`, transported along the equality of the two diagrams. -/
theorem resolveIncl_eqRec_circleTensor
    (t : (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R) :
    resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true) t) = kinkChain R h t := by
  refine congrArg (resolveIncl R D' a false) (funext fun S => ?_)
  exact eqRec_apply h _ S

/-- The coefficient of `kinkChain R h t` at an enhanced state `S` is the coefficient of
`circleTensor` of `t` at the state `S.kinkState h` when `S` has the `0`-smoothing at the kink, and
zero otherwise. -/
theorem kinkChain_apply (t : (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R)
    (S : EnhancedState D') :
    kinkChain R h t S =
      if S.state a = false then circleTensor R (D'.resolve a true) t (S.kinkState h) else 0 :=
  rfl

/-- The chain `kinkChain R h (y ⊗ p)` at the enhanced state with the `0`-smoothing at the kink
given by `x` and the label `ℓ` of the small circle. -/
theorem kinkChain_tmul_kinkLift (y : EnhancedState (D'.resolve a true) → R) (p : DualNumber R)
    (x : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    kinkChain R h (y ⊗ₜ[R] p) (kinkLift h x ℓ) =
      y x * if ℓ = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p := by
  rw [kinkChain_apply, if_pos (kinkLift_state_self h x ℓ), kinkState_kinkLift,
    circleTensor_tmul_apply, EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop]

/-- The chains on the `0`-smoothing of the kink vanish at the enhanced states with the
`1`-smoothing. -/
theorem kinkChain_apply_of_true (t : (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R)
    {T : EnhancedState D'} (hT : T.state a = true) : kinkChain R h t T = 0 := by
  rw [kinkChain_apply, if_neg (by rw [hT]; exact Bool.noConfusion)]

/-- A sum over the enhanced states with the `0`-smoothing at the kink is a sum over the enhanced
states of the diagram without the kink and the labels of the small circle. -/
theorem sum_ite_state_eq_kinkLift {M : Type*} [AddCommMonoid M] (g : EnhancedState D' → M) :
    ∑ S : EnhancedState D', (if S.state a = false then g S else 0) =
      ∑ x : EnhancedState (D'.resolve a true),
        (g (kinkLift h x true) + g (kinkLift h x false)) := by
  have h1 : ∑ S : EnhancedState D', (if S.state a = false then g S else 0) =
      ∑ q : EnhancedState (D'.resolve a true) × Bool, g (kinkLift h q.1 q.2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun S _ => ((S.kinkState h).removeLoop, (S.kinkState h).loopLabel))
      (fun q _ => kinkLift h q.1 q.2) (fun _ _ => Finset.mem_univ _) (fun q _ => ?_)
      (fun S hS => ?_) (fun q _ => ?_) (fun S hS => ?_)
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, kinkLift_state_self h q.1 q.2⟩
    · rw [Finset.mem_filter] at hS
      exact kinkLift_kinkState h hS.2
    · rw [kinkState_kinkLift, EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop]
    · rw [Finset.mem_filter] at hS
      rw [kinkLift_kinkState h hS.2]
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_bool _

/-- The differential of a chain on the `0`-smoothing of the kink, as a sum over the enhanced
states of the diagram without the kink. -/
theorem differential_kinkChain_tmul_apply (y : EnhancedState (D'.resolve a true) → R)
    (p : DualNumber R) (T : EnhancedState D') :
    differential R D' (kinkChain R h (y ⊗ₜ[R] p)) T =
      ∑ x, y x * (TrivSqZeroExt.snd p * (incidence D' (kinkLift h x true) T : R) +
        TrivSqZeroExt.fst p * (incidence D' (kinkLift h x false) T : R)) := by
  rw [differential_apply]
  have h1 : ∀ S : EnhancedState D', kinkChain R h (y ⊗ₜ[R] p) S * (incidence D' S T : R) =
      if S.state a = false then kinkChain R h (y ⊗ₜ[R] p) S * (incidence D' S T : R)
      else 0 := by
    intro S
    by_cases hS : S.state a = false
    · rw [if_pos hS]
    · rw [if_neg hS, kinkChain_apply, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S), sum_ite_state_eq_kinkLift h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kinkChain_tmul_kinkLift, kinkChain_tmul_kinkLift, if_pos rfl, if_neg Bool.false_ne_true]
  ring

/-- The chain `y ⊗ p` of the diagram with the kink, as a linear map in the chain `y` of the
diagram without the kink. -/
noncomputable def kinkIncl (p : DualNumber R) :
    (EnhancedState (D'.resolve a true) → R) →ₗ[R] (EnhancedState D' → R) :=
  kinkChain R h ∘ₗ (TensorProduct.mk R _ _).flip p

/-- The coefficients of a chain of the diagram with the kink at the enhanced states with the
`0`-smoothing at the kink and the label `ℓ` on the small circle. -/
noncomputable def kinkCoeff (ℓ : Bool) :
    (EnhancedState D' → R) →ₗ[R] (EnhancedState (D'.resolve a true) → R) :=
  LinearMap.funLeft R R fun x => kinkLift h x ℓ

/-- The coefficients of a chain of `D` at the enhanced states with the smoothing `e` at `c`. -/
noncomputable def resolveCoeff (D : PD) (c : D.Crossing) (e : Bool) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState (D.resolve c e) → R) :=
  LinearMap.funLeft R R EnhancedState.lift

/-- The coefficients of a chain at the enhanced states with the smoothing `e` at `c` vanish
exactly when the chain vanishes at all these enhanced states. -/
theorem resolveCoeff_eq_zero_iff {D : PD} {c : D.Crossing} {e : Bool} (f : EnhancedState D → R) :
    resolveCoeff R D c e f = 0 ↔ ∀ S : EnhancedState D, S.state c = e → f S = 0 := by
  constructor
  · intro h0 S hS
    rw [← S.lift_restrict hS]
    exact congrFun h0 (S.restrict c e)
  · intro h0
    exact funext fun x => h0 x.lift x.lift_state_self

/-- A chain lies in the range of `KhovanovB.resolveIncl R D c false` exactly when its coefficients
at the enhanced states with the `1`-smoothing at `c` vanish. -/
theorem resolveCoeff_true_eq_zero_iff {D : PD} {c : D.Crossing} (f : EnhancedState D → R) :
    resolveCoeff R D c true f = 0 ↔ f ∈ LinearMap.range (resolveIncl R D c false) := by
  rw [resolveCoeff_eq_zero_iff, mem_range_resolveIncl]
  constructor
  · intro h0 S hS
    cases hv : S.state c
    · rfl
    · exact absurd (h0 S hv) hS
  · intro h0 S hS
    by_contra hne
    rw [h0 S hne] at hS
    exact Bool.noConfusion hS

/-- A chain is the sum of its parts on the two smoothings of the crossing `c`. -/
theorem resolveIncl_resolveCoeff_add_resolveIncl_resolveCoeff {D : PD} {c : D.Crossing}
    (f : EnhancedState D → R) :
    resolveIncl R D c false (resolveCoeff R D c false f) +
      resolveIncl R D c true (resolveCoeff R D c true f) = f := by
  funext S
  rw [Pi.add_apply, resolveIncl_apply, resolveIncl_apply]
  cases hS : S.state c
  · rw [if_pos rfl, if_neg Bool.false_ne_true, add_zero]
    exact congrArg f (S.lift_restrict hS)
  · rw [if_neg (Bool.false_ne_true ∘ Eq.symm), if_pos rfl, zero_add]
    exact congrArg f (S.lift_restrict hS)

/-- The part of a chain of height `i` and degree `j` on the `0`-smoothing of `c` has height `i`
and degree `j`, and its part on the `1`-smoothing has height `i - 1` and degree `j - 1`. -/
theorem bracketPiece_le_map_resolveIncl_sup (D : PD) (c : D.Crossing) (i j : ℤ) :
    bracketPiece R D i j ≤
      (bracketPiece R (D.resolve c false) i j).map (resolveIncl R D c false) ⊔
        (bracketPiece R (D.resolve c true) (i - 1) (j - 1)).map (resolveIncl R D c true) := by
  intro f hf
  rw [← resolveIncl_resolveCoeff_add_resolveIncl_resolveCoeff R f]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem fun x hx => ?_)
    (Submodule.mem_map_of_mem fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := hf x.lift hx
    rw [x.height_lift, if_neg Bool.false_ne_true, add_zero] at h1
    rw [x.qDegree_lift, if_neg Bool.false_ne_true, add_zero] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hf x.lift hx
    rw [x.height_lift, if_pos rfl] at h1
    rw [x.qDegree_lift, if_pos rfl] at h2
    exact ⟨eq_sub_of_add_eq h1, eq_sub_of_add_eq h2⟩

/-- The sign of an enhanced state: `-1` to the number of `1`-smoothings. -/
def stateSign {D : PD} (x : EnhancedState D) : ℤ :=
  (-1) ^ (Finset.univ.filter fun k => x.state k = true).card

/-- The square of the sign of an enhanced state is `1`. -/
theorem stateSign_mul_self {D : PD} (x : EnhancedState D) : stateSign x * stateSign x = 1 := by
  unfold stateSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Multiplication of the coefficient of every enhanced state by its sign. -/
def signMap (D : PD) : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) where
  toFun y := fun x => (stateSign x : R) * y x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Applying the map `signMap` twice gives back the chain. -/
theorem signMap_signMap (D : PD) (y : EnhancedState D → R) : signMap R D (signMap R D y) = y := by
  funext x
  show (stateSign x : R) * ((stateSign x : R) * y x) = y x
  rw [← mul_assoc, ← Int.cast_mul, stateSign_mul_self, Int.cast_one, one_mul]

/-- The three parts of the chains of a diagram with a kink. -/
theorem isParts_kink :
    ReidemeisterI.IsParts (kinkIncl R h 1) (kinkIncl R h DualNumber.eps)
      (resolveIncl R D' a true) (kinkCoeff R h false) (kinkCoeff R h true)
      (resolveCoeff R D' a true) where
  π₁_κ₁ y := funext fun x => by
    show kinkChain R h (y ⊗ₜ[R] 1) (kinkLift h x false) = y x
    rw [kinkChain_tmul_kinkLift, if_neg Bool.false_ne_true, TrivSqZeroExt.fst_one, mul_one]
  π₁_κₓ y := funext fun x => by
    show kinkChain R h (y ⊗ₜ[R] DualNumber.eps) (kinkLift h x false) = 0
    rw [kinkChain_tmul_kinkLift, if_neg Bool.false_ne_true, DualNumber.fst_eps, mul_zero]
  π₁_κₛ y := funext fun x => by
    show resolveIncl R D' a true y (kinkLift h x false) = 0
    exact resolveIncl_apply_of_ne R y (by rw [kinkLift_state_self]; exact Bool.false_ne_true)
  πₓ_κ₁ y := funext fun x => by
    show kinkChain R h (y ⊗ₜ[R] 1) (kinkLift h x true) = 0
    rw [kinkChain_tmul_kinkLift, if_pos rfl, TrivSqZeroExt.snd_one, mul_zero]
  πₓ_κₓ y := funext fun x => by
    show kinkChain R h (y ⊗ₜ[R] DualNumber.eps) (kinkLift h x true) = y x
    rw [kinkChain_tmul_kinkLift, if_pos rfl, DualNumber.snd_eps, mul_one]
  πₓ_κₛ y := funext fun x => by
    show resolveIncl R D' a true y (kinkLift h x true) = 0
    exact resolveIncl_apply_of_ne R y (by rw [kinkLift_state_self]; exact Bool.false_ne_true)
  πₛ_κ₁ y := funext fun x => kinkChain_apply_of_true R h _ x.lift_state_self
  πₛ_κₓ y := funext fun x => kinkChain_apply_of_true R h _ x.lift_state_self
  πₛ_κₛ y := funext fun x => resolveIncl_apply_lift R y x
  sum f := funext fun S => by
    show kinkChain R h ((fun x => f (kinkLift h x false)) ⊗ₜ[R] 1) S +
      kinkChain R h ((fun x => f (kinkLift h x true)) ⊗ₜ[R] DualNumber.eps) S +
      resolveIncl R D' a true (fun x => f x.lift) S = f S
    by_cases hS : S.state a = false
    · obtain ⟨y, ℓ, rfl⟩ := exists_eq_kinkLift h hS
      rw [kinkChain_tmul_kinkLift, kinkChain_tmul_kinkLift,
        resolveIncl_apply_of_ne R _ (by rw [hS]; exact Bool.false_ne_true), add_zero]
      cases ℓ
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, TrivSqZeroExt.fst_one,
          DualNumber.fst_eps, mul_one, mul_zero, add_zero]
      · rw [if_pos rfl, if_pos rfl, TrivSqZeroExt.snd_one, DualNumber.snd_eps, mul_one, mul_zero,
          zero_add]
    · have hS' : S.state a = true := by
        cases hv : S.state a
        · exact absurd hv hS
        · rfl
      rw [kinkChain_apply_of_true R h _ hS', kinkChain_apply_of_true R h _ hS', zero_add,
        zero_add, resolveIncl_apply, if_pos hS', S.lift_restrict hS']

/-- The differential of a chain on the `0`-smoothing of the kink, at an enhanced state with the
`0`-smoothing at the kink: it is the differential of the diagram without the kink. -/
theorem differential_kinkChain_tmul_kinkLift (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a)
    (y : EnhancedState (D'.resolve a true) → R) (p : DualNumber R)
    (b : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    differential R D' (kinkChain R h (y ⊗ₜ[R] p)) (kinkLift h b ℓ) =
      differential R (D'.resolve a true) y b *
        if ℓ = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p := by
  rw [differential_kinkChain_tmul_apply, differential_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [incidence_kinkLift h hD' ha, incidence_kinkLift h hD' ha]
  cases ℓ
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_pos rfl, Int.cast_zero,
      mul_zero, zero_add]
    ring
  · rw [if_pos rfl, if_pos rfl, if_neg (by decide : ¬ true = false), Int.cast_zero,
      mul_zero, add_zero]
    ring

/-- The differential of a chain `y ⊗ 1`, at an enhanced state with the `1`-smoothing at the
kink: the small circle is merged, which gives `y` up to the sign of the enhanced state. -/
theorem differential_kinkChain_tmul_one_apply (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a)
    (y : EnhancedState (D'.resolve a true) → R) {T : EnhancedState D'} (hT : T.state a = true) :
    differential R D' (kinkChain R h (y ⊗ₜ[R] 1)) T =
      signMap R (D'.resolve a true) y (T.restrict a true) := by
  rw [differential_kinkChain_tmul_apply, Finset.sum_eq_single (T.restrict a true)]
  · rw [incidence_kinkLift_false h hD' ha _ hT, if_pos rfl, TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_one, zero_mul, zero_add, one_mul, mul_comm]
    rfl
  · intro x _ hx
    rw [incidence_kinkLift_false h hD' ha _ hT, if_neg (Ne.symm hx), TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_one, zero_mul, zero_add, Int.cast_zero, mul_zero, mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- The map `ξ` of the first Reidemeister move: the component of the differential from the
chains `z ⊗ x` to the chains on the `1`-smoothing of the kink, up to the sign. -/
noncomputable def kinkXi :
    (EnhancedState (D'.resolve a true) → R) →ₗ[R] (EnhancedState (D'.resolve a true) → R) :=
  signMap R (D'.resolve a true) ∘ₗ resolveCoeff R D' a true ∘ₗ differential R D' ∘ₗ
    kinkIncl R h DualNumber.eps

/-- The Khovanov differential of a planar diagram with a kink at its last crossing, in terms of
the three parts of its chains. -/
theorem isKinkDifferential_kink (hD' : D'.IsPlanar) (ha : ∀ c, c ≤ a) :
    ReidemeisterI.IsKinkDifferential (differential R (D'.resolve a true))
      (differential R (D'.resolve a true)) (differential R D') (kinkIncl R h 1)
      (kinkIncl R h DualNumber.eps) (resolveIncl R D' a true) (signMap R (D'.resolve a true))
      (signMap R (D'.resolve a true)) (kinkXi R h) where
  sq x := LinearMap.congr_fun
    ((isMergeSplit_of_isPlanar hD').differential_comp_differential R) x
  d'_κ₁ y := funext fun T => by
    show differential R D' (kinkChain R h (y ⊗ₜ[R] 1)) T =
      kinkChain R h (differential R (D'.resolve a true) y ⊗ₜ[R] 1) T +
        resolveIncl R D' a true (signMap R (D'.resolve a true) y) T
    by_cases hT : T.state a = false
    · obtain ⟨b, ℓ, rfl⟩ := exists_eq_kinkLift h hT
      rw [differential_kinkChain_tmul_kinkLift R h hD' ha, kinkChain_tmul_kinkLift,
        resolveIncl_apply_of_ne R _ (by rw [hT]; exact Bool.false_ne_true), add_zero]
    · have hT' : T.state a = true := by
        cases hv : T.state a
        · exact absurd hv hT
        · rfl
      rw [differential_kinkChain_tmul_one_apply R h hD' ha y hT',
        kinkChain_apply_of_true R h _ hT', zero_add, resolveIncl_apply, if_pos hT']
  d'_κₓ z := funext fun T => by
    show differential R D' (kinkChain R h (z ⊗ₜ[R] DualNumber.eps)) T =
      kinkChain R h (differential R (D'.resolve a true) z ⊗ₜ[R] DualNumber.eps) T +
        resolveIncl R D' a true
          (signMap R (D'.resolve a true) (kinkXi R h z)) T
    by_cases hT : T.state a = false
    · obtain ⟨b, ℓ, rfl⟩ := exists_eq_kinkLift h hT
      rw [differential_kinkChain_tmul_kinkLift R h hD' ha, kinkChain_tmul_kinkLift,
        resolveIncl_apply_of_ne R _ (by rw [hT]; exact Bool.false_ne_true), add_zero]
    · have hT' : T.state a = true := by
        cases hv : T.state a
        · exact absurd hv hT
        · rfl
      have h1 : signMap R (D'.resolve a true) (kinkXi R h z) =
          resolveCoeff R D' a true (differential R D' (kinkIncl R h DualNumber.eps z)) :=
        signMap_signMap R _ _
      rw [kinkChain_apply_of_true R h _ hT', zero_add, resolveIncl_apply, if_pos hT', h1]
      show _ = differential R D' (kinkChain R h (z ⊗ₜ[R] DualNumber.eps))
        (EnhancedState.lift (T.restrict a true))
      rw [T.lift_restrict hT']
  d'_κₛ w := differential_resolveIncl_true_of_last R (isMergeSplit_of_isPlanar hD') ha w
  τ_σ y := signMap_signMap R _ y
  σ_τ y := signMap_signMap R _ y

/-- A chain `y ⊗ p` is supported on the enhanced states `kinkLift h b ℓ` with `y b ≠ 0`. -/
theorem exists_of_kinkChain_tmul_ne_zero {y : EnhancedState (D'.resolve a true) → R}
    {p : DualNumber R} {S : EnhancedState D'} (hS : kinkChain R h (y ⊗ₜ[R] p) S ≠ 0) :
    ∃ b ℓ, S = kinkLift h b ℓ ∧ y b ≠ 0 ∧
      (if ℓ = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p) ≠ 0 := by
  by_cases hSa : S.state a = false
  · obtain ⟨b, ℓ, rfl⟩ := exists_eq_kinkLift h hSa
    rw [kinkChain_tmul_kinkLift] at hS
    exact ⟨b, ℓ, rfl, left_ne_zero_of_mul hS, right_ne_zero_of_mul hS⟩
  · rw [kinkChain_apply, if_neg hSa] at hS
    exact absurd rfl hS

/-- The three parts of the chains of a diagram with a kink and the bidegrees: the chains `y ⊗ 1`
have the height of `y` and one more than its degree, the chains `z ⊗ x` the height of `z` and one
less than its degree, and the chains on the `1`-smoothing of the kink one more than the height
and than the degree. -/
theorem isGraded_kink (hD' : D'.IsPlanar) (j : ℤ) :
    ReidemeisterI.IsGraded (fun i => bracketPiece R D' i j)
      (fun i => bracketPiece R (D'.resolve a true) i (j - 1))
      (fun i => bracketPiece R (D'.resolve a true) i (j + 1))
      (kinkIncl R h 1) (kinkIncl R h DualNumber.eps) (kinkCoeff R h true)
      (resolveCoeff R D' a true) (signMap R (D'.resolve a true)) (kinkXi R h) := by
  have hκₓ : ∀ i, ∀ z ∈ bracketPiece R (D'.resolve a true) i (j + 1),
      kinkIncl R h DualNumber.eps z ∈ bracketPiece R D' i j := by
    intro i z hz S hS
    obtain ⟨b, ℓ, rfl, hb, hℓ⟩ := exists_of_kinkChain_tmul_ne_zero R h hS
    obtain ⟨h1, h2⟩ := hz b hb
    cases ℓ
    · rw [if_neg Bool.false_ne_true, DualNumber.fst_eps] at hℓ
      exact absurd rfl hℓ
    · rw [height_kinkLift, qDegree_kinkLift, if_pos rfl, h1, h2]
      exact ⟨rfl, by ring⟩
  have hπₛ : ∀ i, ∀ x ∈ bracketPiece R D' (i + 1) j,
      resolveCoeff R D' a true x ∈ bracketPiece R (D'.resolve a true) i (j - 1) := by
    intro i x hx w hw
    obtain ⟨h1, h2⟩ := hx w.lift hw
    rw [w.height_lift, if_pos rfl] at h1
    rw [w.qDegree_lift, if_pos rfl] at h2
    exact ⟨add_right_cancel h1, by rw [← h2]; ring⟩
  have hτ : ∀ i, ∀ y ∈ bracketPiece R (D'.resolve a true) i (j - 1),
      signMap R (D'.resolve a true) y ∈ bracketPiece R (D'.resolve a true) i (j - 1) :=
    fun i y hy x hx => hy x (right_ne_zero_of_mul hx)
  refine ⟨fun i y hy S hS => ?_, hκₓ, fun i x hx b hb => ?_, hπₛ, hτ, fun i z hz => ?_⟩
  · obtain ⟨b, ℓ, rfl, hb, hℓ⟩ := exists_of_kinkChain_tmul_ne_zero R h hS
    obtain ⟨h1, h2⟩ := hy b hb
    cases ℓ
    · rw [height_kinkLift, qDegree_kinkLift, if_neg Bool.false_ne_true, h1, h2]
      exact ⟨rfl, by ring⟩
    · rw [if_pos rfl, TrivSqZeroExt.snd_one] at hℓ
      exact absurd rfl hℓ
  · obtain ⟨h1, h2⟩ := hx (kinkLift h b true) hb
    rw [height_kinkLift] at h1
    rw [qDegree_kinkLift, if_pos rfl] at h2
    exact ⟨h1, by rw [← h2]; ring⟩
  · exact hτ i _ (hπₛ i _ ((isMergeSplit_of_isPlanar hD').differential_mem_bracketPiece R
      (hκₓ i z hz)))

end KhovanovB
