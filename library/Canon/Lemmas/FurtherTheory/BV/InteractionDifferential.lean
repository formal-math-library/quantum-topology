/-
The differential of the classical observables for an interaction that is local over every compact
set.
-/
import Canon.Lemmas.FieldTheory.BV.CELeibniz
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Algebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Identities
import Canon.Lemmas.FurtherTheory.BV.BracketArray
import Canon.Lemmas.FurtherTheory.BV.LinearTheory
import Canon.Lemmas.FurtherTheory.BV.LocalOnCompacts

/-!
# The differential of classical observables

An interaction for the fields of a classical theory is local over every compact set, so it has
smooth first derivatives, and on a functional with compact support the antibracket with it is that
with the interaction cut off by a function that is one near the support.  Coefficient by coefficient
`Q + {S, -}` is therefore the bracket with the cut-off action, it keeps the observables on an open
and is a derivation of their product, and the master equation makes its square zero.

## Main definitions

* `BVTheory.ClassicalTheory.IsClassicalInteraction`: an interaction for the fields of a theory.
* `BVTheory.ClassicalTheory.differentialWith`: the map `O ↦ Q O + {S, O}`.

## Main results

In the namespace `BVTheory.ClassicalTheory.IsClassicalInteraction`:

* `bracketId_eq`: the cut-off does not matter.
* `differentialWith_eq_poissonBracket`: the Hamiltonian form.
* `differentialWith_differentialWith`: the differential squares to zero.
* `isCommDGAlgebraOn`: the algebra on an open.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable [MeasurableSpace M]

namespace ClassicalTheory

/-- `S` is an **interaction for the fields of `T`**, with their pairing and differential: it has the
properties of the interaction of `T`, which is left out, but its coefficients are asked to be local
only over every compact set.  They are then the integrals over the diagonal of operators which near
each point are differential operators of finite order
(`BVTheory.isLocalOnCompacts_iff_exists_operator`), so the interaction of every classical theory
with these fields, this pairing and this differential is one. -/
structure IsClassicalInteraction (T : ClassicalTheory n M) (S : Jet T.bundle) : Prop where
  /-- It is at least cubic. -/
  eq_zero : ∀ k, k < 3 → S k = 0
  /-- Its coefficients are functionals. -/
  isDistribution : ∀ k, IsDistribution (S k)
  /-- They are symmetric. -/
  isSymmetric : ∀ k, IsSymmetric (S k)
  /-- They have degree `0`. -/
  isOfDegree : ∀ k, IsOfDegree (S k) 0
  /-- They are local over every compact set. -/
  isLocalOnCompacts : ∀ k, IsLocalOnCompacts T.density (S k)
  /-- The classical master equation. -/
  master_equation : ∀ (m : ℕ) (w : Kernel T.bundle m), IsTestKernel w →
    opDerivation T.differential (S m) w +
      (1 / 2 : ℝ) * bracketId T.density T.coevaluation S S m w = 0

variable (T : ClassicalTheory n M) (S : Jet T.bundle)

/-- The interaction of a theory is one. -/
theorem isClassicalInteraction : T.IsClassicalInteraction T.interaction where
  eq_zero := T.interaction_eq_zero
  isDistribution := T.isDistribution_interaction
  isSymmetric := T.isSymmetric_interaction
  isOfDegree := T.isOfDegree_interaction
  isLocalOnCompacts k := (T.isLocalFunctional_interaction k).isLocalOnCompacts
  master_equation := T.master_equation

/-- The map `O ↦ Q O + {S, O}`, zero on arrays that are not smooth. -/
def differentialWith (O : Jet T.bundle) : Jet T.bundle :=
  fun m => onSmooth fun w => opDerivation T.differential (O m) w +
    bracketId T.density T.coevaluation S O m w

/-- Its value on a smooth array. -/
theorem differentialWith_apply (O : Jet T.bundle) {m : ℕ} {w : Kernel T.bundle m}
    (hw : IsSmoothKernel w) : T.differentialWith S O m w =
      opDerivation T.differential (O m) w + bracketId T.density T.coevaluation S O m w :=
  onSmooth_apply _ hw

/-- It is additive. -/
theorem differentialWith_add (A B : Jet T.bundle) :
    T.differentialWith S (A + B) = T.differentialWith S A + T.differentialWith S B :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp only [differentialWith, Pi.add_apply, onSmooth_apply _ hw, opDerivation,
        bracketId, crossId, castFunctional, Pi.neg_apply, Finset.sum_apply,
        Finset.sum_add_distrib]
      ring
    · simp [differentialWith, onSmooth_of_not _ hw]

/-- It commutes with scalars. -/
theorem differentialWith_smul (c : ℝ) (A : Jet T.bundle) :
    T.differentialWith S (c • A) = c • T.differentialWith S A :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [differentialWith, onSmooth_apply _ hw, opDerivation, bracketId, crossId,
        castFunctional, Finset.mul_sum, mul_add]
    · simp [differentialWith, onSmooth_of_not _ hw]

variable {T S} [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
  {ψ : M → ℝ} {U : Set M} {p q : ℤ} {O A B : Jet T.bundle} {C : Set M} {k l m : ℕ}

/-- The arrays of an observable with smooth first derivatives are smooth. -/
theorem isSmoothKernel_bracketArray_of_mem (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (π : Equiv.Perm (Fin (k + l)))
    {w : Kernel T.bundle (k + l)} (hw : IsSmoothKernel w) :
    IsSmoothKernel (bracketArray T.density T.coevaluation (A (1 + k)) π w) := by
  obtain ⟨D, -, hD, hAD⟩ := hA.hasCompactSupportIn (1 + k)
  exact isSmoothKernel_bracketArray T.contMDiff_coevaluation hD
    (IsFirstDerivative.isSmoothFamily hD hAD T.isSmoothPositiveDensity (hA.isDistribution _)
      (Classical.epsilon_spec (hA2 k))) hw

/-- The bracket with an observable whose derivatives vanish near the supports is zero. -/
theorem poissonBracket_eq_zero_of_forall_firstDerivative (hA : IsClassicalObservable univ q A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hO : IsClassicalObservable U p O)
    (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C)
    (h : ∀ j, ∀ x ∈ C, ∀ᶠ z in 𝓝 x, firstDerivative T.density (A (1 + j)) z = 0) :
    T.linearTheory.poissonBracket A O m = 0 := by
  funext w
  by_cases hw : IsSmoothKernel w
  swap
  · exact onSmooth_of_not _ hw
  simp only [LInfinityTheory.poissonBracket, onSmooth_apply _ hw, bracketId, Pi.neg_apply,
    Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray, Pi.zero_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun π _ => ?_
  have hr := Finset.mem_antidiagonal.mp r.2
  refine ((hO.isDistribution _).apply_congr (hO.hasCompactSupportIn _).isCompact_distSupport
    (isSmoothKernel_bracketArray_of_mem hA hA2 π (hw.castKernel _)) isSmoothKernel_zero
    fun y hy => ?_).trans (hO.isDistribution _).map_zero
  filter_upwards [((continuous_apply (Fin.castAdd r.1.2 (0 : Fin 1))).tendsto y).eventually
    (h r.1.1 _ (hC _ (by omega) hy _ trivial))] with z hz
  funext γ
  simp [bracketArray, hz]

namespace IsClassicalInteraction

variable (hS : T.IsClassicalInteraction S) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
  (hψc : HasCompactSupport ψ)
include hS

section Cutoff

include hψ hψc

omit [BorelSpace M] in
/-- The cut-off interaction is an observable of degree zero. -/
theorem isClassicalObservable_cutJet {U : Set M} (hU : tsupport ψ ⊆ U) :
    IsClassicalObservable U 0 (cutJet ψ S) :=
  BVTheory.isClassicalObservable_cutJet hS.isDistribution hS.isSymmetric hS.isOfDegree hψ hψc hU

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- It is local. -/
theorem isLocalFunctional_cutJet (k : ℕ) : IsLocalFunctional T.density (cutJet ψ S k) :=
  hS.isLocalOnCompacts k _ (contMDiff_powerCutoff hψ k) (isCompact_tsupport_powerCutoff hψc k)

/-- **The cut-off interaction has smooth first derivatives.** -/
theorem hasSmoothFirstDerivative_cutJet : HasSmoothFirstDerivative T.density (cutJet ψ S) :=
  fun k => (hS.isLocalFunctional_cutJet hψ hψc (1 + k)).exists_isFirstDerivative
    T.isSmoothPositiveDensity
    ((hS.isClassicalObservable_cutJet hψ hψc (subset_univ _)).isDistribution _)

/-- Where the cut-off is one the derivative is that of the interaction. -/
theorem firstDerivative_cutJet {x : M} (hx : ψ =ᶠ[𝓝 x] 1) (k : ℕ) :
    firstDerivative T.density (cutJet ψ S (1 + k)) x = firstDerivative T.density (S (1 + k)) x :=
  (hS.isLocalOnCompacts _).firstDerivative_mulFunctional T.isSmoothPositiveDensity
    (hS.isDistribution _) (contMDiff_powerCutoff hψ _)
    (isCompact_tsupport_powerCutoff hψc _) (powerCutoff_eventuallyEq_one fun _ => hx)

/-- Near a tuple where the cut-off is one at the first point the arrays agree. -/
theorem bracketArray_cutJet_eventuallyEq {π : Equiv.Perm (Fin (k + l))}
    (w : Kernel T.bundle (k + l)) {y : Fin (1 + l) → M}
    (hy : ψ =ᶠ[𝓝 (y (Fin.castAdd l 0))] 1) :
    bracketArray T.density T.coevaluation (cutJet ψ S (1 + k)) π w =ᶠ[𝓝 y]
      bracketArray T.density T.coevaluation (S (1 + k)) π w := by
  filter_upwards [((continuous_apply (Fin.castAdd l 0)).tendsto y).eventually hy.eventually_nhds]
    with z hz
  exact bracketArray_congr (hS.firstDerivative_cutJet hψ hψc hz k)

end Cutoff

/-- **The arrays of the interaction are smooth.** -/
theorem isSmoothKernel_bracketArray (π : Equiv.Perm (Fin (k + l)))
    {w : Kernel T.bundle (k + l)} (hw : IsSmoothKernel w) :
    IsSmoothKernel (bracketArray T.density T.coevaluation (S (1 + k)) π w) := fun y => by
  obtain ⟨φ, hφ, hφc, hφ1⟩ :=
    exists_cutoff (n := n) (isCompact_singleton (x := y (Fin.castAdd l 0)))
  exact (isSmoothKernel_bracketArray_of_mem (hS.isClassicalObservable_cutJet hφ hφc
    (subset_univ _)) (hS.hasSmoothFirstDerivative_cutJet hφ hφc) π hw y).congr_of_eventuallyEq
    (hS.bracketArray_cutJet_eventuallyEq hφ hφc w (hφ1 _ rfl)).symm

section Cutoff

include hψ hψc

/-- **On functionals with compact support the bracket with the interaction is that with a
cut-off** that is one near the supports. -/
theorem bracketId_eq (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C)
    {w : Kernel T.bundle m} (hw : IsSmoothKernel w) :
    bracketId T.density T.coevaluation S O m w =
      bracketId T.density T.coevaluation (cutJet ψ S) O m w := by
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_)
  have hr := Finset.mem_antidiagonal.mp r.2
  refine (hO.isDistribution _).apply_congr (hO.hasCompactSupportIn _).isCompact_distSupport
    (hS.isSmoothKernel_bracketArray π (hw.castKernel _))
    (isSmoothKernel_bracketArray_of_mem (hS.isClassicalObservable_cutJet hψ hψc
      (subset_univ _)) (hS.hasSmoothFirstDerivative_cutJet hψ hψc) π (hw.castKernel _))
    fun y hy => (hS.bracketArray_cutJet_eventuallyEq hψ hψc _
      (h1 _ (hC _ (by omega) hy _ trivial))).symm

/-- A coefficient of the differential through the linear part and the cut-off interaction. -/
theorem differentialWith_eq (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) :
    T.differentialWith S O m = T.linearTheory.ceDifferential O m +
      T.linearTheory.poissonBracket (cutJet ψ S) O m := by
  funext w
  rw [Pi.add_apply, T.ceDifferential_linearTheory hO]
  by_cases hw : IsSmoothKernel w
  · rw [T.differentialWith_apply S O hw, hS.bracketId_eq hψ hψc hO h1 hC hw,
      opDerivationSmooth_apply _ _ hw, LInfinityTheory.poissonBracket, onSmooth_apply _ hw]
  · simp [differentialWith, LInfinityTheory.poissonBracket, onSmooth_of_not _ hw,
      opDerivationSmooth, hw]

/-- **The differential is Hamiltonian**: coefficient by coefficient it is the bracket with the
action cut off near the supports. -/
theorem differentialWith_eq_poissonBracket (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) :
    T.differentialWith S O m = T.linearTheory.poissonBracket
      (T.linearTheory.cutoffPairing ψ + cutJet ψ S) O m := by
  rw [hS.differentialWith_eq hψ hψc hO h1 hC,
    LInfinityTheory.ceDifferential_eq_poissonBracket hψ hψc h1 hO hC,
    LInfinityTheory.poissonBracket_add_left (LInfinityTheory.cutoffPairing_mem hψ hψc)
      (LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing hψ)
      (hS.isClassicalObservable_cutJet hψ hψc (subset_univ _))
      (hS.hasSmoothFirstDerivative_cutJet hψ hψc) hO]
  rfl

end Cutoff

/-- **The differential keeps the observables on an open.** -/
theorem differentialWith_mem {W : Set M} (hW : IsOpen W)
    (hO : IsClassicalObservable W p O) :
    IsClassicalObservable W (p + 1) (T.differentialWith S O) := by
  refine isClassicalObservable_of_coeff fun m => ?_
  choose D hDW hD hOD using hO.hasCompactSupportIn
  obtain ⟨φ, hφ, hφc, hφW, hφ1⟩ := exists_cutoff_within (n := n)
    ((Finset.range (m + 2)).isCompact_biUnion fun j _ => hD j) hW
    (iUnion₂_subset fun j _ => hDW j)
  rw [hS.differentialWith_eq hφ hφc hO hφ1 fun j hj => (hOD j).trans (pi_mono fun _ _ =>
    subset_biUnion_of_mem (u := D) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))))]
  have hb := LInfinityTheory.poissonBracket_mem (T := T.linearTheory)
    (hS.isClassicalObservable_cutJet hφ hφc hφW)
    (hS.hasSmoothFirstDerivative_cutJet hφ hφc) hO
  rw [union_self, zero_add] at hb
  exact Submodule.add_mem _ ((T.linearTheory.ceDifferential_mem hO).coeff m) (hb.coeff m)

section Cutoff

include hψ hψc

omit [BorelSpace M] in
/-- The cut-off does not change the value on arrays that meet the diagonal only where it is one. -/
theorem cutJet_apply_eq {s : Kernel T.bundle k} (hs : IsTestKernel s)
    (h : ∀ x, ¬ψ =ᶠ[𝓝 x] 1 → s =ᶠ[𝓝 fun _ => x] 0) : cutJet ψ S k s = S k s := by
  rw [cutJet, mulFunctional_apply hs.1]
  refine (hS.isLocalOnCompacts k).apply_eq_of_forall_diag
    (hs.1.isTestKernel_mul_fun (contMDiff_powerCutoff hψ k)
      (isCompact_tsupport_powerCutoff hψc k)) hs fun x => ?_
  by_cases hx : ψ =ᶠ[𝓝 x] 1
  · exact (powerCutoff_eventuallyEq_one (k := k) (x := fun _ => x) fun _ => hx).mono
      fun y hy => by simp [hy]
  · exact (h x hx).mono fun y hy => by simp [hy]

/-- The brackets of the interaction and of its cut-off with themselves agree on test arrays that
meet the diagonal only where the cut-off is one. -/
theorem bracketId_cutJet_self {u : Kernel T.bundle m} (hu : IsTestKernel u)
    (h : ∀ x : M, ¬ψ =ᶠ[𝓝 x] 1 → u =ᶠ[𝓝 fun _ => x] 0) :
    bracketId T.density T.coevaluation (cutJet ψ S) (cutJet ψ S) m u =
      bracketId T.density T.coevaluation S S m u := by
  have hμ := T.isSmoothPositiveDensity
  have hJ := hS.isClassicalObservable_cutJet hψ hψc (subset_univ (tsupport ψ))
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_)
  obtain ⟨⟨a, b⟩, hab⟩ := r
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hab
  simp only [castKernel_rfl]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : S (1 + 0) = 0 := hS.eq_zero _ (by norm_num)
    have hJ0 : cutJet ψ S (1 + 0) = 0 := funext fun s => by
      simp [cutJet, mulFunctional, h0]
    have hz : ∀ {F : Functional T.bundle (1 + 0)}, IsDistribution F → F = 0 →
          bracketArray T.density T.coevaluation F π u = 0 := fun hF e => by
      funext y γ
      simp [bracketArray, firstDerivative_eq_zero_of_eq_zero hμ hF e]
    rw [hz (hJ.isDistribution _) hJ0,
      hz (hS.isDistribution _) h0,
      (hJ.isDistribution _).map_zero, (hS.isDistribution _).map_zero]
  have hpt : ∀ {F : Functional T.bundle (1 + a)} (hF : IsDistribution F)
      (hl : IsLocalOnCompacts T.density F),
      (∀ z c, IsDistribution (firstDerivative T.density F z c)) ∧
        ∀ z c, distSupport (firstDerivative T.density F z c) ⊆ {fun _ => z} := fun hF hl =>
    ⟨(hl.isFirstDerivative_firstDerivative hμ hF).isDistribution,
      hl.distSupport_firstDerivative_subset hμ hF⟩
  obtain ⟨hId, hIp⟩ := hpt (hS.isDistribution _) (hS.isLocalOnCompacts _)
  obtain ⟨hJd, hJp⟩ := hpt (hJ.isDistribution _)
    (hS.isLocalFunctional_cutJet hψ hψc _).isLocalOnCompacts
  have hI : IsTestKernel (bracketArray T.density T.coevaluation (S (1 + a)) π u) :=
    isTestKernel_bracketArray hId hIp ha.ne' hu (hS.isSmoothKernel_bracketArray π hu.1)
  have hA : IsTestKernel
      (bracketArray T.density T.coevaluation (cutJet ψ S (1 + a)) π u) :=
    isTestKernel_bracketArray hJd hJp ha.ne' hu (isSmoothKernel_bracketArray_of_mem hJ
      (hS.hasSmoothFirstDerivative_cutJet hψ hψc) π hu.1)
  rw [cutJet, mulFunctional_apply hA.1]
  refine (hS.isLocalOnCompacts _).apply_eq_of_forall_diag
    (hA.1.isTestKernel_mul_fun (contMDiff_powerCutoff hψ _)
      (isCompact_tsupport_powerCutoff hψc _)) hI fun x => ?_
  by_cases hx : ψ =ᶠ[𝓝 x] 1
  · filter_upwards [hS.bracketArray_cutJet_eventuallyEq hψ hψc (π := π) u (y := fun _ => x) hx,
      powerCutoff_eventuallyEq_one (k := 1 + b) (x := fun _ => x) fun _ => hx] with y hy hy'
    simp [hy', hy]
  · have hd : diagFirst a (fun _ : Fin (1 + b) => x) = fun _ => x :=
      funext fun i => Fin.addCases (fun j => by simp [diagFirst]) (fun j => by simp [diagFirst]) i
    have he : reindex π u =ᶠ[𝓝 (diagFirst a fun _ : Fin (1 + b) => x)] 0 := by
      rw [hd]
      filter_upwards [((contMDiff_pow_comp (n := n) (r := ∞) π).continuous.tendsto
        fun _ => x).eventually (h x hx)] with y hy
      funext α
      simp [reindex, hy]
    filter_upwards [bracketArray_eventuallyEq_zero (coev := T.coevaluation) hJd hJp hu.1 he,
      bracketArray_eventuallyEq_zero (coev := T.coevaluation) hId hIp hu.1 he] with y hy hy'
    simp [hy, hy']

/-- **The master equation for the cut-off interaction**, where the cut-off is one. -/
theorem cutJet_master_equation {u : Kernel T.bundle m} (hu : IsTestKernel u)
    (h : ∀ x : M, ¬ψ =ᶠ[𝓝 x] 1 → u =ᶠ[𝓝 fun _ => x] 0) :
    (T.linearTheory.ceDifferential (cutJet ψ S) +
      (1 / 2 : ℝ) • T.linearTheory.poissonBracket (cutJet ψ S) (cutJet ψ S)) m u = 0 := by
  have hQ := T.isEllipticComplex.isFieldOperator
  have hJ := hS.isClassicalObservable_cutJet hψ hψc (subset_univ (tsupport ψ))
  have e : opDerivation T.differential (cutJet ψ S m) u =
      opDerivation T.differential (S m) u := Finset.sum_congr rfl fun i _ =>
    hS.cutJet_apply_eq hψ hψc (hQ.isTestKernel_applyAt 1 i ⟨hu.1.parity,
      hu.2.mono fun x hx h0 => hx (funext fun α => by simp [parity, h0])⟩) fun x hx => by
      refine (hQ.applyAt_congr_nhds 1 i hu.1.parity isSmoothKernel_zero
        ((h x hx).mono fun y hy => funext fun α => by simp [parity, hy])).trans (.of_forall
          fun y => ?_)
      simpa using congrFun (hQ.applyAt_smul 1 i 0 (isSmoothKernel_zero (k := m) (E := T.bundle))) y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T.ceDifferential_linearTheory hJ,
    opDerivationSmooth_apply _ _ hu.1, LInfinityTheory.poissonBracket, onSmooth_apply _ hu.1, e,
    hS.bracketId_cutJet_self hψ hψc hu h]
  exact hS.master_equation m u hu

/-- **The bracket with the failure of the cut-off master equation is zero** on functionals
supported where the cut-off is one. -/
theorem poissonBracket_masterResidual_eq_zero (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) :
    T.linearTheory.poissonBracket (T.linearTheory.ceDifferential (cutJet ψ S)) O m +
      (1 / 2 : ℝ) • T.linearTheory.poissonBracket (T.linearTheory.poissonBracket
        (cutJet ψ S) (cutJet ψ S)) O m = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have hJ := hS.isClassicalObservable_cutJet hψ hψc (subset_univ (tsupport ψ))
  have hJ2 := hS.hasSmoothFirstDerivative_cutJet hψ hψc
  obtain ⟨hd, hd2⟩ := T.linearTheory.isHamiltonianDifferential.mem_smoothObservables (U := ⊤)
    (p := 0) (A := cutJet ψ S) ⟨hJ, hJ2⟩
  replace hd : IsClassicalObservable univ 1
      (T.linearTheory.ceDifferential (cutJet ψ S)) := by
    simpa [LInfinityTheory.observables] using hd
  have hb : IsClassicalObservable univ 1 (T.linearTheory.poissonBracket (cutJet ψ S)
      (cutJet ψ S)) := by
    simpa using LInfinityTheory.poissonBracket_mem (T := T.linearTheory) hJ hJ2 hJ
  have hb2 := LInfinityTheory.hasSmoothFirstDerivative_poissonBracket (T := T.linearTheory)
    hJ hJ2 hJ hJ2
  set R := T.linearTheory.ceDifferential (cutJet ψ S) + (1 / 2 : ℝ) •
    T.linearTheory.poissonBracket (cutJet ψ S) (cutJet ψ S) with hR_def
  have hs : IsClassicalObservable univ 1 ((1 / 2 : ℝ) • T.linearTheory.poissonBracket
      (cutJet ψ S) (cutJet ψ S)) :=
    isClassicalObservable_of_coeff fun j => Submodule.smul_mem _ _ (hb.coeff j)
  have hs2 : HasSmoothFirstDerivative T.density ((1 / 2 : ℝ) • T.linearTheory.poissonBracket
      (cutJet ψ S) (cutJet ψ S)) := fun j =>
    ⟨_, (Classical.epsilon_spec (hb2 j)).const_smul hμ (hb.coeff _) _⟩
  have hR : IsClassicalObservable univ 1 R :=
    isClassicalObservable_of_coeff fun j => Submodule.add_mem _ (hd.coeff j) (hs.coeff j)
  have hR2 : HasSmoothFirstDerivative T.density R := fun j =>
    ⟨_, (Classical.epsilon_spec (hd2 j)).add hμ (hd.coeff _) (hs.coeff _)
      (Classical.epsilon_spec (hs2 j))⟩
  have hz := poissonBracket_eq_zero_of_forall_firstDerivative hR hR2 hO hC fun j x hx => by
    filter_upwards [(h1 x hx).eventually_nhds] with z hz
    funext c
    have hδ : IsFirstDerivative T.density (R (1 + j)) (firstDerivative T.density (R (1 + j))) :=
      Classical.epsilon_spec (hR2 j)
    have e : ∀ w, IsTestKernel w → firstDerivative T.density (R (1 + j)) z c w = 0 := fun w hw => by
      refine eq_zero_of_forall_integral_mul_eq_zero hμ (hδ.contMDiff_apply c w hw) isOpen_interior
        (fun f hf hfc hfO => ?_) (mem_interior_iff_mem_nhds.2 hz)
      rw [← hδ.apply_firstTensor hf hfc c hw]
      refine hS.cutJet_master_equation hψ hψc (isTestKernel_firstTensor hf hfc c hw)
        fun y hy => notMem_tsupport_iff_eventuallyEq.1 fun h => hy ?_
      exact mem_interior_iff_mem_nhds.1 (hfO (tsupport_firstTensor_subset f c w h).1)
    obtain ⟨h₁, h₂, -, -⟩ := hδ.mem_observableTerms hμ (hR.coeff _) z c
    exact h₁.ext_testKernel (observableTerms T.bundle j univ 0).zero_mem.1
      h₂.isCompact_distSupport (by simp [distSupport_zero]) e
  rw [hR_def, LInfinityTheory.poissonBracket_add_left hd hd2 hs hs2 hO,
    LInfinityTheory.poissonBracket_smul_left _ hb hb2 hO] at hz
  exact hz

end Cutoff

/-- **The differential squares to zero**: this is what the master equation says. -/
theorem differentialWith_differentialWith (hW : IsOpen U)
    (hO : IsClassicalObservable U p O) :
    T.differentialWith S (T.differentialWith S O) = 0 := by
  funext m
  set L := T.linearTheory
  have hdO := hS.differentialWith_mem hW hO
  choose D _ hD hOD using hO.hasCompactSupportIn
  choose D' _ hD' hOD' using hdO.hasCompactSupportIn
  set C := (⋃ j ∈ Finset.range (m + 3), D j) ∪ ⋃ j ∈ Finset.range (m + 2), D' j
  have hC : ∀ j ≤ m + 2, distSupport (O j) ⊆ univ.pi fun _ => C := fun j hj => (hOD j).trans
    (pi_mono fun _ _ => subset_union_of_subset_left (subset_biUnion_of_mem (u := D)
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))) _)
  have hC' : ∀ j ≤ m + 1, distSupport (T.differentialWith S O j) ⊆ univ.pi fun _ => C :=
    fun j hj => (hOD' j).trans (pi_mono fun _ _ => subset_union_of_subset_right
      (subset_biUnion_of_mem (u := D') (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))) _)
  obtain ⟨φ, hφ, hφc, h1⟩ := exists_cutoff (n := n) (C := C)
    (((Finset.range (m + 3)).isCompact_biUnion fun j _ => hD j).union
      ((Finset.range (m + 2)).isCompact_biUnion fun j _ => hD' j))
  set J := cutJet φ S
  have hJ : IsClassicalObservable univ 0 J :=
    hS.isClassicalObservable_cutJet hφ hφc (subset_univ _)
  have hJ2 : HasSmoothFirstDerivative L.density J :=
    hS.hasSmoothFirstDerivative_cutJet hφ hφc
  have hO' : IsClassicalObservable univ p O :=
    isClassicalObservable_of_coeff fun j => observableTerms_mono (subset_univ _) (hO.coeff j)
  have step : ∀ j ≤ m + 1, T.differentialWith S O j =
      (L.ceDifferential O + L.poissonBracket J O) j := fun j hj =>
    hS.differentialWith_eq hφ hφc hO h1 fun i hi => hC i (by omega)
  -- the two applications
  rw [hS.differentialWith_eq hφ hφc hdO h1 hC']
  change L.ceDifferential (T.differentialWith S O) m +
    L.poissonBracket J (T.differentialWith S O) m = _
  rw [L.ceDifferential_congr step,
    LInfinityTheory.poissonBracket_congr (T := L) (A := J) (A' := J) (m := m)
      (B := T.differentialWith S O) (B' := L.ceDifferential O + L.poissonBracket J O)
      (fun _ _ => rfl) step,
    L.ceDifferential_add, LInfinityTheory.poissonBracket_add_right, Pi.add_apply, Pi.add_apply,
    L.ceDifferential_ceDifferential hO]
  -- the Jacobi identity with the cut-off action
  have j1 : L.ceDifferential (L.poissonBracket J O) m =
      L.poissonBracket (L.ceDifferential J) O m - L.poissonBracket J (L.ceDifferential O) m := by
    rw [L.isHamiltonianDifferential.map_poissonBracket (U := ⊤) (p := 0) ⟨hJ, hJ2⟩ hO']
    simp [Units.smul_def, sub_eq_add_neg]
  have j2 : L.poissonBracket J (L.poissonBracket J O) m =
      L.poissonBracket (L.poissonBracket J J) O m -
        L.poissonBracket J (L.poissonBracket J O) m := by
    conv_lhs => rw [LInfinityTheory.poissonBracket_jacobi hJ hJ2 hJ hJ2 hO']
    simp [Units.smul_def, sub_eq_add_neg]
  have j3 := hS.poissonBracket_masterResidual_eq_zero (m := m) hφ hφc hO h1
    fun j hj => hC j (by omega)
  funext w
  have e1 := congrFun j1 w
  have e2 := congrFun j2 w
  have e3 := congrFun (j3 : _ = (0 : Functional T.bundle m)) w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 e3 ⊢
  linarith

/-- **The differential is a derivation of the product.** -/
theorem differentialWith_observableMul (hA : IsClassicalObservable U p A)
    (hB : IsClassicalObservable U q B) :
    T.differentialWith S (observableMul A B) =
      observableMul (T.differentialWith S A) B +
        p.negOnePow • observableMul A (T.differentialWith S B) := by
  funext m
  set L := T.linearTheory
  have hAB := observableMul_mem hA hB
  choose D₁ _ hD₁ h₁ using hA.hasCompactSupportIn
  choose D₂ _ hD₂ h₂ using hB.hasCompactSupportIn
  choose D₃ _ hD₃ h₃ using hAB.hasCompactSupportIn
  set C := ⋃ j ∈ Finset.range (m + 2), D₁ j ∪ D₂ j ∪ D₃ j
  have hin : ∀ j ≤ m + 1, D₁ j ∪ D₂ j ∪ D₃ j ⊆ C := fun j hj =>
    subset_biUnion_of_mem (u := fun j => D₁ j ∪ D₂ j ∪ D₃ j)
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
  obtain ⟨φ, hφ, hφc, h1⟩ := exists_cutoff (n := n) (C := C)
    ((Finset.range (m + 2)).isCompact_biUnion fun j _ =>
      ((hD₁ j).union (hD₂ j)).union (hD₃ j))
  set J := cutJet φ S
  have hJ : IsClassicalObservable univ 0 J :=
    hS.isClassicalObservable_cutJet hφ hφc (subset_univ _)
  have hJ2 : HasSmoothFirstDerivative L.density J :=
    hS.hasSmoothFirstDerivative_cutJet hφ hφc
  have hU : ∀ {d : ℤ} {X : Jet T.bundle}, IsClassicalObservable U d X →
      IsClassicalObservable univ d X := fun hX =>
    isClassicalObservable_of_coeff fun j => observableTerms_mono (subset_univ _) (hX.coeff j)
  have eA : ∀ j ≤ m, T.differentialWith S A j = (L.ceDifferential A + L.poissonBracket J A) j :=
    fun j hj => hS.differentialWith_eq hφ hφc hA h1 fun i hi => (h₁ i).trans
      (pi_mono fun _ _ => (subset_union_left.trans subset_union_left).trans (hin i (by omega)))
  have eB : ∀ j ≤ m, T.differentialWith S B j = (L.ceDifferential B + L.poissonBracket J B) j :=
    fun j hj => hS.differentialWith_eq hφ hφc hB h1 fun i hi => (h₂ i).trans
      (pi_mono fun _ _ => (subset_union_right.trans subset_union_left).trans (hin i (by omega)))
  have hl : observableMul (T.differentialWith S A) B m =
      observableMul (L.ceDifferential A + L.poissonBracket J A) B m := by
    simp only [observableMul_eq_sum]
    exact Finset.sum_congr rfl fun r hr => by
      rw [eA _ (by have := Finset.mem_antidiagonal.mp hr; omega)]
  have hr : observableMul A (T.differentialWith S B) m =
      observableMul A (L.ceDifferential B + L.poissonBracket J B) m := by
    simp only [observableMul_eq_sum]
    exact Finset.sum_congr rfl fun r hr => by
      rw [eB _ (by have := Finset.mem_antidiagonal.mp hr; omega)]
  rw [hS.differentialWith_eq hφ hφc hAB h1 fun i hi => (h₃ i).trans
      (pi_mono fun _ _ => subset_union_right.trans (hin i (by omega))),
    Pi.add_apply, Pi.smul_apply, hl, hr, observableMul_add_left,
    (hU hA).observableMul_add_right (L.ceDifferential_mem (hU hB))
      (show IsClassicalObservable univ (q + 1) (L.poissonBracket J B) by
        simpa using LInfinityTheory.poissonBracket_mem (T := L) hJ hJ2 (hU hB)),
    L.ceDifferential_observableMul hA hB,
    LInfinityTheory.poissonBracket_observableMul hJ hJ2 hA hB,
    show (((0 : ℤ) + 1) * p) = p by ring]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add]
  abel

/-- **The classical observables on an open form a commutative differential graded algebra**. -/
theorem isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (fun d => {O | IsClassicalObservable (U : Set M) d O})
      (observableOne T.bundle) observableMul (T.differentialWith S) where
  zero_mem _ := isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _
  add_mem _ _ hA _ hB :=
    isClassicalObservable_of_coeff fun k => Submodule.add_mem _ (hA.coeff k) (hB.coeff k)
  smul_mem _ c _ hA := isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ c (hA.coeff k)
  one_mem := observableOne_mem _
  mul_mem _ _ _ hA _ hB := observableMul_mem hA hB
  d_mem _ _ hA := hS.differentialWith_mem U.isOpen hA
  add_mul _ _ _ _ _ _ _ _ := observableMul_add_left _ _ _
  smul_mul _ _ c _ _ _ _ := observableMul_smul_left c _ _
  one_mul _ _ hA := observableOne_mul hA
  mul_assoc _ _ _ _ hA _ hB _ hC := observableMul_assoc hA hB hC
  mul_comm _ _ _ hA _ hB := observableMul_comm hA hB
  d_add _ _ _ _ _ := T.differentialWith_add S _ _
  d_smul _ c _ _ := T.differentialWith_smul S c _
  d_d _ _ hA := hS.differentialWith_differentialWith U.isOpen hA
  d_mul _ _ _ hA _ hB := hS.differentialWith_observableMul hA hB

end IsClassicalInteraction

end ClassicalTheory

end BVTheory
