/-
The interaction that the brackets of a local L∞ algebra define.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential

/-!
# The interaction of a local L∞ algebra

The brackets with at least two arguments of a local L∞ algebra with invariant pairing, paired with
one more field, are the Taylor coefficients of a local functional, the interaction of the theory.
On test arrays it is the cut-off action of the library for any cut-off that is one near the
support, so it is symmetric and of degree zero.

## Main definitions

* `FurtherNotions.ClassicalObservables.actionTerm`: the coefficients on test arrays.
* `FurtherNotions.ClassicalObservables.interaction`: the interaction.

## Main statements

* `FurtherNotions.ClassicalObservables.isDistribution_interaction` and the following: it is a local
  symmetric functional of degree zero.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {χ : M → ℝ} {k l r : ℕ}

/-- **A differential operator in the first places** of an array, the other points being those where
the result is taken, is a differential operator of the same order. -/
theorem isDiffOpOfOrder_firstSlice [T2Space M] [IsManifold (𝓡 n) ∞ M] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Kernel E k → (Fin k → M) → W}
    (hD : IsDiffOpOfOrder (powModel n k) r D) :
    IsDiffOpOfOrder (powModel n (k + l)) r fun (s : Kernel E (k + l)) y (δ : Fin l → Fin E.size) =>
      D (firstSlice (y ∘ Fin.natAdd k) δ s) (y ∘ Fin.castAdd l) := by
  have := boundaryless_powModel n k
  refine ⟨fun s hs => contMDiff_pi_space.2 fun δ => ?_, fun s t hs ht => funext fun y =>
      funext fun δ => ?_, fun c s hs => funext fun y => funext fun δ => ?_,
    fun fs hlen hf s hs => funext fun y => funext fun δ => ?_⟩
  · exact (hD.contMDiff_apply_family (P := Fin (k + l) → M) (IP := powModel n (k + l))
      (Φ := fun y => firstSlice (y ∘ Fin.natAdd k) δ s) (contMDiff_pi_space.2 fun α =>
        (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp (contMDiff_snd.prodMk
          ((contMDiff_pow_comp (Fin.natAdd k)).comp contMDiff_fst))))).comp
      (contMDiff_id.prodMk (contMDiff_pow_comp (Fin.castAdd l)))
  · exact congrFun (hD.map_add _ _ (IsSmoothKernel.firstSlice hs _ δ)
      (IsSmoothKernel.firstSlice ht _ δ)) _
  · exact congrFun (hD.map_smul c _ (IsSmoothKernel.firstSlice hs _ δ)) _
  · let A : Kernel E (k + l) → (Fin (k + l) → M) → (Fin l → Fin E.size) → W := fun s y δ =>
      D (firstSlice (y ∘ Fin.natAdd k) δ s) (y ∘ Fin.castAdd l)
    have key : ∀ (fs : List ((Fin (k + l) → M) → ℝ)) (s : Kernel E (k + l)),
        iteratedCommutator fs A s y δ =
        iteratedCommutator (fs.map fun f x => f (Fin.append x (y ∘ Fin.natAdd k))) D
          (firstSlice (y ∘ Fin.natAdd k) δ s) (y ∘ Fin.castAdd l) := fun fs => by
      induction fs with
      | nil => exact fun s => rfl
      | cons f fs ih =>
        intro s
        simp only [List.map_cons]
        show iteratedCommutator fs A (f • s) y δ - f y • iteratedCommutator fs A s y δ =
          iteratedCommutator _ D ((fun x => f (Fin.append x (y ∘ Fin.natAdd k))) •
            firstSlice (y ∘ Fin.natAdd k) δ s) (y ∘ Fin.castAdd l) -
          f (Fin.append (y ∘ Fin.castAdd l) (y ∘ Fin.natAdd k)) • iteratedCommutator _ D
            (firstSlice (y ∘ Fin.natAdd k) δ s) (y ∘ Fin.castAdd l)
        have e : Fin.append (y ∘ Fin.castAdd l) (y ∘ Fin.natAdd k) = y :=
          Fin.append_castAdd_natAdd
        rw [ih, ih, e]
        rfl
    refine (key fs s).trans ?_
    refine congrFun (hD.iteratedCommutator_eq_zero _ (by simpa using hlen) (fun g hg => ?_) _
      (IsSmoothKernel.firstSlice hs _ δ)) _
    obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
    exact (hf f hf').comp (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))

/-- A compact set of tuples has a function with compact support that is one near its
coordinates. -/
theorem exists_cutoff_coordinates [T2Space M] [IsManifold (𝓡 n) ∞ M] {K : Set (Fin k → M)}
    (hK : IsCompact K) : ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      ∀ y ∈ K, ∀ i, χ =ᶠ[𝓝 (y i)] 1 := by
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n) (C := ⋃ i, (fun y : Fin k → M => y i) '' K)
    (isCompact_iUnion fun i => hK.image (continuous_apply i))
  exact ⟨χ, hχ, hχc, fun y hy i => h1 _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)⟩

variable [MeasurableSpace M]

/-- The zero functional is local. -/
theorem isLocalFunctional_zero {μ : Measure M} : IsLocalFunctional μ (0 : Functional E k) :=
  ⟨fun _ _ => 0, ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
    fun c _ _ => (smul_zero c).symm, fun fs _ _ u _ => congrFun (iteratedCommutator_zero_op fs) u⟩,
    fun _ _ => by simp⟩

variable (T : LInfinityTheory n M)

/-- The coefficient of the action with `k + 1` arguments, on test arrays: minus the pairing of the
bracket of the first `k` arguments with the last. -/
def actionTerm (k : ℕ) : Functional T.bundle (k + 1) :=
  fun s => -pairingFunctional T.density T.pairing (T.bracket k) s

/-- The **interaction** of a local L∞ algebra with invariant pairing: the coefficients of its action
with at least three arguments. -/
def interaction : Jet T.bundle
  | 0 => 0
  | k + 1 => if 2 ≤ k then extendTest (actionTerm T k) else 0

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

variable {T} in
/-- The cut-off action is the action on cut-off arrays. -/
theorem cutoffPairing_apply (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    {s : Kernel T.bundle (k + 1)} (hs : IsSmoothKernel s) :
    T.cutoffPairing χ (k + 1) s = actionTerm T k (powerCutoff χ (k + 1) • s) := by
  have key : ∀ (j : ℕ) (h : 1 + k = j) (s : Kernel T.bundle j), IsSmoothKernel s →
      T.cutoffPairing χ j s = actionTerm T k
        (castKernel (h.symm.trans (Nat.add_comm 1 k)) (powerCutoff χ j • s)) := by
    rintro j rfl s hs
    rw [LInfinityTheory.cutoffPairing_eq_pairingFunctional hχ k hs, actionTerm, neg_inj]
    exact T.isSymmetric_pairing k _ _ ((hs.isTestKernel_mul_fun (contMDiff_powerCutoff hχ (1 + k))
      (isCompact_tsupport_powerCutoff hχc (1 + k))).castKernel _)
  exact key (k + 1) (Nat.add_comm 1 k) s hs

/-- On test arrays the action is the cut-off action, when the cut-off is one near the coordinates
of the support. -/
theorem actionTerm_eq (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set (Fin (k + 1) → M)} (h1 : ∀ y ∈ K, ∀ i, χ =ᶠ[𝓝 (y i)] 1)
    {s : Kernel T.bundle (k + 1)} (hs : IsSmoothKernel s) (hsK : tsupport s ⊆ K) :
    actionTerm T k s = T.cutoffPairing χ (k + 1) s := by
  rw [cutoffPairing_apply hχ hχc hs, mul_fun_eq_self (φ := powerCutoff χ (k + 1))
    (fun y hy => Finset.prod_eq_one fun i _ => (h1 y hy i).self_of_nhds) hsK]

/-- The coefficients of the action are integrals of a differential operator over the diagonal. -/
theorem isLocalFunctional_actionTerm [T.HasFiniteOrder] (k : ℕ) :
    IsLocalFunctional T.density (actionTerm T k) := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := LInfinityTheory.HasFiniteOrder.hasFiniteOrder_bracket (T := T) k
  let C : ((Fin (k + 1) → M) → (Fin 1 → Fin T.bundle.size) → Fin T.bundle.size → ℝ) →ₗ[ℝ]
      ((Fin (k + 1) → M) → ℝ) :=
    { toFun := fun g y => -∑ a, ∑ b, T.pairing (y (Fin.natAdd k 0)) a b * g y (fun _ => b) a
      map_add' := fun g g' => funext fun y => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun c g => funext fun y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          ring) }
  refine ⟨_, ⟨r, (isDiffOpOfOrder_firstSlice (l := 1) hD).pullback LinearMap.id C id
    (fun _ hg => hg) (fun g hg => ContMDiff.neg (contMDiff_finsetSum fun a _ =>
      contMDiff_finsetSum fun b _ => ((T.contMDiff_pairing a b).comp (contMDiff_pow_apply _)).mul
        (contMDiff_pi_space.1 (contMDiff_pi_space.1 hg _) a))) (fun _ hf => hf) (fun _ _ => rfl)
    fun f g => funext fun y => ?_⟩, fun s hs => ?_⟩
  · simp only [C, LinearMap.coe_mk, AddHom.coe_mk, id, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
      mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  · rw [actionTerm, pairingFunctional, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => congrArg Neg.neg (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_))
    have hb : Fin.append ![a] ![b] ∘ Fin.natAdd 1 = fun _ : Fin 1 => b := funext fun i =>
      (Fin.append_right ![a] ![b] i).trans (by rw [Subsingleton.elim i 0]; rfl)
    rw [applyFirst_eq, hb, hBD _ (hs.1.firstSlice _ _), Fin.append_left]
    rfl

variable [BorelSpace M]

/-- The coefficients of the action are linear forms on test arrays, smooth on smooth families. -/
theorem isTestFunctional_actionTerm (k : ℕ) : IsTestFunctional (actionTerm T k) := by
  have hJ : ∀ {χ : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      IsDistribution (T.cutoffPairing χ (k + 1)) := fun hχ hχc =>
    (LInfinityTheory.cutoffPairing_mem hχ hχc).isDistribution _
  refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_coordinates (n := n) (hs.2.union ht.2)
    rw [actionTerm_eq T hχ hχc h1 (hs.add ht).1 (tsupport_add s t),
      actionTerm_eq T hχ hχc h1 hs.1 subset_union_left,
      actionTerm_eq T hχ hχc h1 ht.1 subset_union_right]
    exact (hJ hχ hχc).map_add s t (hs.isAdmissible _) (ht.isAdmissible _)
  · obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_coordinates (n := n) hs.2
    rw [actionTerm_eq T hχ hχc h1 (hs.const_smul c).1 (tsupport_smul_subset_right (fun _ => c) s),
      actionTerm_eq T hχ hχc h1 hs.1 subset_rfl]
    exact (hJ hχ hχc).map_smul c s (hs.isAdmissible _)
  · obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_coordinates (n := n) hs.2
    rw [actionTerm_eq T hχ hχc h1 hs.projectKernel.1 (closure_mono fun x hx hz => hx (by
        funext α
        simp [FieldBundle.projectKernel, hz])),
      actionTerm_eq T hχ hχc h1 hs.1 subset_rfl]
    exact (hJ hχ hχc).apply_projectKernel s (hs.isAdmissible _)
  · refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_coordinates (n := n) hC
    refine ((hJ hχ hχc).contDiff_family m σ hσ fun t => ⟨univ, Filter.univ_mem, _,
      ((LInfinityTheory.cutoffPairing_mem (T := T) hχ hχc).hasCompactSupportIn
        (k + 1)).isCompact_distSupport, fun _ _ => inter_subset_right⟩).contDiffAt
        |>.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    exact actionTerm_eq T hχ hχc h1 (hσ.comp (contMDiff_const.prodMk contMDiff_id)) (hVC t ht)

/-- The values of the interaction on test arrays. -/
theorem interaction_apply (hk : 2 ≤ k) {s : Kernel T.bundle (k + 1)} (hs : IsTestKernel s) :
    interaction T (k + 1) s = actionTerm T k s := by
  rw [interaction, if_pos hk, (isTestFunctional_actionTerm T k).extendTest_apply_testKernel hs]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- The interaction is at least cubic. -/
theorem interaction_eq_zero (hk : k < 3) : interaction T k = 0 := by
  rcases k with _ | k
  · rfl
  · exact if_neg (by omega)

/-- The coefficients of the interaction, those of the action or zero. -/
theorem interaction_induction {P : (k : ℕ) → Functional T.bundle k → Prop} (h0 : ∀ k, P k 0)
    (h : ∀ k F, 2 ≤ k → IsDistribution F → (∀ s, IsTestKernel s → F s = actionTerm T k s) →
      P (k + 1) F) (k : ℕ) : P k (interaction T k) := by
  rcases lt_or_ge k 3 with hk | hk
  · rw [interaction_eq_zero T hk]
    exact h0 k
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hk' : 2 ≤ k := by omega
    refine h k _ hk' ?_ fun s hs => interaction_apply T hk' hs
    rw [interaction, if_pos hk']
    exact (isTestFunctional_actionTerm T k).extendTest_spec.1

/-- The coefficients of the interaction are functionals. -/
theorem isDistribution_interaction (k : ℕ) : IsDistribution (interaction T k) :=
  interaction_induction T (P := fun _ F => IsDistribution F)
    (fun k => (observableTerms T.bundle k univ 0).zero_mem.1) (fun _ _ _ h _ => h) k

/-- They are symmetric. -/
theorem isSymmetric_interaction (k : ℕ) : IsSymmetric (interaction T k) :=
  interaction_induction T (P := fun _ F => IsSymmetric F) (fun _ _ _ _ => rfl)
    (fun k F _ _ h π s hs => by
      have hc : Continuous fun y : Fin (k + 1) → M => y ∘ (π⁻¹ : Equiv.Perm _) :=
        continuous_pi fun i => continuous_apply _
      rw [h s hs, h _ ⟨hs.1.reindex π, (hs.2.image hc).of_isClosed_subset (isClosed_tsupport _)
        fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, funext fun i => by simp⟩⟩]
      exact congrArg Neg.neg (T.isSymmetric_pairing k π s hs)) k

/-- They have degree zero. -/
theorem isOfDegree_interaction (k : ℕ) : IsOfDegree (interaction T k) 0 :=
  interaction_induction T (P := fun _ F => IsOfDegree F 0) (fun _ _ _ _ => rfl)
    (fun k F _ _ h s hs h0 => by
      obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff_coordinates (n := n) hs.2
      rw [h s hs, actionTerm_eq T hχ hχc h1 hs.1 subset_rfl]
      exact (LInfinityTheory.cutoffPairing_mem hχ hχc).isOfDegree _ s hs h0) k

/-- They are local, if the brackets have finite order. -/
theorem isLocalFunctional_interaction [T.HasFiniteOrder] (k : ℕ) :
    IsLocalFunctional T.density (interaction T k) :=
  interaction_induction T (P := fun _ F => IsLocalFunctional T.density F)
    (fun _ => isLocalFunctional_zero)
    (fun k F _ _ h => by
      obtain ⟨D, hD, hFD⟩ := isLocalFunctional_actionTerm T k
      exact ⟨D, hD, fun s hs => (h s hs).trans (hFD s hs)⟩) k

end FurtherNotions.ClassicalObservables
