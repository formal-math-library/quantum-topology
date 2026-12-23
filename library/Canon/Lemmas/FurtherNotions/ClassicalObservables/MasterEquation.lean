/-
The classical master equation of a theory given by brackets.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.FreeTheory

/-!
# The master equation from the L∞ relations

The Hamiltonian field of the cut-off action of a local L∞ algebra is the family of its brackets
where the cut-off is one.  The field of the antibracket of the action with itself is the square of
that family, up to a factor, so it vanishes there by the L∞ relations.  The same holds for the free
theory of the linear bracket; what remains is the master equation of the interaction.

## Main statements

* `FurtherNotions.ClassicalObservables.poissonBracket_self_eq_zero`: observables whose field is that of
  the brackets.
* `FurtherNotions.ClassicalObservables.master_equation`: the classical master equation.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] {T : LInfinityTheory n M}
  {A B : Jet T.bundle} {k m : ℕ}

/-- The brackets are local. -/
theorem bracket_congr_nhds {u v : Kernel T.bundle k} (hu : IsSmoothKernel u)
    (hv : IsSmoothKernel v) {x : M} (h : u =ᶠ[𝓝 fun _ => x] v) :
    T.bracket k u x = T.bracket k v x := funext fun a => by
  have hB := T.isInsertion_bracket k
  obtain ⟨C, hC, -, hs⟩ := T.exists_compact_bracket (U := (∅ : Set M)) k
  have := (hB.isDistribution x a).apply_congr (hB.isCompact_distSupport x a) hu hv fun z hz => by
    rwa [show z = fun _ => x from funext fun i => (hs x a hz i trivial).resolve_right fun h => hC h]
  simpa [evalFunctional, onSmooth_apply _ hu, onSmooth_apply _ hv] using this

variable [BorelSpace M]

/-- **An observable whose Hamiltonian field is that of the brackets** on an open set has zero
antibracket with itself there. -/
theorem poissonBracket_self_eq_zero (hA : IsClassicalObservable univ 0 A)
    (hA2 : HasSmoothFirstDerivative T.density A) {R : Set M} (hR : IsOpen R)
    (h : ∀ k u, IsSmoothKernel u → ∀ x ∈ R, T.hamiltonianField 0 A k u x = T.bracket k u x)
    {w : Kernel T.bundle (1 + m)} (hw : IsTestKernel w) (hwR : ∀ y, w y ≠ 0 → ∀ i, y i ∈ R) :
    T.poissonBracket A A (1 + m) w = 0 := by
  have hZ2 := LInfinityTheory.hasSmoothFirstDerivative_poissonBracket hA hA2 hA hA2
  obtain ⟨hZ, ⟨C, -, hC, hZC⟩, -, -⟩ :=
    (LInfinityTheory.poissonBracket_mem hA hA2 hA).coeff (1 + m)
  have hμ := T.isSmoothPositiveDensity
  have hd := LInfinityTheory.isFirstDerivative_firstDerivative hZ2 m
  have hi := LInfinityTheory.isInsertion_hamiltonianField hA hA2
  have hH : ∀ v, IsSmoothKernel v → ∀ x ∈ R,
      T.hamiltonianField (0 + 0 + 1) (T.poissonBracket A A) m v x = 0 := fun v hv x hx => by
    have e : compositeFamily (T.hamiltonianField 0 A) (T.hamiltonianField 0 A) m v x = 0 := by
      refine Eq.trans ?_ (congrFun (T.coderivationSquare_eq_zero m _ hv) x)
      simp only [compositeFamily, coderivationSquare, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_
      have hu := (hv.castKernel (Finset.mem_antidiagonal.mp r.2).symm).reindex π
      have hX := (hi r.1.1).isSmoothKernel_applyFirst hu
      rw [h _ _ hX x hx]
      refine bracket_congr_nhds hX ((T.isInsertion_bracket _).isSmoothKernel_applyFirst hu) ?_
      have hc : Continuous fun y : Fin (1 + r.1.2) → M => y (Fin.castAdd r.1.2 0) :=
        continuous_apply _
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hR.mem_nhds hx)] with y hy
      funext γ
      rw [applyFirst_eq, applyFirst_eq, h _ _ (hu.firstSlice _ _) _ hy]
    rw [LInfinityTheory.hamiltonianField_poissonBracket hA hA2 hA hA2 m hv, Pi.sub_apply,
      Pi.smul_apply, e, smul_zero, sub_zero]
  rw [hd.apply_eq w hw]
  refine integral_eq_zero_of_ae (.of_forall fun x => Finset.sum_eq_zero fun c _ => ?_)
  by_cases hx : x ∈ R
  · rw [(hd.isDistribution x c).ext_testKernel (observableTerms T.bundle m univ 0).zero_mem.1
      (hd.isCompact_distSupport hC hZC hμ hZ x c) (by simp [distSupport_zero]) fun v hv => ?_]
    · rfl
    rw [← hd.apply_proj hC hZC hμ hZ x c hv]
    have e : ∀ b, ∑ a, (-1 : ℝ) ^ T.bundle.degree a * (T.coevaluation x a b *
        firstDerivative T.density (T.poissonBracket A A (1 + m)) x a v) = 0 := fun b => by
      simpa [LInfinityTheory.hamiltonianField] using congrFun (hH v hv.1 x hx) b
    simp only [← T.coevaluation_pairing, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← mul_zero (T.pairing x b c), ← e b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [show BVTheory.sliceFirst x c w = 0 from funext fun z => funext fun β => ?_,
      (hd.isDistribution x c).map_zero]
    by_contra h0
    exact hx (by simpa using hwR (Fin.append ![x] z) (fun h => h0 (congrFun h _)) (Fin.castAdd m 0))

/-- The Hamiltonian field is additive. -/
theorem hamiltonianField_add (hA : IsClassicalObservable univ 0 A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable univ 0 B)
    (hB2 : HasSmoothFirstDerivative T.density B) (u : Kernel T.bundle k) :
    T.hamiltonianField 0 (A + B) k u = T.hamiltonianField 0 A k u + T.hamiltonianField 0 B k u := by
  funext x a
  simp only [LInfinityTheory.hamiltonianField, Pi.add_apply,
    LInfinityTheory.firstDerivative_add hA hA2 hB hB2, mul_add, Finset.sum_add_distrib, neg_add]

variable {ψ : M → ℝ}

omit [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- On arrays over the set where the cut-off is one it does not change the coefficients. -/
theorem cutJet_apply_eq {E : FieldBundle n M} {J : Jet E} {s : Kernel E m} (hs : IsSmoothKernel s)
    (h1 : ∀ y ∈ tsupport s, ∀ i, ψ =ᶠ[𝓝 (y i)] 1) : cutJet ψ J m s = J m s := by
  rw [cutJet, mulFunctional_apply hs, mul_fun_eq_self (φ := powerCutoff ψ m)
    (fun y hy => Finset.prod_eq_one fun i _ => (h1 y hy i).self_of_nhds) subset_rfl]

variable (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
include hψ hψc

/-- The cut-off interaction is an observable of degree zero. -/
theorem isClassicalObservable_cutInteraction {U : Set M} (hU : tsupport ψ ⊆ U) :
    IsClassicalObservable U 0 (cutJet ψ (interaction T)) :=
  isClassicalObservable_cutJet (isDistribution_interaction T) (isSymmetric_interaction T)
    (isOfDegree_interaction T) hψ hψc hU

variable [T.HasFiniteOrder]

/-- The coefficients of the cut-off interaction are local. -/
theorem isLocalFunctional_cutInteraction (k : ℕ) :
    IsLocalFunctional T.density (cutJet ψ (interaction T) k) :=
  (isLocalFunctional_interaction T k).isLocalFunctional_mulFunctional
    (contMDiff_powerCutoff hψ k) (isCompact_tsupport_powerCutoff hψc k)

/-- The cut-off interaction has smooth first derivatives. -/
theorem hasSmoothFirstDerivative_cutInteraction :
    HasSmoothFirstDerivative T.density (cutJet ψ (interaction T)) := fun k =>
  (isLocalFunctional_cutInteraction hψ hψc (1 + k)).exists_isFirstDerivative
    T.isSmoothPositiveDensity
    ((isClassicalObservable_cutInteraction hψ hψc (subset_univ _)).isDistribution _)

/-- **Where the cut-off is one the Hamiltonian field of the cut-off interaction** consists of the
brackets with at least two arguments. -/
theorem hamiltonianField_cutInteraction {x : M} (hx : ψ =ᶠ[𝓝 x] 1) {u : Kernel T.bundle k}
    (hu : IsSmoothKernel u) : T.hamiltonianField 0 (cutJet ψ (interaction T)) k u x =
      T.bracket k u x - (freeTheory T).linearBracket k u x := by
  let L := (freeTheory T).linearTheory
  have h := congrFun (hamiltonianField_add (T := T) (B := L.cutoffPairing ψ)
    (isClassicalObservable_cutInteraction hψ hψc (subset_univ _))
    (hasSmoothFirstDerivative_cutInteraction hψ hψc)
    (LInfinityTheory.cutoffPairing_mem (T := L) hψ hψc)
    (LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing (T := L) hψ) u) x
  rw [show cutJet ψ (interaction T) + L.cutoffPairing ψ = T.cutoffPairing ψ by
    rw [cutJet_interaction T hψ hψc, sub_add_cancel], Pi.add_apply,
    LInfinityTheory.hamiltonianField_cutoffPairing hψ hψc hx hu] at h
  exact eq_sub_of_add_eq ((congrArg (HAdd.hAdd _)
    (LInfinityTheory.hamiltonianField_cutoffPairing (T := L) hψ hψc hx hu).symm).trans h.symm)

/-- **The master equation for the cut-off interaction**, where the cut-off is one. -/
theorem cutInteraction_master_equation {w : Kernel T.bundle (1 + m)} (hw : IsTestKernel w)
    (h1 : ∀ y ∈ tsupport w, ∀ i, ψ =ᶠ[𝓝 (y i)] 1) :
    opDerivation (T.bracket 1).toFieldOp (cutJet ψ (interaction T) (1 + m)) w + (1 / 2 : ℝ) *
      T.poissonBracket (cutJet ψ (interaction T)) (cutJet ψ (interaction T)) (1 + m) w = 0 := by
  have hR : IsOpen {x | ψ =ᶠ[𝓝 x] 1} := isOpen_setOfPred_eventually_nhds
  have hwR : ∀ y, w y ≠ 0 → ∀ i, y i ∈ {x | ψ =ᶠ[𝓝 x] 1} := fun y hy => h1 y (subset_tsupport _ hy)
  have hDψ := isClassicalObservable_cutInteraction (T := T) hψ hψc (subset_refl (tsupport ψ))
  have hD := isClassicalObservable_cutInteraction (T := T) hψ hψc (subset_univ _)
  have hD2 := hasSmoothFirstDerivative_cutInteraction (T := T) hψ hψc
  let L := (freeTheory T).linearTheory
  -- the action of the free theory, cut off by a function that is one near the interaction
  obtain ⟨P, hP, hP2, hPH, hPD⟩ : ∃ P : Jet T.bundle, IsClassicalObservable univ 0 P ∧
      HasSmoothFirstDerivative T.density P ∧
      (∀ k u, IsSmoothKernel u → ∀ x ∈ {x | ψ =ᶠ[𝓝 x] 1},
        T.hamiltonianField 0 P k u x = L.bracket k u x) ∧
      opDerivation (T.bracket 1).toFieldOp (cutJet ψ (interaction T) (1 + m)) w =
        T.poissonBracket P (cutJet ψ (interaction T)) (1 + m) w := by
    obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff (n := n) hψc.isCompact
    refine ⟨L.cutoffPairing χ, LInfinityTheory.cutoffPairing_mem hχ hχc,
      LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing (T := L) hχ, fun k u hu x hx =>
        LInfinityTheory.hamiltonianField_cutoffPairing (T := L) hχ hχc
          (hχ1 x (subset_tsupport _ (by simp [hx.self_of_nhds]))) hu, ?_⟩
    have h := (freeTheory T).ceDifferential_linearTheory hDψ (1 + m)
    rw [LInfinityTheory.ceDifferential_eq_poissonBracket (T := L) hχ hχc hχ1 hDψ fun j _ => ?_] at h
    · exact ((congrFun h w).trans (opDerivationSmooth_apply _ _ hw.1)).symm
    · obtain ⟨C, hC, -, hs⟩ := hDψ.hasCompactSupportIn j
      exact hs.trans (pi_mono fun _ _ => hC)
  have hS : IsClassicalObservable univ 0 (P + cutJet ψ (interaction T)) :=
    isClassicalObservable_of_coeff fun j => Submodule.add_mem _ (hP.coeff j) (hD.coeff j)
  have hS2 : HasSmoothFirstDerivative T.density (P + cutJet ψ (interaction T)) := fun k =>
    ⟨_, (LInfinityTheory.isFirstDerivative_firstDerivative hP2 k).add
      T.isSmoothPositiveDensity (hP.coeff _) (hD.coeff _)
      (LInfinityTheory.isFirstDerivative_firstDerivative hD2 k)⟩
  -- the two actions solve the master equation, their difference is that of the interaction
  have h0 : T.poissonBracket P P (1 + m) w = 0 :=
    poissonBracket_self_eq_zero (T := L) hP hP2 hR hPH hw hwR
  have h2 := poissonBracket_self_eq_zero hS hS2 hR (fun k u hu x hx => by
    rw [hamiltonianField_add hP hP2 hD hD2, Pi.add_apply, hPH k u hu x hx,
      hamiltonianField_cutInteraction hψ hψc hx hu]
    exact add_sub_cancel _ _) hw hwR
  rw [LInfinityTheory.poissonBracket_add_left hP hP2 hD hD2 hS,
    LInfinityTheory.poissonBracket_add_right, LInfinityTheory.poissonBracket_add_right,
    LInfinityTheory.poissonBracket_comm hD hD2 hP hP2] at h2
  simp only [zero_add, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul, Pi.add_apply, neg_neg,
    h0] at h2
  rw [hPD]
  linarith

/-- On arrays over the set where the cut-off is one the antibracket of the interaction with itself
is that of the cut-off interaction. -/
theorem bracketId_interaction_self {w : Kernel T.bundle m} (hw : IsTestKernel w)
    (h1 : ∀ y ∈ tsupport w, ∀ i, ψ =ᶠ[𝓝 (y i)] 1) :
    bracketId T.density T.coevaluation (interaction T) (interaction T) m w =
      T.poissonBracket (cutJet ψ (interaction T)) (cutJet ψ (interaction T)) m w := by
  have hμ := T.isSmoothPositiveDensity
  have hI := isDistribution_interaction T
  have hIl := isLocalFunctional_interaction T
  have hD := isClassicalObservable_cutInteraction (T := T) hψ hψc (subset_univ _)
  have hDl := isLocalFunctional_cutInteraction (T := T) hψ hψc
  rw [LInfinityTheory.poissonBracket, onSmooth_apply _ hw.1]
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_)
  obtain ⟨⟨k, l⟩, hkl⟩ := r
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hkl
  simp only [castKernel_rfl]
  suffices h : bracketArray T.density T.coevaluation (interaction T (1 + k)) π w =
      bracketArray T.density T.coevaluation (cutJet ψ (interaction T) (1 + k)) π w ∧
      ∀ y ∈ tsupport (bracketArray T.density T.coevaluation (cutJet ψ (interaction T) (1 + k)) π w),
        ∀ i, ψ =ᶠ[𝓝 (y i)] 1 by
    rw [h.1, cutJet_apply_eq (ClassicalTheory.isSmoothKernel_bracketArray_of_mem
      (T := freeTheory T) hD (hasSmoothFirstDerivative_cutInteraction hψ hψc) π hw.1) h.2]
  rcases eq_or_ne k 0 with rfl | hk
  · have hz : ∀ {F : Functional T.bundle (1 + 0)}, IsDistribution F → F = 0 →
        bracketArray T.density T.coevaluation F π w = 0 := fun hF e => by
      funext y γ
      simp [bracketArray, firstDerivative_eq_zero_of_eq_zero hμ hF e]
    have h0 : interaction T (1 + 0) = 0 := interaction_eq_zero T (by norm_num)
    rw [hz (hI _) h0, hz (hD.isDistribution _) (funext fun s => by
      simp [cutJet, mulFunctional, h0])]
    exact ⟨rfl, by simp⟩
  have key : ∀ {F : Functional T.bundle (1 + k)}, IsDistribution F →
      IsLocalFunctional T.density F → ∀ {y : Fin (1 + l) → M},
        y ∈ tsupport (bracketArray T.density T.coevaluation F π w) →
          ∀ i, ψ =ᶠ[𝓝 (y i)] 1 := fun hF hl y hy => by
    have hy' : diagFirst k y ∈ tsupport (reindex π w) := by
      by_contra h
      exact notMem_tsupport_iff_eventuallyEq.2 (bracketArray_eventuallyEq_zero
        (hl.isFirstDerivative_firstDerivative hμ hF).isDistribution
        (hl.distSupport_firstDerivative_subset hμ hF) hw.1
        (notMem_tsupport_iff_eventuallyEq.1 h)) hy
    have h2 : ∀ j, ψ =ᶠ[𝓝 (diagFirst k y j)] 1 := fun j => by
      simpa using h1 _ (tsupport_reindex_subset π w hy') (π⁻¹ j)
    refine Fin.addCases (fun j => ?_) fun j => ?_
    · have h3 := h2 (Fin.castAdd l ⟨0, Nat.pos_of_ne_zero hk⟩)
      rwa [diagFirst, Fin.append_left, Subsingleton.elim 0 j] at h3
    · simpa [diagFirst] using h2 (Fin.natAdd k j)
  refine ⟨funext fun y => ?_, fun y hy => key (hD.isDistribution _) (hDl _) hy⟩
  by_cases hy : ψ =ᶠ[𝓝 (y (Fin.castAdd l 0))] 1
  · exact bracketArray_congr ((hIl _).firstDerivative_mulFunctional hμ (hI _)
      (contMDiff_powerCutoff hψ _) (isCompact_tsupport_powerCutoff hψc _)
      (powerCutoff_eventuallyEq_one fun _ => hy)).symm
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (key (hI _) (hIl _) h _),
      image_eq_zero_of_notMem_tsupport fun h => hy (key (hD.isDistribution _) (hDl _) h _)]

omit hψ hψc in
variable (T) in
/-- **The classical master equation** of the interaction. -/
theorem master_equation (m : ℕ) {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    opDerivation (T.bracket 1).toFieldOp (interaction T m) w + (1 / 2 : ℝ) *
      bracketId T.density T.coevaluation (interaction T) (interaction T) m w = 0 := by
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff_coordinates (n := n) hw.2
  obtain rfl | ⟨l, rfl⟩ : m = 0 ∨ ∃ l, m = 1 + l := by
    rcases m with _ | l
    exacts [Or.inl rfl, Or.inr ⟨l, Nat.add_comm l 1⟩]
  · simp only [opDerivation, Finset.univ_eq_empty, Finset.sum_empty, zero_add, bracketId,
      Pi.neg_apply, Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray]
    refine mul_eq_zero_of_right _ (neg_eq_zero.2 (Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun π _ => ?_))
    have := Finset.mem_antidiagonal.mp r.2
    rw [interaction_eq_zero T (by omega)]
    rfl
  · have hQ := T.isEllipticComplex.isFieldOperator
    rw [bracketId_interaction_self hψ hψc hw h1, ← cutInteraction_master_equation hψ hψc hw h1]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => (cutJet_apply_eq
      (hQ.isSmoothKernel_applyAt 1 i hw.1.parity) fun y hy => h1 y ?_).symm)
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.2 ((hQ.applyAt_congr_nhds 1 i hw.1.parity
      isSmoothKernel_zero ((notMem_tsupport_iff_eventuallyEq.1 h).mono fun z hz =>
        funext fun α => by simp [parity, hz])).trans (.of_forall fun z => ?_)) hy
    simpa using congrFun (hQ.applyAt_smul 1 i 0 (isSmoothKernel_zero (E := T.bundle))) z

end FurtherNotions.ClassicalObservables
