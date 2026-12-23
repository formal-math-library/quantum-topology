import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TraceFunctions
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.InvariantField

/-!
# Hitchin's operators and the twists

The twists by characters with values in the centre preserve the symplectic form and the complex
structures of the moduli space.  So Hitchin's operators commute with them when the functions that
define these operators are invariant.

## Main results

* `FurtherTheory.Faithful.exists_functions_twistModuli`: functions that the twists permute.
* `FurtherTheory.Faithful.commutesWithPullback_moduliOperator`: the operators.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n}

/-- The differentials of the twists are bijective. -/
theorem bijective_dSelf_twistModuli (Q : QuantumModuli g n d) (χ : Fin g × Fin 2 → ZMod n)
    (m : irreducibleModuli g n d) :
    letI := Q.charted
    Function.Bijective (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m) := by
  let := Q.charted
  let := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hτ : ∀ (χ : Fin g × Fin 2 → ZMod n) (m : irreducibleModuli g n d),
      MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m := fun χ =>
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus)).mdifferentiable (by simp)
  have h1 : ∀ (χ : Fin g × Fin 2 → ZMod n) (m : irreducibleModuli g n d) v,
      dSelf (𝓡 (moduliDim g n)) (twistModuli (-χ)) (twistModuli χ m)
        (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m v) = v := fun χ m v => by
    have h2 : (twistModuli (-χ) ∘ twistModuli χ : irreducibleModuli g n d → _) = id :=
      funext fun m => by
        rw [Function.comp_apply, twistModuli_add, neg_add_cancel, twistModuli_zero, id]
    have h3 := mfderiv_comp m (hτ (-χ) (twistModuli χ m)) (hτ χ m)
    rw [h2, mfderiv_id] at h3
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) => L v) h3).symm
  refine ⟨Function.LeftInverse.injective (h1 χ m), fun w =>
    ⟨dSelf (𝓡 (moduliDim g n)) (twistModuli (-χ)) (twistModuli χ m) w, ?_⟩⟩
  have h2 := h1 (-χ) (twistModuli χ m) w
  rwa [neg_neg, twistModuli_add, neg_add_cancel, twistModuli_zero] at h2

/-- There are smooth functions on the irreducible locus that the twists permute and whose
differentials have no common zero vector. -/
theorem exists_functions_twistModuli (Q : QuantumModuli g n d) :
    ∃ (r : ℕ) (H : Fin r → irreducibleModuli g n d → ℝ), (∀ i, Q.IsSmoothFunction (H i)) ∧
      (∀ m v, (∀ i, Q.dFunction (H i) m v = 0) → v = 0) ∧
        ∀ χ, ∃ σ : Equiv.Perm (Fin r), ∀ i m, H (σ i) (twistModuli χ m) = H i m := by
  let := Q.charted
  let := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨q, e, he, hinj⟩ := exists_traceFunctions Q.smooth_iff hg
  let φ := Fintype.equivFin (Fin q × (Fin g × Fin 2 → ZMod n))
  refine ⟨_, fun j m => e (φ.symm j).1 (twistModuli (φ.symm j).2 m),
    fun j => (he _).comp (IsModuliAtlas.contMDiff_twistModuli _ Q.smooth_iff hg),
    fun m v hv => hinj m v fun i => ?_, fun χ =>
      ⟨φ.symm.trans (((Equiv.refl _).prodCongr (Equiv.subRight χ)).trans φ), fun j m => ?_⟩⟩
  · have h := hv (φ (i, 0))
    simp only [Equiv.symm_apply_apply, twistModuli_zero] at h
    exact h
  · simp [twistModuli_add]

variable {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- The twists preserve the variations of the complex structures. -/
theorem dSelf_coordVariation (hD : ∀ m v, Differentiable ℝ fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) (χ : Fin g × Fin 2 → ZMod n)
    (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    letI := Q.charted
    dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (coordVariation Q C y a m v) =
      coordVariation Q C y a (twistModuli χ m) (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m v) := by
  let := Q.charted
  refine ((dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_coordVariation hD y a m v)).unique ?_
  refine (hasDerivAt_coordVariation hD y a (twistModuli χ m) _).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  exact (isHolomorphicSelfMap_twistModuli Q (C.isTeichmullerPoint_lift _) χ).2 m v

variable {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hJ : letI := Q.charted; ∀ i j,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))

include hF hJ

/-- **Hitchin's operators commute with the twists**, when the functions that define them are
invariant. -/
theorem commutesWithPullback_moduliOperator
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : letI := Q.charted; ∀ y, Q.IsSmoothFunction (φ y))
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
    {χ : Fin g × Fin 2 → ZMod n} {σ : Equiv.Perm ι}
    (hσ : ∀ i m, H (σ i) (twistModuli χ m) = H i m)
    (hφχ : ∀ y m, φ y (twistModuli χ m) = φ y m)
    (hψχ : ∀ y a m, ψ y a (twistModuli χ m) = ψ y a m) (k : ℕ+) (y : EuclideanSpace ℝ (Fin N))
    (a : Fin N) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    CommutesWithPullback (Q.smoothSections k) (moduliOperator Q C X Y W φ ψ k y a) Ψ.restrict := by
  let := Q.charted
  let := Q.isManifold
  have hτ := isHolomorphicSelfMap_twistModuli Q (C.isTeichmullerPoint_lift y) χ
  have hτd : ∀ m, MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m :=
    hτ.1.mdifferentiable (by simp)
  intro s hs
  funext p
  refine hF.hitchinOperator_comp (isCircleConnection Q.toPrequantumModuli) rfl
    (eq_zero_of_curvatureMap Q) (contMDiff_moduliCoeff hF hJ y a) hτ.1 ?_ ?_
    (fun x v => (hτ.2 x v).symm) ?_ ?_ (hψχ y a) hσ Ψ.contMDiff_restrict Ψ.map_θ (projIrr_twist Ψ)
    hs.1 p
  · exact fun m => (bijective_dSelf_twistModuli Q χ m).2
  · intro m v w
    exact congrArg (fun x : ℝ => 2 * Real.pi * x) (IsAtiyahBottForm.apply_mfderiv_twistModuli χ
      Q.symplecticForm_eq Q.smooth_iff (two_pos.trans_le Q.two_le_genus) m v w)
  · exact fun m v =>
      (dSelf_coordVariation (differentiable_complexStructure hF hJ) χ y a m v).symm
  · intro m v
    have h1 := mfderiv_comp m ((hφ y).mdifferentiable (by simp) (twistModuli χ m)) (hτd m)
    rw [show φ y ∘ twistModuli χ = φ y from funext (hφχ y)] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L v) h1).symm

end FurtherTheory.Faithful

end
