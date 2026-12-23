/-
Trajectories of index one over a slice which is divided into parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Number
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex

/-!
# Trajectories of index one move over one part

The index of a trajectory over a disjoint union is the sum of the indices over the parts.  If the
trajectories over the parts are regular, then a trajectory of index one moves over one part only.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.index_operator`: the index.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.exists_forall_eq`: **one part moves**.
-/

open scoped Quaternion
open Module
open FurtherProofs.InstantonKnot (ImaginaryForm pathForm)

namespace FurtherProofs.Orbifold.SliceDatum.AreLocalParts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {π : Type*} [Fintype π] {P : π → SliceDatum J}
  {j : ∀ k, OpenPartialHomeomorph (P k).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j) (hE : finrank ℝ E = 3)
  (hP : ∀ k, (P k).cylinder.IsRegularUpTo (P k).perturbation 1)
  {A B : {B // N.term.IsCritical B}} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (ha : N.term.IsTrajectory A.1 B.1 a)
include h hE hP ha

private theorem isFredholm_and_index : (N.operator (pathForm a)).IsFredholm ∧
    (N.operator (pathForm a)).toLinearMap.index =
      ∑ k, ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index := by
  let e := h.areRestrictions.areParts.cylinder.lpEquiv (ImaginaryForm 4)
  let D k := (P k).operator (pathForm fun t => a t ∘ j k)
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_piMap D fun k =>
    have hM : (P k).IsMorse := (hP k).isMorse (.inl 0)
    have := hM.connectedSpace
    (h.isTrajectory_comp ha k).isFredholm_operator hE hM.isRegular
  have h3 := FloerAnalysis.isFredholm_equiv_comp h1 h.jetEquiv e.symm
  have h4 : N.operator (pathForm a) =
      (e.symm : _ →L[ℝ] _) ∘L ContinuousLinearMap.piMap D ∘L (h.jetEquiv : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun u => e.eq_symm_apply.2 (funext fun k =>
      h.lpEquiv_operator ha.isFlowLine.isConnectionPath (isField_pathForm hE ha) k u)
  exact h4 ▸ ⟨h3.1, h3.2.trans h2⟩

/-- **The index** of a trajectory is the sum of the indices over the parts. -/
theorem index_operator : (N.operator (pathForm a)).toLinearMap.index =
    ∑ k, ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index :=
  (h.isFredholm_and_index hE hP ha).2

omit [Fintype π] in
/-- The parts over which a trajectory does not move. -/
theorem index_operator_eq_zero {k : π} (hk : ∀ t, a t ∘ j k = A.1 ∘ j k) :
    ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index = 0 := by
  have hM : (P k).IsMorse := (hP k).isMorse (.inl 0)
  obtain ⟨e, he⟩ := isInvertible_operator hE hM.isRegular (h.isTrajectory_comp ha k) hk
  exact he ▸ e.toLinearEquiv.index_eq_zero

/-- The index of a trajectory which moves over one part. -/
theorem index_operator_eq {i : π} (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k) :
    (N.operator (pathForm a)).toLinearMap.index =
      ((P i).operator (pathForm fun t => a t ∘ j i)).toLinearMap.index := by
  classical
  rw [h.index_operator hE hP ha]
  exact Finset.sum_eq_single i (fun k _ hk => h.index_operator_eq_zero hE hP ha (hi k hk))
    fun hi => (hi (Finset.mem_univ i)).elim

/-- **Exactly one part moves** along a trajectory of index one. -/
theorem exists_forall_eq (h1 : (N.operator (pathForm a)).toLinearMap.index = 1) :
    ∃ i, ((P i).operator (pathForm fun t => a t ∘ j i)).toLinearMap.index = 1 ∧
      ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k := by
  classical
  rw [h.index_operator hE hP ha] at h1
  have h0 (k : π) : 0 ≤ ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index := by
    by_contra! h2
    have h3 := (surjective_operator (X := h.restrict k A) (Y := h.restrict k B) hE (hP k)
      (h.isTrajectory_comp ha k) (h2.le.trans zero_le_one)).2
    exact h2.not_ge (h3 ▸ Int.natCast_nonneg _)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k => ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index) (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase i,
      ((P k).operator (pathForm fun t => a t ∘ j k)).toLinearMap.index :=
    Finset.sum_nonneg fun k _ => h0 k
  have h4 := (h0 i).lt_of_ne' hi
  refine ⟨i, by omega, fun k hk t => ?_⟩
  refine eq_of_index_operator_nonpos (X := h.restrict k A) (Y := h.restrict k B) hE (hP k)
    (h.isTrajectory_comp ha k) ?_ t
  have h5 := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  omega

/-- **The velocity of a trajectory which moves over one part** gives the linearised equation a
further equation which makes it an isomorphism. -/
theorem exists_isVelocityOperator {i : π} (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k)
    (h1 : ((P i).operator (pathForm fun t => a t ∘ j i)).toLinearMap.index = 1) :
    ∃ K S, N.IsVelocityOperator a K S := by
  obtain ⟨K', S', hS⟩ := SliceDatum.exists_isVelocityOperator (X := h.restrict i A)
    (Y := h.restrict i B) hE (hP i) (h.isTrajectory_comp ha i) h1
  obtain ⟨K, hK, hK0⟩ := exists_isJet_velocity hE ha
  obtain rfl : h.restrictJets i K = K' :=
    Subtype.ext (MetricBundle.IsJet.eq (h.isJet_restrictJets i hK) hS.isJet)
  let ℓ : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] Fin 1 → ℝ :=
    .snd ℝ _ _ ∘L S' ∘L .inl ℝ _ _ ∘L h.restrictJets i
  obtain ⟨h2, h3⟩ := ScaledHalfPlane.isFredholm_prod (h.isFredholm_and_index hE hP ha).1 ℓ
  rw [h.index_operator_eq hE hP ha hi, h1, finrank_fin_fun, Nat.cast_one, sub_self] at h3
  have h4 : Function.Injective ((N.operator (pathForm a)).prod ℓ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => h.jetEquiv.injective (funext fun k => ?_)
    have h5 := h.lpEquiv_operator ha.isFlowLine.isConnectionPath (isField_pathForm hE ha) k u
    have h6 : (P k).operator (pathForm fun t => a t ∘ j k) (h.restrictJets k u) = 0 :=
      h5.symm.trans (congrFun ((congrArg _ (congrArg Prod.fst hu)).trans (map_zero _)) k)
    rw [map_zero, h.jetEquiv_apply]
    rcases eq_or_ne k i with rfl | hk
    · have h7 : (S' (h.restrictJets k u, 0)).2 = 0 := congrArg Prod.snd hu
      have h8 : (S' (h.restrictJets k u, 0)).1 = 0 :=
        (congrArg (· (h.restrictJets k u)) hS.corner_eq).trans h6
      exact congrArg Prod.fst
        (hS.isInvertible.injective ((Prod.ext h8 h7).trans (map_zero S').symm))
    · have hM : (P k).IsMorse := (hP k).isMorse (.inl 0)
      exact (isInvertible_operator hE hM.isRegular (h.isTrajectory_comp ha k)
        (hi k hk)).injective (h6.trans (map_zero _).symm)
  have := h2.finite_coker
  rw [LinearMap.index_of_injective (f := ((N.operator (pathForm a)).prod ℓ).toLinearMap) h4,
    neg_eq_zero, Int.natCast_eq_zero, finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at h3
  exact ⟨K, (N.operator (pathForm a)).prod ℓ ∘L .fst ℝ _ _, hK, rfl,
    .comp ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h4) h3,
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩ ⟨.prodUnique ℝ _ _, rfl⟩, hK0, hS.pos⟩

end FurtherProofs.Orbifold.SliceDatum.AreLocalParts
