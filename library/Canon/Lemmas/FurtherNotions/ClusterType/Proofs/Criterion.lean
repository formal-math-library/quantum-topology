/-
The finite type criterion for labelled seeds with frozen variables.
-/
import Canon.Cluster.ClusterType
import Canon.Cluster.SemifieldSeed.Proofs.FiniteType
import Canon.Lemmas.Cluster.CoefficientTransfer.BoundarySeed
import Canon.Lemmas.FurtherNotions.ClusterType.GeometricSeeds
import Canon.StandardForms.ClusterType.Proofs.Classification

/-!
# The finite type criterion with frozen variables

The cluster algebra of a labelled seed with frozen variables has finitely many cluster variables
exactly when a seed reached from this one has a Cartan counterpart of finite type.  So it has a
type exactly when its cluster variables are finitely many.

## Main results

* `FurtherNotions.exists_isGeometricImage`: a labelled seed is the image of a seed of geometric type.
* `FurtherNotions.finite_clusterVariables_iff`: the criterion.
* `FurtherNotions.hasFiniteClusterType_iff`: a type found at one seed is the type.
* `FurtherNotions.exists_hasFiniteClusterType_iff`: finitely many cluster variables give a type.
-/

open Cluster Cluster.SkewSymmetrizableSeed ClusterAlgebra StandardForms.ClusterType

noncomputable section

namespace FurtherNotions

variable {K : Type*} [Field K] {m : ℕ} {ex : Finset (Fin m)}
  {T : (Fin m → K) × Matrix (Fin m) ex ℤ}

/-- **A labelled seed is the image of a seed of geometric type**, with the frozen labels as the
generators of a tropical semifield. -/
theorem exists_isGeometricImage (hT : AlgebraicIndependent ℤ T.1)
    (hB : (principalPart T.2).IsSkewSymmetrizable) {n : ℕ} (e : Fin n ≃ ex)
    (φ : Fin n ⊕ {i // i ∉ ex} ≃ Fin m) (hφ : ∀ i, φ (Sum.inl i) = e i) :
    ∃ (S : SemifieldSeed (FreeTropicalSemifield {i // i ∉ ex})
        (AmbientField (FreeTropicalSemifield {i // i ∉ ex}) (Fin n)) (Fin n))
      (f : AmbientField (FreeTropicalSemifield {i // i ∉ ex}) (Fin n) →+* K),
      IsGeometricImage φ e f FreeTropicalSemifield.generator S T := by
  obtain ⟨d, hd, hskew⟩ := hB
  obtain ⟨S, f, hS, hy, hx, hc, hu⟩ := exists_seed_of_algebraicIndependent
    (hT.comp φ φ.injective) (B := (principalPart T.2).submatrix e e)
    ⟨d ∘ e, fun i => hd _, fun i j => hskew _ _⟩ fun j i => T.2 (φ (.inr j)) (e i)
  refine ⟨S, f, ⟨hu, ?_, hy⟩, ?_⟩
  · rw [hS]
    ext i j
    simp [hφ, principalPart]
  · rintro (i | j)
    · exact (hx i).symm
    · rw [Sum.elim_inr, hc, Finset.prod_eq_single j (fun s _ hs => ?_) (by simp)]
      · simp [FreeTropicalSemifield.generator]
      · simp [FreeTropicalSemifield.generator, Finsupp.single_eq_of_ne hs]

/-- **The finite type criterion with frozen variables**: there are finitely many cluster variables
exactly when some seed that is reached has a Cartan counterpart of finite type. -/
theorem finite_clusterVariables_iff (hT : AlgebraicIndependent ℤ T.1)
    (hB : (principalPart T.2).IsSkewSymmetrizable) :
    (clusterVariables T).Finite ↔ ∃ T', LabelledReachable T T' ∧
      (principalPart T'.2).cartanCounterpart.IsFiniteTypeCartan := by
  let e : Fin ex.card ≃ ex := ex.equivFin.symm
  let φ : Fin ex.card ⊕ {i // i ∉ ex} ≃ Fin m :=
    (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ ex))
  have hφ : ∀ i, φ (Sum.inl i) = e i := fun i => rfl
  obtain ⟨S, f, h⟩ := exists_isGeometricImage hT hB e φ hφ
  have key : ∀ {S' T'}, IsGeometricImage φ e f FreeTropicalSemifield.generator S' T' →
      S'.B.cartanCounterpart.SameCartanKillingType (principalPart T'.2).cartanCounterpart := by
    intro S' T' h'
    refine ⟨e, ?_⟩
    rw [← h'.isGeometricType.toRows₁_eq]
    ext i j
    simp [Matrix.cartanCounterpart, principalPart, hφ]
  rw [h.clusterVariables_eq hφ, Set.finite_union, Set.finite_image_iff f.injective.injOn,
    and_iff_left (Set.finite_range _), finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved]
  constructor
  · rintro ⟨S', hS, hf⟩
    obtain ⟨T', hT', h'⟩ := h.exists_labelledReachable hφ hS
    exact ⟨T', hT', isFiniteTypeCartan_of_sameCartanKillingType hf (key h')⟩
  · rintro ⟨T', hT', hf⟩
    obtain ⟨S', hS, h'⟩ := h.exists_reachable hφ hT'
    exact ⟨S', hS, isFiniteTypeCartan_of_sameCartanKillingType hf
      (sameCartanKillingType_symm (key h'))⟩

/-- A Cartan matrix of finite type found at one seed that is reached is the type: there are then
finitely many cluster variables. -/
theorem hasFiniteClusterType_iff {J : Type*} [Finite J] [DecidableEq J] {A : Matrix J J ℤ} :
    HasFiniteClusterType T A ↔ AlgebraicIndependent ℤ T.1 ∧
      (principalPart T.2).IsSkewSymmetrizable ∧ A.IsFiniteTypeCartan ∧
        ∃ T', LabelledReachable T T' ∧
          (principalPart T'.2).cartanCounterpart.SameCartanKillingType A := by
  have := Fintype.ofFinite J
  refine ⟨fun ⟨hT, hB, hA, _, h⟩ => ⟨hT, hB, hA, h⟩, fun ⟨hT, hB, hA, T', hr, h⟩ =>
    ⟨hT, hB, hA, (finite_clusterVariables_iff hT hB).2 ⟨T', hr, ?_⟩, T', hr, h⟩⟩
  exact isFiniteTypeCartan_of_sameCartanKillingType hA (sameCartanKillingType_symm h)

/-- **A cluster algebra with finitely many cluster variables has a type**, and only such a cluster
algebra. -/
theorem exists_hasFiniteClusterType_iff (hT : AlgebraicIndependent ℤ T.1)
    (hB : (principalPart T.2).IsSkewSymmetrizable) :
    (∃ A : Matrix ex ex ℤ, HasFiniteClusterType T A) ↔ (clusterVariables T).Finite := by
  refine ⟨fun ⟨A, h⟩ => h.2.2.2.1, fun h => ?_⟩
  obtain ⟨T', hr, hf⟩ := (finite_clusterVariables_iff hT hB).1 h
  exact ⟨_, hT, hB, hf, h, T', hr, sameCartanKillingType_refl _⟩

end FurtherNotions
