/-
The hat differential of an admissible diagram counts the elements of finite sets of disks.
-/
import Canon.BorderedFloer.Invariants.HatBoundary
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# The disks that the hat differential counts

On an admissible diagram and for a generic path only finitely many holomorphic disks, up to
translation, lead from one generator to another in the classes of index one that miss the basepoint,
and the coefficients of the hat differential are their numbers modulo two.

## Main results

* `FloerTheory.HatInvariance.holdsForGenericPath_hatBoundaryMap_eq_card`.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.HatInvariance

/-- If disjoint sets have finitely many elements altogether, these are counted by the sum of the
numbers of elements of the sets. -/
private theorem finsum_ncard_eq_card {ι α R : Type*} [AddCommMonoidWithOne R] {A : ι → Prop}
    {P : ι → Set α} (hP : ∀ {i j O}, O ∈ P i → O ∈ P j → i = j)
    (h : {O | ∃ i, A i ∧ O ∈ P i}.Finite) :
    ∑ᶠ (i) (_ : A i), ((P i).ncard : R) = h.toFinset.card := by
  have hs : {i | A i ∧ (P i).Nonempty}.Finite :=
    (h.biUnion (t := fun O => {i | O ∈ P i}) fun O _ =>
      Set.Subsingleton.finite fun i hi j hj => hP hi hj).subset
        fun i ⟨hi, O, hO⟩ => mem_iUnion₂.2 ⟨O, ⟨i, hi, hO⟩, hO⟩
  have hU : ⋃ i ∈ {i | A i ∧ (P i).Nonempty}, P i = (h.toFinset : Set α) := by
    ext O
    simp only [mem_iUnion, h.coe_toFinset, exists_prop]
    exact exists_congr fun i => ⟨fun ⟨hi, hO⟩ => ⟨hi.1, hO⟩, fun ⟨hi, hO⟩ => ⟨⟨hi, O, hO⟩, hO⟩⟩
  rw [← ncard_coe_finset, ← hU, hs.ncard_biUnion
    (fun i hi => h.subset fun O hO => ⟨i, hi.1, hO⟩)
    fun i _ j _ hne => disjoint_left.2 fun O hi hj => hne (hP hi hj), Nat.cast_finsum_mem hs]
  refine finsum_congr fun i => ?_
  by_cases hi : (P i).Nonempty
  · exact finsum_congr_Prop (propext (and_iff_left hi).symm) fun _ => rfl
  · simp [not_nonempty_iff_eq_empty.1 hi]

/-- Without circles no class has index one. -/
private theorem not_isMaslovIndex_one {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S)
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    ¬IsMaslovIndex a b φ 1 := by
  subst hd
  intro h
  simpa using (PointModel.hasClassMaslovIndex_iff SymmetricProductSpace.mk a b φ 1).1 h

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- If finitely many disks are counted, the coefficient is their number. -/
private theorem exists_hatBoundaryMap_eq_card (D : AnalyticDiagram o) (J : D.StructurePath)
    (x y : D.Generator)
    (h : {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      (IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) φ) ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ}.Finite) :
    ∃ s : Finset (Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)),
      (∀ O, O ∈ s ↔ ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 ∧
          O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ) ∧
        D.hatBoundaryMap J (Finsupp.single x 1) y = s.card := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  have : Finite D.Generator := Set.finite_coe_iff.2 (finite_generators ha hb hab)
  refine ⟨h.toFinset, fun O => ?_, ?_⟩
  · rw [h.mem_toFinset]
    refine exists_congr fun φ => and_assoc.trans (and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => (h 0 0).2 rfl, fun h _ n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
        (fun k => (hw k).1) (fun k => (hw k).2) hn h, fun e => e ▸ h⟩⟩)
  · refine (BrokenCount.linearCombination_single_apply (R := ZMod 2) _ x y).trans
      (Eq.trans (finsum_congr fun φ => finsum_congr_Prop (propext (and_congr
        ⟨fun h => (h 1).2 rfl, fun h μ => ⟨fun hμ =>
          (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h,
            fun e => e ▸ h⟩⟩ ⟨fun h _ => h, fun h => h 0⟩)) fun _ => rfl)
        (finsum_ncard_eq_card (fun h h' => eq_of_mem_unparametrizedModuli h h') h))

/-- **The hat differential counts holomorphic disks.**  On an admissible diagram, for a generic path
of nearly symmetric structures, the disks from `x` to `y`, up to translation, in the classes of
index one that miss the basepoint form a finite set, and the coefficient of `y` in `∂x` is the
number of its elements modulo two. -/
theorem holdsForGenericPath_hatBoundaryMap_eq_card (D : AnalyticDiagram o)
    (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      ∀ x y : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)),
        ∃ s : Finset (Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)),
          (∀ O, O ∈ s ↔
            ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
              IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
                IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 ∧
                O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) ∧
            D.hatBoundaryMap J (Finsupp.single x 1) y = s.card := by
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  rw [inter_univ]
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · refine ⟨univ, .univ, dense_univ, fun J _ x y => exists_hatBoundaryMap_eq_card D J.1 x y
      (finite_empty.subset ?_)⟩
    rintro O ⟨φ, ⟨h, -⟩, -⟩
    exact not_isMaslovIndex_one (by omega) _ _ φ h
  · let P : PointedDiagram := PointedDiagram.ofComplex (a := D.lower) (b := D.upper)
      (w' := fun _ : Fin 1 => D.basepoint) D.isDiagram (by omega) (fun _ _ => ⟨rfl, rfl⟩)
      fun _ => rfl
    let A : AnalyticData P :=
      ⟨⟨D.marked, D.nearDiagonal, D.metric, D.exists_isNearlySymmetric.elim fun _ h => h.1,
        D.meetsEveryRegion⟩, D.disjoint_closure, fun _ => D.basepoint_mem_marked⟩
    have hP : P.IsAdmissible := (PointedDiagram.isAdmissible_ofComplex_iff _ _ _ _).2 (by
      rw [range_const]
      exact hD)
    obtain ⟨S, hS, hSd, h⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved P hP A
    refine ⟨S, hS, hSd, fun J hJ x y => exists_hatBoundaryMap_eq_card D J.1 x y ?_⟩
    obtain ⟨h₁, h₂, -⟩ := h J hJ
    refine ((h₁ x).biUnion fun p hp => h₂ x p.1 p.2 hp.1 hp.2.1).subset ?_
    rintro O ⟨φ, ⟨hμ, hn⟩, hO⟩
    exact mem_iUnion₂.2 ⟨⟨y, φ⟩, ⟨hn, hμ, O, hO⟩, hO⟩

end FloerTheory.HatInvariance
