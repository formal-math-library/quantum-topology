/-
Integrals over the trajectories through families of trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ChartSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ContinuousValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsTrajectoryChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Unique

/-!
# Integrals over the trajectories

The trajectories from one critical connection to a class of critical connections lie in countably
many families of trajectories.  So an integral over them is a sum of integrals over sets of
parameters.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.IsPiece o V φ v`: families of trajectories with bases of
  the solutions of the linearised equations.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isPiece`: the piece through a solution.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_pieces`: the integral as a sum.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Filter Module MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : {B // N.term.IsCritical B}} {k : ℕ}

/-- **Pieces of the spaces of trajectories** from `X` to the class of `Y`: a family `φ` of
trajectories and bases `v` of the spaces of the solutions of their linearised equations.  These are
the derivatives of the family up to covariant derivatives, and they are positive for the
orientations `o` up to the sign of the chosen basis of the coordinates. -/
structure IsPiece
    (o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧)))
    (V : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (v : EuclideanSpace ℝ (Fin k) → Fin k → ℝ × N.Slice → FormSpace) : Prop extends
    N.term.IsTrajectoryChart X.1 Y.1 V φ where
  isVariation : ∀ s ∈ V, LinearIndependent ℝ (v s) ∧ ∀ j, ∃ ξ,
    N.term.IsVariation (pathForm (φ s)) (v s j) ∧ N.bundle.cylinder.IsSmooth ξ ∧
      (∀ p, (ξ p).re = 0) ∧ ∀ p, v s j p = N.bundle.cylinder.covForm (pathForm (φ s)) ξ p +
        headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s (EuclideanSpace.single j 1))
  exists_sign : ∀ s ∈ V, ∀ hs : pathForm (φ s) ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧),
    ∃ (J : Fin k → N.bundle.cylinder.imaginaryForms.jets)
      (R : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin k → ℝ)),
      (∀ j, N.bundle.cylinder.imaginaryForms.IsJet (J j).1 fun p => imaginaryPart (v s j p)) ∧
      corner R = N.perturbation.problem.fieldOperator ((), pathForm (φ s)) ∧ R.IsInvertible ∧
      (∀ j, R (J j, 0) = (0, Pi.single j 1)) ∧
      o.sign ⟨((), pathForm (φ s)), hs⟩ R = coordinateSign k

section Forms

variable {d : ℤ} (hW : N.cylinder.IsRegularUpTo N.perturbation d)
include hW

/-- The slices of solutions are irreducible. -/
theorem sliceForm_mem_irreducibles {A : ℝ × N.Slice → FormSpace}
    (hA : A ∈ N.cylinder.solutions N.perturbation) :
    QuaternionBundle.sliceForm id 0 A ∈ N.bundle.irreducibles := by
  obtain ⟨K, -, m, δ, -, h⟩ := isNeighbourhood_slice hW (isCompact_singleton (x := (0 : ℝ))) hA
  refine h A (QuaternionBundle.Ends.isSolution_of_mem_solutions hA).isConnection (fun p _ => ?_) 0
    rfl
  rw [sub_self, MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)]
  exact zero_le

end Forms

/-- **Through each solution there is a piece**, which is an open part of the space of orbits of
solutions. -/
theorem exists_isPiece (hE : finrank ℝ E = 3) (hN : N.term.IsSmoothTerm) (hk : k ≠ 0)
    (hW : N.cylinder.IsRegularUpTo N.perturbation k)
    {o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧))}
    (ho : o.IsInvariant) {Θ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΘ : N.bundle.IsBasic N.bundle.irreducibles Θ)
    (z : N.perturbation.problem.SolutionSpace
      (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k)) :
    ∃ r > 0, ∃ (γ : EuclideanSpace ℝ (Fin k) → N.perturbation.problem.SolutionSpace
        (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k))
      (φ : EuclideanSpace ℝ (Fin k) → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (v : EuclideanSpace ℝ (Fin k) → Fin k → ℝ × N.Slice → FormSpace),
      Problem.IsPositiveChart (P := N.perturbation.problem) o.sgn (ball 0 r) γ ∧
        (OrbitSpace.mk (γ 0) : OrbitSpace N.bundle.cylinder.boundedGaugeGroup _) =
          OrbitSpace.mk z ∧ IsPiece o (ball 0 r) φ v ∧ ∀ s ∈ ball 0 r,
            N.bundle.cylinder.IsGaugeEquivalent (γ s).field (pathForm (φ s)) ∧
              orbitDensity (Problem.coordinates k) γ s * N.perturbation.problem.value o.sgn
                ((Θ.comap (QuaternionBundle.sliceForm id 0)).onPairs Unit)
                  ((γ s).parameter, (γ s).field) =
                    Θ (φ s 0) fun j => timeSlice (v s j) 0 := by
  have hS : N.term.IsRegular := (hW.isMorse (.inr 0)).isRegular
  have : ConnectedSpace N.Slice := (hW.isMorse (.inr 0)).connectedSpace
  obtain ⟨Y', a, hY', ha, hza⟩ := exists_isTrajectory hE hS
    ((equation_family_eq_zero_iff_isSolutionOn z.isSolution.isField.1).1
      z.isSolution.equation_eq_zero) X z.mem.1
  obtain ⟨g, hg, e⟩ := Quotient.exact hY'.symm
  rw [← e] at ha
  have hd := (Problem.IsInvariant.mem_solutions z.2
    ⟨ha.isFlowLine.isConnectionPath.isConnection_pathForm, ha.exists_norm_le hE⟩ hza).2
  obtain ⟨r, hr, γ, φ, h1, h2, rfl, h3⟩ := exists_isTrajectoryChart hE hN hk hW o hg ha hd
  choose! u h4 h5 h6 using h3
  obtain ⟨D, hD⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hD
  refine ⟨r, hr, γ, φ, fun s j => QuaternionBundle.conjForm (u s).1.1 (Problem.direction
    (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2, h1, ?_, ⟨h2, fun s hs =>
      ⟨h5 s hs, fun j => ?_⟩, fun s hs hs' => ?_⟩, fun s hs => ⟨⟨_, (u s).1.2, h4 s hs⟩, ?_⟩⟩
  · exact OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl,
      .trans ⟨_, (u 0).1.2, h4 0 (mem_ball_self hr)⟩ hza.symm⟩)
  · obtain ⟨h7, ξ, h8⟩ := h6 s hs (EuclideanSpace.single j 1)
    exact ⟨ξ, h7, h8⟩
  · exact Perturbation.exists_sign_tangentVector ho h1 hs (hW.isRegularPoint le_rfl (γ s)) hC
      (γ s).mem.1 (h4 s hs) hs'
  · refine (h1.density_mul_value_eq hs _).trans ?_
    have h7 := (hΘ.comap_slice N.bundle.cylinder.toMetricBundle.isIdentification_refl (t := 0)
      fun _ => mem_univ _).apply_gaugeTransform (sliceForm_mem_irreducibles hW
        ⟨_, (γ s).isSolution, (γ s).mem.1⟩) (γ s).isSolution.isField.1 (u s).1.2
          fun i => QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet
            (Problem.tangentVector γ s (EuclideanSpace.single i 1)).2).isSmooth
    rw [h4 s hs] at h7
    exact h7.symm

private theorem isPiece_empty
    (o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧))) :
    IsPiece (k := k) o ∅ (fun _ _ _ => 0) fun _ _ _ => 0 where
  isOpen := isOpen_empty
  injOn := injOn_empty _
  isSmoothFamily _ := fun _ h => h.1.elim
  exists_isTrajectory h := h.elim
  isRegularAt h := h.elim
  exists_isVariation h := h.elim
  exists_isDecayingFamily := ⟨0, fun _ _ => 0, fun _ _ => 0, fun _ => ⟨univ, isOpen_univ,
    mem_univ _, fun _ h => h.2.1.elim, fun _ hK _ _ => ⟨0, 1, one_pos, fun _ _ hp =>
      (hK hp).1.elim⟩⟩, fun _ _ h => h.1.elim, fun _ h => h.elim⟩
  isVariation _ h := h.elim
  exists_sign _ h := h.elim

/-- **The integral over the trajectories** from `X` to the class of `Y` is a sum of integrals over
sets of parameters of pieces.  Each trajectory belongs to one parameter. -/
theorem exists_pieces (hE : finrank ℝ E = 3) (hN : N.term.IsSmoothTerm) (hk : k ≠ 0) (hk' : k ≤ 7)
    (hW : N.cylinder.IsRegularUpTo N.perturbation k)
    {o : (N.perturbation.family Unit).Signs (N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧))}
    (ho : o.IsInvariant) {Θ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Θ' : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (hΘ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Θ Θ')
    (hΘb : N.bundle.IsBasic N.bundle.irreducibles Θ)
    (hΘb' : N.bundle.IsBasic N.bundle.irreducibles Θ') :
    ∃ (V K : ℕ → Set (EuclideanSpace ℝ (Fin k)))
      (φ : ℕ → EuclideanSpace ℝ (Fin k) → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (v : ℕ → EuclideanSpace ℝ (Fin k) → Fin k → ℝ × N.Slice → FormSpace),
      (∀ n, IsPiece o (V n) (φ n) (v n) ∧ K n ⊆ V n ∧ MeasurableSet (K n)) ∧
      (∀ (Y' : {B // N.term.IsCritical B}) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
        N.term.IsTrajectory X.1 Y'.1 a → ((), pathForm a) ∈
          N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k →
            ∃! p : ℕ × EuclideanSpace ℝ (Fin k), p.2 ∈ K p.1 ∧ φ p.1 p.2 = a) ∧
      (∀ n, IntegrableOn (fun s => Θ (φ n s 0) fun j => timeSlice (v n s j) 0) (K n)) ∧
      (Summable fun n => ∫ s in K n, |Θ (φ n s 0) fun j => timeSlice (v n s j) 0|) ∧
      N.cylinder.integral (P := N.perturbation) o (Θ.comap (QuaternionBundle.sliceForm id 0)) =
        (∑' n, ∫ s in K n, Θ (φ n s 0) fun j => timeSlice (v n s j) 0 : ℝ) := by
  have hS : N.term.IsRegular := (hW.isMorse (.inr 0)).isRegular
  have : ConnectedSpace N.Slice := (hW.isMorse (.inr 0)).connectedSpace
  have hM := N.exists_time_pos
  have hP : N.perturbation.IsSmoothTerm := hN.perturbation _ _
  have hI := isIntegrand_slice hW hΘ hΘb hΘb' 0
  rcases isEmpty_or_nonempty (OrbitSpace N.bundle.cylinder.boundedGaugeGroup
    (N.perturbation.problem.SolutionSpace (N.cylinder.ofDimension N.perturbation.problem
      (limits ⟦X⟧ ⟦Y⟧) k))) with h0 | h0
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun n =>
      ⟨isPiece_empty o, subset_rfl, .empty⟩, fun Y' a ha hd => (h0.false (OrbitSpace.mk
        ⟨_, (pathForm_mem_solutions hE ha).1, hd⟩)).elim, fun n => integrableOn_empty, ?_, ?_⟩
    · simp
    · simp [QuaternionBundle.Ends.integral, Problem.integral, integral_of_isEmpty]
  have := N.cylinder.lindelofSpace_orbitSpace (P := N.perturbation.problem)
    (K := N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) fun z hz => hz.1
  choose r hr γ φ v h1 h2 h3 h4 using exists_isPiece hE hN hk hW ho hΘb
  -- countably many pieces
  obtain ⟨t, ht, -, htU⟩ := isLindelof_univ.elim_nhds_subcover (fun q => range
    ((ball 0 (r q.exists_mk_eq.choose)).domRestrict fun s => (OrbitSpace.mk
      (γ q.exists_mk_eq.choose s) : OrbitSpace N.bundle.cylinder.boundedGaugeGroup _)))
    fun q _ => (h1 _).isOpenEmbedding.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self (hr _)⟩,
      (h2 _).trans q.exists_mk_eq.choose_spec⟩
  obtain ⟨f, rfl⟩ := ht.exists_eq_range (by
    obtain ⟨q⟩ := h0
    obtain ⟨q', hq', -⟩ := mem_iUnion₂.1 (htU (mem_univ q))
    exact ⟨q', hq'⟩)
  set z := fun n => (f n).exists_mk_eq.choose
  have hφ n := (hW.isVolume_volume le_rfl).2 _ _ (h1 (z n)).toIsOrbitChart
  obtain ⟨K, hK, hK'⟩ := IsDensityChart.exists_parts hφ fun q => by
    obtain ⟨_, ⟨n, rfl⟩, ⟨s, hs⟩, h⟩ := mem_iUnion₂.1 (htU (mem_univ q))
    exact ⟨n, s, hs, h⟩
  obtain ⟨h5, h6, h7⟩ := IsDensityChart.hasSum_setIntegral hφ hK hK'
    (hW.integrable_value hP (by simp [hE]) hM ho hI hk' hE)
  have h8 n s (hs : s ∈ K n) : (Θ (φ (z n) s 0) fun j => timeSlice (v (z n) s j) 0) =
      orbitDensity (Problem.coordinates k) (γ (z n)) s * N.perturbation.problem.value o.sgn
        ((Θ.comap (QuaternionBundle.sliceForm id 0)).onPairs Unit)
          ((OrbitSpace.exists_mk_eq (OrbitSpace.mk (γ (z n) s) :
            OrbitSpace N.bundle.cylinder.boundedGaugeGroup _)).choose.parameter,
              (OrbitSpace.exists_mk_eq (OrbitSpace.mk (γ (z n) s) :
                OrbitSpace N.bundle.cylinder.boundedGaugeGroup _)).choose.field) :=
    (h4 _ s ((hK n).2 hs)).2.symm.trans (congrArg (_ * ·) (hW.value_eq le_rfl ho
      (hΘb.comap_slice N.bundle.cylinder.toMetricBundle.isIdentification_refl (t := 0)
        fun _ => mem_univ _) (sliceForm_mem_irreducibles hW ⟨_, (γ (z n) s).isSolution,
          (γ (z n) s).mem.1⟩) (OrbitSpace.exists_mk_eq _).choose_spec.symm).symm)
  refine ⟨fun n => ball 0 (r (z n)), K, fun n => φ (z n), fun n => v (z n), fun n =>
    ⟨h3 _, (hK n).2, (hK n).1⟩, fun Y' a ha hd => ?_, fun n => ?_, ?_, ?_⟩
  · let y : N.perturbation.problem.SolutionSpace
        (N.cylinder.ofDimension N.perturbation.problem (limits ⟦X⟧ ⟦Y⟧) k) :=
      ⟨((), pathForm a), (pathForm_mem_solutions hE ha).1, hd⟩
    obtain ⟨p, ⟨hp, hpy⟩, hu⟩ := hK' (OrbitSpace.mk y)
    refine ⟨p, ⟨hp, ?_⟩, fun q hq => hu q ⟨hq.1, ?_⟩⟩
    · have hs := (hK p.1).2 hp
      obtain ⟨g, hg, ht⟩ := (h3 (z p.1)).exists_isTrajectory hs
      have h9 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 hpy)).2
      exact eq_of_isGaugeEquivalent_pathForm (Y := ⟨_, Y.2.gaugeTransform hg⟩) hS ht ha
        ((h4 _ _ hs).1.symm.trans h9)
    · refine OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, ?_⟩)
      exact (congrArg (fun a => N.bundle.cylinder.IsGaugeEquivalent (γ (z q.1) q.2).field
        (pathForm a)) hq.2).mp (h4 _ _ ((hK q.1).2 hq.1)).1
  · exact (h5 n).congr_fun (fun s hs => (h8 n s hs).symm) (hK n).1
  · refine h6.congr fun n => setIntegral_congr_fun (hK n).1 fun s hs => ?_
    beta_reduce
    rw [h8 n s hs]
  · exact congrArg Complex.ofReal (h7.tsum_eq.symm.trans (tsum_congr fun n =>
      setIntegral_congr_fun (hK n).1 fun s hs => (h8 n s hs).symm))

end FurtherProofs.InstantonKnot.SliceDatum
