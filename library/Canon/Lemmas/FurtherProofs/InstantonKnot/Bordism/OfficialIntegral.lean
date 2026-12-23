/-
Integrals over the official moduli spaces as integrals over the solutions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Representatives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryPieces

/-!
# Integrals over the official moduli spaces

The operators of the instanton complex are integrals of classes over moduli spaces of trajectories,
computed through parametrised pieces.  For official signs they are the integrals over the solutions
on the cylinder, up to the sign of the chosen basis of the coordinates.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.isClassIntegral`: a class with the
  values of a basic form has one integral over each moduli space.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set MeasureTheory InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Fredholm linearised equations have a dimension. -/
private theorem Perturbation.hasDimension_sliceDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
    (hz : P.problem.IsSolution ((), A)) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hF : (P.sliceDeriv hz.isField.1 hz.isField.2 hC 0).IsFredholm) : P.problem.HasDimension ((), A)
      (P.sliceDeriv hz.isField.1 hz.isField.2 hC 0).toLinearMap.index := by
  have hL := Family.isLinearization_linearization (P := P.family Unit)
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hC hz
  let e := ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit
  let f := ContinuousLinearEquiv.prodUnique ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF e f.symm
  exact ⟨_, (ContinuousLinearMap.ext (linearization_apply hL hz.isField.1 hz.isField.2 hC) :
    P.problem.linearization ((), A) = f.symm.toContinuousLinearMap ∘L
      P.sliceDeriv hz.isField.1 hz.isField.2 hC 0 ∘L e.toContinuousLinearMap) ▸ hL, h1, h2⟩

/-- **The dimension at a trajectory** is the index of the linearised flow equation. -/
private theorem Official.hasDimension_of_hasIndex {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [ConnectedSpace M]
    {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) {w : Set M} {π : InstantonWeb.Perturbation A univ w}
    {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
    (hS : IsTermOf g ho hA π L hB S) (hS' : S.IsRegular) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)
    (hz : S.line.problem.IsSolution ((), pathForm a)) {C : ℝ≥0}
    (hC : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded C) {k : ℤ}
    (hk : HasIndex g π L (fun t => B + ofForm (I := I) g ho hA P (a t)) k) :
    S.line.problem.HasDimension ((), pathForm a) k := by
  have h1 := h.isInstanton.isFredholm_sliceDeriv hS' hz.isField.2 hC
  have h2 := hasIndex_of_realises (realises_of_isTrajectory g ho hA hB hS h hS'
    h.isInstanton.isConnection hz.isField.2 hC) h1
  rw [hasIndex_unique_of_isConnection g π L (fun t => isConnection_add_ofForm g ho hA hB
    (h.isFlowLine.isConnectionPath.isConnection t)) hk h2]
  exact Perturbation.hasDimension_sliceDeriv hz hC h1

namespace FloerSlice

variable {N : FloerSlice} {η : ℤ} {d : OrientationData N.data} {o : N.datum.Signs} {k : ℕ}

section Piece

variable {X Y : {b // N.datum.term.IsCritical b}} {V : Set (EuclideanSpace ℝ (Fin k))}
  {φ : EuclideanSpace ℝ (Fin k) → ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {v : EuclideanSpace ℝ (Fin k) → Fin k → ℝ × N.datum.Slice → FormSpace}

/-- **The sign of the bases of a piece** does not depend on the point. -/
theorem isFrameSign_of_isPiece (ho : N.HasOfficialSigns η d o)
    (h : SliceDatum.IsPiece (X := X) (Y := Y) (o _) V φ v) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ V) (ha : (fun r => N.connection (φ s r)) ∈
      d.trajectories (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) k) :
    d.IsFrameSign (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) (fun r => N.connection (φ s r))
      (fun j => N.pairPath (v s j)) (η ^ k * coordinateSign k) := by
  obtain ⟨g, hg, ht⟩ := h.exists_isTrajectory hs
  have ha' := SliceDatum.pathForm_mem_withLimits (Y := ⟨_, Y.2.gaugeTransform hg⟩) (by simp) ht
  have e : (⟦⟨_, Y.2.gaugeTransform hg⟩⟧ : N.datum.CriticalClass) = ⟦Y⟧ :=
    Quotient.sound (.symm ⟨g, hg, rfl⟩)
  rw [e] at ha'
  obtain ⟨J, R, h1, h2, h3, h4, h5⟩ := h.exists_sign s hs ha'
  have h6 := ho.isFrameSign ha ha' h1 h2 h3 (fun j => congrArg Prod.fst (h4 j)) (by
    have h6 : (Matrix.of fun i j => (R (J j, 0)).2 i) = 1 := Matrix.ext fun i j => by
      rw [Matrix.of_apply, h4, Matrix.one_apply]
      exact Pi.single_apply j 1 i
    rw [h6, Matrix.det_one]
    exact one_pos)
  have h7 (j : Fin k) : (fun p => toForm (imaginaryPart (v s j p))) = v s j := funext fun p => by
    obtain ⟨ξ, h7, -⟩ := (h.isVariation s hs).2 j
    exact toForm_imaginaryPart (h7.isConnection.2 p)
  rw [h5] at h6
  have h8 : (fun j => N.pairPath fun p => toForm (imaginaryPart (v s j p))) =
      fun j => N.pairPath (v s j) := funext fun j => congrArg N.pairPath (h7 j)
  rwa [h8] at h6

/-- **Pieces parametrise parts of the moduli spaces.** -/
theorem isParametrisation_of_isPiece (ho : N.HasOfficialSigns η d o)
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv ⟦X⟧)).form - N.reference.form))
    (h : SliceDatum.IsPiece (X := X) (Y := Y) (o _) V φ v) :
    d.IsParametrisation (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) V
      (fun s r => N.connection (φ s r)) (fun s j => N.pairPath (v s j))
        fun _ => η ^ k * coordinateSign k := by
  let _ := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  obtain ⟨D, hD⟩ := N.datum.frame.exists_isSobolevPiece_cylinder
  have hC := N.datum.bundle.cylinder.imaginaryForms.isEmbedded hD
  have h1 := h.toIsTrajectoryChart
  rw [hX] at h1
  exact Official.isParametrisation_of_isTrajectoryChart (fun i => (N.data.isPositive i).1)
    N.marked.isTransverseCurve N.exists_term.choose_spec.2 ho.isOnBundle N.isRegular hC rfl h1
      (fun s hs j => ((h.isVariation s hs).2 j).imp fun _ h => h.2)
        fun s hs => isFrameSign_of_isPiece ho h hs
          (Official.mem_trajectories_of_isTrajectoryChart (fun i => (N.data.isPositive i).1)
            N.marked.isTransverseCurve N.exists_term.choose_spec.2 ho.isOnBundle N.isRegular hC rfl
              h1 hs)

/-- In even dimensions the signs are those of the basis of the coordinates. -/
private theorem isParametrisation (ho : N.HasOfficialSigns η d o) (hk : Even k)
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv ⟦X⟧)).form - N.reference.form))
    (h : SliceDatum.IsPiece (X := X) (Y := Y) (o _) V φ v) :
    d.IsParametrisation (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) V
      (fun s r => N.connection (φ s r)) (fun s j => N.pairPath (v s j))
        fun _ => coordinateSign k := by
  obtain ⟨h1, h2, h3, h4⟩ := isParametrisation_of_isPiece ho hX h
  refine ⟨h1, h2, h3, fun s hs => ⟨(h4 s hs).1, ?_, (h4 s hs).2.2⟩⟩
  obtain ⟨-, -, h5, -⟩ := id (h4 s hs).2.1
  have h6 : η ^ k = 1 := (Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left h5)).resolve_right
    fun h => absurd (hk.pow_nonneg η) (by rw [h]; decide)
  have h7 := (h4 s hs).2.1
  rwa [h6, one_mul] at h7

/-- **Trajectories of the instanton complex** are trajectories of the slice. -/
theorem exists_trajectory (hd : Official.IsOnBundle d N.reference)
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv ⟦X⟧)).form - N.reference.form))
    {B : ℝ → FrameOneForm N.data.atlas}
    (hB : B ∈ d.trajectories (N.classEquiv ⟦X⟧) (N.classEquiv ⟦Y⟧) k) :
    ∃ (Y' : {b // N.datum.term.IsCritical b})
      (a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), N.datum.term.IsTrajectory X.1 Y'.1 a ∧
        ((), pathForm a) ∈ N.datum.cylinder.ofDimension N.datum.perturbation.problem
          (SliceDatum.limits ⟦X⟧ ⟦Y⟧) k ∧ (fun r => N.connection (a r)) = B := by
  let _ := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  obtain ⟨h1, h2, Y', h3, h4⟩ := (hd.mem_trajectories_iff (fun i => (N.data.isPositive i).1)
    N.marked.isTransverseCurve N.exists_term.choose_spec.2).1 hB
  rw [← hX] at h4
  have h5 : (fun r => N.reference.form + Official.ofForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.bundle (Official.toForm (I := 𝓡 3)
        N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
          (B r - N.reference.form))) = B := funext fun r => by
    rw [Official.ofForm_toForm N.data.metric N.data.isOriented _ N.reference.isConnection
      (isOneForm_sub (h2 r) N.reference.isConnection), add_sub_cancel]
  obtain ⟨D, hD⟩ := N.datum.frame.exists_isSobolevPiece_cylinder
  have h6 := SliceDatum.pathForm_mem_withLimits (N := N.datum) (X := X) (Y := Y') (by simp) h4
  have e : (⟦Y'⟧ : N.datum.CriticalClass) = ⟦Y⟧ := N.classEquiv.injective h3
  rw [e] at h6
  exact ⟨Y', _, h4, ⟨h6, Official.hasDimension_of_hasIndex N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection N.exists_term.choose_spec.2
      N.isRegular h4 (SliceDatum.pathForm_mem_solutions (N := N.datum) (X := X) (Y := Y')
        (by simp) h4).1 (N.datum.bundle.cylinder.imaginaryForms.isEmbedded hD)
          (h5.symm ▸ h1)⟩, h5⟩

/-- Forms that give one connection are equal. -/
theorem eq_of_connection_eq {a a' : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.datum.bundle.IsConnection a) (ha' : N.datum.bundle.IsConnection a')
    (h : N.connection a = N.connection a') : a = a' := by
  rw [← Official.toForm_ofForm_add N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection ha,
    ← Official.toForm_ofForm_add N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection ha']
  exact congrArg (fun B => Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) (B - N.reference.form)) h

private theorem mem_irreducibles {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.datum.term.IsTrajectory X.1 Y.1 a) : a 0 ∈ N.datum.bundle.irreducibles := by
  have h1 := SliceDatum.sliceForm_mem_irreducibles N.isRegularUpTo
    ⟨_, (SliceDatum.pathForm_mem_solutions (by simp) ha).1,
      SliceDatum.pathForm_mem_withLimits (by simp) ha⟩
  have h2 : QuaternionBundle.sliceForm id 0 (pathForm a) = a 0 := rfl
  rwa [h2] at h1

private theorem mem_irreducibles_of_isPiece (h : SliceDatum.IsPiece (X := X) (Y := Y) (o _) V φ v)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) : φ s 0 ∈ N.datum.bundle.irreducibles ∧
      ∀ j, N.datum.bundle.IsConnection (timeSlice (v s j) 0) := by
  obtain ⟨g, hg, ht⟩ := h.exists_isTrajectory hs
  refine ⟨mem_irreducibles (Y := ⟨_, Y.2.gaugeTransform hg⟩) ht, fun j => ?_⟩
  obtain ⟨ξ, h1, -⟩ := (h.isVariation s hs).2 j
  exact h1.isConnection.isConnectionPath_timeSlice.isConnection 0

end Piece

/-- The one-form of a path of pairs at the time `0`. -/
private def timeForm (N : FloerSlice) :
    FramePairPath N.data.atlas →ₗ[ℝ] N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] where
  toFun u := Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) (u 0).2
  map_add' u v := Official.toForm_add (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) (u 0).2 (v 0).2
  map_smul' c u := Official.toForm_smul (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) c (u 0).2

/-- The form on the trajectories which a form on the connections gives at the time `0`. -/
private def trajectoryForm (κ : ℝ)
    (Θ : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k) :
    TrajectoryForm N.data.atlas k := fun B =>
  κ • (Θ (Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) (B 0 - N.reference.form))).compLinearMap (timeForm N)

/-- **The integral of a basic form over a moduli space** of trajectories. -/
private theorem exists_isModuliIntegral (ho : N.HasOfficialSigns η d o)
    (ho' : ∀ x, (o x).IsInvariant) (hk : Even k) (hk0 : k ≠ 0) (hk4 : k ≤ 4)
    {Θ : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Θ' : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (hΘ : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles Θ Θ')
    (hΘb : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ)
    (hΘb' : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ') (κ : ℝ)
    (s t : N.datum.CriticalClass) : ∃ r : ℝ, N.datum.integral o Θ s t = r ∧ d.IsModuliIntegral
      (N.classEquiv s) (N.classEquiv t) (trajectoryForm κ Θ) (coordinateSign k * κ * r) := by
  obtain ⟨X, rfl, hX⟩ := exists_representative ho.isOnBundle s
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep t
  obtain ⟨V, K, φ, v, h1, h2, h3, h4, h5⟩ := SliceDatum.exists_pieces (X := X) (Y := Y) (by simp)
    N.isSmoothTerm_term hk0 (hk4.trans (by norm_num)) (N.isRegularUpTo.mono (by exact_mod_cast hk4))
      (ho' _) hΘ hΘb hΘb'
  have key (n s) (hs : s ∈ K n) : (coordinateSign k : ℝ) * trajectoryForm κ Θ
      (fun r => N.connection (φ n s r)) (fun j => N.pairPath (v n s j)) =
        coordinateSign k * κ * Θ (φ n s 0) fun j => timeSlice (v n s j) 0 := by
    obtain ⟨h6, h7⟩ := mem_irreducibles_of_isPiece (h1 n).1 ((h1 n).2.1 hs)
    have h8 := Official.toForm_ofForm_add N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection h6.1
    have h9 (j : Fin k) := Official.toForm_ofForm N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.bundle (h7 j).2
    exact (congrArg ((coordinateSign k : ℝ) * ·) (congrArg (κ * ·)
      (congrArg₂ (fun B b => Θ B b) h8 (funext h9)))).trans (mul_assoc _ _ _).symm
  refine ⟨_, h5, V, K, fun n s r => N.connection (φ n s r), fun n s j => N.pairPath (v n s j),
    fun _ _ => coordinateSign k, fun n => ⟨isParametrisation ho hk hX (h1 n).1, (h1 n).2⟩, ?_,
      fun n => IntegrableOn.congr_fun ((h3 n).const_mul _) (fun s hs => (key n s hs).symm)
        (h1 n).2.2, ?_, ?_⟩
  · intro B hB
    obtain ⟨Y', a, ha, hd, rfl⟩ := exists_trajectory ho.isOnBundle hX hB
    obtain ⟨p, ⟨hp, rfl⟩, hu⟩ := h2 Y' a ha hd
    refine ⟨p, ⟨hp, rfl⟩, fun q hq => hu q ⟨hq.1, funext fun r => ?_⟩⟩
    obtain ⟨g, hg, ht⟩ := (h1 q.1).1.exists_isTrajectory ((h1 q.1).2.1 hq.1)
    exact eq_of_connection_eq (ht.isFlowLine.isConnectionPath.isConnection r)
      (ha.isFlowLine.isConnectionPath.isConnection r) (congrFun hq.2 r)
  · refine (h4.mul_left |coordinateSign k * κ|).congr fun n => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (h1 n).2.2 fun s hs =>
      (abs_mul _ _).symm.trans (congrArg abs (key n s hs).symm)
  · rw [← tsum_mul_left]
    exact tsum_congr fun n => (integral_const_mul _ _).symm.trans
      (setIntegral_congr_fun (h1 n).2.2 fun s hs => (key n s hs).symm)

/-- **A class with the values of a basic form** has one integral over each moduli space, for
orientation data on the bundle of the slice. -/
private theorem exists_isClassIntegral_iff (ho : N.HasOfficialSigns η d o)
    (ho' : ∀ x, (o x).IsInvariant) (hk : Even k) (hk0 : k ≠ 0) (hk4 : k ≤ 4)
    {Θ : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Θ' : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (hΘ : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles Θ Θ')
    (hΘb : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ)
    (hΘb' : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ')
    {W : FrameOneForm N.data.atlas → (Fin k → FrameOneForm N.data.atlas) → ℝ → Prop} {κ : ℝ}
    (hW : ∀ B ∈ N.datum.bundle.irreducibles, ∀ b : Fin k → FrameOneForm N.data.atlas,
      (∀ j, N.reference.bundle.IsOneForm (b j)) → ∃ f, W (N.connection B) b f)
    (hW' : ∀ B b f, W B b f → f = κ * Θ (Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) (B - N.reference.form)) fun j =>
        Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric N.data.isOriented
          (fun i => (N.data.isPositive i).1) (b j))
    (s t : N.datum.CriticalClass) : ∃ r : ℝ, N.datum.integral o Θ s t = r ∧ ∀ r',
      d.IsClassIntegral (N.classEquiv s) (N.classEquiv t) W r' ↔ r' = coordinateSign k * κ * r := by
  obtain ⟨r, hr, h⟩ := exists_isModuliIntegral ho ho' hk hk0 hk4 hΘ hΘb hΘb' κ s t
  refine ⟨r, hr, fun r' => ⟨fun ⟨Ω, hΩ, h'⟩ => ?_, ?_⟩⟩
  · refine Official.eq_of_isModuliIntegral (fun B hB v hv => ?_) h' h
    obtain ⟨X, rfl, hX⟩ := exists_representative ho.isOnBundle s
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep t
    obtain ⟨Y', a, ha, -, rfl⟩ := exists_trajectory ho.isOnBundle hX hB
    obtain ⟨α, hα, e⟩ := ho.isOnBundle (N.classEquiv ⟦X⟧)
    obtain ⟨f, hf⟩ := hW _ (mem_irreducibles ha) (fun j => (v j 0).2) fun j => by
      have h1 := ((hv j).1.1 0).2
      rwa [e] at h1
    exact (hΩ _ v f hf).trans (hW' _ _ f hf)
  · rintro rfl
    exact ⟨_, fun B v f hf => (hW' _ _ f hf).symm, h⟩

/-- The integral of a class which isomorphisms of bundles preserve, for carried data. -/
private theorem isClassIntegral_of_isCarried {d d' : OrientationData N.data}
    {τ : N.data.CriticalClass → FrameZeroForm N.data.atlas} (hc : Official.IsCarried d d' τ)
    {W : BifoldBundle N.data.atlas → FrameOneForm N.data.atlas →
      (Fin k → FrameOneForm N.data.atlas) → ℝ → Prop}
    (hW : ∀ {P B b r}, W P B b r → P.IsConnection B)
    (hW' : ∀ {P Q : BifoldBundle N.data.atlas} {σ B B'}, P.IsBundleIso Q σ →
      InstantonWeb.Carries σ B B' → P.IsConnection B → Q.IsConnection B' → ∀ b r, W P B b r →
        W Q B' (fun l => conjForm σ (b l)) r)
    {x y : N.data.CriticalClass} {r : ℝ} (h : d.IsClassIntegral x y (W (d.rep x).bundle) r) :
    d'.IsClassIntegral x y (W (d'.rep x).bundle) r :=
  have h1 := (hc.symm.isIso x).1
  hc.isClassIntegral (fun _ b r hr => hW' h1 (Marking.carries_carriedForm h1) (hW hr)
    (Marking.isConnection_carriedForm h1 (hW hr)) b r hr) h

/-- **A class with the values of a basic form** has one integral over each moduli space of the
instanton complex, if isomorphisms of bundles preserve it. -/
theorem HasOfficialSigns.isClassIntegral {τ : N.data.CriticalClass → FrameZeroForm N.data.atlas}
    (ho : N.HasOfficialSigns η d o) (hc : Official.IsCarried N.orientation d τ)
    (ho' : ∀ x, (o x).IsInvariant) (hk : Even k) (hk0 : k ≠ 0) (hk4 : k ≤ 4)
    {Θ : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Θ' : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (hΘ : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles Θ Θ')
    (hΘb : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ)
    (hΘb' : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Θ')
    {W : BifoldBundle N.data.atlas → FrameOneForm N.data.atlas →
      (Fin k → FrameOneForm N.data.atlas) → ℝ → Prop} {κ : ℝ}
    (hW : ∀ B ∈ N.datum.bundle.irreducibles, ∀ b : Fin k → FrameOneForm N.data.atlas,
      (∀ j, N.reference.bundle.IsOneForm (b j)) →
        ∃ f, W N.reference.bundle (N.connection B) b f)
    (hW' : ∀ B b f, W N.reference.bundle B b f → f = κ * Θ (Official.toForm (I := 𝓡 3)
      (M := N.Space) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        (B - N.reference.form)) fun j => Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric
          N.data.isOriented (fun i => (N.data.isPositive i).1) (b j))
    (hconn : ∀ {P B b r}, W P B b r → P.IsConnection B)
    (hiso : ∀ {P Q : BifoldBundle N.data.atlas} {σ B B'}, P.IsBundleIso Q σ →
      InstantonWeb.Carries σ B B' → P.IsConnection B → Q.IsConnection B' → ∀ b r, W P B b r →
        W Q B' (fun l => conjForm σ (b l)) r)
    (s t : N.datum.CriticalClass) : ∃ r : ℝ, N.datum.integral o Θ s t = r ∧
      N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t)
        (W (N.orientation.rep (N.classEquiv s)).bundle) (coordinateSign k * κ * r) ∧
      ∀ r', N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t)
        (W (N.orientation.rep (N.classEquiv s)).bundle) r' → r' = coordinateSign k * κ * r := by
  obtain ⟨r, hr, h⟩ := exists_isClassIntegral_iff ho ho' hk hk0 hk4 hΘ hΘb hΘb' hW hW' s t
  have e : (d.rep (N.classEquiv s)).bundle = N.reference.bundle := by
    obtain ⟨B, hB, e⟩ := ho.isOnBundle (N.classEquiv s)
    rw [e]
  rw [← e] at h
  exact ⟨r, hr, isClassIntegral_of_isCarried hc.symm hconn hiso ((h _).2 rfl),
    fun r' h' => (h r').1 (isClassIntegral_of_isCarried hc hconn hiso h')⟩

end FloerSlice

end FurtherProofs.InstantonKnot
