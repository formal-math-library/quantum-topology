/-
Floer's counts do not depend on the representatives of the generators.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSignTransport
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.FurtherNotions.InstantonFloer.IndexOneOperator
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The counts under a change of representatives

Let two systems of orientation data differ by a gauge transformation `g a` of the representative
of each class `a`, the framing being carried along.  Conjugation by `g a` carries the trajectories
of index one from `a` of the one system to those of the other, their orbits to orbits and their
signs to signs, so the counts, the differential and the homology are equal.

## Main results

* `GaugeAnalysis.Closed.isTrajectorySign_gaugeTransform`: signs under gauge transformations.
* `GaugeAnalysis.Closed.IsRegauged.trajectoryOrbits_eq`: the orbits correspond.
* `GaugeAnalysis.Closed.IsRegauged.count_eq`: the counts are equal.
* `GaugeAnalysis.Closed.IsRegauged.differential_eq`, `GaugeAnalysis.Closed.IsRegauged.homology_eq`.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign)
open FurtherNotions.InstantonFloer (IsIndexOneOperator mem_trajectoryOrbits_iff)

noncomputable section

namespace GaugeAnalysis.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {g k : M → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of a gauge transformation is one. -/
theorem inv_mem_gaugeGroup (hg : g ∈ gaugeGroup M) : g⁻¹ ∈ gaugeGroup M := by
  rw [show g⁻¹ = fun x => star (g x) from funext (inv_eq_star_of_mem_gaugeGroup hg)]
  exact star_mem_gaugeGroup hg

/-- A gauge transformation followed by its inverse is the identity on forms. -/
theorem gaugeTransform_inv_gaugeTransform (hg : g ∈ gaugeGroup M) (A : Form M) :
    gaugeTransform e g⁻¹ (gaugeTransform e g A) = A := by
  rw [← gaugeTransform_mul e hg (inv_mem_gaugeGroup hg),
    show (fun x => g x * g⁻¹ x) = fun _ => (1 : ℍ[ℝ]) from funext fun x =>
      mul_inv_cancel₀ fun h0 => by simpa [h0] using hg.2 x]
  exact funext fun a => funext fun x => by
    simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

/-- A gauge transformation is injective on forms. -/
theorem gaugeTransform_injective (hg : g ∈ gaugeGroup M) :
    Function.Injective (gaugeTransform e g) :=
  Function.LeftInverse.injective (gaugeTransform_inv_gaugeTransform hg)

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Conjugations of a border by `g`, then by `k`, are one conjugation by `g * k`. -/
theorem transport_gaugeConj_comp (b : Border (PairPath M) (PairPath M)) :
    (b.transport (gaugeConj g) (gaugeConj g⁻¹)).transport (gaugeConj k) (gaugeConj k⁻¹) =
      b.transport (gaugeConj (g * k)) (gaugeConj (g * k)⁻¹) := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have h : ∀ (p q : M → ℍ[ℝ]) (u : PairPath M),
      gaugeConj q (gaugeConj p u) = gaugeConj (p * q) u := fun p q u => by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [gaugeConj, mul_assoc]
  have hinv : k⁻¹ * g⁻¹ = (g * k)⁻¹ := funext fun x => (mul_inv_rev (g x) (k x)).symm
  simp only [Border.transport, h, hinv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation by `g`, then back, leaves a border unchanged. -/
theorem transport_gaugeConj_inv (hg : g ∈ gaugeGroup M) (b : Border (PairPath M) (PairPath M)) :
    (b.transport (gaugeConj g) (gaugeConj g⁻¹)).transport (gaugeConj g⁻¹) (gaugeConj g⁻¹⁻¹) =
      b := by
  rw [transport_gaugeConj_comp,
    show g * g⁻¹ = 1 from funext fun x => mul_inv_cancel₀ fun h0 => by simpa [h0] using hg.2 x]
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have h1 : gaugeConj (1 : M → ℍ[ℝ]) = id := by
    funext u t
    simp [gaugeConj]
  simp only [Border.transport, inv_one, h1]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e}
  {π : P.Element} {A : ℝ → Form M} {bA c fα fβ : Border (PairPath M) (PairPath M)} {σ : ℤ}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The velocity of a transformed path is the conjugated velocity. -/
theorem gaugeConjEquiv_velocity (hg : g ∈ gaugeGroup M) (A : ℝ → Form M) :
    gaugeConjEquiv hg (velocity A) = velocity fun t => gaugeTransform e g (A t) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (g x)⁻¹ * (velocity A t).1 x * g x = _
    simp [velocity]
  · show (g x)⁻¹ * deriv (fun s => A s a x) t * g x =
      deriv (fun s => (g x)⁻¹ * A s a x * g x + (g x)⁻¹ * e.deriv a g x) t
    rw [deriv_add_const, inv_eq_star_of_mem_gaugeGroup hg, deriv_mul_mul_of_inverse
      (mul_star_of_mem_gaugeGroup hg x) (mul_star_of_mem_gaugeGroup hg x)]

/-- The operators along a path and along its transform correspond on the orientation sections. -/
theorem pathOperator_push (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t)) (r : ℝ → ℝ) :
    ∀ u ∈ (orientationSubmodule e : Set (PairPath M)),
      pathOperator (fun t => hessian P π (gaugeTransform e g (A t))) r
          ((gaugeBorderEquiv e hg).unknown u) =
        (gaugeBorderEquiv e hg).rhs (pathOperator (fun t => hessian P π (A t)) r u) :=
  fun _ hu => FarTopology.InstantonClosed.pathOperator_gaugeConj hg hA r
    (orientationSubmodule_le_smoothPaths hu)

/-- **Auxiliary borders are carried by gauge transformations.** -/
theorem isAuxiliaryPair_gaugeTransform (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t))
    (h : IsAuxiliaryPair P π bA c A) :
    IsAuxiliaryPair P π (bA.transport (gaugeConj g) (gaugeConj g⁻¹))
      (c.transport (gaugeConj g) (gaugeConj g⁻¹)) fun t => gaugeTransform e g (A t) := by
  obtain ⟨hm, hn, hb, hv, hc⟩ := h
  rw [← push_gaugeBorderEquiv (e := e) hg, ← push_gaugeBorderEquiv (e := e) hg]
  refine ⟨hm, hn, ?_, fun i => ?_, ?_⟩
  · rw [← coe_orientationSubmodule, ← pathOperator_hessian_zero] at hb ⊢
    exact ((gaugeBorderEquiv e hg).isFraming_push_on (pathOperator_push hg hA _) bA).2 hb
  · show 0 < bA.Q ((gaugeConjEquiv hg).symm (velocity fun t => gaugeTransform e g (A t))) i
    rw [← gaugeConjEquiv_velocity hg A, LinearEquiv.symm_apply_apply]
    exact hv i
  · rw [← coe_orientationSubmodule] at hc ⊢
    exact (gaugeBorderEquiv e hg).isComplexFraming_push (pathOperator_push hg hA _)
      (fun u => (gaugeConj_commutes 0 u).2) (fun u => (gaugeConj_commutes 0 u).2) hc

/-- **Gluing relations are carried by gauge transformations.** -/
theorem gluesWithSign_gaugeTransform (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t))
    (h : GluesWithSign P π bA c fα fβ A σ) :
    GluesWithSign P π (bA.transport (gaugeConj g) (gaugeConj g⁻¹))
      (c.transport (gaugeConj g) (gaugeConj g⁻¹)) (fα.transport (gaugeConj g) (gaugeConj g⁻¹))
      (fβ.transport (gaugeConj g) (gaugeConj g⁻¹)) (fun t => gaugeTransform e g (A t)) σ := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  simp only [← push_gaugeBorderEquiv (e := e) hg]
  have key : ∀ (s : ℝ) (b : Border (PairPath M) (PairPath M)),
      ((gaugeBorderEquiv e hg).push b).transport (shift s) (shift (-s)) =
        (gaugeBorderEquiv e hg).push (b.transport (shift s) (shift (-s))) := fun s b =>
    (gaugeBorderEquiv e hg).transport_push (fun u => (gaugeConj_commutes s u).1)
      (fun u => (gaugeConj_commutes (-s) u).1) b
  have key' : ∀ b : Border (PairPath M) (PairPath M),
      ((gaugeBorderEquiv e hg).push b).transport (shift (-T)) (shift T) =
        (gaugeBorderEquiv e hg).push (b.transport (shift (-T)) (shift T)) := fun b => by
    simpa using key (-T) b
  simp only [key, key', ← BorderEquiv.push_append]
  have h' := h T hT
  rw [← coe_orientationSubmodule] at h' ⊢
  exact (gaugeBorderEquiv e hg).transportSign_push_on
    (fun w hw w' hw' => Submodule.sub_mem _ hw hw') (Submodule.zero_mem _)
    (fun r => pathOperator_push hg (fun t => hA (switchTime T r t)) _) h'

/-- **A gauge transformation constant in time keeps the sign of a trajectory**, the framings of
the ends being carried along. -/
theorem isTrajectorySign_gaugeTransform (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t))
    (h : IsTrajectorySign P π fα fβ A σ) :
    IsTrajectorySign P π (fα.transport (gaugeConj g) (gaugeConj g⁻¹))
      (fβ.transport (gaugeConj g) (gaugeConj g⁻¹)) (fun t => gaugeTransform e g (A t)) σ := by
  obtain ⟨hu, ⟨bA, c, haux, hglue⟩, huniq⟩ := h
  refine ⟨hu, ⟨_, _, isAuxiliaryPair_gaugeTransform hg hA haux,
    gluesWithSign_gaugeTransform hg hA hglue⟩, fun bA' c' haux' τ hτ hglue' => ?_⟩
  have hi := inv_mem_gaugeGroup hg
  have hA' := fun t => isConnection_gaugeTransform e hg (hA t)
  have h₁ := isAuxiliaryPair_gaugeTransform hi hA' haux'
  have h₂ := gluesWithSign_gaugeTransform hi hA' hglue'
  simp only [gaugeTransform_inv_gaugeTransform hg, transport_gaugeConj_inv hg] at h₁ h₂
  exact huniq _ _ h₁ τ hτ h₂

/-- The linearised operators along a path and along its transform correspond on decaying
sections. -/
theorem linearizedOperator_gaugeConj (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t))
    {u : PairPath M} (hu : u ∈ InstantonFloer.Closed.sections e) :
    linearizedOperator P π (fun t => gaugeTransform e g (A t)) (gaugeConjEquiv hg u) =
      gaugeConjEquiv hg (linearizedOperator P π A u) := by
  simp only [← pathOperator_hessian_zero]
  exact FarTopology.InstantonClosed.pathOperator_gaugeConj hg hA _ ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩

/-- **Index one is invariant under gauge transformations constant in time.** -/
theorem hasIndexOne_gaugeTransform (hg : g ∈ gaugeGroup M) (hA : ∀ t, IsConnection (A t))
    (h : HasIndexOne P π A) : HasIndexOne P π fun t => gaugeTransform e g (A t) :=
  IsIndexOneOperator.congr h (gaugeConjEquiv hg) (fun _ hu => gaugeConj_mem_sections hg hu)
    (fun _ hu => gaugeConj_mem_sections (inv_mem_gaugeGroup hg) hu)
    fun _ hu => linearizedOperator_gaugeConj hg hA hu

/-- Orientation data `d'` which are the data `d` moved by the gauge transformations `g a`: the
representative of each class is transformed and its framing conjugated. -/
structure IsRegauged (d d' : OrientationData P π)
    (g : IrreducibleCriticalClass P π → M → ℍ[ℝ]) : Prop where
  /-- Each `g a` is a gauge transformation. -/
  mem : ∀ a, g a ∈ gaugeGroup M
  /-- The representatives are transformed. -/
  rep : ∀ a, d'.rep a = gaugeTransform e (g a) (d.rep a)
  /-- The framings are carried along. -/
  framing : ∀ a, d'.framing a = (d.framing a).transport (gaugeConj (g a)) (gaugeConj (g a)⁻¹)

namespace IsRegauged

variable {d d' : OrientationData P π} {g : IrreducibleCriticalClass P π → M → ℍ[ℝ]}
  (h : IsRegauged d d' g) {a b : IrreducibleCriticalClass P π}
include h

omit [CompactSpace M] in
/-- The relation read backwards. -/
theorem symm : IsRegauged d' d fun a => (g a)⁻¹ where
  mem a := inv_mem_gaugeGroup (h.mem a)
  rep a := by rw [h.rep a, gaugeTransform_inv_gaugeTransform (h.mem a)]
  framing a := by rw [h.framing a, transport_gaugeConj_inv (h.mem a)]

variable [T2Space M]

/-- A trajectory of index one of `d` and the gauge transformation at its end give one of `d'`. -/
theorem mem_indexOneTrajectories {p : (ℝ → Form M) × (M → ℍ[ℝ])}
    (hp : p ∈ indexOneTrajectories d a b) :
    ((fun t => gaugeTransform e (g a) (p.1 t)), fun x => (g b x)⁻¹ * (p.2 x * g a x)) ∈
      indexOneTrajectories d' a b := by
  obtain ⟨hk, hf, hone⟩ := hp
  have hka := mul_mem_gaugeGroup hk (h.mem a)
  have hb := inv_mem_gaugeGroup (h.mem b)
  refine ⟨mul_mem_gaugeGroup hb hka, ?_, hasIndexOne_gaugeTransform (h.mem a) hf.1 hone⟩
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  obtain ⟨B', hB', -⟩ := (d.representative b).2
  have hα : IsConnection (d.rep a) := (show B.1 = d.rep a from hB) ▸ B.2.1.1
  have hβ : IsConnection (d.rep b) := (show B'.1 = d.rep b from hB') ▸ B'.2.1.1
  show IsFlowLine P π (d'.rep a)
    (gaugeTransform e (fun x => (g b)⁻¹ x * (p.2 x * g a x)) (d'.rep b)) _
  rw [h.rep a, h.rep b, gaugeTransform_mul e hb hka,
    gaugeTransform_inv_gaugeTransform (h.mem b), gaugeTransform_mul e hk (h.mem a)]
  exact isFlowLine_gaugeTransform (h.mem a) hα (isConnection_gaugeTransform e hk hβ) hf

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] h in
/-- The orbit of a transformed path is the transformed orbit. -/
theorem translationOrbit_gaugeTransform (k : M → ℍ[ℝ]) (A : ℝ → Form M) :
    translationOrbit (fun t => gaugeTransform e k (A t)) =
      (fun B t => gaugeTransform e k (B t)) '' translationOrbit A :=
  Set.ext fun _ => ⟨fun ⟨c, hc⟩ => ⟨_, ⟨c, rfl⟩, hc.symm⟩,
    fun ⟨_, ⟨c, hc⟩, hB⟩ => ⟨c, hB.symm.trans (hc ▸ rfl)⟩⟩

omit [CompactSpace M] [T2Space M] in
/-- Transforming back an orbit which was transformed gives the orbit. -/
theorem image_image_inv (O : Set (ℝ → Form M)) :
    (fun B t => gaugeTransform e (g a)⁻¹ (B t)) ''
      ((fun B t => gaugeTransform e (g a) (B t)) '' O) = O := by
  simp [← image_comp, gaugeTransform_inv_gaugeTransform (h.mem a)]

/-- An orbit of `d` transformed is an orbit of `d'`. -/
theorem image_mem_trajectoryOrbits {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b) :
    (fun B t => gaugeTransform e (g a) (B t)) '' O ∈ trajectoryOrbits d' a b := by
  obtain ⟨p, hp, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  exact mem_trajectoryOrbits_iff.2
    ⟨_, h.mem_indexOneTrajectories hp, translationOrbit_gaugeTransform _ _⟩

/-- **The orbits of trajectories of index one correspond.** -/
theorem trajectoryOrbits_eq :
    trajectoryOrbits d' a b =
      (fun O => (fun B t => gaugeTransform e (g a) (B t)) '' O) '' trajectoryOrbits d a b := by
  refine Subset.antisymm (fun O hO => ⟨_, h.symm.image_mem_trajectoryOrbits hO, ?_⟩) ?_
  · have h' := h.symm.image_image_inv (a := a) O
    simpa [inv_inv] using h'
  · rintro _ ⟨O, hO, rfl⟩
    exact h.image_mem_trajectoryOrbits hO

/-- **The sign of an orbit does not change.** -/
theorem isOrbitSign_image {O : Set (ℝ → Form M)} {σ : ℤ} (hσ : IsOrbitSign d a b O σ) :
    IsOrbitSign d' a b ((fun B t => gaugeTransform e (g a) (B t)) '' O) σ := by
  obtain ⟨⟨p, hp, hpO⟩, hall⟩ := hσ
  refine ⟨⟨_, h.mem_indexOneTrajectories hp, ?_⟩, fun q hq hqO => ?_⟩
  · rw [← hpO]
    exact translationOrbit_gaugeTransform _ _
  have hi : ((fun t => gaugeTransform e (g a)⁻¹ (q.1 t)),
      fun x => g b x * (q.2 x * (g a x)⁻¹)) ∈ indexOneTrajectories d a b := by
    simpa only [Pi.inv_apply, inv_inv] using h.symm.mem_indexOneTrajectories hq
  have hO : translationOrbit (fun t => gaugeTransform e (g a)⁻¹ (q.1 t)) = O := by
    rw [translationOrbit_gaugeTransform, hqO, h.image_image_inv]
  have hq1 : ∀ t, IsConnection (q.1 t) := hq.2.1.1
  have hA := fun t => isConnection_gaugeTransform e (inv_mem_gaugeGroup (h.mem a)) (hq1 t)
  have h0 := hall _ hi hO
  dsimp only at h0
  have hs := isTrajectorySign_gaugeTransform (h.mem a) hA h0
  have hne : ∀ (x : M), g a x ≠ 0 := fun x h0 => by simpa [h0] using (h.mem a).2 x
  have hk : (fun x => g b x * (q.2 x * (g a x)⁻¹)) * g a = g b * q.2 := funext fun x => by
    simp [mul_assoc, hne x]
  have hback : (fun t => gaugeTransform e (g a) (gaugeTransform e (g a)⁻¹ (q.1 t))) = q.1 :=
    funext fun t => by
      simpa only [inv_inv] using
        gaugeTransform_inv_gaugeTransform (e := e) (inv_mem_gaugeGroup (h.mem a)) (q.1 t)
  rw [transport_gaugeConj_comp, hk, ← h.framing a, hback] at hs
  rw [h.framing b, transport_gaugeConj_comp]
  exact hs

/-- **The counts are equal.** -/
theorem count_eq : count d' a b = count d a b := by
  classical
  unfold count signedSum
  rw [h.trajectoryOrbits_eq, finsum_mem_image]
  · refine finsum_congr fun O => finsum_congr fun _ => ?_
    have hiff : IsOrbitSign d' a b ((fun B t => gaugeTransform e (g a) (B t)) '' O) =
        IsOrbitSign d a b O := funext fun σ => propext
      ⟨fun hσ => by simpa only [h.image_image_inv] using h.symm.isOrbitSign_image hσ,
        h.isOrbitSign_image⟩
    rw [hiff]
  · exact (Function.Injective.image_injective fun _ _ hB =>
      funext fun t => gaugeTransform_injective (h.mem a) (congrFun hB t)).injOn

/-- **The differential is the same.** -/
theorem differential_eq : differential d' = differential d :=
  congrArg matrixMap (funext fun _ => funext fun _ => h.count_eq)

/-- **The homology is the same.** -/
theorem homology_eq : homology d' = homology d :=
  congrArg endomorphismHomology h.differential_eq

/-- **The graded homology is the same.** -/
theorem gradedHomology_eq (j : ZMod 8) : gradedHomology d' j = gradedHomology d j :=
  congrArg (degreeHomology · (degreePart d) j) h.differential_eq

end IsRegauged

end GaugeAnalysis.Closed

end
