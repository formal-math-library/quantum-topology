/-
Velocities of flat bundles that are glued anew at the marked point.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.WordFamily
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Gluings
import Canon.Lemmas.FurtherProofs.LaszloSection.ComplexPeriods

/-!
# Velocities of bundles glued at the marked point

A flat bundle is cut at the marked point of the conjugate curve and glued again by `1 + ε X`, where
`X` has a pole there.  The velocity of the new bundles is the tangent vector of the cocycles that
are the periods of the matrix functions with the polar part of `-X`.

## Main definition

* `LaszloRigidity.IsPolarVelocity`: the velocities.

## Main results

* `LaszloRigidity.IsPolarVelocity.add`, `LaszloRigidity.IsPolarVelocity.I_smul`: they depend
  linearly on `X`.
* `LaszloRigidity.IsPolarVelocity.formInner_eq`: inner products with holomorphic forms.
* `LaszloRigidity.IsPolarVelocity.eq_zero_of_hasPeriods`,
  `LaszloRigidity.IsPolarVelocity.exists_endomorphism`: the velocity is zero if and only if `-X` has
  the polar part of an endomorphism of the bundle.
* `LaszloRigidity.isPolarVelocity_of_isModificationFamilyAt`: the velocities of families of words.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

section Regular

variable {N : ℕ} {X : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- Off `0` a regular matrix function agrees near `0` with a holomorphic one. -/
theorem isRegular_iff : IsRegular X ↔ ∃ Z : ℂ → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ Z 0 ∧
    X =ᶠ[𝓝[≠] 0] Z :=
  exists_congr fun _ => and_congr_left fun _ => ⟨LaszloHitchin.analyticAt_of_entries, fun h i j =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp h⟩

theorem IsRegular.of_analyticAt (hX : AnalyticAt ℂ X 0) : IsRegular X :=
  isRegular_iff.2 ⟨X, hX, .rfl⟩

theorem IsRegular.smul (hX : IsRegular X) (c : ℂ) : IsRegular fun s => c • X s := by
  obtain ⟨Z, hZ, e⟩ := isRegular_iff.1 hX
  exact isRegular_iff.2 ⟨_, hZ.const_smul (c := c), e.const_smul c⟩

end Regular

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {X X' : ℂ → Matrix (Fin n) (Fin n) ℂ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The tangent vector `v` is the velocity of the bundles that are made from the bundle of `ρ` on
the conjugate of the curve of `h` when this is cut at the marked point and glued again by
`1 + ε X`. -/
def IsPolarVelocity (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
    (X : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℝ (Fin (moduliDim g n))) : Prop :=
  ∃ (L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))) (c : ρ.tangentCocycles)
    (a : ℂ → Matrix (Fin n) (Fin n) ℂ), IsTangentMap ρ L ∧ L c = v ∧
      HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) (fun x => c.1 (FreeGroup.of x)) a ∧
      IsRegular fun s => a (I + s) + X s

namespace IsPolarVelocity

/-- Only the polar part counts. -/
theorem congr (hv : IsPolarVelocity h ρ X v) (hX : IsRegular fun s => X' s - X s) :
    IsPolarVelocity h ρ X' v := by
  obtain ⟨L, c, a, hL, hc, ha, hr⟩ := hv
  exact ⟨L, c, a, hL, hc, ha, (hr.add hX).congr (.of_forall fun s => by simp)⟩

theorem add (hv : IsPolarVelocity h ρ X v) (hv' : IsPolarVelocity h ρ X' v') :
    IsPolarVelocity h ρ (fun s => X s + X' s) (v + v') := by
  obtain ⟨L, c, a, hL, rfl, ha, hr⟩ := hv
  obtain ⟨L', c', a', hL', rfl, ha', hr'⟩ := hv'
  obtain rfl := hL.unique hL'
  refine ⟨L, c + c', fun z => a z + a' z, hL, map_add L c c', ⟨fun i j => ?_, fun x z hz => ?_⟩,
    (hr.add hr').congr (.of_forall fun s => by beta_reduce; abel)⟩
  · exact (ha.isHolomorphicOffOrbit i j).add (ha'.isHolomorphicOffOrbit i j)
  · have h1 : (c + c').1 (FreeGroup.of x) = c.1 (FreeGroup.of x) + c'.1 (FreeGroup.of x) := rfl
    rw [ha.map_generator x z hz, ha'.map_generator x z hz, h1, mul_add, add_mul]
    abel

theorem real_smul (hv : IsPolarVelocity h ρ X v) (r : ℝ) :
    IsPolarVelocity h ρ (fun s => (r : ℂ) • X s) (r • v) := by
  obtain ⟨L, c, a, hL, rfl, ha, hr⟩ := hv
  refine ⟨L, r • c, fun z => (r : ℂ) • a z, hL, map_smul L r c, ⟨fun i j => ?_, fun x z hz => ?_⟩,
    (hr.smul r).congr (.of_forall fun s => (smul_add _ _ _).symm)⟩
  · exact (ha.isHolomorphicOffOrbit i j).const_smul (r : ℂ)
  · have h1 : (r • c).1 (FreeGroup.of x) = (r : ℂ) • c.1 (FreeGroup.of x) := by
      ext i j
      simp
    rw [ha.map_generator x z hz, h1, smul_add, Matrix.mul_smul, Matrix.smul_mul]

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- The complex structure of the surface multiplies the velocities by `√-1`. -/
theorem I_smul {J : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J) (hv : IsPolarVelocity h ρ X v) :
    IsPolarVelocity h ρ (fun s => I • X s) (J v) := by
  obtain ⟨L, c, a, hL, rfl, ha, hr⟩ := hv
  obtain ⟨c', hc'⟩ := hL.surjective (J (L c))
  obtain ⟨H, hH, hHp⟩ := exists_holomorphic_hasPeriods hg hh hL hJ hc'
  refine ⟨L, c', fun z => I • a z + H z, hL, hc', ⟨fun i j => ?_, fun x z hz => ?_⟩, ?_⟩
  · exact ((ha.isHolomorphicOffOrbit i j).const_smul I).add (hHp.isHolomorphicOffOrbit i j)
  · rw [ha.map_generator x z hz, hHp.map_generator x z hz, smul_add, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    abel
  · have hI : I + 0 ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    have h1 : AnalyticAt ℂ (fun s => H (I + s)) 0 := AnalyticAt.comp (g := H)
      (hH.analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI)) (by fun_prop)
    refine ((hr.smul I).add (IsRegular.of_analyticAt h1)).congr (.of_forall fun s => ?_)
    simp only [smul_add]
    abel

/-- The inner product of a velocity with a holomorphic form is the residue of the pairing of the
form with the polar part. -/
theorem formInner_eq {χ : ℂ → ℝ} {ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hv : IsPolarVelocity h ρ X v) (hχ : IsCutoff (markingHom h) χ)
    (hψ : IsAdjointDifferential h ρ ψ) (hb : IsTangentForm h ρ v b)
    (hX : ∀ i j, MeromorphicAt (fun s => X s i j) 0) : formInner χ ψ b = Real.pi *
      TopologicalRecursion.residue (fun s => (star (ψ (mirror (I + s))) * X s).trace) 0 := by
  obtain ⟨L, c, a, hL, rfl, ha, hr⟩ := hv
  obtain ⟨Z, hZ, e⟩ := isRegular_iff.1 hr
  have hψ' := LaszloHitchin.analyticAt_star_mirror hψ
  have h1 := LaszloHitchin.meromorphicAt_trace_mul hψ' hX
  have h2 : AnalyticAt ℂ (fun s => (star (ψ (mirror (I + s))) * Z s).trace) 0 :=
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)).analyticAt _).comp
      (hψ'.mul hZ)
  set K : ℂ → ℂ := fun z => (star (ψ (mirror z)) * a z).trace with hK
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), K (I + s) = (star (ψ (mirror (I + s))) * Z s).trace -
      (star (ψ (mirror (I + s))) * X s).trace := by
    filter_upwards [e] with s hs
    rw [hK, ← hs, ← Matrix.trace_sub, mul_add, add_sub_cancel_right]
  have h4 : MeromorphicAt (fun s => K (I + s)) 0 :=
    (h2.meromorphicAt.sub h1).congr (h3.mono fun _ hs => hs.symm)
  have h5 : ∀ z, K (I + (z - I)) = K z := fun z => by rw [add_sub_cancel]
  have h6 : MeromorphicAt K I := by
    have := (sub_self I ▸ h4 : MeromorphicAt _ (I - I)).comp_analyticAt (g := fun z => z - I)
      (by fun_prop)
    simpa only [Function.comp_def, h5] using this
  have h7 := TopologicalRecursion.residue_comp_mul_deriv (ψ := fun z => z - I) (b := I)
    (by fun_prop) (sub_self I) (by simp) h4
  simp only [h5, deriv_sub_const, deriv_id'', mul_one] at h7
  rw [LaszloHitchin.formInner_eq_neg_residue hg hh hχ hψ hL hb ha h6, h7,
    TopologicalRecursion.residue_congr h3, TopologicalRecursion.residue_sub h2.meromorphicAt h1,
    TopologicalRecursion.residue_eq_zero_of_analyticAt h2]
  ring

/-- A velocity without a polar part is zero. -/
theorem eq_zero (hv : IsPolarVelocity h ρ X v) (hX : IsRegular X) : v = 0 := by
  obtain ⟨L, -, -, hL, -⟩ := id hv
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, -, hf, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  have hp := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  refine (hf v).eq_zero_of_formInner (markingHom_of hg hh) hp hχ hg hh fun ψ hψ => ?_
  have h1 : IsPolarVelocity h ρ (fun _ => 0) v := hv.congr
    ((hX.smul (-1)).congr (.of_forall fun s => by simp))
  rw [h1.formInner_eq hg hh hχ hψ (hf v) fun i j => MeromorphicAt.const 0 0]
  simp [TopologicalRecursion.residue_eq_zero_of_analyticAt analyticAt_const]

/-- The polar part determines the velocity. -/
theorem unique (hv : IsPolarVelocity h ρ X v) (hv' : IsPolarVelocity h ρ X v') : v = v' := by
  have h1 := hv.add (hv'.real_smul (-1))
  refine sub_eq_zero.1 ((by module : v - v' = v + (-1 : ℝ) • v').trans (h1.eq_zero hg hh ?_))
  exact (IsRegular.of_analyticAt (X := fun _ => 0) analyticAt_const).congr
    (.of_forall fun s => by simp)

omit hg hh

/-- **The polar parts without velocity** are those of the endomorphisms of the bundle. -/
theorem exists_endomorphism (hv : IsPolarVelocity h ρ X 0)
    (hX : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (X s).trace = 0) : ∃ Y : ℂ → Matrix (Fin n) (Fin n) ℂ,
      HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) 0 Y ∧ (∀ z, (Y z).trace = 0) ∧
        IsRegular fun s => Y (I + s) + X s := by
  obtain ⟨L, c, a, hL, hc, ha, hr⟩ := hv
  obtain ⟨M, -, hM, hcM⟩ := (hL.eq_zero_iff c).1 hc
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toContinuousLinearMap
    (LinearMap.id - ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ).smulRight 1)
  have hT : ∀ Y, T Y = Y - ((n : ℂ)⁻¹ * Y.trace) • 1 := fun Y => rfl
  have hd : ∀ i j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => T (a z - M) i j := fun i j =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).comp
      T).differentiable.comp_differentiableOn (differentiableOn_pi.2 fun i =>
        differentiableOn_pi.2 fun j => (ha.isHolomorphicOffOrbit i j).sub_const (M i j))
  refine ⟨fun z => T (a z - M), ⟨hd, fun x z hz => ?_⟩, fun z => ?_, ?_⟩
  · have h1 := ρ.holonomy_mul_star (FreeGroup.of x)
    have h2 : a ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) - M =
        ρ.holonomy (FreeGroup.of x) * (a z - M) * star (ρ.holonomy (FreeGroup.of x)) := by
      rw [ha.map_generator x z hz, hcM, mul_sub, sub_mul]
      abel
    refine (congrArg T h2).trans ((?_ : T (_ * _ * _) = _ * T _ * _).trans (zero_add _).symm)
    rw [hT, hT, Matrix.trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul,
      mul_sub _ (a z - M), sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h1]
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Finset.sum_empty
    · beta_reduce
      rw [hT, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul, sub_self]
  · obtain ⟨Z, hZ, e⟩ := isRegular_iff.1 hr
    refine isRegular_iff.2 ⟨fun s => T (Z s - M),
      (T.analyticAt _).comp (hZ.sub analyticAt_const), ?_⟩
    filter_upwards [e, hX] with s hs hs'
    rw [← hs, add_sub_right_comm, map_add, hT (X s), hs', mul_zero, zero_smul, sub_zero]

include hg hh

/-- The polar part of an endomorphism has velocity zero. -/
theorem eq_zero_of_hasPeriods (hv : IsPolarVelocity h ρ X v) {Y : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hY : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) 0 Y)
    (hr : IsRegular fun s => Y (I + s) + X s) : v = 0 :=
  have ⟨L, _, _, hL, _⟩ := hv
  hv.unique hg hh ⟨L, 0, Y, hL, map_zero L, hY, hr⟩

end IsPolarVelocity

section Words

variable {N : ℕ} {d : ZMod N} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E}
  {U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {ρ : E → IrreducibleRep g N d} {r : ℝ}
  {A B : E → ℂ → Matrix (Fin N) (Fin N) ℂ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N d)]
  [IsManifold (𝓡 (moduliDim g N)) ∞ (irreducibleModuli g N d)]

/-- **The velocity of a family of words** is the one of the logarithmic derivative of the loops, in
a flat frame. -/
theorem isPolarVelocity_of_isModificationFamilyAt (hA : IsModuliAtlas g N d) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hU : ∀ x, IsUnit (U x).det)
    (hF : IsModificationFamilyAt (fun _ => h) x₀ U L ρ r A B)
    (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) (v : E) :
    IsPolarVelocity h (ρ x₀) (fun s => B x₀ s * ((loopMatrix (wordAt L x₀) s)⁻¹ *
      fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v) * (B x₀ s)⁻¹)
        (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) := by
  obtain ⟨h1, -⟩ := LaszloHitchin.loopMatrix_wordAt hL
  have hdet : ∀ s, IsUnit (loopMatrix (wordAt L x₀) s).det := fun s => by
    rw [LaszloLoops.det_loopMatrix]
    exact isUnit_one
  have hS : IsSmoothFamilyAt 𝓘(ℝ, E) ρ x₀ := fun x i j => by
    simpa only [← values_tuple] using
      (contDiffAt_matrix_iff.1 (hF.contDiffAt_value x) i j).contMDiffAt
  obtain ⟨T, hT⟩ := hA.exists_isTangentMap (by omega) (ρ x₀)
  obtain ⟨k, hk, hkv⟩ := LaszloHitchin.exists_velocityCocycle hA (by omega) hS hT v
  have hc : ContDiff ℝ ∞ fun τ : ℝ => x₀ + τ • v := by fun_prop
  have hp : x₀ + (0 : ℝ) • v = x₀ := by rw [zero_smul, add_zero]
  have hct : Tendsto (fun τ : ℝ => x₀ + τ • v) (𝓝 0) (𝓝 x₀) := by
    simpa only [hp] using hc.continuous.tendsto 0
  have hcz : ∀ z : ℂ, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => (x₀ + q.1 • v, q.2)) (0, z) := fun z => by
    fun_prop
  have hsm : ∀ {C : E → ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ},
      (∀ i j, ContDiffAt ℝ ∞ (fun q : E × ℂ => C q.1 q.2 i j) (x₀, z)) → ∀ i j,
        ContDiffAt ℝ 2 (fun q : ℝ × ℂ => C (x₀ + q.1 • v) q.2 i j) (0, z) := fun {C z} hC i j =>
    ContDiffAt.comp (0, z) (g := fun q : E × ℂ => C q.1 q.2 i j)
      (by rw [hp]; exact (hC i j).of_le ENat.LEInfty.out) (hcz z)
  have hG := hct.eventually hF.isModificationData
  have hP := LaszloHitchin.hasPeriods_paramLogDeriv_of_isModificationData (t := 0) (r := r)
    (R := fun τ => values (tuple (ρ (x₀ + τ • v)))) (w := fun τ => wordAt L (x₀ + τ • v))
    (A := fun τ => A (x₀ + τ • v)) (B := fun τ => B (x₀ + τ • v)) hg hh hG
    (fun z hz hz' => hsm (hF.contDiffAt_upperHalfPlane z hz hz')) hU
    (fun x => by rw [values_tuple, IrreducibleRep.holonomy_mul_star])
    (c := fun x => k.1 (FreeGroup.of x)) fun x => by simpa only [hp, values_tuple] using hk x
  have he := LaszloHitchin.eventually_paramLogDeriv_eq_of_isModificationData (t := 0)
    (R := fun τ => values (tuple (ρ (x₀ + τ • v)))) (w := fun τ => wordAt L (x₀ + τ • v))
    (A := fun τ => A (x₀ + τ • v)) (B := fun τ => B (x₀ + τ • v))
    (X := fun s => (loopMatrix (wordAt L x₀) s)⁻¹ *
        fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v) hg hh hG
    (fun z hz hz' => hsm (hF.contDiffAt_upperHalfPlane z hz hz')) hF.pos
    (Eventually.of_forall fun s => by
      have h4 : HasDerivAt (fun τ : ℝ => x₀ + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      rw [hp, Matrix.mul_nonsing_inv_cancel_left _ _ (hdet s)]
      exact ((h1 s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h4 hp.symm)
  rw [hp, funext (values_tuple (ρ x₀))] at hP
  refine ⟨T, k, _, hT, hkv.symm, hP, ?_⟩
  have hB : AnalyticAt ℂ (fun s => deriv (fun τ : ℝ => B (x₀ + τ • v) s) 0) 0 := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    have hc : ContinuousAt (fun s : ℂ => ((0 : ℝ), s)) 0 := by fun_prop
    filter_upwards [hc.eventually ((contDiffAt_matrix_iff.2
      (hsm hF.contDiffAt_disc)).eventually (by simp)), Metric.ball_mem_nhds (0 : ℂ) hF.pos]
      with s hs hsr
    exact LaszloHitchin.differentiableAt_deriv_param hs (hG.mono fun τ hτ =>
      LaszloHitchin.differentiableAt_of_entries fun i j =>
        (hτ.differentiableOn_disc i j).differentiableAt (Metric.isOpen_ball.mem_nhds hsr))
  refine (IsRegular.of_analyticAt (hB.mul
    (hF.isModificationData.self_of_nhds.analyticAt_disc hF.pos).2)).congr ?_
  filter_upwards [he] with s hs
  rw [hs, hp, ← add_mul, sub_add_cancel]
  rfl

end Words

end LaszloRigidity
