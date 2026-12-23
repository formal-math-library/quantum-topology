/-
The operators of Hitchin's explicit formula have the laws of the heat equation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Invariance
import Canon.Lemmas.FurtherNotions.HitchinFormula.Exists
import Canon.Lemmas.FurtherNotions.HitchinOperator.FrameFormula
import Canon.Lemmas.FurtherNotions.HitchinOperator.PotentialMean
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciPotential

/-!
# Hitchin's formula gives the operators of the heat equation

Over a closed moduli space the operators given by Hitchin's explicit formula, out of his tensor and
the Ricci potential, have the properties that characterise the operators of the heat equation, up to
scalars.

## Main results

* `FurtherNotions.HitchinOperator.IsCoordinateFormula.hasHeatLaws`: the formula in coordinates of
  Teichmüller space.
* `FurtherNotions.HitchinOperator.hasHeatLaws_of_isHitchinFormula`: the formula.
* `FurtherNotions.HitchinOperator.eq_of_isHitchinFormula`: the formula determines the operators.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The order of an operator depends only on its values on smooth sections. -/
theorem hasOrderAtMostTwo_congr {D D' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D)
    (h : ∀ s ∈ Q.smoothSections k, D' s = D s) :
    HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D' :=
  fun s hs a b e ha hb he p h1 h2 h3 => by
    rw [h _ (ofReal_mul_mem_smoothSections
      (isSmoothFunction_mul (isSmoothFunction_mul ha hb) he) hs)]
    exact hD s hs a b e ha hb he p h1 h2 h3

/-- The laws of the heat equation depend only on the values of the operators on smooth sections, at
the velocities of smooth paths. -/
theorem hasHeatLaws_congr (hu : HasHeatLaws Q k u)
    (h : ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, ∀ s ∈ Q.smoothSections k,
      u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s) :
    HasHeatLaws Q k u' where
  mem_smoothSections c hc t s hs := by
    rw [h c hc t s hs]
    exact hu.mem_smoothSections c hc t s hs
  congr_marking c c' hc hc' hcc t s hs := by
    rw [h c hc t s hs, h c' hc' t s hs]
    exact hu.congr_marking c c' hc hc' hcc t s hs
  linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hv s hs p := by
    beta_reduce
    rw [h c hc t s hs, h c₁ hc₁ t s hs, h c₂ hc₂ t s hs]
    exact hu.linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hv s hs p
  smooth_velocity Γ hΓ hΓs s hs hss :=
    (hu.smooth_velocity Γ hΓ hΓs s hs hss).congr fun q => by rw [h (Γ q.1) (hΓ q.1) 0 _ (hs q.1)]
  order_le_two c hc t := hasOrderAtMostTwo_congr (hu.order_le_two c hc t) (h c hc t)
  dbar_eq c hc t s hs p := by
    rw [h c hc t s hs.1]
    exact hu.dbar_eq c hc t s hs p
  continuous_extension c hc t s hs := by
    rw [h c hc t s hs.1]
    exact hu.continuous_extension c hc t s hs
  solves_locally c hc t s hs U hU hs' p hp := by
    beta_reduce
    rw [h c hc t s hs]
    exact hu.solves_locally c hc t s hs U hU hs' p hp
  symbol c hc t := by
    refine ⟨hasOrderAtMostTwo_congr (hu.symbol c hc t).1 (h c hc t),
      fun s hs f hf p X h1 hX => ?_⟩
    have hf2 : Q.IsSmoothFunction fun m => f m ^ 2 := by
      simpa only [pow_two] using isSmoothFunction_mul hf hf
    beta_reduce
    rw [h c hc t _ (ofReal_mul_mem_smoothSections hf2 hs)]
    exact (hu.symbol c hc t).2 s hs f hf p X h1 hX
  commutesWithTwists c hc t χ Ψ s hs := by
    beta_reduce
    rw [h c hc t s hs, h c hc t _ (comp_restrict_mem_smoothSections Ψ hs)]
    exact hu.commutesWithTwists c hc t χ Ψ s hs

/-- The derivative of a smooth function of the coordinates along a path. -/
theorem hasDerivAt_comp_coord {N : ℕ} (C : TeichmullerCoordinates g N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ ∞ f)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    HasDerivAt (fun τ => f (C.coord (c τ))) (∑ a, C.dcoord (c t) (markingVelocity c t) a *
      deriv (fun τ : ℝ => f (C.coord (c t) + τ • EuclideanSpace.single a 1)) 0) t := by
  have h1 : DifferentiableAt ℝ f (C.coord (c t)) := hf.differentiable (by simp) _
  have h2 := h1.hasFDerivAt.comp_hasDerivAt t (C.hasDerivAt_coord hc t)
  have h3 : fderiv ℝ f (C.coord (c t)) (C.dcoord (c t) (markingVelocity c t)) =
      ∑ a, C.dcoord (c t) (markingVelocity c t) a *
        deriv (fun τ : ℝ => f (C.coord (c t) + τ • EuclideanSpace.single a 1)) 0 := by
    have h4 : ∀ a, deriv (fun τ : ℝ => f (C.coord (c t) + τ • EuclideanSpace.single a 1)) 0 =
        fderiv ℝ f (C.coord (c t)) (EuclideanSpace.single a 1) := fun a => h1.lineDeriv_eq_fderiv
    simp only [h4, ← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [h3] at h2

/-- **The derivative of the Ricci potential** along the part of type `(1, 0)` of a tangent vector,
in coordinates. -/
theorem four_mul_eq_sum {N : ℕ} (C : TeichmullerCoordinates g N) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ ∞ f) {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ}
    (hF : ∀ h, IsTeichmullerPoint h → 2 * F h = f (C.coord h))
    {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve c') {t : ℝ} (hct : c' t = c t) {z : ℂ}
    (hz : IsHolomorphicDerivative (fun τ => F (c τ)) (fun τ => F (c' τ)) z t) :
    4 * z = ∑ a, ((C.dcoord (c t) (markingVelocity c t) a : ℂ) -
      Complex.I * C.dcoord (c t) (markingVelocity c' t) a) *
        (deriv (fun τ : ℝ => f (C.coord (c t) + τ • EuclideanSpace.single a 1)) 0 : ℝ) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  have h1 := ((ha.const_mul 2).congr_of_eventuallyEq
    (.of_forall fun τ => (hF _ (hc.1 τ)).symm)).unique (hasDerivAt_comp_coord C hf hc t)
  have h2 := ((hb.const_mul 2).congr_of_eventuallyEq
    (.of_forall fun τ => (hF _ (hc'.1 τ)).symm)).unique (hasDerivAt_comp_coord C hf hc' t)
  rw [hct] at h2
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have h3 := congrArg (fun x : ℝ => (x : ℂ)) h1
  have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
  push_cast at h3 h4
  rw [← h3, ← h4]
  ring

/-- Hitchin's formula is the formula with the Ricci potentials. -/
theorem exists_isFormulaFamily (hu : Q.IsHitchinFormula k u) :
    ∃ F, Q.AreRicciPotentials F ∧ HitchinFormula.IsFormulaFamily Q k F u := by
  obtain ⟨F, hF, hu⟩ := hu
  refine ⟨F, hF, fun c hc t => ?_⟩
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, h⟩ := hu c hc t
  exact ⟨G, f, c', hc', hG, hct, hrot, hf, fun s hs p N a H W hW =>
    h s hs p N a H W hW.1 hW.2 hW.3 hW.4⟩

/-- The data of Hitchin's formula in coordinates of Teichmüller space.  Twice the functions `F` are
the smooth family `φ`, its derivatives along twice the parts of type `(1, 0)` of tangent vectors are
given by `ψ`, and `X`, `Y`, `W` are a Hamiltonian frame of the moduli space. -/
structure IsFormulaFrame {N : ℕ} (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) {r : ℕ}
    (H : Fin r → irreducibleModuli g n d → ℝ)
    (X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ) : Prop where
  isHamiltonianFrame : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W
  contMDiff : letI := Q.charted;
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2
  two_mul_eq : ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m
  sum_eq : ∀ (y : EuclideanSpace ℝ (Fin N)) (v w : Fin N → ℝ),
    (∀ m X, ∑ a, w a • coordVariation Q C y a m X =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m
        (∑ a, v a • coordVariation Q C y a m X)) →
    ∀ m, ∑ a, (v a : ℂ) * ψ y a m = ∑ a, ((v a : ℂ) - Complex.I * w a) *
      (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ)

/-- **Hitchin's formula in coordinates** of Teichmüller space: the operators that the formula gives
out of its data have the properties of the operators of Hitchin's connection. -/
structure IsCoordinateFormula {N : ℕ} (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (k : ℕ+) (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) {r : ℕ}
    (H : Fin r → irreducibleModuli g n d → ℝ)
    (X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ) : Prop
    extends IsFormulaFrame Q C F H X Y W φ ψ where
  isCoordinateFamily : IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k)

section

variable {N : ℕ} {C : TeichmullerCoordinates g N}
  {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}

/-- **The value of Hitchin's formula** is a combination of those for the coordinate directions of
Teichmüller space. -/
theorem IsFormulaFrame.eq_sum_of_formula (h : IsFormulaFrame Q C F H X Y W φ ψ)
    {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve c') {t : ℝ} {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    {f : irreducibleModuli g n d → ℂ} (hG : Q.IsHitchinTensor c hc t G) (hct : c' t = c t)
    (hrot : ∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m))
    (hf : ∀ m, IsHolomorphicDerivative (fun τ => F (c τ) m) (fun τ => F (c' τ) m) (f m) t)
    {s T : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hval : ∀ (p : IrrTotal Q) (N : ℕ)
      (a : Fin N → Fin N → irreducibleModuli g n d → ℂ) (H : Fin N → irreducibleModuli g n d → ℝ)
      (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      HitchinFormula.IsHamiltonianDecomposition Q G p a H W →
        T p = hitchinFormulaValue (Q.cov k) k (ricciConstant n d)
          (fun i j q => a i j (Q.projIrr q)) W
          (fun j => (Q.dFunction (F (c t)) (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
          (f (Q.projIrr p)) s p) :
    T = ∑ a, (C.dcoord (c t) (markingVelocity c t) a : ℂ) •
      moduliOperator Q C X Y W φ ψ k (C.coord (c t)) a s := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨hfr, hφ, hFφ, hsum⟩ := h
  have hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m :=
    fun h h' e => complexStructure_congr Q e
  have hJ := contMDiff_complexStructure_dual (C := C) hfr
  have hD := differentiable_complexStructure hfr hJ
  refine funext fun p => ?_
  obtain ⟨v, hv⟩ : ∃ v, C.dcoord (c t) (markingVelocity c t) = v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, C.dcoord (c t) (markingVelocity c' t) = w := ⟨_, rfl⟩
  have hv' : ∀ m X, Q.complexStructureVariation c hc t m X =
      ∑ a, v a • coordVariation Q C (C.coord (c t)) a m X := fun m X => by
    rw [complexStructureVariation_eq_sum hC hD hc t, hv]
  have hw' : ∀ m X, Q.complexStructureVariation c' hc' t m X =
      ∑ a, w a • coordVariation Q C (C.coord (c t)) a m X := fun m X => by
    rw [complexStructureVariation_eq_sum hC hD hc' t, hct, hw]
  have hJy := fun m => complexStructure_eq_lift (C := C) hC (hc.1 t) m
  have hvw : ∀ m X, ∑ a, w a • coordVariation Q C (C.coord (c t)) a m X =
      Q.complexStructure (C.lift (C.coord (c t))) (C.isTeichmullerPoint_lift _) m
        (∑ a, v a • coordVariation Q C (C.coord (c t)) a m X) := fun m X => by
    rw [← hv', ← hw', ← hJy]
    exact hrot m X
  have hf4 : ∀ m, 4 * f m = ∑ a, (v a : ℂ) * ψ (C.coord (c t)) a m := fun m => by
    have h1 := four_mul_eq_sum C (contMDiff_iff_contDiff.1
      (hφ.comp (contMDiff_id.prodMk (contMDiff_const (c := m)))))
        (fun h hh => hFφ h hh m) hc hc' hct (hf m)
    rw [hv, hw] at h1
    exact h1.trans (hsum _ v w hvw m).symm
  have hdec : ∀ q : IrrTotal Q, IsBivectorDecomposition (G (Q.projIrr q))
      (Q.formCovector (Q.projIrr q)) (Q.form (Q.projIrr q)) (fun i j => ∑ a,
        (2 * Real.pi * v a : ℂ) * hitchinCoeff (curvatureMap Q) Y
          (fun m => Q.complexStructure (C.lift (C.coord (c t))) (C.isTeichmullerPoint_lift _) m)
          (coordVariation Q C (C.coord (c t)) a) i j (Q.projIrr q))
            fun i => Q.dproj q (W i q) := fun q => by
    have h1 := hG (Q.projIrr q)
    rw [hJy, funext (hv' (Q.projIrr q))] at h1
    have h2 : (fun i => Q.dproj q (W i q)) = fun i => X i (Q.projIrr q) :=
      funext fun i => hfr.proj_lift i q
    rw [h2]
    exact isBivectorDecomposition_frame hD hfr _ v _ h1
  have hA := contMDiff_frameCoeff hfr hJ (C.coord (c t)) fun a => (2 * Real.pi * v a : ℂ)
  have h1 := hval p r (fun i j m => ∑ a, (2 * Real.pi * v a : ℂ) *
      hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift (C.coord (c t))) (C.isTeichmullerPoint_lift _) m)
        (coordVariation Q C (C.coord (c t)) a) i j m) (fun i m => (2 * Real.pi)⁻¹ * H i m) W
    ⟨fun i j => ⟨Complex.reCLM.contDiff.comp_contMDiff (hA i j),
      Complex.imCLM.contDiff.comp_contMDiff (hA i j)⟩,
    fun i => contMDiff_const.mul (hfr.contMDiff_function i),
    .of_forall fun q i Z => form_dproj_lift hfr i q Z, .of_forall hdec⟩
  have hφy : Q.IsSmoothFunction (φ (C.coord (c t))) := hφ.comp
    (f := fun m : irreducibleModuli g n d => (C.coord (c t), m))
      (contMDiff_const.prodMk contMDiff_id)
  have h2 := hitchinFormulaValue_frame hfr hJ hφy (fun m => hFφ _ (hc.1 t) m) hs v
    (hf4 (Q.projIrr p))
  rw [hv]
  refine h1.trans (h2.trans ?_)
  simp [Finset.sum_apply]

/-- **The operators of Hitchin's formula** are combinations of those for the coordinate directions
of Teichmüller space. -/
theorem IsFormulaFrame.apply_eq_sum (h : IsFormulaFrame Q C F H X Y W φ ψ)
    (hu : HitchinFormula.IsFormulaFamily Q k F u) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    u (c t) (markingVelocity c t) s = ∑ a, (C.dcoord (c t) (markingVelocity c t) a : ℂ) •
      moduliOperator Q C X Y W φ ψ k (C.coord (c t)) a s := by
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, hval⟩ := hu c hc t
  exact h.eq_sum_of_formula hc hc' hG hct hrot hf hs (hval s hs)

/-- **Hitchin's formula has the laws of the heat equation** when its operators in coordinates have
the properties of the operators of Hitchin's connection. -/
theorem IsCoordinateFormula.hasHeatLaws (h : IsCoordinateFormula Q C k F H X Y W φ ψ)
    (hu : HitchinFormula.IsFormulaFamily Q k F u) : HasHeatLaws Q k u := by
  obtain ⟨u', hu', huU⟩ := exists_hasHeatLaws_of_isCoordinateFamily
    (fun h h' e => complexStructure_congr Q e) (differentiable_complexStructure h.isHamiltonianFrame
      (contMDiff_complexStructure_dual h.isHamiltonianFrame)) h.isCoordinateFamily
  exact hasHeatLaws_congr hu' fun c hc t s hs =>
    (h.apply_eq_sum hu hc t hs).trans (huU _ _ s hs).symm

end

/-- **Hitchin's formula in coordinates** over a closed moduli space. -/
theorem exists_isCoordinateFormula_of_closed {N : ℕ} (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r) (k : ℕ+)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : Q.AreRicciPotentials F) : ∃ (q : ℕ) (H : Fin q → irreducibleModuli g n d → ℝ)
      (X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ),
        IsCoordinateFormula Q C k F H X Y W φ ψ := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have : ConnectedSpace (irreducibleModuli g n d) :=
    connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  obtain ⟨φ, hφ, hφχ, hFφ⟩ := exists_isDensityFamily_two_mul C hirr hr hF
  obtain ⟨K, vol, -, -, -, -⟩ := hF _ (C.isTeichmullerPoint_lift 0)
  have := isFiniteMeasure_of_symplecticForm K.symplecticForm_apply vol
  have hV : vol.μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol,
      MeasureTheory.measure_ne_top _ _⟩
  obtain ⟨ψ, hψ, hψχ, hsum⟩ := exists_isPotentialFamily_sum_eq hirr hr hφ hφχ hV fun y => by
    obtain ⟨K', vol', ric, -, -, hric⟩ := hF _ (C.isTeichmullerPoint_lift y)
    have h1 := hFφ _ (C.isTeichmullerPoint_lift y)
    rw [C.coord_lift] at h1
    simp only [← h1]
    rw [liouvilleMeasure_eq vol vol', MeasureTheory.integral_const_mul, hric.integral_eq_zero,
      mul_zero]
  obtain ⟨q, H, hH, h0, hσ⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  exact ⟨q, H, X, Y, W, φ, ψ, ⟨hfr, hφ.contMDiff, hFφ, hsum⟩,
    isCoordinateFamily_of_invariant hfr hφ hψ hσ hφχ hψχ hirr hr k⟩

/-- **Hitchin's formula has the laws of the heat equation** over a closed moduli space. -/
theorem hasHeatLaws_of_isHitchinFormula {N : ℕ} (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r)
    (hu : Q.IsHitchinFormula k u) : HasHeatLaws Q k u := by
  obtain ⟨F, hF, hu⟩ := exists_isFormulaFamily hu
  obtain ⟨q, H, X, Y, W, φ, ψ, h⟩ := exists_isCoordinateFormula_of_closed C hirr hr k hF
  exact h.hasHeatLaws hu

/-- **Hitchin's formula determines the operators** on the smooth sections over a closed moduli
space. -/
theorem eq_of_isHitchinFormula {N : ℕ} (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r)
    (hu : Q.IsHitchinFormula k u) (hu' : Q.IsHitchinFormula k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    u (c t) (markingVelocity c t) s = u' (c t) (markingVelocity c t) s := by
  obtain ⟨F, hF, hu⟩ := exists_isFormulaFamily hu
  obtain ⟨F', hF', hu'⟩ := exists_isFormulaFamily hu'
  obtain ⟨q, H, X, Y, W, φ, ψ, h⟩ := exists_isCoordinateFormula_of_closed C hirr hr k hF
  exact (h.apply_eq_sum hu hc t hs).trans (h.apply_eq_sum (hu'.congr fun h hh =>
    eq_of_areRicciPotentials_of_closed C hirr hr hF' hF hh) hc t hs).symm

end FurtherNotions.HitchinOperator

end
