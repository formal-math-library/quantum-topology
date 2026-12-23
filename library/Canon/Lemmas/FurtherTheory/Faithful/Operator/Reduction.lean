/-
Hitchin's operators from operators over the coordinate space of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Lift
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HeatLaws

/-!
# Hitchin's operators in coordinates of Teichmüller space

A family of operators `U y i` on the sections of the `k`-th power of the line bundle, one for each
point `y` of the coordinate space of Teichmüller space and each coordinate direction `i`, gives
operators for all tangent vectors of Teichmüller space, by linearity.  If the `U y i` solve the
equation of Hitchin's connection for the complex structures of the coordinate space and their
derivatives in the coordinate directions, have the symbol of Hitchin's operators and commute with
the twists, these operators give ones with the laws of the heat equation.

## Main definitions and results

* `FurtherTheory.Faithful.IsCoordinateFamily`: what is asked of the `U y i`.
* `FurtherTheory.Faithful.exists_hasHeatLaws_of_isCoordinateFamily`: the reduction.
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)

/-- The derivative of the complex structure at the point `y` of the coordinate space in the
direction of the `i`-th coordinate. -/
def coordVariation (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  deriv (fun τ : ℝ => Q.complexStructure (C.lift (y + τ • EuclideanSpace.single i 1))
    (C.isTeichmullerPoint_lift _) m X) 0

/-- Operators `U y i` on the smooth sections of the `k`-th power of the line bundle, for the
points `y` of the coordinate space of Teichmüller space and the coordinate directions `i`, with
the properties of the operators of Hitchin's connection for the complex structures of the points
`y` and their derivatives in the directions `i`. -/
structure IsCoordinateFamily (k : ℕ+)
    (U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) : Prop where
  mem_smoothSections : ∀ y i, ∀ s ∈ Q.smoothSections k, U y i s ∈ Q.smoothSections k
  map_add : ∀ y i, ∀ s ∈ Q.smoothSections k, ∀ s' ∈ Q.smoothSections k,
    U y i (s + s') = U y i s + U y i s'
  map_smul : ∀ y i, ∀ a : ℂ, ∀ s ∈ Q.smoothSections k, U y i (a • s) = a • U y i s
  smooth : ∀ s : ℝ → IrrTotal Q → ℂ, (∀ x, s x ∈ Q.smoothSections k) →
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × IrrTotal Q => s q.1 q.2) →
    ∀ i, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q => U q.1.1 i (s q.1.2) q.2
  solves_locally : ∀ y i,
    HoldsWhereLocally (Q.smoothSections k)
      (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
          (coordVariation Q C y i (Q.projIrr p)) (Q.cov k s p) (Q.cov k (U y i s) p)
  continuous_extension : ∀ y i,
    ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
      HasContinuousExtension (fun p : IrrTotal Q => p.1) (U y i s)
  symbol : ∀ y i,
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) k (Nat.gcd n d.val) X) (U y i)
  commutesWithTwists : ∀ y i (χ : Fin g × Fin 2 → ZMod n)
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      CommutesWithPullback (Q.smoothSections k) (U y i) Ψ.restrict

variable {Q C}

/-- The complex structure at a marked Fuchsian representation is that of the point with the same
coordinates. -/
theorem complexStructure_eq_lift
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) :
    Q.complexStructure h hh m =
      Q.complexStructure (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) m :=
  (hC _ _ (C.same_lift_coord h hh) m).symm

/-- The derivative of the complex structure along a path is the combination of the derivatives in
the coordinate directions. -/
theorem complexStructureVariation_eq_sum
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.complexStructureVariation c hc t m X =
      ∑ i, C.dcoord (c t) (markingVelocity c t) i • coordVariation Q C (C.coord (c t)) i m X := by
  have hF := (hD m X (C.coord (c t))).hasFDerivAt
  have h1 := hF.comp_hasDerivAt t (C.hasDerivAt_coord hc t)
  have h2 : Q.complexStructureVariation c hc t m X =
      fderiv ℝ (fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
        (C.coord (c t)) (C.dcoord (c t) (markingVelocity c t)) := by
    rw [← h1.deriv]
    unfold QuantumModuli.complexStructureVariation
    congr 1
    funext τ
    exact congrFun (complexStructure_eq_lift hC (hc.1 τ) m) X
  have h3 : ∀ i, coordVariation Q C (C.coord (c t)) i m X =
      fderiv ℝ (fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
        (C.coord (c t)) (EuclideanSpace.single i 1) := by
    intro i
    have hl : HasDerivAt (fun τ : ℝ => C.coord (c t) + τ • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (C.coord (c t))
    have h0 : C.coord (c t) + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = C.coord (c t) := by simp
    have hF' : HasFDerivAt
        (fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
        (fderiv ℝ (fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
          (C.coord (c t))) (C.coord (c t) + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [h0]
      exact hF
    exact (hF'.comp_hasDerivAt (0 : ℝ) hl).deriv
  simp only [h2, h3, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The covariant derivative of a section at a point is linear in the tangent vector. -/
theorem exists_linearMap_cov (k : ℕ+) (s : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    ∃ D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] ℂ, ∀ v, D v = Q.cov k s p v := by
  refine ⟨(show EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ from
      mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p).toLinearMap +
    (show EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ from Q.θ p).toLinearMap.smulRight
      ((k : ℕ) * Complex.I * s p), fun v => ?_⟩
  change _ + ((Q.θ p v : ℝ) • ((k : ℕ) * Complex.I * s p) : ℂ) = _ + _
  refine congrArg₂ (· + ·) rfl ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- The differential of the projection is linear. -/
theorem exists_linearMap_dproj (p : IrrTotal Q) :
    ∃ P : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
      ∀ v, P v = Q.dproj p v :=
  letI := Q.charted
  ⟨(show EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))
    from mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p).toLinearMap,
    fun _ => rfl⟩

/-- The complex structure is linear on tangent vectors. -/
theorem exists_linearMap_complexStructure {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d) :
    ∃ J : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
      ∀ X, J X = Q.complexStructure h hh m X :=
  ⟨(Q.complexStructureData h hh m).1.toLinearMap, fun _ => rfl⟩

/-- The curvature form is linear in its first argument. -/
theorem exists_linearMap_curvatureForm (m : irreducibleModuli g n d)
    (Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∃ η : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℝ, ∀ X, η X = Q.curvatureForm m X Y := by
  let := Q.charted
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    ℝ := Q.symplecticForm m
  exact ⟨(2 * Real.pi) • (B.flip Y).toLinearMap, fun _ => rfl⟩

/-- The covariant derivative of a combination of smooth sections. -/
theorem cov_sum (k : ℕ+) {ι : Type*} (I : Finset ι) (a : ι → ℂ) {s : ι → IrrTotal Q → ℂ}
    (hs : ∀ i, s i ∈ Q.smoothSections k) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (∑ i ∈ I, a i • s i) p v = ∑ i ∈ I, a i * Q.cov k (s i) p v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p v
    rwa [zero_mul, show (0 : ℂ) • (fun _ : IrrTotal Q => (0 : ℂ)) = 0 from zero_smul ℂ _] at h
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, ← Q.cov_smul k (hs i).1]
    exact Q.cov_add k (Submodule.smul_mem _ _ (hs i)).1
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs j)).1 p v

/-- A smooth function on the moduli space times a smooth section is a smooth section. -/
theorem ofReal_mul_mem_smoothSections {k : ℕ+} {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    (fun q => ((f (Q.projIrr q) : ℝ) : ℂ) * s q) ∈ Q.smoothSections k := by
  let := Q.charted
  let := Q.isManifold
  refine ⟨contDiff_mul.contMDiff.comp
    ((Complex.ofRealCLM.contMDiff.comp (hf.comp Q.contMDiff_proj)).prodMk_space hs.1),
    fun c a b hab => ?_⟩
  have he : Q.projIrr b = Q.projIrr a :=
    Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hab⟩).symm
  simp only [he, mul_assoc, hs.2 c a b hab]

/-- The product of two smooth functions is smooth. -/
theorem isSmoothFunction_mul {f f' : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (hf' : Q.IsSmoothFunction f') : Q.IsSmoothFunction fun m => f m * f' m := by
  let := Q.charted
  let := Q.isManifold
  exact contDiff_mul.contMDiff.comp (ContMDiff.prodMk_space hf hf')

/-- The symbol of Hitchin's operators is linear in the variation of the complex structure. -/
theorem hitchinSymbolValue_sum {ι : Type*} (I : Finset ι) (a : ι → ℝ) (m : irreducibleModuli g n d)
    (J : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (J' : ι → EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (k l : ℕ) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    hitchinSymbolValue (Q.curvatureForm m) J (fun Y => ∑ i ∈ I, a i • J' i Y) k l X =
      ∑ i ∈ I, (a i : ℂ) * hitchinSymbolValue (Q.curvatureForm m) J (J' i) k l X := by
  obtain ⟨η, hη⟩ := exists_linearMap_curvatureForm (Q := Q) m X
  obtain ⟨η', hη'⟩ := exists_linearMap_curvatureForm (Q := Q) m (J X)
  simp only [hitchinSymbolValue, hitchinTensorValue, ← hη, ← hη', map_sum, map_smul, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Holomorphy at a marked Fuchsian representation is that at the point with the same
coordinates. -/
theorem isHolomorphicAt_lift_iff
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (k : ℕ+)
    (s : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    Q.IsHolomorphicAt (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) k s p ↔
      Q.IsHolomorphicAt h hh k s p := by
  unfold QuantumModuli.IsHolomorphicAt
  rw [complexStructure_eq_lift (C := C) hC hh]

/-- The holomorphic sections at a marked Fuchsian representation are those at the point with the
same coordinates. -/
theorem verlindeFibre_lift
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (k : ℕ+) :
    Q.verlindeFibre k (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) = Q.verlindeFibre k h hh :=
  SetLike.ext fun s => and_congr_right' (and_congr_left'
    (forall_congr' fun p => isHolomorphicAt_lift_iff hC hh k s p))

/-- The operators of a family extend to linear operators on all functions. -/
theorem IsCoordinateFamily.exists_linearMap {k : ℕ+}
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∃ L : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k, L s = U y i s := by
  let f : Q.smoothSections k →ₗ[ℂ] (IrrTotal Q → ℂ) :=
    { toFun := fun s => U y i s.1
      map_add' := fun s s' => hU.map_add y i _ s.2 _ s'.2
      map_smul' := fun a s => hU.map_smul y i a _ s.2 }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun s hs => LinearMap.congr_fun hL ⟨s, hs⟩⟩

/-- **Reduction to coordinates.**  Operators for the coordinate directions of Teichmüller space
with the properties of Hitchin's operators give operators with the laws of the heat equation. -/
theorem exists_hasHeatLaws_of_isCoordinateFamily {k : ℕ+}
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) :
    ∃ u, HasHeatLaws Q k u ∧ ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s := by
  choose L hL using hU.exists_linearMap
  let u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ) :=
    fun h v => ∑ i, (C.dcoord h v i : ℂ) • L (C.coord h) i
  have hu : ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s := fun h v s hs => by
    simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, hL _ _ s hs]
  have hval : ∀ h v, ∀ s ∈ Q.smoothSections k, ∀ p,
      u h v s p = ∑ i, (C.dcoord h v i : ℂ) * U (C.coord h) i s p := fun h v s hs p => by
    rw [hu h v s hs]
    simp [Finset.sum_apply]
  have hloc : ∀ (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (t : ℝ),
      HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
          (Q.complexStructureVariation c hc t (Q.projIrr p))
          (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p) := by
    intro c hc t s hs V hV hol p hp w w' w'' hw' hw''
    have hpr : ∀ X, ∃ v, Q.dproj p v = X := Q.surjective_mfderiv_proj p
    choose W hW using fun i =>
      hpr (coordVariation Q C (C.coord (c t)) i (Q.projIrr p) (Q.dproj p w))
    have e := fun i => hU.solves_locally (C.coord (c t)) i s hs V hV
      (fun q hq => (isHolomorphicAt_lift_iff hC (hc.1 t) k s q).2 (hol q hq)) p hp w w' (W i)
      (by rw [hw', complexStructure_eq_lift (C := C) hC (hc.1 t)]) (hW i)
    obtain ⟨D, hD'⟩ := exists_linearMap_cov k s p
    obtain ⟨P, hP⟩ := exists_linearMap_dproj (Q := Q) p
    obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) (hc.1 t) (Q.projIrr p)
    have hker : ∀ v, P v = 0 → D v = 0 := fun v hv => by
      have h : Q.cov k s p v = Complex.I * Q.cov k s p 0 := hol p hp 0 v (by
        rw [← hP, ← hP, ← hJ, hv, map_zero, map_zero])
      rw [hD', h, ← hD', map_zero, mul_zero]
    have h0 := hker (w'' - ∑ i, C.dcoord (c t) (markingVelocity c t) i • W i) (by
      rw [map_sub, map_sum, hP, hw'', complexStructureVariation_eq_sum hC hD hc t, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hP, hW])
    rw [map_sub, map_sum, sub_eq_zero] at h0
    have hm := fun i => hU.mem_smoothSections (C.coord (c t)) i s hs
    rw [hu _ _ s hs, cov_sum k _ _ hm, cov_sum k _ _ hm, ← hD', h0, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hD', Complex.real_smul]
    linear_combination (C.dcoord (c t) (markingVelocity c t) i : ℂ) * e i
  have hord : ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction
      (Q.smoothSections k) fun s => u (c t) (markingVelocity c t) s := by
    intro c hc t s hs a b e ha hb he p h1 h2 h3
    change u _ _ _ p = 0
    rw [hval _ _ _ (ofReal_mul_mem_smoothSections
      (isSmoothFunction_mul (isSmoothFunction_mul ha hb) he) hs)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [(hU.symbol _ i).1 s hs a b e ha hb he p h1 h2 h3, mul_zero]
  refine ⟨u, {
    mem_smoothSections := ?_
    congr_marking := ?_
    linear_velocity := ?_
    smooth_velocity := ?_
    order_le_two := hord
    dbar_eq := fun c hc t s hs p =>
      hloc c hc t s hs.1 Set.univ isOpen_univ (fun q _ => hs.2.1 q) p trivial
    continuous_extension := ?_
    solves_locally := hloc
    symbol := ?_
    commutesWithTwists := ?_ }, hu⟩
  · intro c hc t s hs
    rw [hu _ _ s hs]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hU.mem_smoothSections _ i s hs)
  · intro c c' hc hc' he t s hs
    have h1 : (fun τ => C.coord (c' τ)) = fun τ => C.coord (c τ) :=
      funext fun τ => (C.coord_congr _ _ (he τ)).symm
    have h2 := C.hasDerivAt_coord hc' t
    rw [h1] at h2
    rw [hu _ _ s hs, hu _ _ s hs, h2.unique (C.hasDerivAt_coord hc t), C.coord_congr _ _ (he t)]
  · intro c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hv s hs p
    simp only [hval _ _ s hs, h₁, h₂, hv, C.dcoord_smul_add_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  · intro Γ hΓ hΓs s hs hss
    have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => C.coord (Γ z.1 z.2) :=
      C.contDiff_coord (fun z => (hΓ z.1).1 z.2) hΓs
    have ha : ∀ i, ContDiff ℝ ∞ fun τ => C.dcoord (Γ τ 0) (markingVelocity (Γ τ) 0) i := by
      have h1 : ∀ τ, C.dcoord (Γ τ 0) (markingVelocity (Γ τ) 0) =
          fderiv ℝ (fun z : ℝ × ℝ => C.coord (Γ z.1 z.2)) (τ, 0) (0, 1) := fun τ =>
        (C.hasDerivAt_coord (hΓ τ) 0).unique
          ((hF.differentiable (by simp) (τ, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id 0)))
      have h2 : ContDiff ℝ ∞ fun τ : ℝ =>
          fderiv ℝ (fun z : ℝ × ℝ => C.coord (Γ z.1 z.2)) (τ, 0) (0, 1) :=
        ((hF.fderiv_right (m := ∞) (by simp)).comp
          (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
      intro i
      simp only [h1]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h2
    have hy : ContDiff ℝ ∞ fun τ => C.coord (Γ τ 0) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    have hfun : (fun q : ℝ × IrrTotal Q => u (Γ q.1 0) (markingVelocity (Γ q.1) 0) (s q.1) q.2) =
        fun q => ∑ i, (C.dcoord (Γ q.1 0) (markingVelocity (Γ q.1) 0) i : ℂ) *
          U (C.coord (Γ q.1 0)) i (s q.1) q.2 :=
      funext fun q => hval _ _ _ (hs q.1) q.2
    rw [hfun]
    refine contMDiff_finsetSum fun i _ => ?_
    exact contDiff_mul.contMDiff.comp
      ((Complex.ofRealCLM.contDiff.comp (ha i)).contMDiff.comp contMDiff_fst |>.prodMk_space
        ((hU.smooth s hs hss i).comp
          (((hy.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  · intro c hc t s hs
    choose F hF hFs using fun i => hU.continuous_extension (C.coord (c t)) i s
      (by rwa [verlindeFibre_lift hC (hc.1 t)])
    refine ⟨fun x => ∑ i, (C.dcoord (c t) (markingVelocity c t) i : ℂ) * F i x,
      continuous_finsetSum _ fun i _ => continuous_const.mul (hF i), fun p => ?_⟩
    rw [hval _ _ s hs.1]
    exact Finset.sum_congr rfl fun i _ => by rw [hFs]
  · intro c hc t
    refine ⟨hord c hc t, fun s hs f hf p X h1 hX => ?_⟩
    change u _ _ _ p = _
    have hf2 : Q.IsSmoothFunction fun m => f m ^ 2 := by
      simpa only [pow_two] using isSmoothFunction_mul hf hf
    have hJ : Q.complexStructureVariation c hc t (Q.projIrr p) = fun Y =>
        ∑ i, C.dcoord (c t) (markingVelocity c t) i •
          coordVariation Q C (C.coord (c t)) i (Q.projIrr p) Y :=
      funext fun Y => complexStructureVariation_eq_sum hC hD hc t _ Y
    rw [hval _ _ _ (ofReal_mul_mem_smoothSections hf2 hs)]
    beta_reduce
    rw [hJ, hitchinSymbolValue_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complexStructure_eq_lift (C := C) hC (hc.1 t), mul_assoc]
    exact congrArg _ ((hU.symbol _ i).2 s hs f hf p X h1 hX)
  · intro c hc t χ Ψ s hs
    funext p
    change u _ _ (s ∘ Ψ.restrict) p = u _ _ s (Ψ.restrict p)
    rw [hval _ _ s hs, hval _ _ _ (comp_restrict_mem_smoothSections Ψ hs)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hU.commutesWithTwists _ i χ Ψ s hs, Function.comp_apply]

end FurtherTheory.Faithful

end
