/-
Hitchin's operators over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Operator.HitchinFamily
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.Manifold.KahlerKoszul

/-!
# Hitchin's operators over the moduli space

Finitely many smooth functions on the irreducible locus, whose differentials have no common zero
vector, give a Hamiltonian frame of the prequantum line bundle, and with it the operators of
Hitchin's connection for the complex structures of all points of the coordinate space of
Teichmüller space.

## Main definitions and results

* `FurtherTheory.Faithful.moduliOperator`: the operators.
* `FurtherTheory.Faithful.exists_isHamiltonianFrame`: the frame.
* `FurtherTheory.Faithful.isCoordinateFamily_moduliOperator`: the operators have the properties of
  the operators of Hitchin's connection once they solve its equation, commute with the twists and
  keep sections continuous.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The curvature form of the line bundle as a continuous bilinear form on tangent vectors. -/
def curvatureMap (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
  letI := Q.charted
  letI B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := Q.symplecticForm m
  (2 * Real.pi) • B

/-- The curvature form is not degenerate. -/
theorem eq_zero_of_curvatureMap (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) (hv : ∀ w, curvatureMap Q m v w = 0) : v = 0 := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  refine σ.nondegenerate m v fun w => (hσ m v w).trans ?_
  exact (mul_eq_zero.1 (hv w)).resolve_left (by positivity)

/-- The curvature form is smooth on smooth vector fields. -/
theorem contMDiff_curvatureMap
    {Z Z' : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hZ : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Z m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
    (hZ' : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Z' m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    letI := Q.charted
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun m => curvatureMap Q m (Z m) (Z' m) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  refine (contMDiff_const (c := 2 * Real.pi)).mul fun m => ?_
  exact (σ.contMDiffAt_apply (hZ m) (hZ' m)).congr_of_eventuallyEq
    (.of_forall fun x => (hσ x _ _).symm)

/-- Smooth functions on the moduli space whose differentials have no common zero vector are part of
a Hamiltonian frame. -/
theorem exists_isHamiltonianFrame {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
    (hH : ∀ i, Q.IsSmoothFunction (H i))
    (hinj : ∀ m v, (∀ i, Q.dFunction (H i) m v = 0) → v = 0) :
    letI := Q.charted
    letI := Q.isManifold
    ∃ X Y W, IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  exact (isCircleConnection Q.toPrequantumModuli).exists_isHamiltonianFrame rfl
    (fun Z Z' => contMDiff_curvatureMap Q) (eq_zero_of_curvatureMap Q) hH hinj

variable {Q} {C : TeichmullerCoordinates g N} {ι : Type*} [Fintype ι]
  {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hJ : letI := Q.charted; ∀ i j,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))

include hF hJ

/-- A smooth family of complex structures is differentiable in the parameter. -/
theorem differentiable_complexStructure (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Differentiable ℝ fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ y, Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v =
      ∑ i, Q.dFunction (H i) m v • ∑ j, Q.dFunction (H j) m
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m (Y i m)) • Y j m :=
    fun y => by
    obtain ⟨J, hJ'⟩ := exists_linearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) m
    have h2 : ∀ w, ∑ i, Q.dFunction (H i) m w • Y i m = w := fun w => hF.sum_smul_dual m w
    simp only [h2, ← hJ', ← map_smul, ← map_sum]
  have h3 : ∀ i, Differentiable ℝ fun y => ∑ j, Q.dFunction (H j) m
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m (Y i m)) • Y j m := fun i =>
    Differentiable.fun_sum fun j _ => Differentiable.smul_const
      ((contMDiff_iff_contDiff.1 ((hJ i j).comp (contMDiff_id.prodMk
        (contMDiff_const (c := m))))).differentiable (by simp)) _
  simp only [h1]
  exact Differentiable.fun_sum fun i _ => (h3 i).const_smul (Q.dFunction (H i) m v)

/-- The variations of a smooth family of complex structures are smooth families. -/
theorem contMDiff_coordVariation (a : Fin N) (i j : ι) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (coordVariation Q C q.1 a q.2 (Y i q.2)) := by
  let := Q.charted
  let := Q.isManifold
  refine (contMDiff_lineDeriv_family (hJ i j) (EuclideanSpace.single a 1)).congr fun q => ?_
  exact ((rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) q.2).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_coordVariation (differentiable_complexStructure hF hJ) q.1 a q.2
      (Y i q.2))).deriv.symm

variable {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  (hφ : letI := Q.charted;
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  (hψ : letI := Q.charted; ∀ a,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2)

omit hF hJ in
variable (Q C X Y W φ ψ) in
/-- Hitchin's operators of level `k` over the moduli space, for the complex structure of the point
`y` of the coordinate space of Teichmüller space and its variation in the direction `a`. -/
def moduliOperator (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    (IrrTotal Q → ℂ) → IrrTotal Q → ℂ :=
  letI := Q.charted
  hitchinOperator (curvatureMap Q) X Y
    (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
    (coordVariation Q C y a) (φ y) Q.projIrr W (ψ y a) k (Nat.gcd n d.val)


omit hJ in
/-- The matrix of the curvature form on the dual fields is smooth. -/
theorem contMDiff_curvatureMap_dual (i j : ι) : letI := Q.charted;
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun m => curvatureMap Q m (Y i m) (Y j m) := by
  let := Q.charted
  let := Q.isManifold
  exact contMDiff_curvatureMap Q (hF.contMDiff_dual i) (hF.contMDiff_dual j)

/-- The coefficients of the operators are smooth. -/
theorem contMDiff_moduliCoeff (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) (i j : ι) :
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
      fun p : IrrTotal Q => hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y a) i j (Q.projIrr p) := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have h1 := hF.contMDiff_hitchinCoeff (T := EuclideanSpace ℝ (Fin N))
    (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
    (J' := fun y => coordVariation Q C y a) (contMDiff_curvatureMap_dual hF) hJ
    (contMDiff_coordVariation hF hJ a) i j
  have h2 := h1.comp ((contMDiff_const (c := y)).prodMk hπ)
  exact h2

include hφ hψ

/-- The operators depend smoothly on the point of the coordinate space. -/
theorem contMDiff_moduliOperator (k : ℕ) (a : Fin N) {s : ℝ → IrrTotal Q → ℂ}
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q =>
        moduliOperator Q C X Y W φ ψ k q.1.1 a (s q.1.2) q.2 := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have h := hF.contMDiff_hitchinOperator (T := EuclideanSpace ℝ (Fin N))
    (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
    (J' := fun y => coordVariation Q C y a) (contMDiff_curvatureMap_dual hF) hJ
    (contMDiff_coordVariation hF hJ a) hπ hφ (ψ := fun y => ψ y a) (hψ a) k (Nat.gcd n d.val) hs
  exact h

omit hφ hψ in
/-- The operators map smooth functions of weight `k` to functions of weight `k`. -/
theorem moduliOperator_apply_mul {k : ℕ+} (y : EuclideanSpace ℝ (Fin N)) (a : Fin N)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) (c : Circle) {p q : IrrTotal Q}
    (hpq : c • p.1 = q.1) :
    moduliOperator Q C X Y W φ ψ k y a s q * (c : ℂ) ^ (k : ℕ) =
      moduliOperator Q C X Y W φ ψ k y a s p := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have hq : rotation Q.toPrequantumModuli t p = q := Subtype.ext hpq
  have h0 : ((Circle.exp t : Circle) : ℂ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have h1 : (fun x => s (rotation Q.toPrequantumModuli t x)) =
      (((Circle.exp t : Circle) : ℂ) ^ (k : ℕ))⁻¹ • s := funext fun x => by
    rw [Pi.smul_apply, ← hs.2 (Circle.exp t) x (rotation Q.toPrequantumModuli t x) rfl,
      smul_eq_mul, mul_comm (s _), inv_mul_cancel_left₀ h0]
  have h2 := hF.hitchinOperator_rotation (k := k) (l := Nat.gcd n d.val) (φ := φ y) (ψ := ψ y a)
    (isCircleConnection Q.toPrequantumModuli) rfl (eq_zero_of_curvatureMap Q)
    (contMDiff_moduliCoeff hF hJ y a) hs.1 t p
  have h3 := congrFun (hF.hitchinOperator_smul (k := k) (l := Nat.gcd n d.val) (φ := φ y)
    (ψ := ψ y a) (contMDiff_moduliCoeff hF hJ y a) (((Circle.exp t : Circle) : ℂ) ^ (k : ℕ))⁻¹
    hs.1) p
  rw [h1, hq] at h2
  have h4 := h2.symm.trans h3
  rw [Pi.smul_apply, smul_eq_mul] at h4
  change hitchinOperator _ _ _ _ _ _ _ _ _ _ _ _ _ * _ = _
  rw [h4, mul_comm, mul_inv_cancel_left₀ h0]
  rfl

/-- The operators map smooth sections to smooth sections. -/
theorem moduliOperator_mem_smoothSections {k : ℕ+} (y : EuclideanSpace ℝ (Fin N)) (a : Fin N)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    moduliOperator Q C X Y W φ ψ k y a s ∈ Q.smoothSections k := by
  have h1 := contMDiff_moduliOperator hF hJ hφ hψ k a (s := fun _ => s) (hs.1.comp contMDiff_snd)
  have h2 := h1.comp ((contMDiff_const (c := (y, (0 : ℝ)))).prodMk contMDiff_id)
  exact ⟨h2, fun c p q => moduliOperator_apply_mul hF hJ y a hs c⟩

omit hφ hψ in
/-- The operators extend to linear operators on all functions. -/
theorem exists_linearMap_moduliOperator (k : ℕ+) (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    ∃ L : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k,
      L s = moduliOperator Q C X Y W φ ψ k y a s := by
  let := Q.charted
  let := Q.isManifold
  have hA := contMDiff_moduliCoeff hF hJ y a
  let f : Q.smoothSections k →ₗ[ℂ] (IrrTotal Q → ℂ) :=
    { toFun := fun s => moduliOperator Q C X Y W φ ψ k y a s.1
      map_add' := fun s s' => hF.hitchinOperator_add hA s.2.1 s'.2.1
      map_smul' := fun b s => hF.hitchinOperator_smul hA b s.2.1 }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun s hs => LinearMap.congr_fun hL ⟨s, hs⟩⟩

omit hφ hψ in
/-- The second order part of the operators. -/
theorem hasSecondOrderSymbol_moduliOperator {k : ℕ+} (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y a (Q.projIrr p)) k (Nat.gcd n d.val) X)
      (moduliOperator Q C X Y W φ ψ k y a) := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have h := hF.hasSecondOrderSymbol hπ (fun m v w => by
      show 2 * Real.pi * Q.form m v w = -(2 * Real.pi * Q.form m w v)
      rw [form_swap, mul_neg])
    (fun m => isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) m)
    (isLinearMap_coordVariation (differentiable_complexStructure hF hJ) y a)
    (contMDiff_moduliCoeff hF hJ y a) (S := Q.smoothSections k) (fun s hs => hs.1) (φ y) (ψ y a) k
    (Nat.gcd n d.val)
  exact h

/-- **Hitchin's operators form a coordinate family**, once they solve the equation of Hitchin's
connection, commute with the twists and keep sections continuous. -/
theorem isCoordinateFamily_moduliOperator {k : ℕ+}
    (hsolve : ∀ y a, HoldsWhereLocally (Q.smoothSections k)
      (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
          (coordVariation Q C y a (Q.projIrr p)) (Q.cov k s p)
          (Q.cov k (moduliOperator Q C X Y W φ ψ k y a s) p))
    (hext : ∀ y a, ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
      HasContinuousExtension (fun p : IrrTotal Q => p.1) (moduliOperator Q C X Y W φ ψ k y a s))
    (htwist : ∀ y a (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      CommutesWithPullback (Q.smoothSections k) (moduliOperator Q C X Y W φ ψ k y a) Ψ.restrict) :
    IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k) where
  mem_smoothSections y a s := moduliOperator_mem_smoothSections hF hJ hφ hψ y a
  map_add y a s hs s' hs' := by
    obtain ⟨L, hL⟩ := exists_linearMap_moduliOperator (φ := φ) (ψ := ψ) hF hJ k y a
    rw [← hL s hs, ← hL s' hs', ← hL _ (add_mem hs hs'), map_add]
  map_smul y a b s hs := by
    obtain ⟨L, hL⟩ := exists_linearMap_moduliOperator (φ := φ) (ψ := ψ) hF hJ k y a
    rw [← hL s hs, ← hL _ (Submodule.smul_mem _ b hs), map_smul]
  smooth s _ hs a := contMDiff_moduliOperator hF hJ hφ hψ k a hs
  solves_locally := hsolve
  continuous_extension := hext
  symbol := hasSecondOrderSymbol_moduliOperator hF hJ
  commutesWithTwists := htwist

end FurtherTheory.Faithful

end
