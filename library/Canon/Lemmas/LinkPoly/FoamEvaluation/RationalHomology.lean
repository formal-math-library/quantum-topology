/-
The homology at zero with integral and with rational coefficients.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalCoefficients

/-!
# From integral to rational foam homology

The chains with rational coefficients are those with integral coefficients up to denominators,
compatibly with the differential, the degrees and the symmetric polynomials without constant term.
So the homology at `x₁ = … = x_N = 0` of the integral complex with rational coefficients is that
of the rational complex.

* `GlFoam.DrawnDiagram.chainToRat`: the map of chains.
* `GlFoam.DrawnDiagram.nonempty_specialHomology_rat`: the two homologies agree.
-/

open TensorProduct

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- Isomorphisms in each degree that commute with the maps and carry parts onto parts give
isomorphisms of the bigraded homology. -/
theorem nonempty_bigradedHomology_equiv {L : Type} [CommRing L] {A B : ℤ → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module L (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module L (B i)] {d : ∀ i i', A i →ₗ[L] A i'} {d' : ∀ i i', B i →ₗ[L] B i'}
    {P : ∀ i, ℤ → Submodule L (A i)} {Q : ∀ i, ℤ → Submodule L (B i)} (e : ∀ i, A i ≃ₗ[L] B i)
    (he : ∀ i i' x, e i' (d i i' x) = d' i i' (e i x))
    (hP : ∀ i j, (P i j).map (e i).toLinearMap = Q i j) (i j : ℤ) :
    Nonempty (BigradedHomology d P i j ≃ₗ[L] BigradedHomology d' Q i j) := by
  have hker : (LinearMap.ker (d i (i + 1))).map (e i).toLinearMap =
      LinearMap.ker (d' i (i + 1)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show d' i (i + 1) (e i x) = 0
      rw [← he, show d i (i + 1) x = 0 from hx, map_zero]
    · intro hy
      refine ⟨(e i).symm y, (e (i + 1)).injective ?_, (e i).apply_symm_apply y⟩
      rw [he, LinearEquiv.apply_symm_apply, map_zero]
      exact hy
  have hS : (P i j ⊓ LinearMap.ker (d i (i + 1))).map (e i).toLinearMap =
      Q i j ⊓ LinearMap.ker (d' i (i + 1)) := by
    rw [Submodule.map_inf _ (e i).injective, hP, hker]
  refine ⟨Submodule.Quotient.equiv _ _
    (((e i).submoduleMap _).trans (LinearEquiv.ofEq _ _ hS)) ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨a, ha, hax⟩, hxy⟩
    refine ⟨e (i - 1) a, hP (i - 1) j ▸ ⟨a, ha, rfl⟩, ?_⟩
    rw [← he, hax]
    exact congrArg Subtype.val hxy
  · rintro ⟨b, hb, hby⟩
    obtain ⟨a, ha, rfl⟩ : b ∈ (P (i - 1) j).map (e (i - 1)).toLinearMap := by rwa [hP]
    obtain ⟨x, hx, hxy⟩ : y ∈ (P i j ⊓ LinearMap.ker (d i (i + 1))).map (e i).toLinearMap := by
      rwa [hS]
    refine ⟨⟨x, hx⟩, ⟨a, ha, (e i).injective ?_⟩, Subtype.ext hxy⟩
    rw [he]
    exact hby.trans hxy.symm

/-- A non-zero integer has an inverse on a rational vector space. -/
theorem inv_smul_zsmul_rat {V : Type} [AddCommGroup V] [Module ℚ V] {m : ℤ} (hm : m ≠ 0) (v : V) :
    (m : ℚ)⁻¹ • (m • v) = v := by
  rw [← Int.cast_smul_eq_zsmul ℚ m, ← mul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hm), one_smul]

/-- A rational subspace contains an element with one of its non-zero integral multiples. -/
theorem mem_of_zsmul_mem_rat {V : Type} [AddCommGroup V] [Module ℚ V] (P : Submodule ℚ V) {m : ℤ}
    (hm : m ≠ 0) {v : V} (h : m • v ∈ P) : v ∈ P :=
  inv_smul_zsmul_rat hm v ▸ P.smul_mem (m : ℚ)⁻¹ h

/-- Integers are pulled out of both sides of a scalar multiplication. -/
theorem zsmul_smul_zsmul_eq {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (m m' : ℤ) (p : R)
    (v : V) : (m • p) • (m' • v) = (m * m') • (p • v) := by
  rw [smul_assoc, smul_comm p m' v, ← mul_smul]

/-- Integral combinations of elements of a submodule. -/
theorem zsmul_add_zsmul_mem {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (P : Submodule R V)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) (m m' : ℤ) : m' • x + m • y ∈ P :=
  add_mem (zsmul_mem hx m') (zsmul_mem hy m)

/-- A common denominator of a sum. -/
theorem zsmul_add_zsmul_eq {V : Type} [AddCommGroup V] (x y : V) (m m' : ℤ) :
    m' • (m • x) + m • (m' • y) = (m * m') • (x + y) := by
  rw [smul_add, ← mul_smul, ← mul_smul, mul_comm m' m]

namespace DrawnDiagram

-- The rational structures on quotients of products of state spaces are found late.
set_option synthInstance.maxHeartbeats 100000

variable (D : DrawnDiagram) (N : ℕ)

/-- An integral chain as a rational one. -/
noncomputable def chainToRat (i : ℤ) : D.Chain N ℤ i →ₛₗ[symPolyRat N] D.Chain N ℚ i where
  toFun x r := StateSpace.toRat N _ (x r)
  map_add' x y := funext fun r => map_add _ (x r) (y r)
  map_smul' a x := funext fun r => LinearMap.map_smulₛₗ _ a (x r)

/-- The map is injective. -/
theorem chainToRat_injective (i : ℤ) : Function.Injective (D.chainToRat N i) := fun _ _ h =>
  funext fun r => StateSpace.toRat_injective (congrFun h r)

/-- The differentials commute with the passage to rational coefficients. -/
theorem chainToRat_differential (i i' : ℤ) (x : D.Chain N ℤ i) :
    D.chainToRat N i' (D.differential N ℤ i i' x) =
      D.differential N ℚ i i' (D.chainToRat N i x) := by
  funext r'
  simp only [chainToRat, LinearMap.coe_mk, AddHom.coe_mk, differential, LinearMap.pi_apply,
    LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [transition, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, StateSpace.toRat_foamMap]
  · simp

/-- A rational chain has an integral multiple. -/
theorem exists_zsmul_eq_chainToRat (i : ℤ) (y : D.Chain N ℚ i) :
    ∃ (m : ℤ) (x : D.Chain N ℤ i), m ≠ 0 ∧ D.chainToRat N i x = m • y := by
  classical
  choose m x hm hx using fun r => StateSpace.exists_zsmul_eq_toRat (N := N) (y r)
  refine ⟨∏ r, m r, fun r => (∏ s ∈ Finset.univ.erase r, m s) • x r,
    Finset.prod_ne_zero_iff.2 fun r _ => hm r, funext fun r => ?_⟩
  show StateSpace.toRat N _ (_ • x r) = _
  rw [map_zsmul, hx, ← mul_smul, mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  rfl

/-- A chain has the degree of its rational image. -/
theorem chainToRat_mem_chainPart_iff {i j : ℤ} {x : D.Chain N ℤ i} :
    D.chainToRat N i x ∈ D.chainPart N ℚ i j ↔ x ∈ D.chainPart N ℤ i j := by
  simp only [chainPart, Submodule.mem_pi, Set.mem_univ, true_implies]
  exact forall_congr' fun r => StateSpace.toRat_mem_part_iff

/-- A rational chain of degree `j` has an integral multiple of degree `j`. -/
theorem exists_zsmul_eq_chainToRat_mem {i j : ℤ} {y : D.Chain N ℚ i}
    (hy : y ∈ D.chainPart N ℚ i j) :
    ∃ (m : ℤ) (x : D.Chain N ℤ i), m ≠ 0 ∧ x ∈ D.chainPart N ℤ i j ∧
      D.chainToRat N i x = m • y := by
  obtain ⟨m, x, hm, hx⟩ := D.exists_zsmul_eq_chainToRat N i y
  exact ⟨m, x, hm, (D.chainToRat_mem_chainPart_iff N).1
    (hx ▸ (D.chainPart N ℚ i j).smul_of_tower_mem m hy), hx⟩

/-- Polynomials without constant term stay so. -/
theorem augmentationIdeal_smul_le (i : ℤ) :
    augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)) ≤
      (augmentationIdeal N ℚ • (⊤ : Submodule (SymPoly N ℚ) (D.Chain N ℚ i))).comap
        (D.chainToRat N i) :=
  Submodule.smul_le.2 fun p hp x _ => by
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
    refine Submodule.smul_mem_smul ?_ trivial
    show MvPolynomial.constantCoeff (MvPolynomial.map (Int.castRingHom ℚ) p.1) = 0
    rw [MvPolynomial.constantCoeff_map, show MvPolynomial.constantCoeff p.1 = 0 from hp,
      map_zero]

set_option maxHeartbeats 1000000 in
/-- An integral chain that vanishes rationally at zero has a multiple that vanishes at zero. -/
theorem exists_zsmul_mem_augmentationIdeal_smul {i : ℤ} {y : D.Chain N ℚ i}
    (hy : y ∈ augmentationIdeal N ℚ • (⊤ : Submodule (SymPoly N ℚ) (D.Chain N ℚ i))) :
    ∃ (m : ℤ) (x : D.Chain N ℤ i), m ≠ 0 ∧
      x ∈ augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)) ∧
      D.chainToRat N i x = m • y := by
  refine Submodule.smul_induction_on hy (fun p hp y _ => ?_) fun y z hy hz => ?_
  · obtain ⟨m, p', hm, hp', -, h0⟩ := exists_zsmul_eq_symPolyRat N p
    obtain ⟨m', x, hm', hx⟩ := D.exists_zsmul_eq_chainToRat N i y
    refine ⟨m * m', p' • x, mul_ne_zero hm hm',
      Submodule.smul_mem_smul (h0 hp) trivial, ?_⟩
    exact ((D.chainToRat N i).map_smulₛₗ p' x).trans
      ((congrArg₂ (· • ·) hp' hx).trans (zsmul_smul_zsmul_eq m m' p y))
  · obtain ⟨m, x, hm, hx, e⟩ := hy
    obtain ⟨m', x', hm', hx', e'⟩ := hz
    refine ⟨m * m', m' • x + m • x', mul_ne_zero hm hm', zsmul_add_zsmul_mem _ hx hx' m m', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, e, e', zsmul_add_zsmul_eq]

/-- An integral chain at zero as a rational one. -/
noncomputable def reducedToRat (i : ℤ) :
    D.ReducedChain N ℤ i →ₛₗ[symPolyRat N] D.ReducedChain N ℚ i :=
  Submodule.mapQ _ _ (D.chainToRat N i) (D.augmentationIdeal_smul_le N i)

/-- An integral chain at zero that vanishes rationally is torsion. -/
theorem exists_zsmul_eq_zero_of_reducedToRat {i : ℤ} {q : D.ReducedChain N ℤ i}
    (hq : D.reducedToRat N i q = 0) : ∃ m : ℤ, m ≠ 0 ∧ m • q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [reducedToRat, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨m, x', hm, hx', e⟩ := D.exists_zsmul_mem_augmentationIdeal_smul N hq
  refine ⟨m, hm, ?_⟩
  rw [← map_zsmul] at e
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← D.chainToRat_injective N i e]
  exact hx'

/-- The rational chains at zero are the integral ones with coefficients extended. -/
noncomputable def specialToRat (i : ℤ) :
    D.SpecialChain N ℤ ℚ i →ₗ[ℚ] D.SpecialChain N ℚ ℚ i :=
  LinearMap.liftBaseChange ℚ
    { toFun := fun q => (1 : ℚ) ⊗ₜ[ℚ] D.reducedToRat N i q
      map_add' := fun q q' => by rw [map_add, tmul_add]
      map_smul' := fun m q => by
        rw [RingHom.id_apply, map_zsmul]
        exact tmul_smul m (1 : ℚ) _ }

/-- The map on an elementary tensor. -/
theorem specialToRat_tmul (i : ℤ) (a : ℚ) (q : D.ReducedChain N ℤ i) :
    D.specialToRat N i (a ⊗ₜ[ℤ] q) = a ⊗ₜ[ℚ] D.reducedToRat N i q := by
  rw [specialToRat, LinearMap.liftBaseChange_tmul]
  show a • ((1 : ℚ) ⊗ₜ[ℚ] D.reducedToRat N i q) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- Every rational chain at zero with integral coefficients is a single tensor. -/
theorem exists_eq_tmul {M : Type} [AddCommGroup M] (z : ℚ ⊗[ℤ] M) :
    ∃ (a : ℚ) (q : M), z = a ⊗ₜ[ℤ] q := by
  induction z with
  | zero => exact ⟨0, 0, (zero_tmul ℚ (0 : M)).symm⟩
  | tmul a q => exact ⟨a, q, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, q, rfl⟩ := hx
    obtain ⟨b, q', rfl⟩ := hy
    refine ⟨(1 : ℚ) / (a.den * b.den),
      (a.num * b.den) • q + (b.num * a.den) • q', ?_⟩
    rw [tmul_add, ← smul_tmul, ← smul_tmul, zsmul_eq_mul, zsmul_eq_mul]
    congr 2 <;> push_cast <;> field_simp <;>
      linarith [Rat.mul_den_eq_num a, Rat.mul_den_eq_num b]

set_option maxHeartbeats 1000000 in
/-- The map is bijective. -/
theorem specialToRat_bijective (i : ℤ) : Function.Bijective (D.specialToRat N i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨a, q, rfl⟩ := exists_eq_tmul z
    rw [specialToRat_tmul] at hz
    rcases eq_or_ne a 0 with rfl | ha
    · exact zero_tmul _ _
    have hq : D.reducedToRat N i q = 0 := by
      have h := congrArg (TensorProduct.lid ℚ _) hz
      rw [lid_tmul, map_zero] at h
      exact (smul_eq_zero_iff_right ha).1 h
    obtain ⟨m, hm, hmq⟩ := D.exists_zsmul_eq_zero_of_reducedToRat N hq
    have e : a ⊗ₜ[ℤ] q = (a / m) ⊗ₜ[ℤ] (m • q) := by
      rw [← smul_tmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hm)]
    rw [e, hmq, tmul_zero]
  · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective
      (augmentationIdeal N ℚ • (⊤ : Submodule (SymPoly N ℚ) (D.Chain N ℚ i)))
      (TensorProduct.lid ℚ (D.ReducedChain N ℚ i) z)
    obtain ⟨m, x, hm, hx⟩ := D.exists_zsmul_eq_chainToRat N i y
    refine ⟨(m : ℚ)⁻¹ ⊗ₜ[ℤ] Submodule.Quotient.mk x, (TensorProduct.lid ℚ _).injective ?_⟩
    rw [specialToRat_tmul, lid_tmul, reducedToRat, Submodule.mapQ_apply, hx,
      Submodule.Quotient.mk_smul, hy]
    exact inv_smul_zsmul_rat hm _

/-- The differentials at zero commute with the map. -/
theorem specialToRat_specialDifferential (i i' : ℤ) (z : D.SpecialChain N ℤ ℚ i) :
    D.specialToRat N i' (D.specialDifferential N ℤ ℚ i i' z) =
      D.specialDifferential N ℚ ℚ i i' (D.specialToRat N i z) := by
  obtain ⟨a, q, rfl⟩ := exists_eq_tmul z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [specialDifferential, LinearMap.baseChange_tmul, specialToRat_tmul,
    LinearMap.coe_restrictScalars, reducedDifferential, reducedToRat, Submodule.mapQ_apply,
    chainToRat_differential]

set_option maxHeartbeats 1000000 in
/-- The parts correspond. -/
theorem map_specialToRat_specialPart (i j : ℤ) :
    (D.specialPart N ℤ ℚ i j).map (D.specialToRat N i) = D.specialPart N ℚ ℚ i j := by
  rw [specialPart, specialPart, Submodule.baseChange_eq_span, Submodule.baseChange_eq_span,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, ⟨D.chainToRat N i x,
      (D.chainToRat_mem_chainPart_iff N).2 hx, rfl⟩, ?_⟩
    simp only [TensorProduct.mk_apply, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
      specialToRat_tmul, reducedToRat, Submodule.mapQ_apply]
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨m, x, hm, hxj, hx⟩ := D.exists_zsmul_eq_chainToRat_mem N hy
    refine mem_of_zsmul_mem_rat _ hm (Submodule.subset_span ⟨_, ⟨_, ⟨x, hxj, rfl⟩, rfl⟩, ?_⟩)
    simp only [TensorProduct.mk_apply, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
      specialToRat_tmul, reducedToRat, Submodule.mapQ_apply, hx, Submodule.Quotient.mk_smul,
      tmul_smul]

/-- **The integral complex with rational coefficients at zero has the homology of the rational
complex at zero.** -/
theorem nonempty_specialHomology_rat (i j : ℤ) :
    Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ] D.specialHomology N ℚ ℚ i j) :=
  nonempty_bigradedHomology_equiv
    (fun i => LinearEquiv.ofBijective _ (D.specialToRat_bijective N i))
    (D.specialToRat_specialDifferential N) (D.map_specialToRat_specialPart N) i j

end DrawnDiagram

end GlFoam
