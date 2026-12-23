/-
The adjoint bundle of a bifold bundle without singular set as a bundle with inner products.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms

/-!
# The adjoint bundle

The skew endomorphisms of `ℝ³` are `ℝ³` by their axes, isometrically for `-tr (a b) / 2`.  So on a
bifold without singular set the adjoint bundle of a bifold bundle has orthogonal changes of
coefficients with values in `ℝ³`, and it is a direct summand of the bundle of pairs of forms.

## Main definitions

* `GaugeAnalysis.axisEquiv`: the axis of a skew endomorphism.
* `GaugeAnalysis.zeroCore`: the adjoint bundle.
* `GaugeAnalysis.zeroLift`, `GaugeAnalysis.zeroPart`: its inclusion in and projection from the pairs.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The endomorphism `v ↦ u × v`. -/
def crossEnd (u : EuclideanSpace ℝ (Fin 3)) : End3 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]

/-- A cross product is skew. -/
theorem star_crossEnd (u : EuclideanSpace ℝ (Fin 3)) : star (crossEnd u) = -crossEnd u := by
  rw [crossEnd, ← map_star, ← map_neg]
  congr 1
  ext k l
  fin_cases k <;> fin_cases l <;> simp [Matrix.star_apply]

/-- The axis of an endomorphism: `u` for `v ↦ u × v`. -/
def axisVector (a : End3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a (EuclideanSpace.single 1 1) 2, a (EuclideanSpace.single 2 1) 0,
    a (EuclideanSpace.single 0 1) 1]

/-- The entries of an endomorphism in the standard basis. -/
theorem end3_apply_single (N : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) N (EuclideanSpace.single k 1) l = N l k := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

/-- The axis of a cross product. -/
theorem axisVector_crossEnd (u : EuclideanSpace ℝ (Fin 3)) : axisVector (crossEnd u) = u := by
  ext k
  fin_cases k <;> simp [axisVector, crossEnd, end3_apply_single]

/-- A skew endomorphism is the cross product with its axis. -/
theorem crossEnd_axisVector {a : End3} (ha : star a = -a) : crossEnd (axisVector a) = a := by
  obtain ⟨N, rfl⟩ : ∃ N, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) N = a :=
    ⟨_, (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).apply_symm_apply a⟩
  have hN : star N = -N :=
    EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
      (by rw [map_star, map_neg, ha])
  have h : ∀ k l, N l k = -N k l := fun k l => by
    simpa [Matrix.star_apply] using congrFun (congrFun hN k) l
  rw [crossEnd]
  congr 1
  ext k l
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 2
  fin_cases k <;> fin_cases l <;> simp [axisVector, end3_apply_single] <;>
    linarith [h 0 1, h 0 2, h 1 2]

/-- Cross products have the inner products of their axes. -/
theorem innerEnd_crossEnd (u v' : EuclideanSpace ℝ (Fin 3)) :
    innerEnd (crossEnd u) (crossEnd v') = ⟪u, v'⟫ := by
  simp [innerEnd, crossEnd, PiLp.inner_apply, Fin.sum_univ_three, end3_apply_single]
  ring

/-- The axis of a skew endomorphism. -/
def axisEquiv : ↥skewEnd ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => axisVector a
      invFun := fun u => ⟨crossEnd u, star_crossEnd u⟩
      map_add' := fun a b => by
        ext k
        fin_cases k <;> simp [axisVector]
      map_smul' := fun c a => by
        ext k
        fin_cases k <;> simp [axisVector]
      left_inv := fun a => Subtype.ext (crossEnd_axisVector a.2)
      right_inv := fun u => axisVector_crossEnd u }

/-- The axis is an isometry. -/
theorem inner_axisEquiv (a b : ↥skewEnd) :
    ⟪axisEquiv a, axisEquiv b⟫ = innerEnd (a : End3) (b : End3) := by
  rw [← innerEnd_crossEnd]
  exact congrArg₂ innerEnd (crossEnd_axisVector a.2) (crossEnd_axisVector b.2)

/-- A vector as a section component of a pair. -/
def axisInl : EuclideanSpace ℝ (Fin 3) →L[ℝ] PairFibre 3 :=
  (PairFibre.inlL 3).comp axisEquiv.symm.toContinuousLinearMap

/-- The section component of a lift. -/
theorem fst_axisInl (v : EuclideanSpace ℝ (Fin 3)) : (axisInl v).1 = axisEquiv.symm v :=
  rfl

/-- The 1-form component of a lift. -/
theorem snd_axisInl (v : EuclideanSpace ℝ (Fin 3)) (μ : Fin 3) : (axisInl v).2 μ = 0 :=
  rfl

/-- The axis of the section component of a pair. -/
def axisPart : PairFibre 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  axisEquiv.toContinuousLinearMap.comp (PairFibre.fstL 3)

/-- The axis of a pair is that of its section component. -/
theorem axisPart_apply (u : PairFibre 3) : axisPart u = axisEquiv u.1 :=
  rfl

/-- The axis of a lift. -/
theorem axisPart_axisInl (v : EuclideanSpace ℝ (Fin 3)) : axisPart (axisInl v) = v :=
  axisEquiv.apply_symm_apply v

/-- The product of two lifts. -/
theorem innerEnd_axisInl (v w : EuclideanSpace ℝ (Fin 3)) :
    innerEnd ((axisInl v).1 : End3) ((axisInl w).1 : End3) = ⟪v, w⟫ :=
  innerEnd_crossEnd v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The change of coefficients of sections from the section `ρ` to the section `σ`. -/
def zeroChange (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  axisPart.comp ((pairChange P ρ σ p).comp axisInl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The change of coefficients conjugates the skew endomorphism with a given axis. -/
theorem zeroChange_apply (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M)
    (v : EuclideanSpace ℝ (Fin 3)) :
    zeroChange P ρ σ p v = axisEquiv (conjSkew (cocycle P σ ρ p) (axisEquiv.symm v)) :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The change of pairs carries lifts to lifts. -/
theorem pairChange_axisInl (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M)
    (v : EuclideanSpace ℝ (Fin 3)) :
    pairChange P ρ σ p (axisInl v) = axisInl (zeroChange P ρ σ p v) := by
  refine PairFibre.ext ?_ fun μ => ?_
  · rw [fst_axisInl, zeroChange_apply, axisEquiv.symm_apply_apply]
    rfl
  · rw [snd_axisInl, pairChange, turn_snd]
    exact Finset.sum_eq_zero fun ν _ => by rw [snd_axisInl, map_zero, smul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The change of pairs acts on the section component alone. -/
theorem axisPart_pairChange (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M) (u : PairFibre 3) :
    axisPart (pairChange P ρ σ p u) = zeroChange P ρ σ p (axisPart u) := by
  rw [zeroChange_apply, axisPart_apply, axisPart_apply, axisEquiv.symm_apply_apply]
  rfl

/-- The adjoint bundle of `P`, by the axes of the coefficients. -/
def zeroCore (P : BifoldBundle A) :
    VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) (ChartSection A) where
  baseSet σ := σ.baseSet
  isOpen_baseSet σ := σ.isOpen_baseSet
  indexAt := (pairCore P).indexAt
  mem_baseSet_at := (pairCore P).mem_baseSet_at
  coordChange := zeroChange P
  coordChange_self σ p hp v := by
    show axisPart (pairChange P σ σ p (axisInl v)) = v
    rw [show pairChange P σ σ p (axisInl v) = axisInl v from
      (pairCore P).coordChange_self σ p hp _, axisPart_axisInl]
  continuousOn_coordChange ρ σ :=
    continuousOn_const.clm_comp
      (((pairCore P).continuousOn_coordChange ρ σ).clm_comp continuousOn_const)
  coordChange_comp ρ σ θ p hp v := by
    show zeroChange P σ θ p (zeroChange P ρ σ p v) = axisPart (pairChange P ρ θ p (axisInl v))
    rw [zeroChange, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← pairChange_axisInl]
    exact congrArg axisPart ((pairCore P).coordChange_comp ρ σ θ p hp _)

instance (P : BifoldBundle A) : (zeroCore P).IsContMDiff I ∞ :=
  ⟨fun ρ σ => contMDiffOn_const.clm_comp
    ((contMDiffOn_pairChange P ρ σ).clm_comp contMDiffOn_const)⟩

instance (P : BifoldBundle A) (p : M) : NormedAddCommGroup ((zeroCore P).Fiber p) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))

instance (P : BifoldBundle A) (p : M) : InnerProductSpace ℝ ((zeroCore P).Fiber p) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The smooth sections of the adjoint bundle. -/
abbrev ZeroSections (P : BifoldBundle A) : Type _ :=
  ↥(contMDiffSections I ℝ (EuclideanSpace ℝ (Fin 3)) (zeroCore P).Fiber)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The changes of coefficients are orthogonal. -/
theorem inner_zeroChange (P : BifoldBundle A) {ρ σ : ChartSection A} {p : M} (hρ : p ∈ ρ.baseSet)
    (hσ : p ∈ σ.baseSet) (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪zeroChange P ρ σ p v, zeroChange P ρ σ p w⟫ = ⟪v, w⟫ := by
  rw [zeroChange_apply, zeroChange_apply, inner_axisEquiv, coe_conjSkew, coe_conjSkew, ← mul_assoc,
    ← mul_assoc, innerEnd_conj (isRotation_cocycle hσ hρ), ← inner_axisEquiv,
    axisEquiv.apply_symm_apply, axisEquiv.apply_symm_apply]

instance (P : BifoldBundle A) :
    IsSmoothHermitianBundle I ℝ (EuclideanSpace ℝ (Fin 3)) (zeroCore P).Fiber := by
  refine ⟨fun s t p₀ => ?_⟩
  have hp := (pairCore P).mem_baseSet_at p₀
  set σ := (pairCore P).indexAt p₀
  have : MemTrivializationAtlas ((zeroCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  have hs := (Bundle.Trivialization.contMDiffAt_section_iff ((zeroCore P).localTriv σ) hp).1
    (s.2 p₀)
  have ht := (Bundle.Trivialization.contMDiffAt_section_iff ((zeroCore P).localTriv σ) hp).1
    (t.2 p₀)
  refine ((contDiff_inner (𝕜 := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp p₀
    (hs.prodMk_space ht)).congr_of_eventuallyEq ?_
  filter_upwards [σ.isOpen_baseSet.mem_nhds hp] with q hq
  exact (inner_zeroChange P ((pairCore P).mem_baseSet_at q) hq (s.1 q) (t.1 q)).symm

variable (P : BifoldBundle A)

/-- The lift of a smooth section is smooth. -/
theorem axisInl_mem (s : ZeroSections P) :
    (fun p => axisInl (s.1 p)) ∈ contMDiffSections I ℝ (PairFibre 3) (pairCore P).Fiber := by
  intro p₀
  have hp := (pairCore P).mem_baseSet_at p₀
  set σ := (pairCore P).indexAt p₀
  have : MemTrivializationAtlas ((pairCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  have : MemTrivializationAtlas ((zeroCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  refine (Bundle.Trivialization.contMDiffAt_section_iff ((pairCore P).localTriv σ) hp).2 ?_
  refine (axisInl.contDiff.contMDiff.contMDiffAt.comp p₀
    ((Bundle.Trivialization.contMDiffAt_section_iff ((zeroCore P).localTriv σ) hp).1
      (s.2 p₀))).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact pairChange_axisInl P _ _ q (s.1 q)

/-- The axis of the section component of a smooth section of pairs is smooth. -/
theorem axisPart_mem (u : PairSections P) :
    (fun p => axisPart (u.1 p)) ∈
      contMDiffSections I ℝ (EuclideanSpace ℝ (Fin 3)) (zeroCore P).Fiber := by
  intro p₀
  have hp := (pairCore P).mem_baseSet_at p₀
  set σ := (pairCore P).indexAt p₀
  have : MemTrivializationAtlas ((pairCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  have : MemTrivializationAtlas ((zeroCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  refine (Bundle.Trivialization.contMDiffAt_section_iff ((zeroCore P).localTriv σ) hp).2 ?_
  refine (axisPart.contDiff.contMDiff.contMDiffAt.comp p₀
    ((Bundle.Trivialization.contMDiffAt_section_iff ((pairCore P).localTriv σ) hp).1
      (u.2 p₀))).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact (axisPart_pairChange P _ _ q (u.1 q)).symm

/-- A section of the adjoint bundle as a section of the bundle of pairs. -/
def zeroLift : ZeroSections P →ₗ[ℝ] PairSections P where
  toFun s := ⟨fun p => axisInl (s.1 p), axisInl_mem P s⟩
  map_add' s t := Subtype.ext (funext fun p => axisInl.map_add (s.1 p) (t.1 p))
  map_smul' c s := Subtype.ext (funext fun p => axisInl.map_smul c (s.1 p))

/-- The section component of a section of the bundle of pairs. -/
def zeroPart : PairSections P →ₗ[ℝ] ZeroSections P where
  toFun u := ⟨fun p => axisPart (u.1 p), axisPart_mem P u⟩
  map_add' s t := Subtype.ext (funext fun p => axisPart.map_add (s.1 p) (t.1 p))
  map_smul' c s := Subtype.ext (funext fun p => axisPart.map_smul c (s.1 p))

/-- The value of a lift. -/
theorem zeroLift_apply (s : ZeroSections P) (p : M) : (zeroLift P s).1 p = axisInl (s.1 p) :=
  rfl

/-- The value of a section component. -/
theorem zeroPart_apply (u : PairSections P) (p : M) : (zeroPart P u).1 p = axisPart (u.1 p) :=
  rfl

/-- The lift is of order zero. -/
theorem isDifferentialOperator_zeroLift : IsDifferentialOperator 0 (zeroLift P) :=
  isDifferentialOperator_of_pointwise (fun _ => axisInl.toLinearMap) fun _ _ => rfl

/-- The projection is of order zero. -/
theorem isDifferentialOperator_zeroPart : IsDifferentialOperator 0 (zeroPart P) :=
  isDifferentialOperator_of_pointwise (fun _ => axisPart.toLinearMap) fun _ _ => rfl

/-- The one-form component of a lift vanishes and its section component has the coefficients
of the section. -/
theorem pairValue_zeroLift (s : ZeroSections P) {σ : ChartSection A} {p : M}
    (hp : p ∈ σ.baseSet) :
    pairValue (pairSectionsEquiv P (zeroLift P s)).1 σ.index (σ.toFun p) =
      axisInl (zeroChange P ((pairCore P).indexAt p) σ p (s.1 p)) := by
  rw [pairSectionsEquiv_apply, sectionValue_toFun P _ hp, zeroLift_apply]
  exact pairChange_axisInl P _ σ p (s.1 p)

/-- The one-form of a lift vanishes. -/
theorem snd_zeroLift (s : ZeroSections P) : (pairSectionsEquiv P (zeroLift P s)).1.2 = 0 := by
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · obtain ⟨σ, rfl, hp, hσx, -⟩ := exists_injOn_chartSection i hx
    have h := congrArg (fun v : PairFibre 3 => ((v.2 μ : ↥skewEnd) : End3))
      (pairValue_zeroLift P s hp)
    rw [hσx] at h
    refine (congrArg Subtype.val (skewPart_coe ⟨_, ?_⟩)).symm.trans
      (h.trans (congrArg Subtype.val (snd_axisInl _ μ)))
    exact (pairSectionsEquiv P (zeroLift P s)).2.2.2.2.1 _ x μ
  · rw [(pairSectionsEquiv P (zeroLift P s)).2.2.2.1 i x hx]
    rfl

end GaugeAnalysis

end
