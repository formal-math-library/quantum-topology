/-
The flat three-torus with a bundle which is odd over two of its directions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.OddEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.FlatBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.FlatTorus
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The product of an odd torus and the circle

The flat three-torus is the product of a circle, the first direction, and a torus.  The quaternions
over it change by the conjugations with `i` and `j` along the two directions of this torus.  So the
flat connections are non-degenerate, and all solutions over the cylinder are regular.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.holonomy y`: the automorphisms.
* `FurtherProofs.Orbifold.TorusRing.datum`: the three-torus with this bundle.

## Main results

* `FurtherProofs.Orbifold.TorusRing.isRegular_datum`: flat connections are non-degenerate.
* `FurtherProofs.Orbifold.TorusRing.isRegularTo_datum`: solutions over the cylinder are regular.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open InstantonKnot

/-- The automorphisms of the quaternions over Euclidean space which change by the conjugations with
`i` and `j` under the last two periods. -/
def holonomy (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  signTurn (Int.negOnePow ⌊y 1⌋) (Int.negOnePow ⌊y 2⌋)

/-- The changes under the periods. -/
theorem holonomy_add (y : EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) (p : ℍ[ℝ]) :
    holonomy (y + WithLp.toLp 2 fun i => (m i : ℝ)) p =
      signTurn (Int.negOnePow (m 1)) (Int.negOnePow (m 2)) (holonomy y p) := by
  have h (i : Fin 3) : ⌊(y + WithLp.toLp 2 fun i => (m i : ℝ)) i⌋ = ⌊y i⌋ + m i :=
    Int.floor_add_intCast _ _
  rw [holonomy, h, h, holonomy, signTurn_signTurn, Int.negOnePow_add, Int.negOnePow_add, mul_comm,
    mul_comm (Int.negOnePow ⌊y 2⌋)]

/-- The changes under one period. -/
theorem holonomy_add_single (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (p : ℍ[ℝ]) :
    holonomy (y + EuclideanSpace.single i 1) p = signTurn (Int.negOnePow (if 1 = i then 1 else 0))
      (Int.negOnePow (if 2 = i then 1 else 0)) (holonomy y p) := by
  rw [← holonomy_add y fun j => if j = i then 1 else 0]
  congr 2
  ext j
  simp

private theorem measurable_holonomy (p : ℍ[ℝ]) :
    @Measurable _ _ _ (borel ℍ[ℝ]) fun y => holonomy y p := by
  borelize ℍ[ℝ]
  have h (i : Fin 3) : Measurable fun y : EuclideanSpace ℝ (Fin 3) => ⌊y i⌋ :=
    Measurable.floor (by fun_prop)
  have h1 : Measurable fun q : ℤ × ℤ => signTurn q.1.negOnePow q.2.negOnePow p :=
    measurable_of_countable _
  have h2 := h1.comp ((h 1).prodMk (h 2))
  rwa [Function.comp_def] at h2

theorem isHolonomy_holonomy : IsHolonomy holonomy where
  measurable := measurable_holonomy
  map_mul y p q := signTurn_map_mul _ _ p q
  exists_eq {n} hn := by
    rw [← FlatTorus.proj_zero, eq_comm, FlatTorus.proj_eq_proj_iff] at hn
    choose m hm using hn
    refine ⟨signTurn (Int.negOnePow (m 1)) (Int.negOnePow (m 2)), fun x =>
      LinearIsometryEquiv.ext fun p => ?_⟩
    rw [show n = WithLp.toLp 2 fun i => (m i : ℝ) by ext i; simp [← hm]]
    exact holonomy_add x m p

/-- **The three-torus** with the bundle which is odd over its last two directions. -/
def datum : InstantonKnot.SliceDatum (𝓡 3) where
  Slice := FlatTorus 3
  frame := cubeTorus 3
  bundle := isHolonomy_holonomy.bundle
  term := 0

/-- The coordinate fields are parallel. -/
theorem isParallel_cubeTorus (d : ℕ) : (cubeTorus d).IsParallel where
  turn _ := rfl
  connection {k x} hk i := by
    have h1 : (cubeTorus d).IsIdentification (flatTorus d) (.refl (FlatTorus d)) :=
      MetricFrame.isIdentification_refl_iff.2 rfl
    have h2 := (flatTorus d).mem_source_index x
    rw [h1.connection_eq (mem_univ x) (l := k) (k := (flatTorus d).index x) (iff_of_true hk h2)
      fun _ _ => rfl]
    exact (isParallel_flatTorus d).connection h2 i

/-- The actions of the signs are conjugations with `i` and `j`. -/
theorem mul_signTurn (p : ℍ[ℝ]) :
    ofPair Complex.I 0 * signTurn (-1) 1 p = p * ofPair Complex.I 0 ∧
      ofPair 0 1 * signTurn 1 (-1) p = p * ofPair 0 1 := by
  have h1 (a b : ℤˣ) : signTurn a b p = ofPair ⟨p.re, (b : ℤ) * p.imI⟩
    ⟨(a : ℤ) * p.imJ, (a : ℤ) * (b : ℤ) * p.imK⟩ := signTurn_apply a b p
  rw [h1, h1]
  constructor <;> ext <;> simp

/-- **The bundle is odd** over the last two directions. -/
theorem isOddTorus_bundle (x : FlatTorus 3) :
    isHolonomy_holonomy.bundle.IsOddTorus fun z => FlatTorus.proj
      (z.1 • EuclideanSpace.single 1 1 + z.2 • EuclideanSpace.single 2 1) + x := by
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective x
  have h1 (i : Fin 3) : FlatTorus.proj (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [← FlatTorus.proj_zero, eq_comm, FlatTorus.proj_eq_proj_iff]
    exact fun j => ⟨if j = i then 1 else 0, by simp⟩
  have h3 : ofPair Complex.I 0 ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imI h
  have h4 : ofPair 0 1 ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imJ h
  simp only [← FlatTorus.proj_add]
  refine isHolonomy_holonomy.isOddTorus (p := ofPair Complex.I 0) (q := ofPair 0 1)
    (h1 1) (h1 2) ?_ (fun x u => ?_) ?_ (fun x u => ?_) ?_ x
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def']
  · rw [eq_mul_inv_iff_mul_eq₀ h3, holonomy_add_single]
    exact (mul_signTurn _).1.symm
  · rw [norm_ofPair_zero, norm_one]
  · rw [eq_mul_inv_iff_mul_eq₀ h4, holonomy_add_single]
    exact (mul_signTurn _).2.symm
  · ext <;> simp

/-- The translations along the last two directions, for any form of the Borel sets. -/
private theorem isTorusFlow_cubeTorus :
    ∀ [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)],
      (cubeTorus 3).IsTorusFlow 1 2 1 1 fun z x => FlatTorus.proj
        (z.1 • EuclideanSpace.single 1 1 + z.2 • EuclideanSpace.single 2 1) + x := by
  have h1 := isTorusFlow_flatTorus (d := 3) 1 2
  have h2 := BorelSpace.measurable_eq (α := FlatTorus 3)
  intro m h
  obtain rfl := h.measurable_eq.trans h2.symm
  exact ⟨h1.continuous, h1.measurePreserving, h1.mfderiv_apply⟩

/-- **The bundle is odd** over the orbits of the translations. -/
theorem hasOddOrbits_datum : datum.bundle.HasOddOrbits 1 2 1 1 fun z (x : FlatTorus 3) =>
    FlatTorus.proj (z.1 • EuclideanSpace.single 1 1 + z.2 • EuclideanSpace.single 2 1) + x where
  isParallel := isParallel_cubeTorus 3
  isTorusFlow := @isTorusFlow_cubeTorus (inferInstanceAs (MeasurableSpace datum.Slice))
    (inferInstanceAs (BorelSpace datum.Slice))
  isOddTorus := isOddTorus_bundle

instance : ConnectedSpace datum.Slice :=
  FlatTorus.proj_surjective.connectedSpace (FlatTorus.continuous_proj (d := 3))

/-- **The flat connections are non-degenerate.** -/
theorem isRegular_datum : datum.term.IsRegular :=
  hasOddOrbits_datum.isRegular

/-- **All solutions over the cylinder are regular.** -/
theorem isRegularTo_datum
    (x : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => datum) (fun _ => datum) k).CriticalClass)
    (d : ℤ) :
    datum.perturbation.problem.IsRegularTo {z | z.2 ∈ datum.cylinder.withLimits x} d :=
  SliceDatum.isRegularTo_of_hasOddOrbits isRegular_datum (fun _ _ => rfl) hasOddOrbits_datum x d

end FurtherProofs.Orbifold.TorusRing
