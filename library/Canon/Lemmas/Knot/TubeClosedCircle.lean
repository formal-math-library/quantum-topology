/-
The solid tori of a smooth tube of a link in the 3-sphere, as topological tubes, and the loops
on their boundary tori.
-/
import Canon.Knot.Framing
import Canon.Knot.PeripheralPair
import Canon.Knot.PositiveTube
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.TubeTopology

/-!
# Solid tori of a smooth tube as topological tubes

A tube `T` of a link gives for each component the map `(z, w) ↦ T i (arg z, w)` of the solid
torus into the sphere.

## Main results

* `Knot.Tube.closedCircleTube`: that map.
* `Knot.Tube.isPositiveTube_closedCircleTube`: it is a positive tube when `T` preserves orientation.
* `Knot.Tube.disjoint_range_closedCircleTube`: it misses the other components.
* `Knot.Tube.abelianization_parallel_eq_one`: the parallel of a topological tube that runs along
  the parallel of a zero-framed tube is null-homologous.
* `Knot.Tube.meridian_of_torusMap`, `Knot.Tube.parallel_of_torusMap`: a map of the torus with the
  same values as the tube carries the two loops to the meridian and the parallel class.
-/

open Metric
open scoped Manifold unitInterval

namespace Knot.Tube

variable {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The solid torus `(z, w) ↦ T i (arg z, w)` of the `i`-th component of a tube. -/
noncomputable def closedCircleTube (T : Tube L) (i : Fin m)
    (p : Circle × closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))

/-- The value of a solid torus at a point of the parameter `t`. -/
theorem closedCircleTube_exp (T : Tube L) (i : Fin m) (t : ℝ) (w : closedBall (0 : ℂ) 1) :
    T.closedCircleTube i (Circle.exp t, w) = T i (t, (w : ℂ)) := T.apply_arg_exp i t w

/-- The core of a solid torus is the component. -/
theorem closedCircleTube_core (T : Tube L) (i : Fin m) (t : ℝ) :
    L i t = T.closedCircleTube i (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  rw [closedCircleTube_exp]
  exact (T.core i t).symm

/-- A solid torus of a tube that preserves orientation is a positive tube of its component. -/
theorem isPositiveTube_closedCircleTube (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin m) :
    IsPositiveTube (Set.range (L i)) (T.closedCircleTube i) := by
  refine ⟨IsTube.of_isEmbedding ((T.isClosedEmbedding_solidTorusMap i).isEmbedding.comp
    (Homeomorph.prodComm _ _).isEmbedding) ?_, fun u hu0 hu1 => ?_⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Complex.arg (p.1 : ℂ), ?_⟩
      show L i _ = T i (_, (p.2 : ℂ))
      rw [show (p.2 : ℂ) = 0 from hp, T.core]
    · rintro ⟨t, rfl⟩
      refine ⟨(Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, ?_⟩
      show T i (Complex.arg (Circle.exp t : ℂ), 0) = L i t
      rw [T.apply_arg_exp, T.core]
  · refine ((Tube.preservesOrientation_sphere_iff_cone T).1 hT i u hu0 hu1).congr ?_
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
      isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).pow 2)) continuous_const
    filter_upwards [hopen.mem_nhds hu1] with v hv
    have h2 : ((discPoint ⟨v 2, v 3⟩ : closedBall (0 : ℂ) 1) : ℂ) = ⟨v 2, v 3⟩ := by
      show (⟨v 2, v 3⟩ : ℂ) / ((max 1 ‖(⟨v 2, v 3⟩ : ℂ)‖ : ℝ) : ℂ) = ⟨v 2, v 3⟩
      have h1 : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
        nlinarith [show v 2 ^ 2 + v 3 ^ 2 < 1 from hv]
      rw [max_eq_left h1, Complex.ofReal_one, div_one]
    rw [solidTorusCone, if_pos (le_of_lt hv)]
    show v 0 • (T i (v 1, ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4)) =
      v 0 • (T i (Complex.arg (Circle.exp (v 1) : ℂ),
        ((discPoint ⟨v 2, v 3⟩ : closedBall (0 : ℂ) 1) : ℂ)) : EuclideanSpace ℝ (Fin 4))
    rw [h2, T.apply_arg_exp]

/-- A solid torus misses the other components. -/
theorem disjoint_range_closedCircleTube (T : Tube L) (i j : Fin m) (hj : j ≠ i) :
    Disjoint (Set.range (T.closedCircleTube i)) (Set.range (L j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨t, ht⟩
  rw [← T.core j t] at ht
  exact hj (T.injective ht).1

/-- The parallel of a topological tube that takes the values `T i (arg z, 1)` on the boundary
parallel of a zero-framed tube `T` is null-homologous off the component. -/
theorem abelianization_parallel_eq_one (T : Tube L) (hz : T.IsZeroFramed) (i : Fin m)
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube (Set.range (L i)) ν)
    (hν : ∀ z : Circle, ν (torusInclusion (z, 1)) = T i (Complex.arg (z : ℂ), 1)) :
    Abelianization.of (h.parallel (1, 1)) = 1 := by
  have hb' : h.boundaryTorus (1, 1) = T.framingBase i := by
    apply Subtype.ext
    show ν (torusInclusion (1, 1)) = T i (0, 1)
    rw [hν]
    simp
  have e := FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb'
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous) (T.parallelLoop i)
    fun s => Subtype.ext (by
      show ν (torusInclusion (1 * Circle.exp (2 * Real.pi * s), 1)) = T i (2 * Real.pi * s, 1)
      rw [hν, one_mul, T.apply_arg_exp])
  set E := FundamentalGroup.fundamentalGroupMulEquivOfPath
    ((Path.refl (T.framingBase i)).cast hb' rfl) with hE
  apply E.abelianizationCongr.injective
  rw [map_one, abelianizationCongr_of]
  show Abelianization.of (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous)))) = 1
  rw [e]
  exact hz i

variable {f : C(Circle × Circle, ↥(⋃ j, Set.range (L j))ᶜ)}

/-- A map of the torus that takes the values `T i (0, w)` on the circle over `1` carries the
meridian loop to the meridian class of `T`. -/
theorem meridian_of_torusMap (T : Tube L) (i : Fin m) (hf : ∀ w : Circle,
    (f (1, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, (w : ℂ)))
    (hb : f (1, 1) = T.basePoint i) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint i)).cast hb rfl)
        (FundamentalGroup.map f (1, 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))))) =
      T.meridianClass i := by
  refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
    ((torusMeridianLoop (1, 1)).map f.continuous) (T.torusLoop i 1 0) fun s => Subtype.ext ?_
  show (f ((1 : Circle), 1 * Circle.exp (2 * Real.pi * s))).1 =
    T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
  rw [hf]
  congr 2 <;> simp

/-- A map of the torus that takes the values `T i (arg z, 1)` on the circle through `1` carries
the parallel loop to the parallel class of `T`. -/
theorem parallel_of_torusMap (T : Tube L) (i : Fin m) (hf : ∀ z : Circle,
    (f (z, 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (Complex.arg (z : ℂ), 1))
    (hb : f (1, 1) = T.basePoint i) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint i)).cast hb rfl)
        (FundamentalGroup.map f (1, 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1))))) =
      T.parallelClass i := by
  refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
    ((torusParallelLoop (1, 1)).map f.continuous) (T.torusLoop i 0 1) fun s => Subtype.ext ?_
  show (f (1 * Circle.exp (2 * Real.pi * s), (1 : Circle))).1 =
    T i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
  rw [hf, one_mul, T.apply_arg_exp]
  congr 2 <;> simp

end Knot.Tube
