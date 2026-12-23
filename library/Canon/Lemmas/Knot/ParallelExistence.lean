import Canon.Knot.SatelliteLink
import Canon.Lemmas.Knot.Longitude

/-!
# Parallels of knots exist

A zero-framed oriented tube around a knot carries the points `j / k` of the disc, turned by the
framing, to a parallel with `k` copies.

## Main results

* `Knot.exists_isParallelLink`: every knot of the 3-sphere has parallels with any number of copies
  and any framing.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric (sphere)

variable {k : ℕ}

/-- Constant points of the disc, different for different components, are carried by a tube to
parallel copies of the core. -/
theorem Tube.exists_constLink {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube L) (a : Fin k → ℂ) (ha : Function.Injective a) :
    ∃ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k, ∀ j t, D j t = T 0 (t, a j) :=
  ⟨{ isManifold := L.isManifold
     t2Space := L.t2Space
     toFun := fun j t => T 0 (t, a j)
     contMDiff' := fun _ => contMDiff_comp_curve (T.contMDiff 0) contDiff_id contDiff_const
     periodic' := fun _ t => T.periodic 0 t _
     mfderiv_ne_zero' := fun j t =>
       mfderiv_comp_ne_zero (T.contMDiff 0) (hasDerivAt_id t) (hasDerivAt_const t (a j))
         (Or.inl one_ne_zero) (T.mfderiv_injective 0 _)
     injective' := fun _ _ _ _ h => ⟨ha (T.injective h).2.1, (T.injective h).2.2⟩ },
    fun _ _ => rfl⟩

/-- The radii of the parallel pattern are pairwise different. -/
theorem parallelRadius_injective (k : ℕ) :
    Function.Injective fun i : Fin k => ((i : ℕ) : ℂ) / k := by
  intro i j h
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  exact Fin.ext (Nat.cast_injective (R := ℂ) ((div_left_inj' hk).1 h))

/-- A tube carries the parallel pattern to the constant points in the twisted tube. -/
theorem Tube.apply_parallelPattern {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube L) (f : ℤ) (i : Fin k) (s : ℝ) :
    T 0 (parallelPattern k f i s) = (T.twist fun _ => f) 0 (s, ((i : ℕ) : ℂ) / k) := by
  rw [Tube.twist_apply, parallelPattern, mul_comm]

/-- The parallel pattern consists of smooth curves. -/
theorem contDiff_parallelPattern (k : ℕ) (f : ℤ) (i : Fin k) :
    ContDiff ℝ ∞ (parallelPattern k f i) :=
  contDiff_id.prodMk (contDiff_const.mul
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp)

/-- The parallel pattern lies in the open solid torus. -/
theorem norm_parallelPattern_lt_one (k : ℕ) (f : ℤ) (i : Fin k) (s : ℝ) :
    ‖(parallelPattern k f i s).2‖ < 1 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
  have he : ‖Complex.exp ((f : ℂ) * s * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [parallelPattern, norm_mul, he, mul_one, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, div_lt_one hk]
  exact Nat.cast_lt.2 i.isLt

/-- Every knot of the 3-sphere has parallels with any number of copies and any framing. -/
theorem exists_isParallelLink
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℕ) (f : ℤ) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k, IsParallelLink o f K L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₀, -, -, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨T, hz, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation T₀ o
  obtain ⟨D, hD⟩ := (T.twist fun _ => f).exists_constLink _ (parallelRadius_injective k)
  exact ⟨D, isSatelliteLink_knot_iff.2 ⟨contDiff_parallelPattern k f, norm_parallelPattern_lt_one k f, T, hz, ho, D,
    fun i s => by rw [hD, Tube.apply_parallelPattern], Link.IsotopicB.refl D⟩⟩

end Knot
