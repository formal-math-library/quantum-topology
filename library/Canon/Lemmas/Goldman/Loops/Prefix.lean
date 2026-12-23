/-
Initial pieces of a path and its lift to the universal cover by classes of paths.
-/
import Canon.Topology.Covering.Galois
import Mathlib.Topology.Subpath

/-!
# Prefixes of a path

For a path `γ` and a class `c` of paths ending at its start, `τ ↦ (γ τ, c · γ|[0,τ])` is the lift
of `γ` to the space of classes of paths.

* `Goldman.prefixClass`: the class of the initial piece.
* `Goldman.continuous_prefixLift`: the lift is continuous.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Goldman

variable {X : Type*} [TopologicalSpace X] {p p' x₀ : X}

/-- The class of the initial piece of a path up to the parameter `τ`, clamped to `[0, 1]`. -/
def prefixClass (γ : Path p p') (τ : ℝ) : Path.Homotopic.Quotient p (γ.extend τ) :=
  Path.Homotopic.Quotient.mk ((γ.subpath 0 (projIcc 0 1 zero_le_one τ)).cast γ.source.symm rfl)

/-- The lift of a path to the space of classes of paths, from the class `c`. -/
def prefixLift (γ : Path p p') (c : Path.Homotopic.Quotient x₀ p) (τ : ℝ) : UniversalCover X x₀ :=
  ⟨γ.extend τ, c.trans (prefixClass γ τ)⟩

/-- The lift of a path starts at the given class. -/
theorem prefixLift_zero (γ : Path p p') (c : Path.Homotopic.Quotient x₀ p) :
    prefixLift γ c 0 = ⟨p, c⟩ := by
  refine Sigma.ext γ.extend_zero ?_
  show HEq (c.trans (prefixClass γ 0)) c
  have h : prefixClass γ 0 =
      (Path.Homotopic.Quotient.refl p).cast rfl γ.extend_zero := by
    rw [prefixClass, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext s
    change γ (Icc.convexComb 0 (projIcc 0 1 zero_le_one 0) s) = _
    simp
  rw [h]
  generalize γ.extend_zero = e
  revert e
  generalize γ.extend 0 = y
  rintro rfl
  simp [Path.Homotopic.Quotient.trans_refl]

/-- The lift of a path ends at the class followed by the class of the path. -/
theorem prefixLift_one (γ : Path p p') (c : Path.Homotopic.Quotient x₀ p) :
    prefixLift γ c 1 = ⟨p', c.trans (Path.Homotopic.Quotient.mk γ)⟩ := by
  refine Sigma.ext γ.extend_one ?_
  show HEq (c.trans (prefixClass γ 1)) _
  have h : prefixClass γ 1 = (Path.Homotopic.Quotient.mk γ).cast rfl γ.extend_one := by
    rw [prefixClass, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext s
    change γ (Icc.convexComb 0 (projIcc 0 1 zero_le_one 1) s) = γ s
    simp
  rw [h]
  generalize γ.extend_one = e
  revert e
  generalize γ.extend 1 = y
  rintro rfl
  simp

/-- The initial piece up to a later parameter. -/
theorem subpath_trans_subpath (γ : Path p p') (s s' : I) :
    (Path.Homotopic.Quotient.mk ((γ.subpath 0 s).cast γ.source.symm rfl)).trans
        (Path.Homotopic.Quotient.mk (γ.subpath s s')) =
      Path.Homotopic.Quotient.mk ((γ.subpath 0 s').cast γ.source.symm rfl) := by
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  have h : ((γ.subpath 0 s).trans (γ.subpath s s')).Homotopic (γ.subpath 0 s') :=
    ⟨Path.Homotopy.subpathTransSubpath γ 0 s s'⟩
  exact h.pathCast γ.source.symm rfl

/-- The lift of a path to the space of classes of paths is continuous. -/
theorem continuous_prefixLift (γ : Path p p') (c : Path.Homotopic.Quotient x₀ p) :
    Continuous (prefixLift γ c) := by
  let G : I → UniversalCover X x₀ := fun s => ⟨γ s, c.trans (Path.Homotopic.Quotient.mk
    ((γ.subpath 0 s).cast γ.source.symm rfl))⟩
  have h : Continuous G := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, y, d, hU, -, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun s ⟨η, hη, hd⟩ => ?_
    have hs : γ s ∈ U := by simpa using hη 1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.1.preimage γ.continuous) s hs
    filter_upwards [Metric.ball_mem_nhds s hε] with s' hs'
    have hsub : ∀ r, γ.subpath s s' r ∈ U := by
      intro r
      have hr : γ.subpath s s' r ∈ range (γ.subpath s s') := ⟨r, rfl⟩
      rw [Path.range_subpath] at hr
      obtain ⟨u, hu, e⟩ := hr
      rw [← e]
      refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hs')))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      refine abs_sub_left_of_mem_uIcc ?_
      rcases le_total s s' with h | h
      · rw [uIcc_of_le h] at hu; rw [uIcc_of_le (show (s : ℝ) ≤ s' from h)]; exact hu
      · rw [uIcc_of_ge h] at hu; rw [uIcc_of_ge (show (s' : ℝ) ≤ s from h)]; exact hu
    refine ⟨η.trans (γ.subpath s s'), fun r => ?_, ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      · exact hη _
      · exact hsub _
    · show c.trans _ = d.trans _
      rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc d, ← hd,
        Path.Homotopic.Quotient.trans_assoc, subpath_trans_subpath]
  exact h.comp continuous_projIcc

end Goldman

end
