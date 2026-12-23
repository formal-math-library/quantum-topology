/-
The walls over two-sided sets and the official spaces with walls.
-/
import Canon.Lemmas.Links.Proofs.GroupTheory.SeparatingWalls
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Sides

/-!
# The walls over two-sided sets

The proofs look at a simply connected covering of a space with two-sided sets.  The components over
the sets are walls, and each of them has two sides.  If finitely many of them separate two points,
as is the case for finitely many sets, then the covering is an official space with walls.

## Main definitions

* `Published2.Links.WallSpace.ofFamily`: the space with walls.
* `Published2.Links.WallSpace.sideOf`: the sides of its walls.

## Main results

* `Published2.Links.WallSpace.halfSet_eq_halfSpace`: the halves of the walls.
* `Published2.Links.WallSpace.sepWalls_eq_separating`: the walls that separate two points.
* `Published2.Links.WallSpace.between_eq_separating`: the walls between two walls.
-/

open Canon NormalSurfaces.Conjugacy Set

noncomputable section

namespace Published2.Links.WallSpace

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {F : TwoSidedFamily ι X E}

/-- Both halves of a wall have points. -/
theorem halfSet_nonempty (D : F.Wall) (s : Bool) : (halfSet D s).Nonempty := by
  obtain ⟨y, hy⟩ := exists_mem_wall D
  let x : F.set D.1.1 := ⟨F.proj y, D.proj_mem hy⟩
  have h₀ : F.collar D.1.1 (x, ⟨0, by simp⟩) = F.proj y := F.collar_zero _ x
  have hc : Continuous fun t => F.collar D.1.1 (x, t) :=
    (F.isOpenEmbedding D.1.1).continuous.comp (by fun_prop)
  have h := hc.continuousAt.preimage_mem_nhds (x := ⟨0, by simp⟩)
    (h₀ ▸ F.isCoveringMap.isOpenMap.image_mem_nhds (D.eventually_sign_sideFun hy))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε one_pos)
  have key (t : ℝ) (ht : |t| = r) : ∃ z, SignType.sign (D.sideFun z) = SignType.sign t := by
    have h1 : |t| < 1 := ht.trans_lt (hr'.trans_le (min_le_right _ _))
    obtain ⟨z, hz, e⟩ := hball (a := ⟨t, abs_lt.1 h1⟩) (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, ht]
      exact hr'.trans_le (min_le_left _ _))
    refine ⟨z, hz.trans ?_⟩
    rw [e, TwoSidedLift.height_apply (F.isOpenEmbedding D.1.1).injective]
  cases s
  · obtain ⟨z, hz⟩ := key (-r) (by rw [abs_neg, abs_of_pos hr])
    rw [sign_neg (neg_lt_zero.2 hr), sign_eq_neg_one_iff] at hz
    exact ⟨z, fun h => hz.ne ((D.sideFun_eq_zero z).2 h), decide_eq_false hz.not_gt⟩
  · obtain ⟨z, hz⟩ := key r (abs_of_pos hr)
    rw [sign_pos hr, sign_eq_one_iff] at hz
    exact ⟨z, fun h => hz.ne' ((D.sideFun_eq_zero z).2 h), decide_eq_true hz⟩

/-- Every wall has points on both sides. -/
theorem surjective_side (D : F.Wall) : Function.Surjective (F.configuration.side D) :=
  fun s => (halfSet_nonempty D s).imp fun _ h => h.2

/-- The covering as an official space with walls: the walls are the components over the sets, and
the sides of a wall are told apart by its side function. -/
def ofFamily (F : TwoSidedFamily ι X E) (hF : ∀ u v, (sepWalls F u v).Finite) :
    Published.GroupTheory.WallSpace E :=
  Published.Links.SeparatingWalls.ofSide F.configuration.side surjective_side hF

variable {hF : ∀ u v, (sepWalls F u v).Finite}

variable (hF) in
/-- The sides of a wall in the official sense, for the two values of its side function. -/
def sideOf (D : F.Wall) : Bool ≃ Quotient ((ofFamily F hF).sides D) :=
  (Setoid.quotientKerEquivOfSurjective _ (surjective_side D)).symm

/-- The official half-spaces are told apart by the side function. -/
theorem mem_halfSpace_iff {D : F.Wall} {s : Bool} {y : E} :
    y ∈ (ofFamily F hF).halfSpace D (sideOf hF D s) ↔ F.configuration.side D y = s :=
  (Setoid.quotientKerEquivOfSurjective _ (surjective_side D)).eq_symm_apply

/-- **The halves of the walls are the official half-spaces** without the points of the wall. -/
theorem halfSet_eq_halfSpace (D : F.Wall) (s : Bool) :
    halfSet D s = (ofFamily F hF).halfSpace D (sideOf hF D s) \ D.1.2 :=
  ext fun _ => and_comm.trans (and_congr_left' mem_halfSpace_iff.symm)

/-- **The walls between two points are the official separating walls.** -/
theorem sepWalls_eq_separating (u v : E) : sepWalls F u v = (ofFamily F hF).separating u v :=
  rfl

/-- **The walls between two walls** over one set, seen from a point of each, are the other official
walls that separate these points. -/
theorem between_eq_separating [Subsingleton ι] (D V : F.Wall) (y v : E) :
    between D V y v = (ofFamily F hF).separating y v \ {D, V} := by
  ext W
  change W ≠ D ∧ W ≠ V ∧ _ ↔ _ ∧ ¬ (W = D ∨ W = V)
  rw [not_or, ← and_assoc, and_comm]
  rfl

end Published2.Links.WallSpace
