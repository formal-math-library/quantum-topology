/-
The lifts of the trivial bundle off a line: there are two.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlitCover

/-!
# Lifts off a line

Two lifts of one bundle to `SU(2)` differ by a sign class.  Over a simply connected set there is
only the trivial class, and off a line in space there are two, by the sign around the line.  So each
lift of the trivial bundle off the line is isomorphic either to the lift in one piece or to the lift
with monodromy `-1`.

## Main results

* `GaugeAnalysis.Marking.isCompatible_twistedLift_iff`: the two classes of lifts off the line.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.Marking

/-- The two slit spaces fill the complement of the line. -/
theorem slit_union_offLine : FlatModel.slit 1 ∪ FlatModel.slit (-1) = offLine := by
  refine Subset.antisymm (union_subset (fun _ => slit_subset) fun _ => slit_subset) fun x hx => ?_
  by_cases h : x 2 = 0
  · rcases lt_trichotomy (x 1) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr (by linarith))
    · exact absurd (Or.inr ⟨h1, h⟩) hx.2
    · exact Or.inl (Or.inr (by linarith))
  · exact Or.inl (Or.inl h)

/-- Space less the line is open. -/
theorem isOpen_offLine : IsOpen offLine :=
  slit_union_offLine ▸ (FlatModel.isOpen_slit 1).union (FlatModel.isOpen_slit (-1))

/-- Space less a half plane is star-shaped. -/
theorem starConvex_slit_space {σ : ℝ} (hσ : σ ≠ 0) :
    StarConvex ℝ (pt 0 σ 0) (FlatModel.slit σ) := by
  intro x hx a b ha hb hab
  have h1 : (a • pt 0 σ 0 + b • x) 1 = a * σ + b * x 1 := by simp
  have h2 : (a • pt 0 σ 0 + b • x) 2 = b * x 2 := by simp
  rcases hb.eq_or_lt with rfl | hb'
  · exact Or.inr (by rw [h1]; nlinarith [mul_self_pos.2 hσ])
  · refine hx.imp (fun h => by rw [h2]; exact mul_ne_zero hb'.ne' h) fun h => ?_
    rw [h1]
    nlinarith [mul_nonneg ha (mul_self_nonneg σ), mul_pos hb' h]

/-- The complements of two half planes on the line are simply connected, and they meet in two half
spaces. -/
def lineCover : SlitCover offLine where
  slit a := FlatModel.slit (cond a 1 (-1))
  part a := {x | 0 < cond a 1 (-1) * x 2}
  isOpen_slit a := FlatModel.isOpen_slit _
  simplyConnected_slit a := by
    have h : (cond a 1 (-1) : ℝ) ≠ 0 := by cases a <;> simp
    have := (starConvex_slit_space h).contractibleSpace
      ⟨pt 0 (cond a 1 (-1)) 0, Or.inr (mul_self_pos.2 h)⟩
    infer_instance
  locallyPathConnected_slit a := (FlatModel.isOpen_slit _).locallyPathConnectedSpace
  union_slit := slit_union_offLine
  inter_slit := by
    ext x
    refine ⟨fun h => (height_ne_zero h.1 h.2).lt_or_gt.symm.imp (fun h => ?_) fun h => ?_, ?_⟩
    · simpa using h
    · simpa using h
    · rintro (h | h) <;> exact ⟨Or.inl (by rintro e; simp [e] at h), Or.inl (by rintro e; simp [e] at h)⟩
  isPreconnected_part a := ((convex_Ioi (0 : ℝ)).linear_preimage
    ((cond a 1 (-1) : ℝ) • (EuclideanSpace.proj 2 : Coord 3 →L[ℝ] ℝ)).toLinearMap).isPreconnected

/-- The lift with monodromy `-1` and the lift in one piece are not isomorphic. -/
theorem not_isCompatible_twistedLift_flatLift :
    ¬ twistedLift.IsCompatible (flatLift isOpen_offLine) offLine fun _ _ => 1 := fun h => by
  obtain ⟨u, hu⟩ := isCompatible_one_iff.1 h
  let f : Bool → Coord 3 → ℝ := fun a x => (u (piece (cond a 1 (-1))) ((), offLine) x x).re
  have hmem : ∀ a, piece (cond a 1 (-1)) ∈ twistedLift.pieces := by
    rintro (_ | _)
    exacts [Or.inr rfl, Or.inl rfl]
  have hval : ∀ a, ∀ x ∈ lineCover.slit a,
      u (piece (cond a 1 (-1))) ((), offLine) x x = f a x ∧ (f a x = 1 ∨ f a x = -1) :=
    fun a x hx => by
      rcases CircleModel.eq_or_neg_of_lifts (hu.liftsRotation _ (hmem a) ((), offLine) rfl x hx x
        (slit_subset hx) rfl (slit_subset hx)) liftsRotation_one with e | e <;>
        simp [f, e]
  have hconst : ∀ a, ∀ x ∈ lineCover.slit a, ∀ y ∈ lineCover.slit a, f a x = f a y :=
    fun a x hx y hy => by
      have := lineCover.simplyConnected_slit a
      have hc : IsPreconnected (lineCover.slit a) :=
        isPreconnected_iff_preconnectedSpace.2 inferInstance
      exact sign_eq_of_isPreconnected hc
        (Quaternion.continuous_re.comp_continuousOn ((hu.continuousOn _ (hmem a) ((), offLine) rfl
          univ id ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id,
            fun _ _ => rfl⟩).mono fun z hz => ⟨⟨mem_univ z, hz⟩, slit_subset hz, slit_subset hz⟩))
        (fun z hz => (hval a z hz).2) hx hy
  have glue : ∀ b : ℝ, b ≠ 0 → ∀ s : ℝ, heightSign (pt 0 0 b) = s →
      f false (pt 0 0 b) * s = f true (pt 0 0 b) := fun b hb s hs => by
    have hm : ∀ a, pt 0 0 b ∈ lineCover.slit a := fun a => Or.inl hb
    have h1 := hu.comp_lift _ (hmem true) _ (hmem false) ((), offLine) rfl ((), offLine) rfl _
      (hm true) _ (hm false) _ (slit_subset (hm true)) _ (slit_subset (hm true)) rfl rfl rfl
      (slit_subset (hm true))
    rw [(hval false _ (hm false)).1, (hval true _ (hm true)).1] at h1
    have h2 : twistedLift.lift (piece 1) (piece (-1)) (pt 0 0 b) (pt 0 0 b) = s :=
      (if_neg slit_ne).trans hs
    have h3 := congrArg (fun q : ℍ[ℝ] => q.re) ((congrArg _ h2).symm.trans h1)
    simpa [flatLift] using h3
  have hp : heightSign (pt 0 0 1) = ((1 : ℝ) : ℍ[ℝ]) := by simp [heightSign]
  have hn : heightSign (pt 0 0 (-1)) = ((-1 : ℝ) : ℍ[ℝ]) := by simp [heightSign]
  have g1 := glue 1 one_ne_zero 1 hp
  have g2 := glue (-1) (by norm_num) (-1) hn
  have hm : ∀ a, ∀ b : ℝ, b ≠ 0 → pt 0 0 b ∈ lineCover.slit a := fun a b hb => Or.inl hb
  have e := fun a => hconst a _ (hm a 1 one_ne_zero) _ (hm a (-1) (by norm_num))
  rw [e, e] at g1
  rcases (hval true _ (hm true (-1) (by norm_num))).2 with h | h <;> rw [h] at g1 g2 <;> linarith

/-- **Two lifts off a line.**  A lift of the trivial bundle off the line is isomorphic to the lift
with monodromy `-1` exactly if it is not isomorphic to the lift in one piece. -/
theorem isCompatible_twistedLift_iff (L : SpinLift trivialBundle offLine) :
    (L.IsCompatible twistedLift offLine fun _ _ => 1) ↔
      ¬ L.IsCompatible (flatLift isOpen_offLine) offLine fun _ _ => 1 := by
  refine ⟨fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨u, hu⟩ := isCompatible_one_iff.1 h
    obtain ⟨v, hv⟩ := isCompatible_one_iff.1 h'
    obtain ⟨w, hw, -⟩ := hu.symm.exists_comp hv subset_rfl
    exact not_isCompatible_twistedLift_flatLift (isCompatible_one_iff.2 ⟨w, hw⟩)
  · rcases lineCover.isCompatible_or L twistedLift (flatLift isOpen_offLine) with h' | h' | h'
    · exact h'
    · exact absurd h' not_isCompatible_twistedLift_flatLift
    · exact absurd h' h

end GaugeAnalysis.Marking

end
