/-
The orbifold of all changes of a cube is a cylinder off the changes in one ball.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# Cylinders in the orbifold of all changes

After three changes in one ball a link is the same as before.  Off these changes the orbifold is the
cylinder over its slice.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.isIdentification_part`
* `FurtherProofs.SingularCube.SaddleCube.Realization.mem_stillRegion_or`
-/

open Metric Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {N m : ℕ} {X : SaddleCube N} {v w : Fin N → Fin (m + 1)}

/-- Where and when the balls show the pictures `v` or `w` of one link, the orbifold is the cylinder
over the slice of this link. -/
theorem SaddleCube.Realization.isIdentification_part (R : X.Realization m)
    (h : pictures w = pictures v) :
    (R.slice (pictures v)).bundle.cylinder.toMetricBundle.IsIdentification R.bundle.toMetricBundle
      ((R.equations.surface X.isSaddleCube m).part
        ((Homeomorph.refl ℝ).prodCongr (R.homeo (pictures v)))
        ((isOpen_stillRegion X.isSaddleCube v).union (isOpen_stillRegion X.isSaddleCube w))) := by
  have h1 : ∀ u, pictures w = u →
      (R.slice u).bundle.cylinder.toMetricBundle.IsIdentification R.bundle.toMetricBundle
        ((R.equations.surface X.isSaddleCube m).part
          ((Homeomorph.refl ℝ).prodCongr (R.homeo u)) (isOpen_stillRegion X.isSaddleCube w)) := by
    rintro _ rfl
    exact R.isStill w
  exact .of_forall_exists fun p hp => hp.2.elim
    (fun h3 => ⟨_, R.isStill v, ⟨trivial, h3⟩, .rfl⟩) fun h3 => ⟨_, h1 _ h, ⟨trivial, h3⟩, .rfl⟩

/-- Between two links which differ only in the ball `k` the other balls do not change. -/
theorem SaddleCube.Realization.mem_stillRegion_or (R : X.Realization m) {k : Fin N}
    (h : ∀ i ≠ k, v i = w i) {a b : Fin m} (ha : v k = a.succ) (hb : w k = b.castSucc)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p.1 ∈ Icc (R.graph v p.2) (R.graph w p.2)) :
    p ∈ stillRegion X.ball v ∪ stillRegion X.ball w ∨
      p.1 ∈ Icc (eventTime k a) (eventTime k b + 1) ∧ p.2 ∈ X.ball k '' closedBall 0 1 := by
  have h1 {u : Fin N → Fin (m + 1)} {i : Fin N} (hi : p.2 ∈ X.ball i '' closedBall 0 1) :
      R.graph u p.2 ∈ restTimes i (u i) := by
    refine mem_restTimes ?_
    rw [(R.eventually_graph_eq_innerLevel u i).self_of_nhdsSet _ hi, sub_self, abs_zero]
    norm_num
  have h2 {i : Fin N} (hi : p.2 ∈ X.ball i '' closedBall 0 1) (hik : i ≠ k) :
      p.1 ∈ restTimes i (v i) := fun j => ⟨fun hj => ((h1 hi j).1 hj).trans_le hp.1, fun hj =>
        hp.2.trans_lt ((h1 hi j).2 (hj.trans_eq (h i hik)))⟩
  have h3 {i j : Fin m} (hij : i ≤ j) : eventTime k j ≤ eventTime k i := by
    obtain rfl | hij := hij.eq_or_lt
    · exact le_rfl
    · linarith [eventTime_add_period_le (i := k) hij, twenty_le_period m k]
  by_cases hk : p.2 ∈ X.ball k '' closedBall 0 1
  · rcases lt_or_ge p.1 (eventTime k a) with h4 | h4
    · refine .inl (.inl fun i hi => ?_)
      obtain rfl | hik := eq_or_ne i k
      · exact fun j => ⟨fun hj => ((h1 hi j).1 hj).trans_le hp.1,
          fun hj => h4.trans_le (h3 (Fin.succ_le_succ_iff.1 (hj.trans_eq ha)))⟩
      · exact h2 hi hik
    · rcases lt_or_ge (eventTime k b + 1) p.1 with h5 | h5
      · refine .inl (.inr fun i hi => ?_)
        obtain rfl | hik := eq_or_ne i k
        · exact fun j => ⟨fun hj => (add_le_add_left (h3 (Fin.castSucc_le_castSucc_iff.1
            (hb.ge.trans hj))) 1).trans_lt h5, fun hj => hp.2.trans_lt ((h1 hi j).2 hj)⟩
        · exact h i hik ▸ h2 hi hik
      · exact .inr ⟨⟨h4, h5⟩, hk⟩
  · exact .inl (.inl fun i hi => h2 hi fun hik => hk (hik ▸ hi))

end FurtherProofs.SingularCube
