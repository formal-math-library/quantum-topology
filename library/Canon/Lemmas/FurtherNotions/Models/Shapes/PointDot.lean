/-
The dot at a place of the cables, and dotted annuli along different components.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.BornCommute
import Canon.Lemmas.FurtherNotions.Models.Shapes.DotsThrough

/-!
# The dot at a place

Cables with a strand at a place along a component have one operator of the dot there.  With it
the dotted annuli along two components commute, although the cables between them differ.

## Main definitions and results

* `Lasagna.Theory.pointDot`: the dot at a place, whatever the cable.
* `Lasagna.Theory.strandDot_bareMap_comm`: dotted annuli along different components commute.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {R : Type} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {p : ℤ × ℤ}

open scoped Classical in
/-- **The dot at a place** `z` along the `i`-th component: the same for the cables that have a
strand there. -/
def Theory.pointDot (A : Theory.{0} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (i : Fin m) (z : ℂ) (x : A.space roundUnknot p) :
    Module.End R (⨁ d, A.space (cable T k) d) :=
  ∑ a : Strand k, if a.1 = i ∧ a.point = z then A.strandDot T a x else 0

/-- The dot at the place of a strand. -/
theorem Theory.pointDot_point (A : Theory.{0} R N) (a : Strand k) (x : A.space roundUnknot p) :
    A.pointDot T k a.1 a.point x = A.strandDot T a x := by
  rw [Theory.pointDot, Finset.sum_eq_single a (fun b _ hb => if_neg fun h =>
    hb (Strand.point_injective h.1 h.2)) (fun h => absurd (Finset.mem_univ a) h),
    if_pos ⟨rfl, rfl⟩]

/-- The new place of one component does not depend on the pairs along another. -/
theorem point_newPos_addPair {i j : Fin m} (h : i ≠ j) :
    (Strand.newPos (addPair k j) i).point = (Strand.newPos k i).point := by
  rw [(Strand.point_new _ i).1, (Strand.point_new k i).1]
  simp [addPair, Pi.single_eq_of_ne h]

/-- **Dotted annuli along different components commute**, as maps of all the cables. -/
theorem Theory.strandDot_bareMap_comm (A : Theory.{0} R N) (T : Knot.Tube L) (hp : Even p.1)
    (x : A.space roundUnknot p) {i j : Fin m} (hij : i ≠ j) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (v : ⨁ d, A.space (cable T k) d) :
    (⟨_, A.strandDot T (Strand.newPos (addPair k j) i) x (A.bareMap T (addPair k j) i
        (A.strandDot T (Strand.newPos k j) x (A.bareMap T k j v)))⟩ :
          Σ l, ⨁ d, A.space (cable T l) d) =
      ⟨_, A.strandDot T (Strand.newPos (addPair k i) j) x (A.bareMap T (addPair k i) j
        (A.strandDot T (Strand.newPos k i) x (A.bareMap T k i v)))⟩ := by
  have hthrough : ∀ (i j : Fin m) k v,
      A.bareMap T (addPair k j) i (A.strandDot T (Strand.newPos k j) x (A.bareMap T k j v)) =
        A.strandDot T (Strand.old i (Strand.newPos k j)) x
          (A.bareMap T (addPair k j) i (A.bareMap T k j v)) := fun i j k v =>
    LinearMap.congr_fun (A.bareMap_comp_strandDot i (Strand.newPos k j) hp x) _
  rw [hthrough, hthrough]
  let Φ : (Σ l, ⨁ d, A.space (cable T l) d) → Σ l, ⨁ d, A.space (cable T l) d := fun q =>
    ⟨q.1, A.pointDot T q.1 i (Strand.newPos k i).point x
      (A.pointDot T q.1 j (Strand.newPos k j).point x q.2)⟩
  have key := congrArg Φ (A.bareMap_bareMap_of_ne T k hij v)
  have e₁ : A.pointDot T (addPair (addPair k j) i) i (Strand.newPos k i).point x =
      A.strandDot T (Strand.newPos (addPair k j) i) x := by
    rw [← point_newPos_addPair hij, ← A.pointDot_point]
    rfl
  have e₂ : A.pointDot T (addPair (addPair k j) i) j (Strand.newPos k j).point x =
      A.strandDot T (Strand.old i (Strand.newPos k j)) x := by
    rw [← A.pointDot_point, Strand.point_old]
    rfl
  have e₃ : A.pointDot T (addPair (addPair k i) j) i (Strand.newPos k i).point x =
      A.strandDot T (Strand.old j (Strand.newPos k i)) x := by
    rw [← A.pointDot_point, Strand.point_old]
    rfl
  have e₄ : A.pointDot T (addPair (addPair k i) j) j (Strand.newPos k j).point x =
      A.strandDot T (Strand.newPos (addPair k i) j) x := by
    rw [← point_newPos_addPair hij.symm, ← A.pointDot_point]
    rfl
  simp only [Φ, e₁, e₂, e₃, e₄] at key
  rw [key]
  exact congrArg (Sigma.mk _) (LinearMap.congr_fun (A.strandDot_comm _ _ hp x) _)

end Lasagna

end
