import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.Diagram.Raw.Flows
import Mathlib.Tactic.LinearCombination

/-!
# The code of a map with its vertices blown up

From a map on the sphere with rotation `σ` and edge involution `α` on a set `D` of darts one
gets a map all of whose vertices have degree four: every vertex is blown up to a circle, on which
every dart has a vertex of its own, and every edge is doubled. Around the vertex of the dart `d`
stand, counterclockwise, the two copies of `d`, the way to the next dart and the way to the dart
before. The new map has genus zero when the old one has, so it is the code of a link diagram.

## Main results

* `FurtherNotions.blownEdge`: the pairing of the ends.
* `FurtherNotions.exists_blown_potential`: the integer flows of the new map have face potentials.
* `FurtherNotions.exists_blown_code`: the code.
-/

open CombinatorialMapB Diagram

namespace FurtherNotions

variable {D : Type*} {σ α : Equiv.Perm D}

variable (σ α) in
/-- The other end of the arc that starts at an end of a blown up map: the ends `0` and `1` of the
vertex of `d` lead to the ends `1` and `0` of the vertex of `α d`, and the end `2` leads to the
end `3` of the vertex of the next dart. -/
def blownEdge (x : D × ZMod 4) : D × ZMod 4 :=
  if x.2 = 0 then (α x.1, 1) else if x.2 = 1 then (α x.1, 0) else
    if x.2 = 2 then (σ x.1, 3) else (σ.symm x.1, 2)

/-- The end `0`. -/
theorem blownEdge_zero (d : D) : blownEdge σ α (d, 0) = (α d, 1) := rfl

/-- The end `1`. -/
theorem blownEdge_one (d : D) : blownEdge σ α (d, 1) = (α d, 0) := rfl

/-- The end `2`. -/
theorem blownEdge_two (d : D) : blownEdge σ α (d, 2) = (σ d, 3) := rfl

/-- The end `3`. -/
theorem blownEdge_three (d : D) : blownEdge σ α (d, 3) = (σ.symm d, 2) := rfl

/-- A statement about the four ends. -/
theorem forall_end {p : D × ZMod 4 → Prop} (h : ∀ d, p (d, 0) ∧ p (d, 1) ∧ p (d, 2) ∧ p (d, 3))
    (x : D × ZMod 4) : p x := by
  obtain ⟨d, i⟩ := x
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨h0, h1, h2, h3⟩ := h d
  rcases hi i with rfl | rfl | rfl | rfl <;> assumption

/-- The arcs are run through in both directions. -/
theorem blownEdge_blownEdge (hα : ∀ d, α (α d) = d) (x : D × ZMod 4) :
    blownEdge σ α (blownEdge σ α x) = x := by
  refine forall_end (p := fun x => blownEdge σ α (blownEdge σ α x) = x) (fun d => ?_) x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blownEdge_zero, blownEdge_one, hα]
  · rw [blownEdge_one, blownEdge_zero, hα]
  · rw [blownEdge_two, blownEdge_three, Equiv.symm_apply_apply]
  · rw [blownEdge_three, blownEdge_two, Equiv.apply_symm_apply]

/-- The two ends of an arc are different. -/
theorem blownEdge_ne (x : D × ZMod 4) : blownEdge σ α x ≠ x := by
  refine forall_end (p := fun x => blownEdge σ α x ≠ x) (fun d => ?_) x
  have h : (1 : ZMod 4) ≠ 0 ∧ (0 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 ∧ (2 : ZMod 4) ≠ 3 := by decide
  exact ⟨fun e => h.1 (congrArg Prod.snd e), fun e => h.2.1 (congrArg Prod.snd e),
    fun e => h.2.2.1 (congrArg Prod.snd e), fun e => h.2.2.2 (congrArg Prod.snd e)⟩

/-- The sum over the four ends. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- **The flows of a blown up map of genus zero have face potentials.** -/
theorem exists_blown_potential [Fintype D] [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d)
    (euler : numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
      numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)))
    (z : D × ZMod 4 → ℤ) (hz : ∀ x, z (blownEdge σ α x) = -z x)
    (hc : ∀ d, ∑ i : ZMod 4, z (d, i) = 0) :
    ∃ g : D × ZMod 4 → ℚ,
      (∀ x, g ((blownEdge σ α x).1, (blownEdge σ α x).2 + 1) = g x) ∧
        ∀ x, (z x : ℚ) = g x - g (blownEdge σ α x) := by
  have hsum : ∀ d, (z (d, 0) : ℚ) + z (d, 1) + z (d, 2) + z (d, 3) = 0 := fun d => by
    have := hc d
    rw [sum_ends] at this
    exact_mod_cast this
  have hz0 : ∀ d, (z (α d, 1) : ℚ) = -z (d, 0) := fun d => by
    exact_mod_cast hz (d, 0)
  have hz1 : ∀ d, (z (α d, 0) : ℚ) = -z (d, 1) := fun d => by
    exact_mod_cast hz (d, 1)
  have hz2 : ∀ d, (z (σ d, 3) : ℚ) = -z (d, 2) := fun d => by
    exact_mod_cast hz (d, 2)
  obtain ⟨G, hG, hGz⟩ := exists_face_potential (K := ℚ) σ α hα hα' euler
    (fun d => (z (d, 0) : ℚ) + z (d, 1)) (fun d => by rw [hz0, hz1]; ring) (fun u hu => by
      have h1 : ∑ d, u d * (z (d, 3) : ℚ) = -∑ d, u d * (z (d, 2) : ℚ) := by
        rw [← Equiv.sum_comp σ (fun d => u d * (z (d, 3) : ℚ)), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [hu, hz2]; ring
      have h2 : ∀ d, u d * ((z (d, 0) : ℚ) + z (d, 1)) = -(u d * z (d, 2)) - u d * z (d, 3) :=
        fun d => by linear_combination u d * hsum d
      rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1]
      ring)
  have hG' : ∀ d, G (σ d) = G (α d) := fun d => by
    have := hG (α d)
    rwa [hα] at this
  let g : D × ZMod 4 → ℚ := fun x =>
    if x.2 = 0 then G x.1 else if x.2 = 1 then G (α x.1) + z (x.1, 1) else
      if x.2 = 2 then G (α x.1) else G x.1 + z (x.1, 3)
  have g0 : ∀ d, g (d, 0) = G d := fun d => rfl
  have g1 : ∀ d, g (d, 1) = G (α d) + z (d, 1) := fun d => rfl
  have g2 : ∀ d, g (d, 2) = G (α d) := fun d => rfl
  have g3 : ∀ d, g (d, 3) = G d + z (d, 3) := fun d => rfl
  refine ⟨g, forall_end fun d => ⟨?_, ?_, ?_, ?_⟩, forall_end fun d => ⟨?_, ?_, ?_, ?_⟩⟩
  · change g (α d, 2) = g (d, 0)
    rw [g2, g0, hα]
  · change g (α d, 1) = g (d, 1)
    rw [g1, g1, hα, hz0]
    linear_combination -hGz d
  · change g (σ d, 0) = g (d, 2)
    rw [g0, g2, hG']
  · obtain ⟨e, rfl⟩ := σ.surjective d
    change g (σ.symm (σ e), 3) = g (σ e, 3)
    rw [Equiv.symm_apply_apply, g3, g3, hG', hz2]
    linear_combination hsum e - hGz e
  · rw [blownEdge_zero, g0, g1, hα, hz0]
    ring
  · rw [blownEdge_one, g1, g0]
    ring
  · rw [blownEdge_two, g2, g3, hG', hz2]
    ring
  · obtain ⟨e, rfl⟩ := σ.surjective d
    rw [blownEdge_three, Equiv.symm_apply_apply, g3, g2, hG']
    ring

/-- **The code of a blown up map of genus zero.** The darts of the map are numbered by the
crossings of a planar code, whose arcs are those of the blown up map. -/
theorem exists_blown_code [Finite D] (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (euler : numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
      numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D))) :
    ∃ (P : PD) (ε : D ≃ P.Crossing), ∀ (d : D) (i : ZMod 4),
      P.edge (ε d, i) = (ε (blownEdge σ α (d, i)).1, (blownEdge σ α (d, i)).2) := by
  classical
  have := Fintype.ofFinite D
  let ε : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let f : D × ZMod 4 ≃ Fin (Fintype.card D) × ZMod 4 := Equiv.prodCongr ε (Equiv.refl _)
  let edge : Fin (Fintype.card D) × ZMod 4 → Fin (Fintype.card D) × ZMod 4 := fun x =>
    f (blownEdge σ α (f.symm x))
  have h1 : ∀ x, edge (edge x) = x := fun x => by
    simp only [edge, Equiv.symm_apply_apply, blownEdge_blownEdge hα, Equiv.apply_symm_apply]
  have h2 : ∀ x, edge x ≠ x := fun x h => by
    refine blownEdge_ne (σ := σ) (α := α) (f.symm x) (f.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact h
  have hp : faceCount edge h1 = Fintype.card D + 2 * pieceCount edge :=
    faceCount_eq_of_flows edge h1 h2 fun z hz hc => by
      obtain ⟨g, hg, hg'⟩ := exists_blown_potential hα hα' euler (fun x => z (f x))
        (fun x => by
          have := hz (f x)
          simpa only [edge, Equiv.symm_apply_apply] using this)
        fun d => hc (ε d)
      refine ⟨fun x => g (f.symm x), fun x => ?_, fun x => ?_⟩
      · have e : f.symm ((edge x).1, (edge x).2 + 1) =
            ((blownEdge σ α (f.symm x)).1, (blownEdge σ α (f.symm x)).2 + 1) :=
          Prod.ext (ε.symm_apply_apply _) rfl
        simp only [e, hg]
      · have := hg' (f.symm x)
        rw [Equiv.apply_symm_apply] at this
        simpa only [edge, Equiv.symm_apply_apply] using this
  have : Fact (IsPlanarPairing edge) := ⟨⟨h1, hp⟩⟩
  refine ⟨{ numCrossings := Fintype.card D
            edge := edge
            edge_edge := h1
            edge_ne := h2
            isOver := PD.overOfOdd fun _ => true
            isOver_rot := PD.overOfOdd_rot _
            loops := 0 }, ε, fun d i => ?_⟩
  have e : f.symm (ε d, i) = (d, i) := f.symm_apply_apply (d, i)
  change f (blownEdge σ α (f.symm (ε d, i))) = _
  rw [e]
  rfl

end FurtherNotions
