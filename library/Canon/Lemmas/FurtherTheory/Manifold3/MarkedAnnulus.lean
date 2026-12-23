/-
The thickened annulus with a disc on one side.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.CollaredProduct
import Canon.Lemmas.FurtherTheory.Manifold3.SideDisc

/-!
# The thickened annulus with a disc on one side

The two ends of the thickened annulus and a disc on one of its sides are an incompressible pair.  No
fibred submanifold reaches the side with the disc, and the rest can be moved into a collar of the
other side.

## Main results

* `FurtherTheory.isCharacteristicSubmanifold_shellDisc`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

/-- A disc on one side of the thickened annulus. -/
def shellDisc : Set ((Circle × I) × I) :=
  {p | p.1.2 = 0 ∧ (p.1.1 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4}

/-- It is a copy of the disc on the side of the thickened one-holed torus. -/
theorem nonempty_homeomorph_shellDisc : Nonempty (↥shellDisc ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sideDisc
  let f : ↥shellDisc ≃ₜ ↥sideDisc :=
    { toFun := fun p => ⟨(⟨(Circle.ofNormOne Complex.I (by simp), p.1.1.1), Or.inl le_rfl⟩, p.1.2),
        rfl, p.2.2⟩
      invFun := fun p => ⟨((p.1.1.1.2, 0), p.1.2), rfl, p.2.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Prod.ext rfl p.2.1.symm) rfl)
      right_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
        (Circle.ext p.2.1.symm) rfl)) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨f.trans e⟩

theorem disjoint_ends_shellDisc : Disjoint (ends (Circle × I)) shellDisc := by
  refine disjoint_left.2 fun p hp hpD => ?_
  have h := abs_le.1 hpD.2.2
  rcases hp with hp | hp <;> rw [hp] at h <;> norm_num at h

/-- **The two ends and the disc** satisfy all the conditions on an incompressible pair. -/
theorem shellDisc_pair : IsIncompressiblePair (ends (Circle × I) ∪ shellDisc) := by
  obtain ⟨e⟩ := nonempty_homeomorph_shellDisc
  have hb : shellDisc ⊆ boundary 3 ((Circle × I) × I) := fun p hp => by
    have h := isTopologicalManifold_circle_prod_unitInterval.boundary_prod_unitInterval
    change boundary 3 ((Circle × I) × I) = _ at h
    rw [h, boundary_circle_prod_unitInterval]
    exact Or.inl (Or.inl hp.1)
  obtain ⟨h1, h2, h3, h4⟩ :=
    ends_union_disc isTopologicalManifold_circle_prod_unitInterval hb disjoint_ends_shellDisc e
  exact ⟨isTopologicalManifold_thickAnnulus, inferInstance, nonempty_orientation_thickAnnulus,
    isIrreducible_thickAnnulus, h1, h2, h3, h4⟩

/-- **The collar of the other side is characteristic.** -/
theorem isCharacteristicSubmanifold_shellDisc :
    IsCharacteristicSubmanifold (ends (Circle × I) ∪ shellDisc) {p | 1 / 2 ≤ (p.1.2 : ℝ)} := by
  obtain ⟨e⟩ := nonempty_homeomorph_shellDisc
  have h := (isCharacteristicSubmanifold_beside shellDisc_pair
    isTopologicalManifold_circle_prod_unitInterval (κ := id) continuous_id Function.injective_id
    (by simpa using isOpen_ne_fun continuous_snd continuous_const)
    (fun d ζ hd _ hz => ⟨fun z => (d z).1, by fun_prop, fun z => congrArg Prod.fst (hz z)⟩)
    disjoint_ends_shellDisc (fun p hp => ⟨p.1.1, Prod.ext rfl hp.1.symm⟩) e).1
  refine (congrArg (IsCharacteristicSubmanifold _) ?_).mp h
  ext p
  simp

/-- It is a collar of an annulus in the rest of the boundary. -/
theorem exists_collar_shellDisc : ∃ g : (Fin 1 × (Circle × I)) × I → (Circle × I) × I,
    IsEmbedding g ∧ range g = {p | 1 / 2 ≤ (p.1.2 : ℝ)} ∧
    (∀ q s, g (q, s) ∈ frontier {p : (Circle × I) × I | 1 / 2 ≤ (p.1.2 : ℝ)} ↔ s = 0) ∧
    ∀ q s, g (q, s) ∈ ends (Circle × I) ∪ shellDisc ↔ q.2.2 = 0 ∨ q.2.2 = 1 := by
  have hmem : ∀ s : I, (1 + (s : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let g : (Fin 1 × (Circle × I)) × I → (Circle × I) × I := fun x =>
    ((x.1.2.1, ⟨_, hmem x.2⟩), x.1.2.2)
  have hfr : frontier {p : (Circle × I) × I | 1 / 2 ≤ (p.1.2 : ℝ)} = {p | (p.1.2 : ℝ) = 1 / 2} := by
    have h := frontier_collar (κ := (id : Circle × I → Circle × I)) continuous_id
      Function.injective_id (by simpa using isOpen_ne_fun continuous_snd continuous_const)
    have e : {p : (Circle × I) × I | 1 / 2 ≤ (p.1.2 : ℝ)} =
        (id '' {q : Circle × I | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ := by
      ext p
      simp
    rw [e, frontier_prod_univ_eq, h]
    ext p
    simp
  refine ⟨g, (Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_).isEmbedding,
    Subset.antisymm ?_ fun p hp => ?_, fun q s => ?_, fun q s => ?_⟩
  · have h1 : (1 + (x.2 : ℝ)) / 2 = (1 + (y.2 : ℝ)) / 2 :=
      congrArg (fun p : (Circle × I) × I => (p.1.2 : ℝ)) h
    have h2 : x.1.2.2 = y.1.2.2 := congrArg (fun p : (Circle × I) × I => p.2) h
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext
      (congrArg (fun p : (Circle × I) × I => p.1.1) h) h2)) (Subtype.ext (by linarith))
  · rintro _ ⟨x, rfl⟩
    show 1 / 2 ≤ (1 + (x.2 : ℝ)) / 2
    linarith [x.2.2.1]
  · have hp : 1 / 2 ≤ (p.1.2 : ℝ) := hp
    refine ⟨((0, (p.1.1, p.2)), ⟨2 * p.1.2 - 1, by linarith, by linarith [p.1.2.2.2]⟩),
      Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl⟩
    show (1 + (2 * (p.1.2 : ℝ) - 1)) / 2 = p.1.2
    ring
  · rw [hfr]
    show (1 + (s : ℝ)) / 2 = 1 / 2 ↔ s = 0
    exact ⟨fun h => Subtype.ext (by rw [Icc.coe_zero]; linarith), fun h => by rw [h]; simp⟩
  · refine or_iff_left fun h => ?_
    have h1 : (1 + (s : ℝ)) / 2 = 0 := congrArg Subtype.val h.1
    linarith [s.2.1]

end FurtherTheory
