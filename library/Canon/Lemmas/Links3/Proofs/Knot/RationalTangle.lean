import Canon.Lemmas.Links2.Proofs.TwoBridge.TypeLink
import Canon.Lemmas.Links3.Proofs.Braid.PlaneTwist
import Canon.Lemmas.Links3.Proofs.Knot.PlatClosure

/-!
# The rational tangle in space and its diagram

The rational tangle of a continued fraction is given by a diagram (`Diagram.rationalTangle`) and as
a subset of space (`Published3.rationalTangle`).  The two belong together: a knot that is drawn by
the denominator closure of the diagram is ambient isotopic to the denominator closure of the tangle
in space, which is closed by two half circles above the plane.

## Main results

* `Published3.Links.RationalTangle.ambientIsotopic_carrier`
-/

open Canon Canon.PlatModel Complex
open Knot (AmbientIsotopic)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.RationalTangle

open PlatClosure PlaneTwist

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The half circles above the plane that join NW to SW and NE to SE. -/
def outerArcs : Set E := {x | 0 ≤ x 2 ∧ x 0 ^ 2 = 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1}

/-- A half twist about a point that is turned by a right angle about the origin. -/
theorem smoothHalfTwist_I_mul (ρ : TwistProfile) (c : ℂ) (k : ℤ) (z : ℂ) :
    smoothHalfTwist ρ (I * c) k (I * z) = I * smoothHalfTwist ρ c k z := by
  show I * c + cexp ((k * Real.pi * ρ ‖I * z - I * c‖ : ℝ) * I) * (I * z - I * c) =
    I * (c + cexp ((k * Real.pi * ρ ‖z - c‖ : ℝ) * I) * (z - c))
  rw [← mul_sub, norm_mul, norm_I, one_mul]
  ring

/-- The product of half twists of a continued fraction, turned by a right angle. -/
theorem rationalTwist_I_mul (ρ : TwistProfile) (c c' : ℂ) (l : List ℤ) (z : ℂ) :
    rationalTwist ρ (I * c) (I * c') l (I * z) = I * rationalTwist ρ c c' l z := by
  induction l using rationalTwist.induct generalizing z with
  | case1 => rfl
  | case2 a => exact smoothHalfTwist_I_mul ρ c (-a) z
  | case3 a b l ih =>
    show smoothHalfTwist ρ _ (-a) (smoothHalfTwist ρ _ b (rationalTwist ρ _ _ l _)) = _
    rw [ih, smoothHalfTwist_I_mul, smoothHalfTwist_I_mul]
    rfl

theorem wordBase_eq : ∀ (h : Bool) (l : List ℤ), wordBase h l = (h == decide (Even l.length))
  | h, [] => by cases h <;> rfl
  | h, a :: l => by
    rw [wordBase, wordBase_eq]
    by_cases he : Even l.length <;> cases h <;> simp_all [Nat.even_add_one]

/-- The points of the tangle in space, turned by a right angle. -/
theorem mem_rationalTangle_iff (l : List ℤ) (m : (ℝ × ℝ) × ℝ) :
    levels ((-m.1.2, m.1.1), m.2) ∈ Published3.rationalTangle profile l ↔
      m.2 ≤ 0 ∧ (twistWord true l).symm m.1 ∈ cup m.2 := by
  obtain ⟨⟨p, h⟩, rfl⟩ : ∃ q : (ℝ × ℝ) × ℝ, (twistWord true l q.1, q.2) = m :=
    ⟨((twistWord true l).symm m.1, m.2), by simp⟩
  have key : (⟨-(twistWord true l p).2, (twistWord true l p).1⟩ : ℂ) =
      rationalTwist profile 1 I l (I * equivRealProd.symm (baseTurn (wordBase true l) p)) := by
    have h1 := rationalTwist_I_mul profile (-I) 1 l
      (equivRealProd.symm (baseTurn (wordBase true l) p))
    rw [mul_neg, I_mul_I, neg_neg, mul_one] at h1
    have h2 : equivRealProd.symm (twistWord true l p) =
      rationalTwist profile (-I) 1 l (equivRealProd.symm (baseTurn (wordBase true l) p)) :=
        twistWord_eq true l p
    rw [h1, ← h2]
    simp [Complex.ext_iff]
  set w := I * equivRealProd.symm (baseTurn (wordBase true l) p) with hw
  trans (w, h) ∈ trivialArcs (Even l.length)
  · constructor
    · rintro ⟨q, hq, e⟩
      have h₁ : rationalTwist profile 1 I l w = rationalTwist profile 1 I l q.1 :=
        key.symm.trans (Complex.ext (congrArg (fun x : E => x 0) e)
          (congrArg (fun x : E => x 1) e))
      have h₂ : h = q.2 := congrArg (fun x : E => x 2) e
      rwa [(rationalTwist profile 1 I l).injective h₁, h₂]
    · intro hq
      exact ⟨_, hq, by rw [← key]; rfl⟩
  · rw [Diffeomorph.symm_apply_apply, hw, wordBase_eq]
    have hp : -p.2 = 1 ∨ p.2 = 1 ↔ p.2 = 1 ∨ p.2 = -1 := by rw [neg_eq_iff_eq_neg, or_comm]
    by_cases he : Even l.length <;> simp [he, baseTurn, trivialArcs, cup, hp, and_comm]

/-- The plat of the proofs for a continued fraction is the denominator closure of the rational
tangle in space. -/
theorem ambientIsotopic_platSet_twistWord (l : List ℤ) :
    AmbientIsotopic (platSet (twistWord true l))
      (Published3.rationalTangle profile l ∪ outerArcs) := by
  refine (ambientIsotopic_roundPlat _).trans (ambientIsotopic_of_maps
    (fun t m => ((Real.cos (Real.pi / 2 * t) * m.1.1 - Real.sin (Real.pi / 2 * t) * m.1.2,
      Real.sin (Real.pi / 2 * t) * m.1.1 + Real.cos (Real.pi / 2 * t) * m.1.2), m.2))
    (fun t m => ((Real.cos (Real.pi / 2 * t) * m.1.1 + Real.sin (Real.pi / 2 * t) * m.1.2,
      -Real.sin (Real.pi / 2 * t) * m.1.1 + Real.cos (Real.pi / 2 * t) * m.1.2), m.2))
    (by fun_prop) (by fun_prop) ?_ ?_ (by simp) fun m => ?_)
  · intro t m
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · linear_combination m.1.1 * this
    · linear_combination m.1.2 * this
  · intro t m
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · linear_combination m.1.1 * this
    · linear_combination m.1.2 * this
  · have h := mem_rationalTangle_iff l m
    simp only [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_sub, one_mul,
      add_zero, Set.mem_union, h, mem_roundPlat]
    rw [or_comm]
    refine or_congr ?_ Iff.rfl
    show 0 ≤ m.2 ∧ (-m.1.2) ^ 2 = 1 ∧ m.1.1 ^ 2 + m.2 ^ 2 = 1 ↔ _
    rw [neg_sq, and_comm (a := m.1.2 ^ 2 = 1)]
    rfl

/-- **The rational tangle in space and its diagram.**  A knot that is drawn by the denominator
closure of the diagram, in which there is a crossing, is ambient isotopic to the denominator closure
of the tangle in space. -/
theorem ambientIsotopic_carrier {l : List ℤ} (hl : ∃ a ∈ l, a ≠ 0) {K : Knot.Link (𝓡 3) E 1}
    {o : (Diagram.denominator (Diagram.rationalTangle l)).Orientation}
    (h : (Diagram.denominator (Diagram.rationalTangle l)).IsDiagramOf o K) :
    AmbientIsotopic K.carrier (Published3.rationalTangle profile l ∪ outerArcs) := by
  have hr := Published2.Links.TwoBridge.exists_isDiagramOf_denominator_iff.1 ⟨o, h⟩
  have hc : 0 < (UnorientedVirtualTangleDiagram.rationalTangleAux true l).numCrossings := by
    rw [UnorientedVirtualTangleDiagram.numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    obtain ⟨a, ha, h0⟩ := hl
    exact fun hs => h0 (Int.natAbs_eq_zero.1
      (List.sum_eq_zero_iff.1 hs _ (List.mem_map_of_mem ha)))
  obtain ⟨K', ⟨e, ψ, g, hψ⟩, himg⟩ :=
    exists_knot_image_platSet_twistWord (K := K.toPeriodOneKnot) hr hc
  refine .trans ⟨fun t => ⟨⟨ψ.toFun t, ψ.invFun t, ψ.left_inv t, ψ.right_inv t⟩,
    ψ.smooth.continuous.comp (Continuous.prodMk_right (t : ℝ)),
      ψ.smooth_inv.continuous.comp (Continuous.prodMk_right (t : ℝ))⟩,
        ψ.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd), Homeomorph.ext ψ.map_zero, ?_⟩ (ambientIsotopic_platSet_twistWord l)
  rw [← himg, ← K.image_toPeriodOne, Link.image, Link.image, Set.image_iUnion]
  refine (Set.iUnion_congr fun i => ?_).trans (e.surjective.iUnion_comp fun j =>
    Set.range (K'.1.curve j))
  rw [← Set.range_comp]
  exact (congrArg Set.range (funext (hψ i))).trans ((g i).surjective.range_comp _)

end Published3.Links.RationalTangle
