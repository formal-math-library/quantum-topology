/-
The strands with a ball on one of them.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Lasagna.CableBraid.Reduction.OrientedCarrier
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.SheetPoints

/-!
# The strands with a ball

Both ends of the cut contain the straight strands, with the field of the sheets, and one ball on
them.  The value of such a diagram depends only on the ball.

## Main definitions and results

* `Lasagna.TwistModel.endProfile`: the profile by which a strand is moved.
* `Lasagna.TwistModel.IsStrandCut`: the diagram.
* `Lasagna.TwistModel.IsStrandCut.evaluate_eq`: its value is determined by the ball.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}

/-- The profile of the move at a strand. -/
def endProfile (a c : Strand k) : ℝ → ℝ :=
  open Classical in if c = a then strandProfile else bandProfile

theorem isBallProfile_endProfile (a c : Strand k) : IsBallProfile (endProfile a c) := by
  rw [endProfile]
  split_ifs
  exacts [isBallProfile_strandProfile, isBallProfile_bandProfile]

theorem strictMono_endProfile (a c : Strand k) : StrictMono (endProfile a c) :=
  strictMono_of_deriv_pos (isBallProfile_endProfile a c).deriv_pos

theorem endProfile_half (a c : Strand k) : endProfile a c (1 / 2) = 1 / 4 := by
  rw [(isBallProfile_endProfile a c).eq_half _ le_rfl]; norm_num

/-- Every value of `[1/4, 1]` is taken on `[1/2, 1]`. -/
theorem exists_endProfile_eq (a c : Strand k) {r : ℝ} (hr : r ∈ Icc (1 / 4 : ℝ) 1) :
    ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, endProfile a c ρ = r :=
  intermediate_value_Icc (by norm_num)
    (isBallProfile_endProfile a c).contDiff.continuous.continuousOn
    (by rwa [endProfile_half, (isBallProfile_endProfile a c).one])

theorem endProfile_le_one (a c : Strand k) {ρ : ℝ} (h : ρ ≤ 1) : endProfile a c ρ ≤ 1 :=
  ((strictMono_endProfile a c).monotone h).trans (isBallProfile_endProfile a c).one.le

section Field

variable (hΦ : IsPairChart a Φ)

include hΦ

/-- Where a strand is moved to at least half of the radius its field is the standard one. -/
theorem endVec_of_half_le (c : Strand k) {ρ : ℝ} (h1 : 1 / 2 ≤ endProfile a c ρ) (h2 : ρ ≤ 1)
    (t : ℝ) : endVec a Φ p₀ q₀ c ρ t = Complex.I := by
  by_cases hc : c = a
  · refine endVec_of_le hΦ c ?_ h2 t
    by_contra h
    rw [not_le] at h
    rw [endProfile, if_pos hc, strandProfile_eq_half h.le] at h1
    linarith
  · rw [endVec, if_neg hc]

/-- Below half of the radius the field of a strand is that at twice the new radius. -/
theorem endVec_two_mul (c : Strand k) {ρ : ℝ} (h1 : endProfile a c ρ ≤ 1 / 2) (h2 : ρ ≤ 1)
    (t : ℝ) : endVec a Φ p₀ q₀ c (2 * endProfile a c ρ) t = endVec a Φ p₀ q₀ c ρ t := by
  by_cases hc : c = a
  · rcases le_total ρ (19 / 20) with h | h
    · rw [endProfile, if_pos hc, strandProfile_eq_half h, show 2 * (ρ / 2) = ρ by ring]
    · rw [endVec_of_le hΦ c h h2, endVec_of_le hΦ c ?_ (by linarith)]
      have := (strictMono_endProfile a c).monotone h
      rw [endProfile, if_pos hc, strandProfile_eq_half le_rfl] at this
      rw [endProfile, if_pos hc]
      linarith
  · simp only [endVec, if_neg hc]

end Field

/-- The strands with their field outside a ball on them, over the half ball. -/
def IsStrandCut (T : Knot.Tube L) (a : Strand k) (Φ : ℂ → ℂ) (p q : ℤ)
    (b : Ball (Manifold.Orientation.euclidean 4))
    (P : Diagram (fun o : Option Unit => o.elim roundUnknot fun _ => cable T k) (cable T k)) :
    Prop :=
  IsHalfBall (P.ball (some ())) ∧ EqOn (P.ball none).toFun b.toFun (closedBall 0 1) ∧
    P.surface.carrier = strandCylinders T (fun (c : Strand k) _ => c.point) \
      b.toFun '' Metric.ball 0 1 ∧
    P.surface.normal = {x | x.proj ∉ b.toFun '' Metric.ball 0 1 ∧
      ∃ (c : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
        x = radialField ρ (T.parallelField c.point (endVec a Φ p q c ρ t) c.1 t)} ∧
    ∀ (c : Strand k) (t : ℝ), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
      ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉ b.toFun '' Metric.ball 0 1 →
      ∃ u : ℝ, 0 < u ∧
        ((⟨ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
            u • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))⟩ :
              TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
          (⟨ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
            ρ • fderiv ℝ (fun y : ℝ × ℂ => (T c.1 y : EuclideanSpace ℝ (Fin 4))) (t, c.point)
              (c.direction, 0)⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ∈
          P.surface.frames

/-- The degrees of the labels of the strands and their ball. -/
def strandDeg (d : Bool ⊕ Unit → ℤ × ℤ) : Option Unit → ℤ × ℤ :=
  fun o => o.elim (d (.inl false)) fun _ => d (.inr ())

/-- The labels of the strands and their ball. -/
def strandLabel {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {d : Bool ⊕ Unit → ℤ × ℤ}
    (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
      (d j)) :
    ∀ o : Option Unit, A.space (o.elim roundUnknot fun _ => cable T k) (strandDeg d o)
  | none => v (.inl false)
  | some () => v (.inr ())

/-- **The value of the strands with a ball depends only on the ball.** -/
theorem IsStrandCut.evaluate_eq {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {b : Ball (Manifold.Orientation.euclidean 4)}
    {P P' : Diagram (fun o : Option Unit => o.elim roundUnknot fun _ => cable T k) (cable T k)}
    (h : IsStrandCut T a Φ p₀ q₀ b P) (h' : IsStrandCut T a Φ p₀ q₀ b P')
    (d : Option Unit → ℤ × ℤ)
    (v : ∀ o : Option Unit, A.space (o.elim roundUnknot fun _ => cable T k) (d o)) :
    letI := optionOrder Unit
    DirectSum.of (fun p => A.space (cable T k) p) (P'.surface.degree N d) (A.evaluate P' d v) =
      DirectSum.of (fun p => A.space (cable T k) p) (P.surface.degree N d) (A.evaluate P d v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h'
  let _ := optionOrder Unit
  refine A.of_evaluate_eq_of_eqOn P P' ?_ (h3.trans g3.symm) ?_ (h4.trans g4.symm) d v
  · rintro (_ | ⟨⟩) p hp
    · exact (g2 hp).trans (h2 hp).symm
    · exact (g1 p hp).trans (h1 p hp).symm
  · refine Surface.frames_eq_of_carrier_eq (h3.trans g3.symm) fun x hx => ?_
    refine ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, ?_⟩
    rw [h3] at hx
    obtain ⟨⟨c, t, ρ, hρ, rfl⟩, hb⟩ := hx
    obtain ⟨u, hu, hf⟩ := h5 c t ρ hρ hb
    obtain ⟨u', hu', hf'⟩ := g5 c t ρ hρ hb
    refine ⟨_, _, _, innerSL ℝ (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)), hf, hf', ?_⟩
    simp only [innerSL_apply_apply, inner_smul_right, T.inner_coe_fderiv_coe, mul_zero,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    exact ⟨trivial, by simpa using hu, by simpa using hu'⟩

end Lasagna.TwistModel

end
