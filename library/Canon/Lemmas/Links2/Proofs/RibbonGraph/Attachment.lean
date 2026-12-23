/-
Framed arcs and ribbons attached to the sides of squares.
-/
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Arrangement
import Canon.Published2.RibbonAttachment

/-!
# Arcs attached to squares in space

A ribbon that ends on a base of a coupon is recorded by its core with a framing.  For
`Canon.Skein.AttachesAt` the framing lies in the ribbon, for `Published2.IsRibbonAttached` it is
normal to it, on the front side.  The normal completes the velocity of the core and the framing in
the ribbon to a positive frame.  The first notion asks moreover that velocity and framing follow the
two sides of the coupon and that the arc has the colour and the direction of its place.

## Main result

* `Published2.Links.RibbonGraph.attachesAt_iff`.
-/

open Canon Canon.Skein RibbonGraphB
open scoped Manifold

namespace Published2.Links.RibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {γ : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {ν : ℝ → ℝ × ℝ × ℝ} {c : κ} {b : Fin 2}
  {sq : ℝ × ℝ → ℝ × ℝ × ℝ} {lab : CouponLabel κ Coupon} {p : lab.Port}

private theorem det3_smul_smul (a e : ℝ) (u v n : ℝ × ℝ × ℝ) :
    det3 (a • v) (e • u) n = -(a * e) * det3 u v n := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem det3_add_smul (a t : ℝ) (u v n : ℝ × ℝ × ℝ) :
    det3 u (a • u + t • v) n = t * det3 u v n := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

private theorem neg_outward_mul_outward :
    -outward (lab.arrives p) * outward p.isRight = if (lab.portEnd p).2 then 1 else -1 := by
  obtain j | j := p
  · show -outward (lab.bottom.get j).2 * outward false = if (lab.bottom.get j).2 then 1 else -1
    cases (lab.bottom.get j).2 <;> simp [outward]
  · show -outward (!(lab.top.get j).2) * outward true = if (lab.top.get j).2 then 1 else -1
    cases (lab.top.get j).2 <;> simp [outward]

/-- **Attached arcs are attached ribbons.** Let an arc end at a place of a square in space, with the
colour and the direction of the place, and let `ν` be normals of its ribbon.  The arc is attached
there exactly when the ribbon is attached to the base of the square and its velocity and framing
follow the two directions of the square. -/
theorem attachesAt_iff (hc : c = (lab.portEnd p).1) (hb : decide (b = 1) = lab.arrives p)
    (hp : (γ ((b : ℕ) : ℝ)).proj = sq (lab.portPoint p))
    (hγ : DifferentiableAt ℝ (fun t => (γ t).proj) ((b : ℕ) : ℝ))
    (hν : 0 < det3 (deriv (fun t => (γ t).proj) ((b : ℕ) : ℝ)) (γ ((b : ℕ) : ℝ)).2
      (ν ((b : ℕ) : ℝ))) :
    AttachesAt γ c b sq lab p ↔
      Published2.IsRibbonAttached (fun t => (γ t).proj) ν sq (b = 1) p.isRight
          (lab.portPoint p).1 ∧
        (∃ a : ℝ, deriv (fun t => (γ t).proj) ((b : ℕ) : ℝ) =
          a • fderiv ℝ sq (lab.portPoint p) (0, 1)) ∧
        ∃ e : ℝ, ((γ ((b : ℕ) : ℝ)).2 : ℝ × ℝ × ℝ) = e • fderiv ℝ sq (lab.portPoint p) (1, 0) := by
  have hv : velocityIn γ (Set.Icc 0 1) ((b : ℕ) : ℝ) =
      deriv (fun t => (γ t).proj) ((b : ℕ) : ℝ) := by
    have hb' : ((b : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    exact (DFunLike.congr_fun mfderivWithin_eq_fderivWithin (1 : ℝ)).trans
      (hγ.derivWithin (uniqueDiffOn_Icc_zero_one _ hb'))
  have hd : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sq (lab.portPoint p) =
      fderiv ℝ sq (lab.portPoint p) := mfderiv_eq_fderiv
  have hlb : level (b = 1) = ((b : ℕ) : ℝ) := by fin_cases b <;> simp [level]
  have hlp : ((lab.portPoint p).1, level p.isRight) = lab.portPoint p := by
    obtain j | j := p <;> simp [level, CouponLabel.portPoint]
  have hs (a : ℝ) : (if (lab.portEnd p).2 then a else -a) =
      -outward (b = 1) * outward p.isRight * a := by
    rw [hb, neg_outward_mul_outward]
    split_ifs <;> ring
  have ho : outward p.isRight * outward p.isRight = 1 := by cases p.isRight <;> simp [outward]
  unfold AttachesAt Published2.IsRibbonAttached IsLegAt
  rw [hlb, hlp, hv, hd]
  constructor
  · rintro ⟨-, -, a, e, ha, hae, h1, h2⟩
    refine ⟨⟨hp, ⟨0, _, ha, ?_⟩, ?_⟩, ⟨a, h1⟩, e, h2⟩
    · rw [h1, hs, smul_smul, zero_smul, zero_add, mul_right_comm _ a, mul_assoc _ _ (outward _), ho,
        mul_one]
    · rw [h1, h2, det3_smul_smul] at hν
      nlinarith
  · rintro ⟨⟨-, ⟨a', b', hb', h⟩, hn⟩, ⟨a, h1⟩, e, h2⟩
    rw [h1, h2, det3_smul_smul] at hν
    refine ⟨hc, hb, a, e, ?_, by nlinarith, h1, h2⟩
    have h3 := congrArg (fun w => det3 (fderiv ℝ sq (lab.portPoint p) (1, 0)) w (ν (b : ℕ))) h
    simp only [h1, smul_smul, det3_add_smul] at h3
    rw [← zero_add ((_ * a) • _), ← zero_smul ℝ (fderiv ℝ sq (lab.portPoint p) (1, 0)),
      det3_add_smul] at h3
    have h4 := mul_right_cancel₀ hn.ne' h3
    have h5 : -outward (b = 1) * outward p.isRight * a = b' := by
      linear_combination outward p.isRight * h4 + b' * ho
    rwa [hs, h5]

end Published2.Links.RibbonGraph
