import Canon.Lemmas.Links3.Proofs.Braid.StrandSystem
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.StrandSystem
import Canon.Published3.Braid.ClosedTorusBraid

/-!
# The strand system of a torus link

The proofs on torus links use a motion of `p` equally spaced points of a circle, which turn by
`q / p` of a full turn. This is the official closed torus braid, in other coordinates of the plane.

## Main definitions

* `Published3.Links.TorusSystem.planeChart`: the change of coordinates.

## Main results

* `Published3.Links.TorusSystem.bijOn_planeChart`: it maps a half-plane onto the plane.
* `Published3.Links.TorusSystem.systemEquiv_torusSystem`: the closed braids agree.
-/

noncomputable section

open Real

namespace Published3.Links.TorusSystem

open StrandSystems (systemEquiv)

/-- The coordinates of the plane in the proofs: the half-plane `Re z > -2` is turned by half a turn
and stretched to the plane. -/
def planeChart (z : ℂ) : ℂ := ⟨-Real.log (2 + z.re), -z.im⟩

/-- The change of coordinates maps the half-plane bijectively onto the plane. -/
theorem bijOn_planeChart : Set.BijOn planeChart {z | -2 < z.re} Set.univ := by
  refine ⟨fun _ _ => trivial, fun z hz w hw h => ?_, fun w _ => ?_⟩
  · have h1 := neg_injective (congrArg Complex.re h)
    have h2 := neg_injective (congrArg Complex.im h)
    have hpos : ∀ {u : ℂ}, -2 < u.re → 2 + u.re ∈ Set.Ioi 0 := fun h => neg_lt_iff_pos_add'.1 h
    exact Complex.ext (add_left_cancel (log_injOn_pos (hpos hz) (hpos hw) h1)) h2
  · refine ⟨⟨exp (-w.re) - 2, -w.im⟩, ?_, ?_⟩
    · simp [exp_pos]
    · simp [planeChart]

/-- **The closed braids agree.** The motion of the proofs is the official closed torus braid, turned
by the angle of its phase `c`, in the other coordinates of the plane. -/
theorem systemEquiv_torusSystem (p q : ℕ) [NeZero p] (c : ℝ) :
    (systemEquiv (Canon.StrandSystem.torusSystem p q c)).perm = (ClosedBraid.torus p q).perm ∧
      ∀ k s, (systemEquiv (Canon.StrandSystem.torusSystem p q c)).strand k s =
        planeChart (Complex.exp (2 * π * c / p * Complex.I) *
          (ClosedBraid.torus p q).strand k s) := by
  constructor
  · refine Equiv.ext fun k => Fin.ext ?_
    obtain ⟨m, hm⟩ := ClosedBraid.exists_finRotate_zpow p q k
    have h1 := Canon.StrandSystem.val_torusSystem_perm_pow p q c 1 k
    rw [pow_one, one_mul] at h1
    have h2 := Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Nat.cast_lt.2 ((finRotate p ^ (q : ℤ)) k).isLt)
    rw [hm, Int.add_mul_emod_self_right, ← hm] at h2
    exact h1.trans (by exact_mod_cast h2)
  · intro k s
    have h : Complex.exp (2 * π * c / p * Complex.I) * (ClosedBraid.torus p q).strand k s =
        Complex.exp ((Canon.StrandSystem.torusAngle p q c k (s / (2 * π)) : ℝ) * Complex.I) := by
      rw [ClosedBraid.torus, ← Complex.exp_add]
      congr 1
      rw [Canon.StrandSystem.torusAngle]
      push_cast
      field_simp
      ring
    rw [h]
    refine Complex.ext ?_ ?_
    · simp [systemEquiv, Canon.StrandSystem.torusSystem, Canon.StrandSystem.meridianPoint,
        planeChart, Complex.exp_ofReal_mul_I_re]
    · simp [systemEquiv, Canon.StrandSystem.torusSystem, Canon.StrandSystem.meridianPoint,
        planeChart, Complex.exp_ofReal_mul_I_im]

end Published3.Links.TorusSystem
