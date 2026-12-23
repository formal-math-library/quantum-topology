import Canon.Lemmas.Links2.Proofs.PlaneGerm.Regular
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Intersection
import Canon.Published2.Puiseux

/-!
# Systems of Puiseux roots

The proofs have their own systems of Puiseux roots of a plane curve, with the same data as the
official ones in another order.  The points on the roots, the property to parametrise the zeros of a
function and the property to consist of the roots of a convergent series agree as well.

## Main definition

* `Published2.Links.Puiseux.rootSystemEquiv`: the systems are the same.

## Main results

* `Published2.Links.Puiseux.point_rootSystemEquiv`: the points on the roots.
* `Published2.Links.Puiseux.parametrizes_iff`: the zeros of a function.
* `Published2.Links.Puiseux.isRootsOf_iff`: the roots of a convergent series.
-/

open Filter Topology

namespace Published2.Links.Puiseux

variable {m : ℕ}

/-- The systems of `m` Puiseux roots of the proofs are the official systems of `m` Puiseux roots:
both have the same denominator, roots and monodromy, with the same laws. -/
@[simps]
def rootSystemEquiv (m : ℕ) :
    SkeinStructure.PlaneCurve.RootSystem m ≃ Published2.Puiseux.RootSystem m where
  toFun S :=
    { denominator := S.N
      denominator_pos := S.N_pos
      root := S.root
      analyticAt_root := S.analyticAt
      eventually_ne := S.distinct _ _
      monodromy := S.perm
      root_monodromy := S.shift }
  invFun S :=
    { N := S.denominator
      N_pos := S.denominator_pos
      root := S.root
      perm := S.monodromy
      analyticAt := S.analyticAt_root
      shift := S.root_monodromy
      distinct := fun _ _ => S.eventually_ne }
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : SkeinStructure.PlaneCurve.RootSystem m)

/-- The point of the proofs on a root is the official point, for all systems, roots and
parameters. -/
theorem point_rootSystemEquiv : (rootSystemEquiv m S).point = S.point :=
  rfl

/-- A system parametrises the zeros of a function in the sense of the proofs exactly when it does in
the official sense.  The proofs bound the parameters of the points, the official notion does not. -/
theorem parametrizes_iff {G : ℂ × ℂ → ℂ} :
    (rootSystemEquiv m S).Parametrizes G ↔ S.Parametrizes G := by
  have key : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      ((∃ i t, S.point i t = p) ↔ ∃ i, ∃ T ∈ Metric.ball (0 : ℂ) δ, p = (T ^ S.N, S.root i T)) := by
    intro δ hδ
    have h : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ‖p.1‖ < δ ^ S.N :=
      continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
        (by simpa using pow_pos hδ _)
    filter_upwards [h] with p hp
    constructor
    · rintro ⟨i, t, rfl⟩
      refine ⟨i, t, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      exact lt_of_pow_lt_pow_left₀ S.N hδ.le (by simpa [SkeinStructure.PlaneCurve.RootSystem.point]
        using hp)
    · rintro ⟨i, T, -, rfl⟩
      exact ⟨i, T, rfl⟩
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := S.exists_isRadius
    exact ⟨δ, hδ, by filter_upwards [h, key hδ.pos] with p h1 h2 using h1.trans h2⟩
  · rintro ⟨δ, hδ, h⟩
    filter_upwards [h, key hδ.pos] with p h1 h2 using h1.trans h2.symm

/-- A system consists of the roots of a convergent series in the sense of the proofs exactly when it
does in the official sense. -/
theorem isRootsOf_iff {f : PlaneCurve.convergentSeries} :
    (rootSystemEquiv m S).IsRootsOf f ↔ S.IsRootsOf f :=
  ⟨fun h => ⟨Published2.Links.PlaneGerm.isYRegular_iff.2 h.isYRegular, h.root_zero, h.eval_eq_zero⟩,
    fun h => ⟨Published2.Links.PlaneGerm.isYRegular_iff.1 h.isYRegular, h.isCentred, h.eq_zero⟩⟩

end Published2.Links.Puiseux
