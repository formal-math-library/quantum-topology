import Canon.Knot.MeridianCircle
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeFilling
import Canon.Lemmas.Knot.EssentialDiscLongitude

/-!
# The meridian curve of an open tube

`CassonGordon.meridianCurve` is the curve `v ↦ τ (1, v)`, `‖v‖ = 1`, of an open tube
`τ : S¹ × ℂ → X` whose core is left out of a subset `S` of the space.  When the tube is a solid
torus of a tubular neighbourhood of a link in a 3-manifold and `S` the complement of the link, it
runs round the boundary circle of a fibre disc of the neighbourhood, and every such circle is
obtained in this way.

## Main definitions

* `Published3.Links.MeridianCurves.openTube`: a solid torus of a tubular neighbourhood, with a given
  first point, as an open tube.

## Main results

* `Published3.Links.MeridianCurves.isMeridianCircle_iff`.
-/

open scoped Manifold

namespace Published3.Links.MeridianCurves

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The `i`-th solid torus of a tubular neighbourhood, with `S¹` turned by `u`, as an open tube. -/
noncomputable def openTube (T : Knot.Tube L) (i : Fin n) (u : Circle) : C(Circle × ℂ, M) where
  toFun q := T i (Complex.arg (u * q.1 : Circle), q.2)
  continuous_toFun := by
    have h := (T.continuous_apply_int_mul_arg i 1).comp
      (show Continuous fun q : Circle × ℂ => (u * q.1, q.2) by fun_prop)
    simp only [Int.cast_one, one_mul] at h
    exact h

/-- The points of the open tube that lie in the complement of the link are those off the core. -/
theorem openTube_mem_iff (T : Knot.Tube L) (i : Fin n) (u : Circle) (q : Circle × ℂ) :
    openTube T i u q ∈ L.carrierᶜ ↔ q.2 ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, s, hs⟩ := L.mem_carrier.1 h
    rw [← T.core] at hs
    exact (T.injective hs).2.1.symm
  · refine L.mem_carrier.2 ⟨i, Complex.arg (u * q.1 : Circle), (T.core i _).symm.trans ?_⟩
    rw [← h]
    rfl

/-- **Meridian circles.**  A subset of a 3-manifold is the boundary circle of a fibre disc of a
tubular neighbourhood of a link, over a point of the `i`-th component, exactly when it is the set of
points of the meridian curve of an open tube given by a tubular neighbourhood of the link. -/
theorem isMeridianCircle_iff (i : Fin n) (c : Set M) :
    (∃ (T : Knot.Tube L) (t : ℝ),
      c = Set.range fun θ : ℝ => T i (t, Complex.exp (θ * Complex.I))) ↔
    ∃ (T : Knot.Tube L) (u : Circle),
      c = Set.range fun v => (CassonGordon.meridianCurve (openTube_mem_iff T i u) v : M) := by
  have key : ∀ (T : Knot.Tube L) (t θ : ℝ),
      (CassonGordon.meridianCurve (openTube_mem_iff T i (Circle.exp t)) (Circle.exp θ) : M) =
        T i (t, Complex.exp (θ * Complex.I)) := fun T t θ => by
    show T i (Complex.arg (Circle.exp t * 1 : Circle), ((Circle.exp θ : Circle) : ℂ)) = _
    rw [mul_one, T.apply_arg_exp, Circle.coe_exp]
  have hr : ∀ (T : Knot.Tube L) (t : ℝ), (Set.range fun v =>
      (CassonGordon.meridianCurve (openTube_mem_iff T i (Circle.exp t)) v : M)) =
        Set.range fun θ : ℝ => T i (t, Complex.exp (θ * Complex.I)) := fun T t => by
    rw [← Circle.exp_surjective.range_comp]
    exact congrArg Set.range (funext (key T t))
  constructor
  · rintro ⟨T, t, rfl⟩
    exact ⟨T, Circle.exp t, (hr T t).symm⟩
  · rintro ⟨T, u, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact ⟨T, t, hr T t⟩

end Published3.Links.MeridianCurves
