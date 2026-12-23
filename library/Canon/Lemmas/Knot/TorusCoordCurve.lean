/-
Embedded circles on the boundary torus of a tube, in its angular coordinates.
-/
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Topology.CircleDegree

/-!
# Embedded circles on the boundary torus of a tube

The `i`-th boundary torus of a tube `T` has the angular coordinates `(u, w) ↦ T i (arg u, w)`,
with `u` and `w` on the unit circle.  A closed curve of the boundary torus given by a lift to
the plane is, in these coordinates, an embedded circle of the torus `Circle × Circle`.  An
embedded circle of the torus whose class is not zero does not separate the torus; in the angular
coordinates this says that its image does not separate the boundary torus of the tube.

## Main results

* `Knot.Tube.range_coe_torusCoord`: the angular coordinates parametrise the boundary torus.
* `Knot.Tube.exists_loop_of_lift`: a closed curve `t ↦ T i (a t, e^{i b t})` of the boundary
  torus without double points is the image of an embedded circle of the torus, with degrees
  given by the increments of `a` and `b`.
* `Knot.Tube.isPreconnected_boundaryTorus_diff_range`: the complement in the boundary torus of
  the image of an embedded circle of non-zero class is connected.
-/

open scoped Manifold
open Set Metric Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The angular coordinates `(u, w) ↦ T i (arg u, w)` of the `i`-th boundary torus of a tube
have the boundary torus as their image. -/
theorem range_coe_torusCoord (T : Tube L) (i : Fin n) :
    (range fun x : Circle × Circle => (T.torusCoord i x : M)) = T.boundaryTorus i := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Complex.arg (x.1 : ℂ), (x.2 : ℂ)),
      ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe x.2)⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hwc : w ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk]
      exact hw
    refine ⟨(Circle.exp t, ⟨w, hwc⟩), ?_⟩
    show T i (Complex.arg (Circle.exp t : ℂ), w) = T i (t, w)
    exact T.apply_arg_exp i t w

/-- **A closed curve of the boundary torus as a loop of the torus.**  Let `a` and `b` be
continuous real functions that increase by `2πq` and `2πp` over a period `2π`, such that the
curve `t ↦ T i (a t, e^{i b t})` on the `i`-th boundary torus of a tube meets no point twice
within a period.  Then the curve is the image, in the angular coordinates
`(u, w) ↦ T i (arg u, w)`, of an injective loop of the torus `Circle × Circle` whose first
coordinate has degree `q` and whose second coordinate has degree `p`. -/
theorem exists_loop_of_lift (T : Tube L) (i : Fin n) {p q : ℤ} {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hqa : ∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi))
    (hpb : ∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi))
    (hinj : ∀ s t, T i (a s, Complex.exp (b s * Complex.I)) =
      T i (a t, Complex.exp (b t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      (range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
        range (fun t : ℝ => T i (a t, Complex.exp (b t * Complex.I))) ∧
      Circle.degree (ContinuousMap.fst.comp γ) = q ∧
      Circle.degree (ContinuousMap.snd.comp γ) = p := by
  -- the curve in the coordinates of the torus, as a periodic map of the line
  let g : C(ℝ, Circle × Circle) :=
    ⟨fun t => (Circle.exp (a t), Circle.exp (b t)),
      (Circle.exp.continuous.comp ha).prodMk (Circle.exp.continuous.comp hb)⟩
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro t
    show ((Circle.exp (a (t + 2 * Real.pi)), Circle.exp (b (t + 2 * Real.pi))) : Circle × Circle) =
      (Circle.exp (a t), Circle.exp (b t))
    rw [hqa, hpb, Circle.exp_add, Circle.exp_add, Circle.exp_int_mul_two_pi,
      Circle.exp_int_mul_two_pi, mul_one, mul_one]
  have hfac : Function.FactorsThrough g Circle.exp := by
    intro s t hst
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hst
    exact hper.int_mul m t
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  have hγ : ∀ t, (hq.lift g hfac) (Circle.exp t) = (Circle.exp (a t), Circle.exp (b t)) :=
    fun t => congrArg (fun k : C(ℝ, Circle × Circle) => k t) (hq.lift_comp g hfac)
  -- the point of the curve at the parameter `t`
  have hpt : ∀ t, T i (Complex.arg (((hq.lift g hfac) (Circle.exp t)).1 : ℂ),
      (((hq.lift g hfac) (Circle.exp t)).2 : ℂ)) = T i (a t, Complex.exp (b t * Complex.I)) := by
    intro t
    rw [hγ t]
    show T i (Complex.arg (Circle.exp (a t) : ℂ), (Circle.exp (b t) : ℂ)) = _
    rw [T.apply_arg_exp, Circle.coe_exp]
  refine ⟨hq.lift g hfac, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    have h1 : T i (a s, Complex.exp (b s * Complex.I)) =
        T i (a t, Complex.exp (b t * Complex.I)) := by
      rw [← hpt s, ← hpt t, huv]
    obtain ⟨k, hk⟩ := hinj s t h1
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · ext y
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨t, (hpt t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, hpt t⟩
  · refine Circle.degree_eq_of_lift ha (fun t => ?_) (hqa 0)
    show Circle.exp (a t) = ((hq.lift g hfac) (Circle.exp t)).1
    rw [hγ t]
  · refine Circle.degree_eq_of_lift hb (fun t => ?_) (hpb 0)
    show Circle.exp (b t) = ((hq.lift g hfac) (Circle.exp t)).2
    rw [hγ t]

/-- **An essential embedded circle does not separate the boundary torus.**  Let `γ` be an
injective loop of the torus `Circle × Circle` whose class is not zero.  The complement of its
image under the angular coordinates `(u, w) ↦ T i (arg u, w)` in the `i`-th boundary torus of a
tube is connected: the loop bounds no disc of the torus. -/
theorem isPreconnected_boundaryTorus_diff_range [T2Space M] (T : Tube L) (i : Fin n)
    {γ : C(Circle, Circle × Circle)} (hγ : Function.Injective γ)
    (hclass : Torus.loopClass γ ≠ 0) :
    IsPreconnected (T.boundaryTorus i \
      range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) := by
  have hemb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hdisc : ¬ Surface.BoundsDisk (range γ) := fun h =>
    hclass ((Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hemb).1 h)
  have hconn : IsConnected (range γ)ᶜ :=
    Surface.IsSimpleClosedCurve.isConnected_compl_torus ⟨γ, hemb, rfl⟩ hdisc
  -- the complement of the curve in the torus, in the angular coordinates
  have hΦc : Continuous fun x : Circle × Circle => (T.torusCoord i x : M) :=
    continuous_subtype_val.comp (T.torusCoord i).continuous
  have hΦi : Function.Injective fun x : Circle × Circle => (T.torusCoord i x : M) :=
    Subtype.val_injective.comp (T.injective_torusCoord i)
  have himg : (fun x : Circle × Circle => (T.torusCoord i x : M)) '' (range γ)ᶜ =
      T.boundaryTorus i \
        range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ)) := by
    have h1 : (range γ)ᶜ = univ \ range γ := compl_eq_univ_sdiff _
    rw [h1, image_sdiff hΦi, image_univ, T.range_coe_torusCoord, ← range_comp]
    rfl
  rw [← himg]
  exact hconn.isPreconnected.image _ hΦc.continuousOn

end Knot.Tube
