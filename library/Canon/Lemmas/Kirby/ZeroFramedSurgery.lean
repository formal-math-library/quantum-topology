/-
Surgery on the great circle of the 3-sphere along a zero-framed tube does not give the 3-sphere.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.OrientedLongitude
import Mathlib.Topology.TietzeExtension

/-!
# Surgery along a zero-framed tube of the great circle

Let `T` be a tube of the great circle `x₂ = x₃ = 0` of the 3-sphere whose parallel is
null-homologous in the complement of the circle.  The angle of the last two coordinates is a map
of the complement of the circle to the unit circle; along the parallels of `T` it does not wind,
so it extends over the solid torus glued in by the surgery, and the boundary of the trace along
`T` gets a map to the circle that winds once along the meridian of `T`.  Such a map has no
continuous logarithm, so the boundary of the trace is not homeomorphic to any simply connected
space, in particular not to the 3-sphere.

The parallel of a tube of the great circle is null-homologous exactly when its linking number
with the great circle is zero (`Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero`).
So the result holds for every tube whose parallel has linking number zero with the great circle:
surgery with framing zero on the great circle never gives the 3-sphere.

* `Knot.SphereTube.groupEquiv_meridian_eq_or`: the meridian of every tube of the great circle
  has integer `1` or `-1` in the group of the great circle.
* `Kirby.exists_continuousMap_boundary_of_isZeroFramed`: the extension of the angle map.
* `Kirby.isEmpty_homeomorph_boundary_of_isZeroFramed`: no simply connected, locally path connected
  space is homeomorphic to the boundary of the trace along a zero-framed tube of the great circle.
* `Kirby.isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_eq_zero`: the 3-sphere is not
  homeomorphic to the boundary of the trace along a tube of the great circle whose parallel has
  linking number zero with the great circle.

The attaching maps `(a, b) ↦ T i (arg a, b)` of the handles are written out, so that the file
does not depend on the definition of surgery on a framed link.
-/

open scoped Manifold ContDiff
open unitInterval Metric

namespace Knot.SphereTube

/-- For every tube of the great circle, a loop of the complement that runs once around the
meridian `s ↦ T 0 (0, e^{2π i s})` has integer `1` or `-1`. -/
theorem groupEquiv_meridian_eq_or (T : Tube greatCircle) {x : greatCircle.complement}
    (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd 1 ∨
      groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd (-1) := by
  rcases T.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with h | h
  · refine Or.inl (groupEquiv_meridian_of_preservesOrientation T (fun i => ?_) γ hγ)
    rw [Fin.fin_one_eq_zero i]
    exact h
  · have hc : T.conj.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact T.preserves_comp_discConj 0 h
    have hpos : 0 < Tube.frameDet (fun p => (T.conj 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) :=
      (Tube.preservesOrientation_sphere_iff T.conj).1 hc 0 (0, 0)
    rw [Tube.frameDet_conj] at hpos
    have h0 : Tube.discConj ((0 : ℝ), (0 : ℂ)) = (0, 0) := by simp
    rw [h0] at hpos
    exact Or.inr (groupEquiv_meridian_of_frameDet_neg T (by linarith) γ hγ)

end Knot.SphereTube

namespace Kirby

open Knot Knot.SphereTube

/-- A point of the exterior of a tube of the great circle does not lie on the great circle. -/
theorem notMem_greatCircle_of_mem_exterior (T : Tube greatCircle)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ T.exterior) :
    x ∉ Sphere3.greatCircle := by
  rw [← range_greatCircle 0]
  rintro ⟨s, rfl⟩
  rw [← T.core 0 s, T.apply_mem_exterior_iff] at hx
  simp at hx
  linarith

/-- For a zero-framed tube of the great circle, the angle of the last two coordinates along the
boundary torus is `exp (q v + Ψ (u, v))` for an integer `q` and a continuous function `Ψ` of the
plane of period `2π` in each variable: the angle does not wind along the parallels. -/
theorem exists_lift_tubeAngle (T : Tube greatCircle) (hT : T.IsZeroFramed) :
    ∃ (Ψ : C(ℝ × ℝ, ℝ)) (q : ℤ),
      (∀ u v, Ψ (u + 2 * Real.pi, v) = Ψ (u, v)) ∧ (∀ u v, Ψ (u, v + 2 * Real.pi) = Ψ (u, v)) ∧
        ∀ u v, Circle.exp (q * v + Ψ (u, v)) = tubeAngle T (u, v) := by
  obtain ⟨Φ, p, hΦ, hp⟩ := exists_lift_tubeAngle_add T
  have hQ : ∀ x : ℝ × ℝ, Circle.exp (Φ (x.1, x.2 + 2 * Real.pi)) = Circle.exp (Φ x) := by
    intro x
    rw [hΦ, hΦ, tubeAngle_apply, tubeAngle_apply]
    have h : Complex.exp (((x.2 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((x.2 : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [h]
  obtain ⟨q, hq⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ => Φ (x.1, x.2 + 2 * Real.pi)) (g := Φ)
    (Φ.continuous.comp (by fun_prop)) Φ.continuous hQ
  -- the parallel is null-homologous, so there is no period in the first variable
  have hp0 : p = 0 := by
    have h1 := (isZeroFramed_iff T).1 hT
    rw [Sphere3.groupEquivOfEq_mk] at h1
    let Θ : C(I, ℝ) := ⟨fun s => Φ (2 * Real.pi * s, 0), by fun_prop⟩
    have hΘ : ∀ s, Circle.exp (Θ s) = Sphere3.toCircle
        (((T.parallelLoop 0).map (Sphere3.complHomeomorph (range_greatCircle 0)).continuous)
          s) := by
      intro s
      show Circle.exp (Φ (2 * Real.pi * s, 0)) = _
      rw [hΦ, tubeAngle_apply]
      congr 1
      apply Subtype.ext
      show T 0 (2 * Real.pi * s, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) =
        T 0 (2 * Real.pi * s, 1)
      simp
    have h2 := (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff _ Θ hΘ 0).1
      (by rw [ofAdd_zero]; exact h1)
    have h3 := hp 0 0
    have h4 : Φ (0 + 2 * Real.pi, 0) = Φ (0, 0) := by
      have h5 : Θ 1 = Φ (0 + 2 * Real.pi, 0) := by
        show Φ (2 * Real.pi * ((1 : I) : ℝ), 0) = _
        simp
      have h6 : Θ 0 = Φ (0, 0) := by
        show Φ (2 * Real.pi * ((0 : I) : ℝ), 0) = _
        simp
      rw [← h5, ← h6, h2]
      simp
    have h7 : (p : ℝ) * (2 * Real.pi) = 0 := by
      linarith
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.1 h7).resolve_right hpi
  refine ⟨⟨fun x => Φ x - q * x.2, by fun_prop⟩, q, fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
  · have h := hp u v
    simp only [hp0, Int.cast_zero, zero_mul, add_zero] at h
    show Φ (u + 2 * Real.pi, v) - q * v = Φ (u, v) - q * v
    rw [h]
  · have h := hq (u, v)
    simp only at h
    show Φ (u, v + 2 * Real.pi) - q * (v + 2 * Real.pi) = Φ (u, v) - q * v
    rw [h]
    ring
  · show Circle.exp (q * v + (Φ (u, v) - q * v)) = _
    rw [← hΦ]
    congr 1
    ring

/-- For a zero-framed tube `T` of the great circle, the angle of the last two coordinates at the
point `T 0 (arg a, b)` of the boundary torus, for `a` and `b` on the unit circle, is
`b ^ q * exp (ψ (a, b))` for an integer `q` and a continuous real function `ψ` on the torus. -/
theorem exists_torus_lift (T : Tube greatCircle) (hT : T.IsZeroFramed) :
    ∃ (ψ : C(Circle × Circle, ℝ)) (q : ℤ), ∀ a b : Circle,
      b ^ q * Circle.exp (ψ (a, b)) = Sphere3.toCircle ⟨T 0 (Complex.arg (a : ℂ), (b : ℂ)),
        tube_notMem_greatCircle T _ b.coe_ne_zero⟩ := by
  obtain ⟨Ψ, q, h1, h2, h3⟩ := exists_lift_tubeAngle T hT
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  have hquot : Topology.IsQuotientMap (Prod.map Circle.exp Circle.exp) :=
    (hexp.prodMap hexp).isQuotientMap
  have h1' : ∀ (m : ℤ) (u v : ℝ), Ψ (u + m * (2 * Real.pi), v) = Ψ (u, v) := fun m u v =>
    (Function.Periodic.int_mul (f := fun u => Ψ (u, v)) (fun u => h1 u v) m) u
  have h2' : ∀ (m : ℤ) (u v : ℝ), Ψ (u, v + m * (2 * Real.pi)) = Ψ (u, v) := fun m u v =>
    (Function.Periodic.int_mul (f := fun v => Ψ (u, v)) (fun v => h2 u v) m) v
  have harg : ∀ u v : ℝ, Ψ (Complex.arg (Circle.exp u : ℂ), Complex.arg (Circle.exp v : ℂ)) =
      Ψ (u, v) := by
    intro u v
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
    obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp v))
    rw [hm, hm', h1', h2']
  let ψ₀ : Circle × Circle → ℝ := fun z => Ψ (Complex.arg (z.1 : ℂ), Complex.arg (z.2 : ℂ))
  have hψ : Continuous ψ₀ := by
    rw [hquot.continuous_iff]
    have h : ψ₀ ∘ Prod.map Circle.exp Circle.exp = Ψ := funext fun x => harg x.1 x.2
    rw [h]
    exact Ψ.continuous
  refine ⟨⟨ψ₀, hψ⟩, q, fun a b => ?_⟩
  have h4 := h3 (Complex.arg (a : ℂ)) (Complex.arg (b : ℂ))
  rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_arg, tubeAngle_apply] at h4
  show b ^ q * Circle.exp (Ψ (Complex.arg (a : ℂ), Complex.arg (b : ℂ))) = _
  rw [h4]
  congr 1
  apply Subtype.ext
  have h5 : Complex.exp ((Complex.arg (b : ℂ) : ℂ) * Complex.I) = (b : ℂ) := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  show T 0 (Complex.arg (a : ℂ), Complex.exp ((Complex.arg (b : ℂ) : ℂ) * Complex.I)) = _
  rw [h5]

/-- For a zero-framed tube `T` of the great circle there is a continuous map of the solid torus
`D² × S¹` to the circle that, at a point `(a, b)` of the boundary torus, is the angle of the last
two coordinates of the point `T 0 (arg a, b)`. -/
theorem exists_handle_map (T : Tube greatCircle) (hT : T.IsZeroFramed) :
    ∃ f : C(closedBall (0 : ℂ) 1 × Circle, Circle),
      ∀ (a : closedBall (0 : ℂ) 1) (b : Circle), ‖(a : ℂ)‖ = 1 →
        f (a, b) = Sphere3.toCircle ⟨T 0 (Complex.arg (a : ℂ), (b : ℂ)),
          tube_notMem_greatCircle T _ b.coe_ne_zero⟩ := by
  obtain ⟨ψ, q, h⟩ := exists_torus_lift T hT
  let e : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun z =>
    (⟨z.1, mem_closedBall_zero_iff.2 z.1.norm_coe.le⟩, z.2)
  have hec : Continuous e :=
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
  have hei : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h'
    have h1 : (a : ℂ) = a' := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h'
    have h2 : b = b' := congrArg Prod.snd h'
    exact Prod.ext (Circle.ext h1) h2
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (hec.isClosedEmbedding hei) ψ
  refine ⟨⟨fun z => z.2 ^ q * Circle.exp (g z), by fun_prop⟩, fun a b ha => ?_⟩
  have h3 : g (a, b) = ψ (⟨a, mem_sphere_zero_iff_norm.2 ha⟩, b) :=
    congrFun hg (⟨a, mem_sphere_zero_iff_norm.2 ha⟩, b)
  show b ^ q * Circle.exp (g (a, b)) = _
  rw [h3]
  exact h ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ b

/-- For a zero-framed tube of the great circle, the angle of the last two coordinates, a map of
the exterior of the tube to the circle, extends to a continuous map of the boundary of the trace
along the tube to the circle. -/
theorem exists_continuousMap_boundary_of_isZeroFramed (T : Tube greatCircle)
    (hT : T.IsZeroFramed) :
    ∃ F : C(↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))), Circle),
      ∀ (x : ↥(Trace.exterior (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) (hx : x.1 ∉ Sphere3.greatCircle),
        F (Trace.boundaryMk _ (Sum.inl x)) = Sphere3.toCircle ⟨x.1, hx⟩ := by
  set t : Fin 1 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) with ht
  obtain ⟨f, hf⟩ := exists_handle_map T hT
  have hmem : ∀ x : ↥(Trace.exterior t), x.1 ∉ Sphere3.greatCircle := fun x =>
    notMem_greatCircle_of_mem_exterior T (by rw [← Trace.exterior_tube_arg T]; exact x.2)
  let G : ↥(Trace.exterior t) ⊕ Fin 1 × closedBall (0 : ℂ) 1 × Circle → Circle :=
    Sum.elim (fun x => Sphere3.toCircle ⟨x.1, hmem x⟩) (fun p => f p.2)
  have hG : Continuous G := continuous_sum_dom.2
    ⟨Sphere3.toCircle.continuous.comp (Continuous.subtype_mk continuous_subtype_val _),
      f.continuous.comp continuous_snd⟩
  have hquot := Trace.isQuotientMap_boundaryMk t (Trace.continuous_tube_arg T)
    (Trace.isClosed_exterior_tube_arg T)
  have hglue : ∀ (x : ↥(Trace.exterior t)) (i : Fin 1)
      (a : closedBall (0 : ℂ) 1) (b : Circle),
      Trace.boundaryMk t (Sum.inl x) =
        Trace.boundaryMk t (Sum.inr (i, a, b)) →
      Sphere3.toCircle ⟨x.1, hmem x⟩ = f (a, b) := by
    intro x i a b h
    obtain ⟨ha, hx⟩ := (Trace.boundaryMk_inl_eq_inr_iff _).1 h
    rw [hf a b ha]
    congr 1
    apply Subtype.ext
    rw [hx, Fin.fin_one_eq_zero i]
  have hfac : Function.FactorsThrough G (Trace.boundaryMk t) := by
    rintro (x | ⟨i, a, b⟩) (y | ⟨j, a', b'⟩) h
    · rw [(Trace.boundaryMk_inl_eq_inl_iff _).1 h]
    · exact hglue x j a' b' h
    · exact (hglue y i a b h.symm).symm
    · rw [(Trace.boundaryMk_inr_eq_inr_iff _ (Trace.tube_arg_injective T)).1 h]
  let F : C(↥(Trace.surgeredSphere t), Circle) :=
    hquot.lift (f := ⟨Trace.boundaryMk t, Trace.continuous_boundaryMk _⟩)
      ⟨G, hG⟩ hfac
  refine ⟨F, fun x hx => ?_⟩
  have h := congrArg (fun φ : C(_, Circle) => φ (Sum.inl x))
    (hquot.lift_comp (f := ⟨Trace.boundaryMk t, Trace.continuous_boundaryMk _⟩)
      ⟨G, hG⟩ hfac)
  exact h

/-- No simply connected, locally path connected space is homeomorphic to the boundary of the
trace along a zero-framed tube of the great circle: the extension of the angle map would have a
continuous logarithm, but it winds once along the meridian of the tube. -/
theorem isEmpty_homeomorph_boundary_of_isZeroFramed (T : Tube greatCircle) (hT : T.IsZeroFramed)
    (Z : Type*) [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] :
    IsEmpty (Z ≃ₜ ↥(Trace.surgeredSphere
      (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) := by
  refine ⟨fun h => ?_⟩
  set t : Fin 1 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) with ht
  obtain ⟨F, hF⟩ := exists_continuousMap_boundary_of_isZeroFramed T hT
  -- the points of the meridian, in the exterior and in the complement of the great circle
  have hmer : ∀ s : ℝ, T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) ∈
      Trace.exterior t := by
    intro s
    rw [ht, Trace.exterior_tube_arg T, T.apply_mem_exterior_iff]
    have h1 : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  let P : ℝ → ↥(Trace.surgeredSphere t) := fun s =>
    Trace.boundaryMk t
      (Sum.inl ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)), hmer s⟩)
  have hP : Continuous P := by
    refine (Trace.continuous_boundaryMk _).comp (continuous_inl.comp ?_)
    exact Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
  -- a logarithm of the extended angle map
  let f : C(Z, Circle) := F.comp ⟨h, h.continuous⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (h.symm (P 0)))
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (h.symm (P 0)) e₀ he₀
  let Θ : C(I, ℝ) := ⟨fun s => φ (h.symm (P s)), by fun_prop⟩
  -- the meridian as a loop of the complement of the great circle
  let x₀ : greatCircle.complement := ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
  let γ : Path x₀ x₀ :=
    { toFun := fun s => ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        T.mem_complement 0 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show T 0 (0, Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) = T 0 (0, 1)
        simp
      target' := by
        apply Subtype.ext
        show T 0 (0, Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I)) = T 0 (0, 1)
        simp [Complex.exp_two_pi_mul_I] }
  have hΘ : ∀ s, Circle.exp (Θ s) = Sphere3.toCircle
      ((γ.map (Sphere3.complHomeomorph carrier_greatCircle).continuous) s) := by
    intro s
    have h1 : Circle.exp (φ (h.symm (P s))) = f (h.symm (P s)) := congrFun hφ _
    have h2 : f (h.symm (P s)) = F (P s) := by
      show F (h (h.symm (P s))) = F (P s)
      rw [h.apply_symm_apply]
    show Circle.exp (φ (h.symm (P s))) = _
    rw [h1, h2]
    exact hF _ _
  have h0 : Θ 1 = Θ 0 := by
    show φ (h.symm (P ((1 : I) : ℝ))) = φ (h.symm (P ((0 : I) : ℝ)))
    have h1 : P ((1 : I) : ℝ) = P ((0 : I) : ℝ) := by
      apply congrArg (Trace.boundaryMk t)
      apply congrArg Sum.inl
      apply Subtype.ext
      simp [Complex.exp_two_pi_mul_I]
    rw [h1]
  have hk : ∀ k : ℤ, groupEquiv x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k → k = 0 := by
    intro k hk
    have h2 := (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff
      (γ.map (Sphere3.complHomeomorph carrier_greatCircle).continuous) Θ hΘ k).1 hk
    rw [h0] at h2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h3 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right hpi
  rcases groupEquiv_meridian_eq_or T γ (fun s => rfl) with h1 | h1
  · exact one_ne_zero (hk 1 h1)
  · have := hk (-1) h1
    omega

/-- The 3-sphere is not homeomorphic to the boundary of the trace along a zero-framed tube of the
great circle. -/
theorem isEmpty_homeomorph_sphere_boundary_of_isZeroFramed (T : Tube greatCircle)
    (hT : T.IsZeroFramed) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      ↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) :=
  haveI := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  haveI : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  isEmpty_homeomorph_boundary_of_isZeroFramed T hT _

/-- **Surgery with framing zero on the great circle gives no simply connected space.**  Let `T`
be a tube of the great circle of the 3-sphere whose parallel has linking number zero with the
great circle.  Then no simply connected, locally path connected space is homeomorphic to the
boundary of the trace along `T`. -/
theorem isEmpty_homeomorph_boundary_of_sphereLinkingNumber_eq_zero (T : Tube greatCircle)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    (Z : Type*) [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] :
    IsEmpty (Z ≃ₜ ↥(Trace.surgeredSphere
      (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) :=
  isEmpty_homeomorph_boundary_of_isZeroFramed T
    ((isZeroFramed_iff_sphereLinkingNumber_eq_zero T).2 hT) Z

/-- **Surgery with framing zero on the great circle does not give the 3-sphere.**  Let `T` be a
tube of the great circle of the 3-sphere whose parallel has linking number zero with the great
circle.  Then the 3-sphere is not homeomorphic to the boundary of the trace along `T`. -/
theorem isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_eq_zero (T : Tube greatCircle)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      ↥(Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))) :=
  isEmpty_homeomorph_sphere_boundary_of_isZeroFramed T
    ((isZeroFramed_iff_sphereLinkingNumber_eq_zero T).2 hT)

end Kirby
