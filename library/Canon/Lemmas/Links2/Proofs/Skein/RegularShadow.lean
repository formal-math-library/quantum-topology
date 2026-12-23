import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.RelFibred.Basic
import Canon.Topology.Knot.Kontsevich.QTangle

/-!
# Regular shadows of curves and tangles in general position

The proofs on skein modules of thickened surfaces speak of the shadows of closed curves and arcs
under a fibred map from a 3-manifold to a surface.  For the projection of `ℝ³` along the `y`-axis to
the plane, and for the circles and arcs of a tangle, the shadows are regular exactly when the tangle
is in general position in the official sense.

## Main results

* `Published2.Links.RegularShadow.isRegularOverOn_iff`: for the projection of `ℝ³` to the plane,
  regularity in terms of the velocities of the curves.
* `Published2.Links.RegularShadow.isInGeneralPosition_iff`: the case of a tangle.
-/

open scoped Manifold ContDiff
open Set Skein.Fibred Skein.RelFibred

namespace Published2.Links.RegularShadow

/-- The projection of `ℝ³` along the `y`-axis to the plane with the coordinates `x` and `z`. -/
def shadow (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0, v 2]

/-- The projection is homogeneous. -/
theorem shadow_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : shadow (a • v) = a • shadow v := by
  ext i
  fin_cases i <;> simp [shadow]

/-- Two points have one shadow exactly when they differ only in the `y`-coordinate. -/
theorem shadow_eq_iff {v w : EuclideanSpace ℝ (Fin 3)} :
    shadow v = shadow w ↔ v 0 = w 0 ∧ v 2 = w 2 := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff, Fin.forall_fin_two]
  simp [shadow]

/-- The linear map `(x, y, z) ↦ (x, ε z, y)` of `ℝ³`, for `ε = ±1`. -/
noncomputable def turn (ε : ℤˣ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0, ((ε : ℤ) : ℝ) * v 2, v 1]
      invFun := fun v => !₂[v 0, v 2, ((ε : ℤ) : ℝ) * v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun v => by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> ext i <;> fin_cases i <;> simp
      right_inv := fun v => by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> ext i <;> fin_cases i <;> simp }

/-- The determinant of the map `(x, y, z) ↦ (x, ε z, y)`. -/
theorem det_turn (ε : ℤˣ) :
    LinearMap.det ((turn ε).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      -((ε : ℤ) : ℝ) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turn]

/-- For either orientation of `ℝ³` there is a fibre chart of the projection over the whole plane. -/
theorem exists_isFibreChart (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ ψ, IsFibreChart o shadow (OpenPartialHomeomorph.refl _) ψ := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (Manifold.Orientation.euclidean 3).Preserves o (turn ε) := by
    rcases Manifold.Orientation.eq_euclidean_or_eq_neg o with rfl | rfl
    · refine ⟨-1, (Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 ?_⟩
      rw [det_turn]
      norm_num
    · refine ⟨1, (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_⟩
      rw [det_turn]
      norm_num
  exact ⟨turn ε, {
    target_eq := rfl
    contMDiff := (turn ε).contDiff.contMDiff
    preserves := hε
    injective := (turn ε).injective
    isInteriorPoint := fun _ => BoundarylessManifold.isInteriorPoint
    proj := fun _ => rfl
    mem_range := fun x _ _ => (turn ε).surjective x }⟩

variable {N : ℕ} {c : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {per : Fin N → Bool}

/-- The velocity of the shadow of a curve. -/
theorem deriv_shadow {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (h : DifferentiableAt ℝ γ s) :
    deriv (fun t => shadow (γ t)) s = !₂[deriv γ s 0, deriv γ s 2] := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
    { toFun := shadow
      map_add' := fun v w => by ext i; fin_cases i <;> simp [shadow]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [shadow] }
  exact (A.hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv

/-- For the projection of `ℝ³` to the plane, the shadows of smooth curves are regular over `Q`
exactly when over `Q` no velocity is vertical, different parameter points with one shadow have
velocities with linearly independent shadows, and no three different parameter points have one
shadow. -/
theorem isRegularOverOn_iff (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hc : ∀ x, ContDiff ℝ ∞ (c x)) (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRegularOverOn o shadow c per Q ↔
      (∀ x, ∀ s ∈ window per x, shadow (c x s) ∈ Q → shadow (deriv (c x) s) ≠ 0) ∧
      (∀ x y, ∀ s ∈ window per x, ∀ s' ∈ window per y, shadow (c x s) ∈ Q →
        shadow (c x s) = shadow (c y s') → ¬ SameParam per x y s s' →
        LinearIndependent ℝ ![shadow (deriv (c x) s), shadow (deriv (c y) s')]) ∧
      ∀ x y z, ∀ s ∈ window per x, ∀ s' ∈ window per y, ∀ s'' ∈ window per z,
        shadow (c x s) ∈ Q → shadow (c x s) = shadow (c y s') →
        shadow (c y s') = shadow (c z s'') →
        SameParam per x y s s' ∨ SameParam per y z s' s'' ∨ SameParam per x z s s'' := by
  obtain ⟨ψ₀, h₀⟩ := exists_isFibreChart o
  have hd : ∀ x s, deriv (fun t => shadow (c x t)) s = shadow (deriv (c x) s) := fun x s =>
    deriv_shadow ((hc x).differentiable (by simp) s)
  have key : ∀ {e ψ}, IsFibreChart o shadow e ψ → ∀ {q}, q ∈ e.source →
      ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x s, shadow (c x s) = q →
        deriv (fun t => e (shadow (c x t))) s = L (shadow (deriv (c x) s)) := by
    intro e ψ h q hq
    obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h (mem_univ q) hq
    refine ⟨L, fun x s hs => ?_⟩
    rw [← hd]
    exact hL (c x) s (hc x).contMDiff.contMDiffAt BoundarylessManifold.isInteriorPoint hs
  refine and_congr ⟨fun h x s hs hQ => ?_, fun h e ψ he x s hs hQ hx => ?_⟩
    (and_congr ⟨fun h x y s hs s' hs' hQ he hne => ?_, fun h e ψ he x y s hs s' hs' hQ hx heq hne =>
      ?_⟩ Iff.rfl)
  · rw [← hd]
    exact h _ _ h₀ x s hs hQ (mem_univ _)
  · obtain ⟨L, hL⟩ := key he hx
    rw [hL x s rfl]
    exact L.map_ne_zero_iff.2 (h x s hs hQ)
  · rw [← hd, ← hd]
    exact h _ _ h₀ x y s hs s' hs' hQ (mem_univ _) he hne
  · obtain ⟨L, hL⟩ := key he hx
    rw [hL x s rfl, hL y s' heq.symm]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    refine LinearIndependent.pair_iff.1 (h x y s hs s' hs' hQ heq hne) a b (L.injective ?_)
    rw [map_add, map_smul, map_smul, map_zero, hab]

/-- Two vectors have linearly independent shadows exactly when a determinant does not vanish. -/
theorem linearIndependent_shadow_iff (v w : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ ![shadow v, shadow w] ↔ v 0 * w 2 ≠ v 2 * w 0 := by
  have hcoord : ∀ a b : ℝ, a • shadow v + b • shadow w = 0 ↔
      a * v 0 + b * w 0 = 0 ∧ a * v 2 + b * w 2 = 0 := fun a b => by
    rw [← WithLp.ofLp_eq_zero, funext_iff, Fin.forall_fin_two]
    simp [shadow]
  simp only [LinearIndependent.pair_iff, hcoord]
  constructor
  · intro h he
    have h1 := h (w 2) (-v 2) ⟨by linarith, by ring⟩
    have h2 := h (w 0) (-v 0) ⟨by ring, by linarith⟩
    have h3 := h 1 0 ⟨by linarith [h2.2], by linarith [h1.2]⟩
    exact one_ne_zero h3.1
  · rintro h a b ⟨h1, h2⟩
    constructor
    · refine (mul_eq_zero.1 (?_ : a * (v 0 * w 2 - v 2 * w 0) = 0)).resolve_right (sub_ne_zero.2 h)
      linear_combination w 2 * h1 - w 0 * h2
    · refine (mul_eq_zero.1 (?_ : b * (v 0 * w 2 - v 2 * w 0) = 0)).resolve_right (sub_ne_zero.2 h)
      linear_combination v 0 * h2 - v 2 * h1

variable {X : TangleSkeleton}

/-- The circles and the arcs of a tangle as one system of curves, the circles first and with period
one. -/
noncomputable def curve (T : Tangle X) : Fin (X.circles + X.arcs) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.addCases (fun i s => T.circ i (Circle.exp (2 * Real.pi * s))) T.arc

/-- The point of the skeleton with the parameter `s` on the curve `x`. -/
noncomputable def point (X : TangleSkeleton) (x : Fin (X.circles + X.arcs)) (s : ℝ) : X.Point :=
  Fin.addCases (motive := fun _ => X.Point) (fun i => .inl (i, Circle.exp (2 * Real.pi * s)))
    (fun j => .inr (j, projIcc 0 1 zero_le_one s)) x

/-- Every point of the skeleton has a parameter on one of the curves. -/
theorem exists_point_eq (p : X.Point) :
    ∃ x, ∃ s ∈ window (relPer X.circles X.arcs) x, point X x s = p := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · refine ⟨Fin.castAdd _ i, (2 * Real.pi)⁻¹ * Complex.arg z, by simp [window, relPer], ?_⟩
    rw [point, Fin.addCases_left, mul_inv_cancel_left₀ (by positivity), Circle.exp_arg]
  · refine ⟨Fin.natAdd _ j, s, by simp [window, relPer], ?_⟩
    rw [point, Fin.addCases_right, projIcc_val]

/-- Two parameters name the same point exactly when they are the same parameter of a system of
curves. -/
theorem point_eq_iff {x y : Fin (X.circles + X.arcs)} {s s' : ℝ}
    (hs : s ∈ window (relPer X.circles X.arcs) x) (hs' : s' ∈ window (relPer X.circles X.arcs) y) :
    point X x s = point X y s' ↔ SameParam (relPer X.circles X.arcs) x y s s' := by
  revert hs hs'
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;>
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) y <;> intro hs hs'
  · have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [point, Fin.addCases_left, SameParam, relPer, Sum.inl.injEq, Prod.mk.injEq,
      (Fin.castAdd_injective _ _).eq_iff, Circle.exp_eq_exp, true_and]
    refine and_congr_right fun _ => ⟨fun ⟨m, hm⟩ => Or.inr ⟨-m, ?_⟩, ?_⟩
    · refine mul_left_cancel₀ hpi ?_
      push_cast
      linear_combination -hm
    · rintro (rfl | ⟨m, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨-m, by push_cast; ring⟩
  · simp [point, SameParam, Fin.ext_iff]
    omega
  · simp [point, SameParam, Fin.ext_iff]
    omega
  · simp only [window, relPer, Fin.addCases_right, Bool.false_eq_true, if_false] at hs hs'
    simp only [point, Fin.addCases_right, SameParam, relPer, Sum.inr.injEq, Prod.mk.injEq,
      (Fin.natAdd_injective _ _).eq_iff, Bool.false_eq_true, false_and, or_false]
    exact and_congr_right fun _ => ⟨fun h =>
      (strictMonoOn_projIcc zero_le_one |>.injOn hs hs' h).symm, fun h => h ▸ rfl⟩

/-- The point of the tangle with a given parameter. -/
theorem toFun_point (T : Tangle X) {x : Fin (X.circles + X.arcs)} {s : ℝ}
    (hs : s ∈ window (relPer X.circles X.arcs) x) : T.toFun (point X x s) = curve T x s := by
  revert hs
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> intro hs
  · simp [point, curve, Tangle.toFun]
  · simp only [window, relPer, Fin.addCases_right, Bool.false_eq_true, if_false] at hs
    simp [point, curve, Tangle.toFun, projIcc_of_mem _ hs]

/-- The velocity of a tangle at a point of a circle. -/
theorem velocity_exp (T : Tangle X) (i : Fin X.circles) (t : ℝ) :
    T.velocity (.inl (i, Circle.exp t)) = deriv (fun t => T.circ i (Circle.exp t)) t := by
  simp only [Tangle.velocity, ← Circle.exp_add]
  rw [deriv_comp_const_add (fun t => T.circ i (Circle.exp t)), add_zero]

/-- The velocity of a tangle vanishes nowhere. -/
theorem velocity_ne_zero (T : Tangle X) (p : X.Point) : T.velocity p ≠ 0 := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · rw [← Circle.exp_arg z, velocity_exp]
    exact T.circ_deriv_ne_zero i _
  · exact T.arc_deriv_ne_zero j s s.2

/-- The velocity of a curve of a tangle is a multiple of the velocity of the tangle. -/
theorem exists_deriv_curve (T : Tangle X) {x : Fin (X.circles + X.arcs)} {s : ℝ}
    (hs : s ∈ window (relPer X.circles X.arcs) x) :
    ∃ a : ℝ, a ≠ 0 ∧ deriv (curve T x) s = a • T.velocity (point X x s) := by
  revert hs
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> intro hs
  · refine ⟨2 * Real.pi, by positivity, ?_⟩
    simp only [point, curve, Fin.addCases_left, velocity_exp]
    exact deriv_comp_mul_left (2 * Real.pi) (fun t => T.circ i (Circle.exp t)) s
  · simp only [window, relPer, Fin.addCases_right, Bool.false_eq_true, if_false] at hs
    exact ⟨1, one_ne_zero, by simp [point, curve, Tangle.velocity, projIcc_of_mem _ hs]⟩

/-- The curves of a tangle are smooth. -/
theorem contDiff_curve (T : Tangle X) (x : Fin (X.circles + X.arcs)) :
    ContDiff ℝ ∞ (curve T x) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp only [curve, Fin.addCases_left]
    exact (T.circ_contDiff i).comp (contDiff_const.mul contDiff_id)
  · simp only [curve, Fin.addCases_right]
    exact T.arc_contDiff j

/-- The vector `(0, 1, 0)` is no multiple of a non-zero vector exactly when the shadow of that
vector is non-zero. -/
theorem forall_ne_smul_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    (∀ c : ℝ, (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ c • v) ↔ shadow v ≠ 0 := by
  have h0 : shadow v = 0 ↔ v 0 = 0 ∧ v 2 = 0 := by
    rw [← WithLp.ofLp_eq_zero, funext_iff, Fin.forall_fin_two]
    simp [shadow]
  constructor
  · intro h h'
    obtain ⟨h1, h2⟩ := h0.1 h'
    have h3 : v 1 ≠ 0 := fun h3 => hv (by ext i; fin_cases i <;> simp [h1, h2, h3])
    exact h (v 1)⁻¹ (by ext i; fin_cases i <;> simp [h1, h2, h3])
  · intro h c hc
    have h1 : 1 = c * v 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hc
    have h2 : 0 = c * v 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hc
    have h3 : 0 = c * v 2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hc
    have hc0 : c ≠ 0 := fun hc0 => one_ne_zero (h1.trans (by rw [hc0, zero_mul]))
    exact h (h0.2 ⟨(mul_eq_zero.1 h2.symm).resolve_left hc0,
      (mul_eq_zero.1 h3.symm).resolve_left hc0⟩)

/-- Of two different points of a tangle with one shadow, one passes over the other. -/
theorem passesOver_or (T : Tangle X) {p q : X.Point} (h : shadow (T.toFun p) = shadow (T.toFun q))
    (hne : p ≠ q) : T.PassesOver p q ∨ T.PassesOver q p := by
  obtain ⟨h0, h2⟩ := shadow_eq_iff.1 h
  have hpq : T.projection p = T.projection q := Prod.ext h0 h2
  have h1 : T.toFun p 1 ≠ T.toFun q 1 := fun h1 => hne (T.injective (by
    ext i
    fin_cases i
    exacts [h0, h1, h2]))
  exact (lt_or_gt_of_ne h1).imp (fun h => ⟨hpq, h⟩) fun h => ⟨hpq.symm, h⟩

/-- Two points of which one passes over the other have one shadow. -/
theorem shadow_eq_of_passesOver {T : Tangle X} {p q : X.Point} (h : T.PassesOver p q) :
    shadow (T.toFun p) = shadow (T.toFun q) :=
  shadow_eq_iff.2 (Prod.ext_iff.1 h.1)

/-- General position of a tangle in terms of its points: the projection along the `y`-axis has no
vertical velocities, no tangencies and no triple points. -/
theorem isInGeneralPosition_iff_point (T : Tangle X) :
    T.IsInGeneralPosition ↔ (∀ p, shadow (T.velocity p) ≠ 0) ∧
      (∀ p q, shadow (T.toFun p) = shadow (T.toFun q) → p ≠ q →
        LinearIndependent ℝ ![shadow (T.velocity p), shadow (T.velocity q)]) ∧
      ∀ p q r, shadow (T.toFun p) = shadow (T.toFun q) → shadow (T.toFun q) = shadow (T.toFun r) →
        p = q ∨ q = r ∨ p = r := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p q he hne => ?_, fun p q r he he' => ?_⟩
    · refine (forall_ne_smul_iff (velocity_ne_zero T p)).1 ?_
      rcases p with ⟨i, z⟩ | ⟨j, s⟩
      · rw [← Circle.exp_arg z, velocity_exp]
        exact h.circ_regular i _
      · exact h.arc_regular j s s.2
    · rw [linearIndependent_shadow_iff]
      rcases passesOver_or T he hne with h' | h'
      · exact h.transverse p q h'
      · exact fun e => h.transverse q p h' (by linarith)
    · by_contra! hne
      rcases passesOver_or T he hne.1 with h1 | h1 <;>
        rcases passesOver_or T he' hne.2.1 with h2 | h2 <;>
          rcases passesOver_or T (he.trans he') hne.2.2 with h3 | h3
      all_goals first
        | exact h.no_triple _ _ _ h1 h2
        | exact h.no_triple _ _ _ h2 h1
        | exact h.no_triple _ _ _ h1 h3
        | exact h.no_triple _ _ _ h3 h1
        | exact h.no_triple _ _ _ h2 h3
        | exact h.no_triple _ _ _ h3 h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i t => ?_, fun j s hs => ?_, fun p q h => ?_, fun p q r h h' => ?_⟩
    · rw [← velocity_exp]
      exact (forall_ne_smul_iff (velocity_ne_zero T _)).2 (h1 _)
    · exact (forall_ne_smul_iff (velocity_ne_zero T (.inr (j, ⟨s, hs⟩)))).2 (h1 _)
    · exact (linearIndependent_shadow_iff _ _).1 (h2 p q (shadow_eq_of_passesOver h)
        (fun e => h.2.ne (by rw [e])))
    · rcases h3 p q r (shadow_eq_of_passesOver h) (shadow_eq_of_passesOver h') with e | e | e
      · exact h.2.ne (by rw [e])
      · exact h'.2.ne (by rw [e])
      · exact (h.2.trans h'.2).ne (by rw [e])

/-- A tangle is in general position exactly when the shadows of its circles and arcs under the
projection of `ℝ³` to the plane are regular, for either orientation of `ℝ³`. -/
theorem isInGeneralPosition_iff (T : Tangle X)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    T.IsInGeneralPosition ↔
      IsRegularOverOn o shadow (curve T) (relPer X.circles X.arcs) univ := by
  rw [isInGeneralPosition_iff_point, isRegularOverOn_iff o (contDiff_curve T)]
  refine and_congr ⟨fun h x s hs _ => ?_, fun h p => ?_⟩ (and_congr
    ⟨fun h x y s hs s' hs' _ he hne => ?_, fun h p q he hne => ?_⟩
    ⟨fun h x y z s hs s' hs' s'' hs'' _ he he' => ?_, fun h p q r he he' => ?_⟩)
  · obtain ⟨a, ha, e⟩ := exists_deriv_curve T hs
    rw [e, shadow_smul]
    exact smul_ne_zero ha (h _)
  · obtain ⟨x, s, hs, rfl⟩ := exists_point_eq p
    obtain ⟨a, -, e⟩ := exists_deriv_curve T hs
    have h' := h x s hs trivial
    rw [e, shadow_smul] at h'
    exact right_ne_zero_of_smul h'
  · obtain ⟨a, ha, e⟩ := exists_deriv_curve T hs
    obtain ⟨b, hb, e'⟩ := exists_deriv_curve T hs'
    rw [← toFun_point T hs, ← toFun_point T hs'] at he
    have h' := h _ _ he (mt (point_eq_iff hs hs').1 hne)
    rw [linearIndependent_shadow_iff] at h' ⊢
    rw [e, e']
    refine fun h'' => h' (mul_left_cancel₀ (mul_ne_zero ha hb) ?_)
    simp only [PiLp.smul_apply, smul_eq_mul] at h''
    linear_combination h''
  · obtain ⟨x, s, hs, rfl⟩ := exists_point_eq p
    obtain ⟨y, s', hs', rfl⟩ := exists_point_eq q
    obtain ⟨a, ha, e⟩ := exists_deriv_curve T hs
    obtain ⟨b, hb, e'⟩ := exists_deriv_curve T hs'
    rw [toFun_point T hs, toFun_point T hs'] at he
    have h' := h x y s hs s' hs' trivial he (mt (point_eq_iff hs hs').2 hne)
    rw [e, e', linearIndependent_shadow_iff] at h'
    rw [linearIndependent_shadow_iff]
    refine fun h'' => h' ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination a * b * h''
  · rw [← toFun_point T hs, ← toFun_point T hs'] at he
    rw [← toFun_point T hs', ← toFun_point T hs''] at he'
    rw [← point_eq_iff hs hs', ← point_eq_iff hs' hs'', ← point_eq_iff hs hs'']
    exact h _ _ _ he he'
  · obtain ⟨x, s, hs, rfl⟩ := exists_point_eq p
    obtain ⟨y, s', hs', rfl⟩ := exists_point_eq q
    obtain ⟨z, s'', hs'', rfl⟩ := exists_point_eq r
    rw [toFun_point T hs, toFun_point T hs'] at he
    rw [toFun_point T hs', toFun_point T hs''] at he'
    rw [point_eq_iff hs hs', point_eq_iff hs' hs'', point_eq_iff hs hs'']
    exact h x y z s hs s' hs' s'' hs'' trivial he he'

end Published2.Links.RegularShadow
