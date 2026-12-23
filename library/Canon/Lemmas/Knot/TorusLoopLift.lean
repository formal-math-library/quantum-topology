/-
Closed curves on the boundary torus of a tube: lifts to the coordinates of the tube, the two
winding numbers, and the homotopy to a standard curve.
-/
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.AnnulusWinding
import Canon.Lemmas.Topology.CircleDegree

/-!
# Closed curves on the boundary torus of a tube

Let `T` be a tube around a link.  A closed curve on the `i`-th boundary torus has the form
`t ↦ T i (θ t, e^{iφ t})` for continuous real functions `θ` and `φ`, which after one period have
advanced by `2πa` and `2πb` for integers `a` and `b`: the curve runs `a` times along the component
and `b` times around it.

* `Complex.increment_eq_of_family`: along a continuous family of closed curves in the punctured
  plane, the increment of a logarithm over one period does not change.
* `Knot.Tube.angle_increment_eq`, `Knot.Tube.disc_increment_eq`: along a continuous family of
  closed curves in the image of a parametrization of a tube, the increment of the circle
  coordinate does not change, and if the family avoids the core, neither does the increment of
  the logarithm of the disc coordinate.
* `Knot.Tube.exists_lift_of_mem_boundaryTorus`: the lifts `θ` and `φ` of a closed curve on a
  boundary torus.
* `Knot.Tube.exists_homotopy_of_lift`: the straight homotopy on the torus from
  `t ↦ T i (θ t, e^{iφ t})` to the standard curve `t ↦ T i (a t, e^{ibt})`.
-/

open scoped Manifold ContDiff Real

namespace Complex

/-- Along a continuous family `t ↦ H (s, t)` of `2π`-periodic loops in the punctured plane, the
increment over one period of a continuous logarithm of the loop does not depend on `s`: if
`H (0, t) = exp (ℓ₀ t)` and `H (1, t) = exp (ℓ₁ t)`, then `ℓ₀ (2π) - ℓ₀ 0 = ℓ₁ (2π) - ℓ₁ 0`. -/
theorem increment_eq_of_family (H : ℝ × ℝ → ℂ) (hH : Continuous H) (hne : ∀ p, H p ≠ 0)
    (hper : ∀ s t, H (s, t + 2 * π) = H (s, t)) {ℓ₀ ℓ₁ : ℝ → ℂ} (h₀ : Continuous ℓ₀)
    (h₁ : Continuous ℓ₁) (hstart : ∀ t, H (0, t) = Complex.exp (ℓ₀ t))
    (hend : ∀ t, H (1, t) = Complex.exp (ℓ₁ t)) :
    ℓ₀ (2 * π) - ℓ₀ 0 = ℓ₁ (2 * π) - ℓ₁ 0 := by
  have hbase : Complex.exp (Complex.log (H (0, 0))) = (⟨H, hH⟩ : C(ℝ × ℝ, ℂ)) (0, 0) :=
    Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ))
      (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := Complex.log (H (0, 0))) hbase
      (fun a => by simpa using hne a)
  have hF' : ∀ p, Complex.exp (F p) = H p := fun p => congrFun hF p
  have hD : Continuous fun s : ℝ => F (s, 2 * π) - F (s, 0) := by fun_prop
  have hDint : ∀ s : ℝ, ∃ k : ℤ, F (s, 2 * π) - F (s, 0) = k * (2 * π * Complex.I) := by
    intro s
    have : Complex.exp (F (s, 2 * π)) = Complex.exp (F (s, 0)) := by
      rw [hF', hF']
      simpa using hper s 0
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
    exact ⟨k, by rw [hk]; ring⟩
  have hD01 := eq_of_continuous_of_forall_exists_int_mul hD hDint 0 1
  have key : ∀ (s : ℝ) (ℓ : ℝ → ℂ), Continuous ℓ → (∀ t, H (s, t) = Complex.exp (ℓ t)) →
      F (s, 2 * π) - F (s, 0) = ℓ (2 * π) - ℓ 0 := by
    intro s ℓ hℓ hs
    have hG : Continuous fun t : ℝ => F (s, t) - ℓ t := by fun_prop
    have hGint : ∀ t : ℝ, ∃ j : ℤ, F (s, t) - ℓ t = j * (2 * π * Complex.I) := by
      intro t
      have h1 : Complex.exp (F (s, t)) = Complex.exp (ℓ t) := by rw [hF', hs]
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
      exact ⟨j, by rw [hj]; ring⟩
    have hG1 := eq_of_continuous_of_forall_exists_int_mul hG hGint (2 * π) 0
    linear_combination hG1
  rw [← key 0 ℓ₀ h₀ hstart, ← key 1 ℓ₁ h₁ hend]
  exact hD01

end Complex

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The boundary tori of a tube lie in the images of its parametrizations. -/
theorem boundaryTorus_subset_range (T : Tube L) (i : Fin n) :
    T.boundaryTorus i ⊆ Set.range (T i) := by
  rintro x ⟨p, -, rfl⟩
  exact Set.mem_range_self p

/-- The boundary tori of a tube do not meet the components of the link. -/
theorem notMem_range_of_mem_boundaryTorus (T : Tube L) (i : Fin n) {x : M}
    (hx : x ∈ T.boundaryTorus i) : x ∉ Set.range (L i) := by
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  rintro ⟨s, hs⟩
  rw [← T.core i s] at hs
  have h := (T.injective hs).2.1
  rw [← h] at hw
  simp at hw

/-- Along a continuous family of closed curves in the image of the `i`-th parametrization of a
tube, the increment of the circle coordinate over one period does not change: if the curves at
`s = 0` and `s = 1` have the continuous circle coordinates `θ₀` and `θ₁`, then
`θ₀ (2π) - θ₀ 0 = θ₁ (2π) - θ₁ 0`. -/
theorem angle_increment_eq (T : Tube L) (i : Fin n) {H : ℝ × ℝ → M} (hH : Continuous H)
    (hper : ∀ s t, H (s, t + 2 * π) = H (s, t)) (hmem : ∀ p, H p ∈ Set.range (T i))
    {θ₀ θ₁ : ℝ → ℝ} (h₀ : Continuous θ₀) (h₁ : Continuous θ₁)
    (hstart : ∀ t, ∃ w, H (0, t) = T i (θ₀ t, w)) (hend : ∀ t, ∃ w, H (1, t) = T i (θ₁ t, w)) :
    θ₀ (2 * π) - θ₀ 0 = θ₁ (2 * π) - θ₁ 0 := by
  set G : ℝ × ℝ → ℂ := fun p => ((T.angleCoord i ⟨H p, hmem p⟩ : Circle) : ℂ) with hG
  have hGc : Continuous G :=
    continuous_subtype_val.comp ((T.continuous_angleCoord i).comp (hH.subtype_mk _))
  have hval : ∀ (p : ℝ × ℝ) (θ : ℝ) (w : ℂ), H p = T i (θ, w) →
      G p = Complex.exp ((θ : ℂ) * Complex.I) := by
    intro p θ w h
    have e : (⟨H p, hmem p⟩ : Set.range (T i)) = T.rangeMap i (θ, w) := Subtype.ext h
    simp only [hG]
    rw [e, angleCoord_rangeMap, Circle.coe_exp]
  have h := Complex.increment_eq_of_family G hGc (fun p => Circle.coe_ne_zero _)
    (fun s t => by simp only [hG]; congr 3; exact hper s t)
    (ℓ₀ := fun t => (θ₀ t : ℂ) * Complex.I) (ℓ₁ := fun t => (θ₁ t : ℂ) * Complex.I)
    (by fun_prop) (by fun_prop)
    (fun t => by obtain ⟨w, hw⟩ := hstart t; exact hval _ _ _ hw)
    (fun t => by obtain ⟨w, hw⟩ := hend t; exact hval _ _ _ hw)
  have h' : ((θ₀ (2 * π) - θ₀ 0 : ℝ) : ℂ) * Complex.I =
      ((θ₁ (2 * π) - θ₁ 0 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination h
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h'

/-- Along a continuous family of closed curves in the image of the `i`-th parametrization of a
tube that avoids the `i`-th component, the increment over one period of a continuous logarithm of
the disc coordinate does not change. -/
theorem disc_increment_eq (T : Tube L) (i : Fin n) {H : ℝ × ℝ → M} (hH : Continuous H)
    (hper : ∀ s t, H (s, t + 2 * π) = H (s, t)) (hmem : ∀ p, H p ∈ Set.range (T i))
    (hne : ∀ p, H p ∉ Set.range (L i)) {ℓ₀ ℓ₁ : ℝ → ℂ} (h₀ : Continuous ℓ₀) (h₁ : Continuous ℓ₁)
    (hstart : ∀ t, ∃ θ : ℝ, H (0, t) = T i (θ, Complex.exp (ℓ₀ t)))
    (hend : ∀ t, ∃ θ : ℝ, H (1, t) = T i (θ, Complex.exp (ℓ₁ t))) :
    ℓ₀ (2 * π) - ℓ₀ 0 = ℓ₁ (2 * π) - ℓ₁ 0 := by
  set G : ℝ × ℝ → ℂ := fun p => T.discCoord i ⟨H p, hmem p⟩ with hG
  have hGc : Continuous G := (T.continuous_discCoord i).comp (hH.subtype_mk _)
  have hval : ∀ (p : ℝ × ℝ) (θ : ℝ) (w : ℂ), H p = T i (θ, w) → G p = w := by
    intro p θ w h
    have e : (⟨H p, hmem p⟩ : Set.range (T i)) = T.rangeMap i (θ, w) := Subtype.ext h
    simp only [hG]
    rw [e, discCoord_rangeMap]
  exact Complex.increment_eq_of_family G hGc (fun p => T.discCoord_ne_zero i _ (hne p))
    (fun s t => by simp only [hG]; congr 2; exact hper s t) h₀ h₁
    (fun t => by obtain ⟨θ, hθ⟩ := hstart t; exact hval _ _ _ hθ)
    (fun t => by obtain ⟨θ, hθ⟩ := hend t; exact hval _ _ _ hθ)

/-- A closed curve on the `i`-th boundary torus of a tube has continuous coordinates: it is
`t ↦ T i (θ t, e^{iφ t})` for continuous real functions `θ` and `φ` that advance by `2πa` and
`2πb` over one period, for integers `a` and `b`. -/
theorem exists_lift_of_mem_boundaryTorus (T : Tube L) (i : Fin n) {c : ℝ → M} (hc : Continuous c)
    (hper : Function.Periodic c (2 * π)) (hmem : ∀ t, c t ∈ T.boundaryTorus i) :
    ∃ (θ φ : ℝ → ℝ) (a b : ℤ), Continuous θ ∧ Continuous φ ∧
      (∀ t, c t = T i (θ t, Complex.exp ((φ t : ℂ) * Complex.I))) ∧
      (∀ t, θ (t + 2 * π) = θ t + a * (2 * π)) ∧ ∀ t, φ (t + 2 * π) = φ t + b * (2 * π) := by
  have hr : ∀ t, c t ∈ Set.range (T i) := fun t => T.boundaryTorus_subset_range i (hmem t)
  set v : ℝ → Set.range (T i) := fun t => ⟨c t, hr t⟩ with hv
  have hvc : Continuous v := hc.subtype_mk _
  have hvper : ∀ t, v (t + 2 * π) = v t := fun t => Subtype.ext (hper t)
  have hnorm : ∀ t, ‖T.discCoord i (v t)‖ = 1 := by
    intro t
    obtain ⟨p, ⟨-, hp⟩, hpc⟩ := hmem t
    have e : v t = T.rangeMap i p := Subtype.ext hpc.symm
    rw [e, discCoord_rangeMap]
    simpa using hp
  let g₁ : C(ℝ, Circle) := ⟨fun t => T.angleCoord i (v t), (T.continuous_angleCoord i).comp hvc⟩
  let g₂ : C(ℝ, Circle) := ⟨fun t => ⟨T.discCoord i (v t), mem_sphere_zero_iff_norm.2 (hnorm t)⟩,
    ((T.continuous_discCoord i).comp hvc).subtype_mk _⟩
  obtain ⟨e₁, he₁⟩ := Circle.exp_surjective (g₁ 0)
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g₁ (0 : ℝ)
    e₁ he₁
  obtain ⟨e₂, he₂⟩ := Circle.exp_surjective (g₂ 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g₂ (0 : ℝ)
    e₂ he₂
  have hΘ' : ∀ t, Circle.exp (Θ t) = T.angleCoord i (v t) := fun t => congrFun hΘ t
  have hΦ' : ∀ t, Complex.exp ((Φ t : ℂ) * Complex.I) = T.discCoord i (v t) := by
    intro t
    have h : ((Circle.exp (Φ t) : Circle) : ℂ) = ((g₂ t : Circle) : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ)) (congrFun hΦ t)
    rw [Circle.coe_exp] at h
    exact h
  obtain ⟨a, ha⟩ := Circle.exists_int_of_exp_eq (F := fun t => Θ (t + 2 * π)) (G := Θ)
    (by fun_prop) Θ.continuous (fun t => by rw [hΘ', hΘ', hvper])
  obtain ⟨b, hb⟩ := Circle.exists_int_of_exp_eq (F := fun t => Φ (t + 2 * π)) (G := Φ)
    (by fun_prop) Φ.continuous (fun t => by
      apply Circle.ext
      rw [Circle.coe_exp, Circle.coe_exp, hΦ', hΦ', hvper])
  refine ⟨Θ, Φ, a, b, Θ.continuous, Φ.continuous, fun t => ?_, ha, hb⟩
  obtain ⟨p, -, hpc⟩ := hmem t
  have e : v t = T.rangeMap i p := Subtype.ext hpc.symm
  have h1 : Circle.exp (Θ t) = Circle.exp p.1 := by rw [hΘ', e, angleCoord_rangeMap]
  have h2 : Complex.exp ((Φ t : ℂ) * Complex.I) = p.2 := by rw [hΦ', e, discCoord_rangeMap]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  rw [h2, ← hpc, show Θ t = p.1 + k * (2 * π) by linarith, T.periodic_int]

/-- The straight homotopy, in the coordinates of a tube, from the closed curve
`t ↦ T i (θ t, e^{iφ t})` on the `i`-th boundary torus to the standard curve
`t ↦ T i (a t, e^{ibt})`, where `θ` and `φ` advance by `2πa` and `2πb` over one period: a
continuous family of closed curves on the torus. -/
theorem exists_homotopy_of_lift (T : Tube L) (i : Fin n) {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) {a b : ℤ} (ha : ∀ t, θ (t + 2 * π) = θ t + a * (2 * π))
    (hb : ∀ t, φ (t + 2 * π) = φ t + b * (2 * π)) :
    ∃ H : ℝ × ℝ → M, Continuous H ∧ (∀ s t, H (s, t + 2 * π) = H (s, t)) ∧
      (∀ s t, H (s, t) ∈ T.boundaryTorus i) ∧
      (∀ t, H (0, t) = T i (θ t, Complex.exp ((φ t : ℂ) * Complex.I))) ∧
      ∀ t, H (1, t) = T i ((a : ℝ) * t, Complex.exp ((((b : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  refine ⟨fun p => T i ((1 - p.1) * θ p.2 + p.1 * ((a : ℝ) * p.2),
    Complex.exp ((((1 - p.1) * φ p.2 + p.1 * ((b : ℝ) * p.2) : ℝ) : ℂ) * Complex.I)),
    ?_, fun s t => ?_, fun s t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (T.continuous i).comp (by fun_prop)
  · simp only
    rw [ha, hb]
    have e1 : (1 - s) * (θ t + a * (2 * π)) + s * ((a : ℝ) * (t + 2 * π)) =
        (1 - s) * θ t + s * ((a : ℝ) * t) + a * (2 * π) := by ring
    have e2 : Complex.exp ((((1 - s) * (φ t + b * (2 * π)) + s * ((b : ℝ) * (t + 2 * π)) : ℝ) : ℂ)
        * Complex.I) = Complex.exp ((((1 - s) * φ t + s * ((b : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      have : (((1 - s) * (φ t + b * (2 * π)) + s * ((b : ℝ) * (t + 2 * π)) : ℝ) : ℂ) * Complex.I =
          (((1 - s) * φ t + s * ((b : ℝ) * t) : ℝ) : ℂ) * Complex.I +
            (b : ℂ) * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e1, e2, T.periodic_int]
  · exact ⟨_, ⟨Set.mem_univ _, by
      rw [mem_sphere_zero_iff_norm]
      exact Complex.norm_exp_ofReal_mul_I _⟩, rfl⟩
  · simp
  · simp

/-- A knot `t ↦ T i (t, z e^{ipt})` with `‖z‖ = 1` lies on the `i`-th boundary torus. -/
theorem carrier_subset_boundaryTorus_of_apply_eq (T : Tube L) (i : Fin n) (p : ℤ) {z : ℂ}
    (hz : ‖z‖ = 1) {c : Link (𝓡 3) M 1}
    (hc : ∀ t, c 0 t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) :
    c.carrier ⊆ T.boundaryTorus i := by
  intro x hx
  obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hx
  rw [Subsingleton.elim j 0, hc]
  refine ⟨_, ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
  rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A knot `t ↦ T i (t, z e^{ipt})` with `‖z‖ = 1` on the `i`-th boundary torus is isotopic to
the `i`-th component inside the `i`-th solid torus: the radius shrinks to zero. -/
theorem exists_isotopy_of_apply_eq (T : Tube L) (i : Fin n) (p : ℤ) {z : ℂ} (hz : ‖z‖ = 1)
    {c : Link (𝓡 3) M 1}
    (hc : ∀ t, c 0 t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) :
    ∃ F : ℝ → Link (𝓡 3) M 1,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => F p.1 0 p.2) ∧
        F 0 = c ∧ F 1 = L.component i ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1,
            (F u).carrier ⊆ T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  have hcz : c = T.longKnot i p z := by
    ext j t
    rw [Subsingleton.elim j 0, hc, longKnot_apply]
  have hn : ∀ r t : ℝ, ‖(r : ℂ) * z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)‖ = |r| := by
    intro r t
    rw [norm_mul, norm_mul, hz, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one, mul_one]
  have hρ : ContDiff ℝ ∞ fun u : ℝ => ((1 - u : ℝ) : ℂ) * z :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const
  refine ⟨fun u => T.longKnot i p (((1 - u : ℝ) : ℂ) * z), ?_, ?_, ?_, ?_⟩
  · exact T.isSmoothFamily_of_curves i (fun u => T.longKnot i p (((1 - u : ℝ) : ℂ) * z))
      (fun _ t => t)
      (fun u t => ((1 - u : ℝ) : ℂ) * z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))
      contDiff_snd (contDiff_mul_cexp p hρ) (fun u t => rfl) 0
  · rw [hcz]
    simp
  · simp only [sub_self, Complex.ofReal_zero, zero_mul]
    exact T.longKnot_zero i p
  · intro u hu x hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨_, ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rw [hn (1 - u) t, abs_le]
    constructor <;> linarith [hu.1, hu.2]

/-- The boundary tori of a tube lie in the closed solid tori. -/
theorem boundaryTorus_subset_image_closedBall (T : Tube L) (i : Fin n) :
    T.boundaryTorus i ⊆ T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) :=
  Set.image_mono (Set.prod_mono subset_rfl Metric.sphere_subset_closedBall)

/-- The components of a link lie in the closed solid tori of a tube. -/
theorem carrier_component_subset_image_closedBall (T : Tube L) (i : Fin n) :
    (L.component i).carrier ⊆ T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  intro x hx
  obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hx
  exact ⟨(t, 0), ⟨Set.mem_univ _, by simp⟩, T.core i t⟩

end Knot.Tube
