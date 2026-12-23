/-
Connections on the cylinder over a 3-manifold and their gauge transformations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge

/-!
# Connections on the cylinder

A connection on the trivial `SU(2)` bundle over `ℝ × M` is a form `φ dt + A`, the path of the pairs
`(φ, A)`, and a gauge transformation is a smooth map from `ℝ × M` to the unit quaternions.  The
paths of connections on `M` are the connections in temporal gauge, those with `φ = 0`.  Two of these
which start at one irreducible connection and are gauge equivalent on `ℝ × M` are equal.

## Main definitions

* `FurtherNotions.InstantonFloer.cylinderTransform e u X`: the transform of a connection.
* `FurtherNotions.InstantonFloer.timeCurvature e X`: the components of the curvature along the time.
* `FurtherNotions.InstantonFloer.IsTranslateEquivalent e X Y`: gauge equivalence up to a translation.

## Main results

* `FurtherNotions.InstantonFloer.timeCurvature_cylinderTransform`: the curvature is covariant.
* `FurtherNotions.InstantonFloer.IsTranslateEquivalent.exists_eq_translate`: uniqueness in temporal
  gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {u v : ℝ → M → ℍ[ℝ]} {X Y Z : PairPath M}

variable (e) in
/-- The transform `u⁻¹ X u + u⁻¹ du` of the connection `X = φ dt + A` on `ℝ × M`, the path of the
pairs `(φ, A)`, by a function `u` on `ℝ × M`. -/
def cylinderTransform (u : ℝ → M → ℍ[ℝ]) (X : PairPath M) : PairPath M := fun t =>
  (fun x => (u t x)⁻¹ * (X t).1 x * u t x + (u t x)⁻¹ * deriv (fun s => u s x) t,
    gaugeTransform e (u t) (X t).2)

variable (e) in
/-- The components `F_X (∂/∂t, e_a) = ∂A_a/∂t - (d_A φ)_a` of the curvature of the connection
`X = φ dt + A` on `ℝ × M`. -/
def timeCurvature (X : PairPath M) (t : ℝ) : Form M :=
  fun a x => deriv (fun s => (X s).2 a x) t - covDeriv e (X t).2 (X t).1 a x

variable (e) in
/-- The connection `Y` on `ℝ × M` is the transform of a translate of `X` in time by a gauge
transformation, a smooth map from `ℝ × M` to the unit quaternions. -/
def IsTranslateEquivalent (X Y : PairPath M) : Prop :=
  ∃ (c : ℝ) (u : ℝ → M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t x, ‖u t x‖ = 1) ∧
    Y = cylinderTransform e u fun t => X (t + c)

/-- In temporal gauge the curvature along the time is the derivative in time. -/
theorem timeCurvature_temporal (A : ℝ → Form M) (t : ℝ) (a : Fin 3) (x : M) :
    timeCurvature e (fun t => (0, A t)) t a x = deriv (fun s => A s a x) t := by
  rw [timeCurvature, covDeriv, show e.deriv a (0 : M → ℍ[ℝ]) x = 0 from deriv_of_const a 0 x]
  simp [Ring.lie_def]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slices of a gauge transformation of the cylinder are gauge transformations. -/
theorem mem_gaugeGroup_of_isSmoothFamily (hu : IsSmoothFamily u) (h : ∀ t x, ‖u t x‖ = 1) (t : ℝ) :
    u t ∈ gaugeGroup M :=
  ⟨contMDiff_slice hu t, h t⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of the conjugate of a gauge transformation. -/
theorem familyTimeDeriv_star (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M) (t : ℝ)
    (x : M) : familyTimeDeriv (fun t x => star (u t x)) t x =
      -(star (u t x) * familyTimeDeriv u t x * star (u t x)) := by
  have h := congrFun₂ (familyTimeDeriv_mul (isSmoothFamily_star hu) hu) t x
  simp only [fun s => star_mul_of_mem_gaugeGroup (hug s)] at h
  rw [show familyTimeDeriv (fun (_ : ℝ) (_ : M) => (1 : ℍ[ℝ])) t x = 0 from deriv_const t _] at h
  have h' := congrArg (· * star (u t x)) h
  simp only [zero_mul, add_mul, mul_assoc, mul_star_of_mem_gaugeGroup (hug t), mul_one] at h'
  rw [← mul_assoc] at h'
  exact eq_neg_of_add_eq_zero_left h'.symm

/-- **The curvature is covariant**, in its components along the time. -/
theorem timeCurvature_cylinderTransform (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (h1 : IsSmoothFamily fun t => (X t).1) (h2 : ∀ a, IsSmoothFamily fun t => (X t).2 a) (t : ℝ)
    (a : Fin 3) (x : M) :
    timeCurvature e (cylinderTransform e u X) t a x =
      star (u t x) * timeCurvature e X t a x * u t x := by
  have hinv : ∀ s x, (u s x)⁻¹ = star (u s x) := fun s => inv_eq_star_of_mem_gaugeGroup (hug s)
  have hu2 : ∀ w : ℍ[ℝ], u t x * (star (u t x) * w) = w := fun w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup (hug t), one_mul]
  have hs := isSmoothFamily_star hu
  have hq := isSmoothFamily_familyTimeDeriv hu
  have hd : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → HasDerivAt (fun s => f s x)
      (familyTimeDeriv f t x) t := fun hf => hasDerivAt_familyTimeDeriv hf t x
  have hm : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (f t) x := fun hf =>
    (contMDiff_slice hf t x).mdifferentiableAt (by simp)
  have hT : deriv (fun s => star (u s x) * (X s).2 a x * u s x + star (u s x) * e.deriv a (u s) x)
      t = _ := ((((hd hs).mul (hd (h2 a))).mul (hd hu)).add
        ((hd hs).mul (hd (isSmoothFamily_familyFrameDeriv (e := e) hu a)))).deriv
  have hF : e.deriv a (fun y => star (u t y) * (X t).1 y * u t y +
      star (u t y) * familyTimeDeriv u t y) x = _ :=
    e.deriv_fun_add a (((hm hs).mul (hm h1)).mul (hm hu)) ((hm hs).mul (hm hq))
  have hF1 : e.deriv a (fun y => star (u t y) * (X t).1 y * u t y) x = _ :=
    e.deriv_fun_mul a ((hm hs).mul (hm h1)) (hm hu)
  have hF2 : e.deriv a (fun y => star (u t y) * (X t).1 y) x = _ :=
    e.deriv_fun_mul a (hm hs) (hm h1)
  have hF3 : e.deriv a (fun y => star (u t y) * familyTimeDeriv u t y) x = _ :=
    e.deriv_fun_mul a (hm hs) (hm hq)
  rw [hF1, hF2, hF3, deriv_star_of_mem_gaugeGroup e (hug t)] at hF
  rw [familyTimeDeriv_star hu hug, show familyTimeDeriv (familyFrameDeriv e a u) t x =
    e.deriv a (familyTimeDeriv u t) x from (hasDerivAt_deriv_family (e := e) hu a t x).deriv] at hT
  simp only [timeCurvature, cylinderTransform, covDeriv, gaugeTransform, hinv]
  rw [hT]
  simp only [familyTimeDeriv] at hF ⊢
  rw [hF]
  simp only [Ring.lie_def, familyFrameDeriv, Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul,
    neg_mul, mul_assoc, hu2]
  abel

/-- Two gauge transformations of the cylinder one after the other are their product. -/
theorem cylinderTransform_mul (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hv : IsSmoothFamily v) (hvg : ∀ t, v t ∈ gaugeGroup M) (X : PairPath M) :
    cylinderTransform e (fun t x => u t x * v t x) X =
      cylinderTransform e v (cylinderTransform e u X) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (gaugeTransform_mul e (hug t) (hvg t) _)
  have h : deriv (fun s => u s x * v s x) t =
      deriv (fun s => u s x) t * v t x + u t x * deriv (fun s => v s x) t :=
    congrFun₂ (familyTimeDeriv_mul hu hv) t x
  have h1 : (u t x)⁻¹ * u t x = 1 := by
    rw [inv_eq_star_of_mem_gaugeGroup (hug t), star_mul_of_mem_gaugeGroup (hug t)]
  simp only [cylinderTransform, h, mul_inv_rev, mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (u t x)⁻¹ (u t x), h1, one_mul]
  abel

/-- The constant gauge transformation one does nothing. -/
theorem cylinderTransform_one (X : PairPath M) : cylinderTransform e (fun _ _ => 1) X = X := by
  funext t
  exact Prod.ext (funext fun x => by simp [cylinderTransform])
    (funext fun a => funext fun x => by simp [cylinderTransform, gaugeTransform, deriv_of_const])

omit [IsManifold (𝓡 3) ∞ M] in
/-- The translates of a smooth family are smooth. -/
theorem isSmoothFamily_translate (hu : IsSmoothFamily u) (c : ℝ) :
    IsSmoothFamily fun t => u (t + c) :=
  hu.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)

/-- The translate of a transform is the transform of the translate. -/
theorem cylinderTransform_translate (u : ℝ → M → ℍ[ℝ]) (X : PairPath M) (c t : ℝ) :
    cylinderTransform e u X (t + c) =
      cylinderTransform e (fun t => u (t + c)) (fun t => X (t + c)) t := by
  refine Prod.ext (funext fun x => ?_) rfl
  simp only [cylinderTransform]
  rw [deriv_comp_add_const (fun s => u s x) c t]

namespace IsTranslateEquivalent

/-- A connection on the cylinder is equivalent to itself. -/
theorem refl (X : PairPath M) : IsTranslateEquivalent e X X :=
  ⟨0, fun _ _ => 1, contMDiff_const, fun _ _ => norm_one, by simp [cylinderTransform_one]⟩

/-- Equivalence of connections on the cylinder is transitive. -/
theorem trans (h : IsTranslateEquivalent e X Y) (h' : IsTranslateEquivalent e Y Z) :
    IsTranslateEquivalent e X Z := by
  obtain ⟨c, u, hu, hu1, rfl⟩ := h
  obtain ⟨d, v, hv, hv1, rfl⟩ := h'
  refine ⟨d + c, fun t x => u (t + d) x * v t x,
    isSmoothFamily_mul (isSmoothFamily_translate hu d) hv,
    fun t x => by rw [norm_mul, hu1, hv1, one_mul], ?_⟩
  rw [cylinderTransform_mul (isSmoothFamily_translate hu d)
    (fun t => mem_gaugeGroup_of_isSmoothFamily hu hu1 _) hv
    (mem_gaugeGroup_of_isSmoothFamily hv hv1)]
  simp only [cylinderTransform_translate, add_assoc]

/-- Equivalence of connections on the cylinder is symmetric. -/
theorem symm (h : IsTranslateEquivalent e X Y) : IsTranslateEquivalent e Y X := by
  obtain ⟨c, u, hu, hu1, rfl⟩ := h
  have hg := mem_gaugeGroup_of_isSmoothFamily hu hu1
  refine ⟨-c, fun t x => star (u (t + -c) x),
    isSmoothFamily_translate (isSmoothFamily_star hu) (-c),
    fun t x => by rw [norm_star, hu1], ?_⟩
  simp only [cylinderTransform_translate, add_assoc]
  rw [← cylinderTransform_mul (isSmoothFamily_translate hu (-c)) (fun t => hg _)
    (isSmoothFamily_translate (isSmoothFamily_star hu) (-c)) (fun t => star_mem_gaugeGroup (hg _))]
  simp only [mul_star_of_mem_gaugeGroup (hg _), cylinderTransform_one]
  simp

/-- **Uniqueness in temporal gauge**: two equivalent paths of connections which start at one
irreducible connection are translates of each other. -/
theorem exists_eq_translate {A B : ℝ → Form M} {α : Form M}
    (h : IsTranslateEquivalent e (fun t => (0, A t)) fun t => (0, B t)) (hα : IsIrreducible e α)
    (hA : ∀ a x, Tendsto (fun t => A t a x) atBot (𝓝 (α a x)))
    (hB : ∀ a x, Tendsto (fun t => B t a x) atBot (𝓝 (α a x))) :
    ∃ c : ℝ, B = fun t => A (t + c) := by
  obtain ⟨c, u, hu, hu1, h⟩ := h
  have hconst : ∀ t, u t = u 0 := fun t => funext fun x => by
    refine is_const_of_deriv_eq_zero (f := fun s => u s x)
      ((contDiff_time hu x).differentiable (by simp)) (fun s => ?_) t 0
    have h1 := congrFun (congrArg Prod.fst (congrFun h s)) x
    simp only [cylinderTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero fun h0 => by simpa [h0] using hu1 s x)
  have hBA : ∀ t, B t = gaugeTransform e (u 0) (A (t + c)) := fun t => by
    rw [← hconst t]
    exact congrArg Prod.snd (congrFun h t)
  have hfix : gaugeTransform e (u 0) α = α := funext fun a => funext fun x => by
    refine tendsto_nhds_unique ?_ (hB a x)
    simp only [hBA, gaugeTransform]
    exact ((((hA a x).comp (tendsto_atBot_add_const_right _ c tendsto_id)).const_mul _).mul_const
      _).add_const _
  refine ⟨c, funext fun t => (hBA t).trans ?_⟩
  rcases hα _ (mem_gaugeGroup_of_isSmoothFamily hu hu1 0) hfix with h1 | h1 <;> rw [h1] <;>
    funext a x
  · simp [gaugeTransform, show e.deriv a (1 : M → ℍ[ℝ]) x = 0 from deriv_of_const a 1 x]
  · simp [gaugeTransform, show e.deriv a (-1 : M → ℍ[ℝ]) x = 0 from deriv_of_const a (-1) x]

end IsTranslateEquivalent

end FurtherNotions.InstantonFloer

end
