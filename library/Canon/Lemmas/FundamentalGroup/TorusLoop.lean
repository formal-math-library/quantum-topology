/-
Loops traced on a torus in a space: the classes of the coordinate circles commute.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Loops on a torus

A continuous map `F` of the plane into a space `X` that is periodic of period `1` in each variable
is a map of a torus into `X`.  The straight segment from a point `x` to `x + (p, q)`, with `p` and
`q` integers, is sent by `F` to a loop at `F x`, and because the plane is simply connected the
class of this loop depends additively on `(p, q)`.

* `FundamentalGroup.planePath`: the image of a path of the plane.
* `FundamentalGroup.gridLoop`: the loop `t ↦ F (x + t • (p, q))`.
* `FundamentalGroup.gridLoop_add`: the class of the `(p + p', q + q')` loop is the product of the
  classes of the `(p, q)` and `(p', q')` loops.
* `FundamentalGroup.gridLoop_commute`: any two of these classes commute.
* `FundamentalGroup.gridLoop_eq_zpow_mul_zpow`: the `(p, q)` class is the `p`-th power of the
  `(1, 0)` class times the `q`-th power of the `(0, 1)` class.
* `FundamentalGroup.gridLoop_transport`: moving the base point along the torus carries the
  `(p, q)` class to the `(p, q)` class.
* `FundamentalGroup.transport_of_freeHomotopy`: loops joined by a free homotopy are conjugate
  along the track of the base point.
* `FundamentalGroup.torus_commute`, `FundamentalGroup.torus_eq_zpow_mul_zpow`,
  `FundamentalGroup.torus_transport`: the same for a map of `Circle × Circle` and loops described
  by their values.
-/

open unitInterval

namespace FundamentalGroup

/-- A map of the plane with period `1` in each variable is invariant under every translation by
a vector with integer coordinates. -/
theorem plane_apply_add_int {X : Type*} {F : ℝ × ℝ → X} (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) (x : ℝ × ℝ) (p q : ℤ) :
    F (x + ((p : ℝ), (q : ℝ))) = F x := by
  have e₁ : ∀ v, Function.Periodic (fun u => F (u, v)) 1 := fun v u => h₁ u v
  have e₂ : ∀ u, Function.Periodic (fun v => F (u, v)) 1 := fun u v => h₂ u v
  have a₁ := ((e₁ (x.2 + q)).int_mul p) x.1
  have a₂ := ((e₂ x.1).int_mul q) x.2
  simp only [mul_one] at a₁ a₂
  show F (x.1 + p, x.2 + q) = F (x.1, x.2)
  rw [a₁, a₂]

variable {X : Type*} [TopologicalSpace X]

/-- Transport of a class along a path, on representatives: conjugation by the path. -/
theorem fundamentalGroupMulEquivOfPath_mk {x₀ x₁ : X} (δ : Path x₀ x₁) (γ : Path x₀ x₀) :
    fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans (γ.trans δ))) :=
  rfl

variable {F : ℝ × ℝ → X}

/-- The image under `F` of a path of the plane, as a path between the images of the end
points (which are named `y` and `y'`). -/
def planePath (hF : Continuous F) {a b : ℝ × ℝ} (c : Path a b) {y y' : X} (ha : F a = y)
    (hb : F b = y') : Path y y' where
  toFun t := F (c t)
  continuous_toFun := hF.comp c.continuous
  source' := by simp [ha]
  target' := by simp [hb]

@[simp]
theorem planePath_apply (hF : Continuous F) {a b : ℝ × ℝ} (c : Path a b) {y y' : X}
    (ha : F a = y) (hb : F b = y') (t : I) : planePath hF c ha hb t = F (c t) := rfl

/-- Two paths of the plane with the same end points have homotopic images. -/
theorem planePath_homotopic (hF : Continuous F) {a b : ℝ × ℝ} (c c' : Path a b) {y y' : X}
    (ha : F a = y) (hb : F b = y') :
    (planePath hF c ha hb).Homotopic (planePath hF c' ha hb) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic c c'
  refine ⟨{ toFun := fun p => F (H p)
            continuous_toFun := hF.comp H.continuous
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · show F (H (0, t)) = F (c t)
    rw [H.apply_zero]
    rfl
  · show F (H (1, t)) = F (c' t)
    rw [H.apply_one]
    rfl
  · show F (H (s, t)) = F (c t)
    rcases ht with rfl | rfl
    · rw [H.source, c.source]
    · rw [H.target, c.target]

/-- The image of a concatenation is the concatenation of the images. -/
theorem planePath_trans (hF : Continuous F) {a b d : ℝ × ℝ} (c : Path a b) (c' : Path b d)
    {y y' y'' : X} (ha : F a = y) (hb : F b = y') (hd : F d = y'') :
    planePath hF (c.trans c') ha hd = (planePath hF c ha hb).trans (planePath hF c' hb hd) := by
  ext t
  simp only [planePath_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- The image of the reversed path is the reversed image. -/
theorem planePath_symm (hF : Continuous F) {a b : ℝ × ℝ} (c : Path a b) {y y' : X}
    (ha : F a = y) (hb : F b = y') :
    planePath hF c.symm hb ha = (planePath hF c ha hb).symm := by
  ext t
  rfl

/-- Two paths of the plane with pointwise equal images give the same path. -/
theorem planePath_congr (hF : Continuous F) {a b a' b' : ℝ × ℝ} (c : Path a b) (c' : Path a' b')
    {y y' : X} (ha : F a = y) (hb : F b = y') (ha' : F a' = y) (hb' : F b' = y')
    (h : ∀ t, F (c t) = F (c' t)) : planePath hF c ha hb = planePath hF c' ha' hb' := by
  ext t
  exact h t

/-- The straight path between two points of the plane. -/
def planeSegment (a b : ℝ × ℝ) : Path a b where
  toFun t := a + (t : ℝ) • (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem planeSegment_apply (a b : ℝ × ℝ) (t : I) :
    planeSegment a b t = a + (t : ℝ) • (b - a) := rfl

/-- The loop `t ↦ F (x + t • (p, q))`, `t ∈ [0, 1]`, for a map `F` of the plane with period `1`
in each variable and integers `p`, `q`: it winds `p` times in the first direction of the torus
and `q` times in the second.  The base point `F x` is named `y`. -/
def gridLoop (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) (p q : ℤ) :
    Path y y :=
  planePath hF (planeSegment x (x + ((p : ℝ), (q : ℝ)))) hy
    ((plane_apply_add_int h₁ h₂ x p q).trans hy)

theorem gridLoop_apply (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) (p q : ℤ) (t : I) :
    gridLoop hF h₁ h₂ hy p q t = F (x.1 + t * p, x.2 + t * q) := by
  show F (x + (t : ℝ) • (x + ((p : ℝ), (q : ℝ)) - x)) = _
  congr 1
  ext <;> simp

/-- The class of the `(p + p', q + q')` loop on a torus is the product of the classes of the
`(p, q)` loop and of the `(p', q')` loop. -/
theorem gridLoop_add (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) (p q p' q' : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy (p + p') (q + q'))) =
      fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p q)) *
        fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p' q')) := by
  rw [mul_def]
  show Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk _).trans
    (Path.Homotopic.Quotient.mk _)
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  set m : ℝ × ℝ := x + ((p' : ℝ), (q' : ℝ)) with hm
  set e : ℝ × ℝ := x + (((p + p' : ℤ) : ℝ), ((q + q' : ℤ) : ℝ)) with he
  have hme : F m = y := (plane_apply_add_int h₁ h₂ x p' q').trans hy
  have hee : F e = y := (plane_apply_add_int h₁ h₂ x (p + p') (q + q')).trans hy
  have key : planePath hF (planeSegment m e) hme hee = gridLoop hF h₁ h₂ hy p q := by
    refine planePath_congr hF _ _ _ _ _ _ fun t => ?_
    have : planeSegment m e t =
        planeSegment x (x + ((p : ℝ), (q : ℝ))) t + ((p' : ℝ), (q' : ℝ)) := by
      simp only [planeSegment_apply, hm, he]
      ext <;> simp <;> ring
    rw [this, plane_apply_add_int h₁ h₂]
  have h := planePath_homotopic hF (planeSegment x e)
    ((planeSegment x m).trans (planeSegment m e)) hy hee
  rw [planePath_trans hF _ _ hy hme hee, key] at h
  exact h

/-- The `(0, 0)` loop on a torus is trivial. -/
theorem gridLoop_zero (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) :
    fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy 0 0)) = 1 := by
  have h := gridLoop_add hF h₁ h₂ hy 0 0 0 0
  simp only [add_zero] at h
  exact (mul_eq_left.1 h.symm)

/-- The classes of the loops on a torus, as a homomorphism from the lattice `ℤ × ℤ` to the
fundamental group at the base point. -/
noncomputable def gridHom (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) :
    Multiplicative (ℤ × ℤ) →* FundamentalGroup X y where
  toFun v := fromPath (Path.Homotopic.Quotient.mk
    (gridLoop hF h₁ h₂ hy (Multiplicative.toAdd v).1 (Multiplicative.toAdd v).2))
  map_one' := gridLoop_zero hF h₁ h₂ hy
  map_mul' _ _ := gridLoop_add hF h₁ h₂ hy _ _ _ _

/-- Any two loops on a torus have commuting classes. -/
theorem gridLoop_commute (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) (p q p' q' : ℤ) :
    Commute (fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p q)))
      (fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p' q'))) :=
  (Commute.all (Multiplicative.ofAdd ((p, q) : ℤ × ℤ))
    (Multiplicative.ofAdd ((p', q') : ℤ × ℤ))).map (gridHom hF h₁ h₂ hy)

/-- The class of the `(p, q)` loop on a torus is the `p`-th power of the class of the `(1, 0)`
loop times the `q`-th power of the class of the `(0, 1)` loop. -/
theorem gridLoop_eq_zpow_mul_zpow (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x : ℝ × ℝ} {y : X} (hy : F x = y) (p q : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p q)) =
      fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy 1 0)) ^ p *
        fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy 0 1)) ^ q := by
  have h : Multiplicative.ofAdd ((p, q) : ℤ × ℤ) =
      Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ p * Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ q := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  have h' := congrArg (gridHom hF h₁ h₂ hy) h
  rw [map_mul, map_zpow, map_zpow] at h'
  exact h'

/-- Moving the base point along the torus, from `F x` to `F x'` along the image of the straight
segment, carries the class of the `(p, q)` loop at `F x` to the class of the `(p, q)` loop at
`F x'`. -/
theorem gridLoop_transport (hF : Continuous F) (h₁ : ∀ u v, F (u + 1, v) = F (u, v))
    (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) {x x' : ℝ × ℝ} {y y' : X} (hy : F x = y)
    (hy' : F x' = y') (p q : ℤ) :
    fundamentalGroupMulEquivOfPath (planePath hF (planeSegment x x') hy hy')
        (fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy p q))) =
      fromPath (Path.Homotopic.Quotient.mk (gridLoop hF h₁ h₂ hy' p q)) := by
  rw [fundamentalGroupMulEquivOfPath_mk]
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.Homotopic.Quotient.eq]
  set v : ℝ × ℝ := ((p : ℝ), (q : ℝ)) with hv
  have hxv : F (x + v) = y := (plane_apply_add_int h₁ h₂ x p q).trans hy
  have hxv' : F (x' + v) = y' := (plane_apply_add_int h₁ h₂ x' p q).trans hy'
  have key : planePath hF (planeSegment (x + v) (x' + v)) hxv hxv' =
      planePath hF (planeSegment x x') hy hy' := by
    refine planePath_congr hF _ _ _ _ _ _ fun t => ?_
    have : planeSegment (x + v) (x' + v) t = planeSegment x x' t + v := by
      simp only [planeSegment_apply]
      ext <;> simp <;> ring
    rw [this, hv, plane_apply_add_int h₁ h₂]
  have h := planePath_homotopic hF
    ((planeSegment x x').symm.trans ((planeSegment x (x + v)).trans
      (planeSegment (x + v) (x' + v)))) (planeSegment x' (x' + v)) hy' hxv'
  rw [planePath_trans hF _ _ hy' hy hxv', planePath_trans hF _ _ hy hxv hxv', key,
    planePath_symm hF _ hy hy'] at h
  exact h

/-- Two loops joined by a free homotopy `K` (a continuous family of closed loops `K (r, ·)`)
are conjugate: carrying the class of the first loop along the track `r ↦ K (r, 0)` of the base
point gives the class of the second. -/
theorem transport_of_freeHomotopy (K : C(I × I, X)) (hK : ∀ r, K (r, 0) = K (r, 1))
    {y₀ y₁ : X} (γ₀ : Path y₀ y₀) (γ₁ : Path y₁ y₁) (δ : Path y₀ y₁)
    (h₀ : ∀ s, γ₀ s = K (0, s)) (h₁ : ∀ s, γ₁ s = K (1, s)) (hδ : ∀ r, δ r = K (r, 0)) :
    fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk γ₀)) =
      fromPath (Path.Homotopic.Quotient.mk γ₁) := by
  let F : ℝ × ℝ → X := fun x =>
    K (Set.projIcc 0 1 zero_le_one x.1, Set.projIcc 0 1 zero_le_one x.2)
  have hF : Continuous F := K.continuous.comp (by fun_prop)
  have hFI : ∀ r s : I, F ((r : ℝ), (s : ℝ)) = K (r, s) := by
    intro r s
    show K (Set.projIcc 0 1 zero_le_one (r : ℝ), Set.projIcc 0 1 zero_le_one (s : ℝ)) = K (r, s)
    rw [Set.projIcc_val, Set.projIcc_val]
  have ha : F (0, 0) = y₀ := by
    have := hFI 0 0
    simp only [Set.Icc.coe_zero] at this
    rw [this, ← h₀ 0, γ₀.source]
  have hb : F (0, 1) = y₀ := by
    have := hFI 0 1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at this
    rw [this, ← h₀ 1, γ₀.target]
  have hc : F (1, 1) = y₁ := by
    have := hFI 1 1
    simp only [Set.Icc.coe_one] at this
    rw [this, ← h₁ 1, γ₁.target]
  have hd : F (1, 0) = y₁ := by
    have := hFI 1 0
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at this
    rw [this, ← h₁ 0, γ₁.source]
  have e₁ : planePath hF (planeSegment (0, 0) (0, 1)) ha hb = γ₀ := by
    ext t
    rw [planePath_apply, h₀, ← hFI 0 t]
    congr 1
    ext <;> simp
  have e₂ : planePath hF (planeSegment (0, 1) (1, 1)) hb hc = δ := by
    ext t
    rw [planePath_apply, hδ, hK, ← hFI t 1]
    congr 1
    ext <;> simp
  have e₃ : planePath hF (planeSegment (0, 0) (1, 0)) ha hd = δ := by
    ext t
    rw [planePath_apply, hδ, ← hFI t 0]
    congr 1
    ext <;> simp
  have e₄ : planePath hF (planeSegment (1, 0) (1, 1)) hd hc = γ₁ := by
    ext t
    rw [planePath_apply, h₁, ← hFI 1 t]
    congr 1
    ext <;> simp
  have h := planePath_homotopic hF
    ((planeSegment (0, 0) (0, 1)).trans (planeSegment (0, 1) (1, 1)))
    ((planeSegment (0, 0) (1, 0)).trans (planeSegment (1, 0) (1, 1))) ha hc
  rw [planePath_trans hF _ _ ha hb hc, planePath_trans hF _ _ ha hd hc, e₁, e₂, e₃, e₄] at h
  rw [fundamentalGroupMulEquivOfPath_mk]
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.Homotopic.Quotient.eq]
  have s₁ : (δ.symm.trans (γ₀.trans δ)).Homotopic (δ.symm.trans (δ.trans γ₁)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl _) h
  have s₂ : (δ.symm.trans (δ.trans γ₁)).Homotopic ((δ.symm.trans δ).trans γ₁) :=
    ⟨(Path.Homotopy.transAssoc δ.symm δ γ₁).symm⟩
  have s₃ : ((δ.symm.trans δ).trans γ₁).Homotopic ((Path.refl y₁).trans γ₁) :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflSymmTrans δ).symm⟩ (Path.Homotopic.refl _)
  have s₄ : ((Path.refl y₁).trans γ₁).Homotopic γ₁ := ⟨Path.Homotopy.reflTrans γ₁⟩
  exact ((s₁.trans s₂).trans s₃).trans s₄

section Circle

variable {f : Circle × Circle → X}

/-- The map of the plane covering a map of the torus `Circle × Circle`, with the point `(a, b)`
of the torus over the origin. -/
noncomputable def torusCover (f : Circle × Circle → X) (a b : Circle) (x : ℝ × ℝ) : X :=
  f (a * Circle.exp (2 * Real.pi * x.1), b * Circle.exp (2 * Real.pi * x.2))

theorem continuous_torusCover (hf : Continuous f) (a b : Circle) :
    Continuous (torusCover f a b) := by
  unfold torusCover
  exact hf.comp (by fun_prop)

omit [TopologicalSpace X] in
theorem torusCover_add_one_left (f : Circle × Circle → X) (a b : Circle) (u v : ℝ) :
    torusCover f a b (u + 1, v) = torusCover f a b (u, v) := by
  simp [torusCover, mul_add, Circle.exp_add]

omit [TopologicalSpace X] in
theorem torusCover_add_one_right (f : Circle × Circle → X) (a b : Circle) (u v : ℝ) :
    torusCover f a b (u, v + 1) = torusCover f a b (u, v) := by
  simp [torusCover, mul_add, Circle.exp_add]

omit [TopologicalSpace X] in
theorem torusCover_zero (f : Circle × Circle → X) (a b : Circle) :
    torusCover f a b (0, 0) = f (a, b) := by
  simp [torusCover]

/-- A loop at `f (a, b)` whose values are `f (a * exp (2π p t), b * exp (2π q t))` is the
`(p, q)` loop of the covering map of the plane. -/
theorem eq_gridLoop_torusCover (hf : Continuous f) (a b : Circle) (p q : ℤ)
    (c : Path (f (a, b)) (f (a, b)))
    (hc : ∀ t : I, c t = f (a * Circle.exp (2 * Real.pi * (p * t)),
      b * Circle.exp (2 * Real.pi * (q * t)))) :
    c = gridLoop (continuous_torusCover hf a b) (torusCover_add_one_left f a b)
      (torusCover_add_one_right f a b) (torusCover_zero f a b) p q := by
  ext t
  rw [hc, gridLoop_apply]
  simp [torusCover, mul_comm]

/-- For a continuous map `f` of the torus `Circle × Circle` into a space, the loop that runs
`p` times around the first circle and `q` times around the second has class `l ^ p * m ^ q`,
where `l` and `m` are the classes of the first and second coordinate circles through the base
point.  The three loops are described by their values. -/
theorem torus_eq_zpow_mul_zpow (hf : Continuous f) (a b : Circle) (p q : ℤ)
    (l m c : Path (f (a, b)) (f (a, b)))
    (hl : ∀ t : I, l t = f (a * Circle.exp (2 * Real.pi * t), b))
    (hm : ∀ t : I, m t = f (a, b * Circle.exp (2 * Real.pi * t)))
    (hc : ∀ t : I, c t = f (a * Circle.exp (2 * Real.pi * (p * t)),
      b * Circle.exp (2 * Real.pi * (q * t)))) :
    fromPath (Path.Homotopic.Quotient.mk c) =
      fromPath (Path.Homotopic.Quotient.mk l) ^ p *
        fromPath (Path.Homotopic.Quotient.mk m) ^ q := by
  rw [eq_gridLoop_torusCover hf a b p q c hc,
    eq_gridLoop_torusCover hf a b 1 0 l (fun t => by simpa using hl t),
    eq_gridLoop_torusCover hf a b 0 1 m (fun t => by simpa using hm t)]
  exact gridLoop_eq_zpow_mul_zpow _ _ _ _ p q

/-- For a continuous map of the torus `Circle × Circle` into a space, the classes of the two
coordinate circles through a point commute. -/
theorem torus_commute (hf : Continuous f) (a b : Circle) (l m : Path (f (a, b)) (f (a, b)))
    (hl : ∀ t : I, l t = f (a * Circle.exp (2 * Real.pi * t), b))
    (hm : ∀ t : I, m t = f (a, b * Circle.exp (2 * Real.pi * t))) :
    Commute (fromPath (Path.Homotopic.Quotient.mk l))
      (fromPath (Path.Homotopic.Quotient.mk m)) := by
  rw [eq_gridLoop_torusCover hf a b 1 0 l (fun t => by simpa using hl t),
    eq_gridLoop_torusCover hf a b 0 1 m (fun t => by simpa using hm t)]
  exact gridLoop_commute _ _ _ _ 1 0 0 1

/-- For a continuous map of the torus `Circle × Circle` into a space, moving the base point
from `f (a, b)` to `f (a', b')` along the torus carries the class of the loop winding `p` times
around the first circle and `q` times around the second to the class of the loop of the same
kind at the new base point.  The loops and the connecting path are described by their values;
`a' = a * exp (2π α)` and `b' = b * exp (2π β)`. -/
theorem torus_transport (hf : Continuous f) (a b a' b' : Circle) (α β : ℝ)
    (ha' : a' = a * Circle.exp (2 * Real.pi * α)) (hb' : b' = b * Circle.exp (2 * Real.pi * β))
    (p q : ℤ) (c : Path (f (a, b)) (f (a, b))) (c' : Path (f (a', b')) (f (a', b')))
    (δ : Path (f (a, b)) (f (a', b')))
    (hc : ∀ t : I, c t = f (a * Circle.exp (2 * Real.pi * (p * t)),
      b * Circle.exp (2 * Real.pi * (q * t))))
    (hc' : ∀ t : I, c' t = f (a' * Circle.exp (2 * Real.pi * (p * t)),
      b' * Circle.exp (2 * Real.pi * (q * t))))
    (hδ : ∀ t : I, δ t = f (a * Circle.exp (2 * Real.pi * (α * t)),
      b * Circle.exp (2 * Real.pi * (β * t)))) :
    fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk c)) =
      fromPath (Path.Homotopic.Quotient.mk c') := by
  have hy' : torusCover f a b (α, β) = f (a', b') := by
    simp [torusCover, ha', hb']
  have e₁ : c = gridLoop (continuous_torusCover hf a b) (torusCover_add_one_left f a b)
      (torusCover_add_one_right f a b) (torusCover_zero f a b) p q :=
    eq_gridLoop_torusCover hf a b p q c hc
  have e₂ : c' = gridLoop (continuous_torusCover hf a b) (torusCover_add_one_left f a b)
      (torusCover_add_one_right f a b) hy' p q := by
    ext t
    have h1 : a' * Circle.exp (2 * Real.pi * (p * t)) =
        a * Circle.exp (2 * Real.pi * (α + t * p)) := by
      rw [ha', mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    have h2 : b' * Circle.exp (2 * Real.pi * (q * t)) =
        b * Circle.exp (2 * Real.pi * (β + t * q)) := by
      rw [hb', mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    rw [hc', gridLoop_apply, h1, h2]
    rfl
  have e₃ : δ = planePath (continuous_torusCover hf a b) (planeSegment (0, 0) (α, β))
      (torusCover_zero f a b) hy' := by
    ext t
    rw [hδ, planePath_apply]
    simp [torusCover, mul_comm]
  rw [e₁, e₂, e₃]
  exact gridLoop_transport _ _ _ _ _ p q

end Circle

end FundamentalGroup
