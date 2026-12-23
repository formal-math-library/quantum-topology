/-
A coupon with straight legs and the linear blend of its shape with that of a stacked coupon.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CouponStack
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Blending a coupon with straight legs into a stacked coupon

A coupon in the plane of the centres with horizontal and vertical sides and straight ribbons from
its bases to the faces is deformable into the coupon of the stack of a slide, a drawn coupon and a
slide with legs along given paths: the profiles of the coupon and of the ribbons and the places
of the ribbons are interpolated linearly, in the coordinate of each ribbon between its face and
its base.

## Main definitions

* `LatticeConjectures.Skein.IsStraightCoupon`: a coupon with straight legs.
* `LatticeConjectures.Skein.IsStackPaths`: paths for its legs in a stack.
* `LatticeConjectures.Skein.stackLegHeight`: the heights of a leg of a stack.
* `LatticeConjectures.Skein.baseBlend`, `LatticeConjectures.Skein.blendTime`,
  `LatticeConjectures.Skein.pathBlend`, `LatticeConjectures.Skein.heightBlend`,
  `LatticeConjectures.Skein.strandBlend`: the interpolation.

## Main results

* `LatticeConjectures.Skein.IsStraightCoupon.exists_isDeformableTo_graphs`: the deformation.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB

/-- The height at a parameter of a leg of the stack of a slide, a drawn coupon and a slide: from
its face to its base on the lower side, from its base to its face on the upper side. -/
def stackLegHeight (top : Bool) (s : ℝ) : ℝ :=
  if top then 5 / 12 + (1 - 5 / 12) * s else 1 / 3 * s

/-- The height of a base at a time of the blend from a profile to that of the stack. -/
def baseBlend (η : ℝ → ℝ) (t : ℝ) (top : Bool) : ℝ :=
  (1 - t) * η (level top) + t * baseHeight top

/-- The height in the stack that corresponds to a height on a side at a time of the blend:
linear, fixing the face and taking the base to the base. -/
def blendTime (η : ℝ → ℝ) (t : ℝ) (top : Bool) (z : ℝ) : ℝ :=
  level top + (z - level top) * ((baseHeight top - level top) / (baseBlend η t top - level top))

/-- The second coordinate over a height of a straight leg blended with a path. -/
def pathBlend {ι : Type*} (σ : ι → Bool) (η : ℝ → ℝ) (y : ι → ℝ) (P : ι → ℝ → ℝ) (t : ℝ) (r : ι)
    (z : ℝ) : ℝ :=
  (1 - t) * y r + t * P r (blendTime η t (σ r) z)

/-- The height of a leg of a stack increases. -/
theorem hasDerivAt_stackLegHeight (top : Bool) (s : ℝ) :
    ∃ k > (0 : ℝ), HasDerivAt (stackLegHeight top) k s := by
  cases top <;> unfold stackLegHeight
  · exact ⟨1 / 3, by norm_num, by simpa using (hasDerivAt_id s).const_mul (1 / 3 : ℝ)⟩
  · exact ⟨1 - 5 / 12, by norm_num, by
      simpa using ((hasDerivAt_id s).const_mul (1 - 5 / 12 : ℝ)).const_add (5 / 12 : ℝ)⟩

/-- The height of a leg of a stack is smooth. -/
theorem contDiff_stackLegHeight (top : Bool) : ContDiff ℝ ∞ (stackLegHeight top) := by
  cases top <;> unfold stackLegHeight <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    fun_prop

section Diagrams

open RibbonGraphB.Diagram

/-- If a differentiable curve is nowhere decreasing in a linear coordinate on the unit interval,
its velocity is non-negative in that coordinate. -/
theorem apply_deriv_nonneg_of_monotoneOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {γ : ℝ → E} {g : ℝ → ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s)
    (hs : s ∈ Icc (0 : ℝ) 1) (hg : MonotoneOn g (Icc 0 1))
    (he : ∀ x ∈ Icc (0 : ℝ) 1, L (γ x) = g x) : 0 ≤ L (deriv γ s) := by
  have h1 : HasDerivWithinAt g (L (deriv γ s)) (Icc 0 1) s :=
    ((L.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).hasDerivWithinAt).congr
      (fun x hx => (he x hx).symm) (he s hs).symm
  rw [← h1.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  exact hg.derivWithin_nonneg

/-- If a differentiable curve is constant in a linear coordinate on the unit interval, its
velocity vanishes in that coordinate. -/
theorem apply_deriv_eq_zero_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {γ : ℝ → E} {b s : ℝ} (hγ : DifferentiableAt ℝ γ s)
    (hs : s ∈ Icc (0 : ℝ) 1) (he : ∀ x ∈ Icc (0 : ℝ) 1, L (γ x) = b) : L (deriv γ s) = 0 :=
  le_antisymm
    (by
      have h1 := apply_deriv_nonneg_of_monotoneOn (-L) hγ hs (monotoneOn_const (c := -b))
        (fun x hx => by simp [he x hx])
      simpa using h1)
    (apply_deriv_nonneg_of_monotoneOn L hγ hs monotoneOn_const he)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} (D : Diagram A B)

/-- A ribbon in the plane of the centres that rises straight and is framed towards the viewer has
a vertical velocity pointing up. -/
theorem deriv_strand_of_upright {r : Fin D.graph.ribbons} {y : ℝ} {h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc 0 1))
    (hstrand : ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y, h s)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ a > (0 : ℝ), deriv (D.strand r) s = (0, 0, a) := by
  have hd : DifferentiableAt ℝ (D.strand r) s := (D.strand_contDiff r).differentiable (by simp) s
  have h1 : (deriv (D.strand r) s).1 = 0 :=
    apply_deriv_eq_zero_of_eqOn (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) hd hs
      fun x hx => by simp [hstrand x hx]
  have h2 : (deriv (D.strand r) s).2.1 = 0 :=
    apply_deriv_eq_zero_of_eqOn ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (b := y) hd hs fun x hx => by simp [hstrand x hx]
  have h3 : 0 ≤ (deriv (D.strand r) s).2.2 :=
    apply_deriv_nonneg_of_monotoneOn ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hd hs hh fun x hx => by simp [hstrand x hx]
  refine ⟨_, lt_of_le_of_ne h3 fun h => ?_, Prod.ext h1 (Prod.ext h2 rfl)⟩
  have h0 : deriv (D.strand r) s = 0 := Prod.ext h1 (Prod.ext h2 h.symm)
  exact (D.framing_independent r s hs).ne_zero 0 (by simpa using h0)

/-- The derivative of a coupon in the plane of the centres with horizontal and vertical sides,
whose second coordinate increases along the bases, scales both parameters by positive numbers. -/
theorem fderiv_plaque_of_upright {c : Fin D.graph.coupons} {ρ η : ℝ → ℝ}
    (hρ : MonotoneOn ρ (Icc 0 1))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ w : ℝ × ℝ,
      fderiv ℝ (D.plaque c) q w = (0, a * w.1, b * w.2) := by
  obtain ⟨x, t⟩ := q
  have hd : DifferentiableAt ℝ (D.plaque c) (x, t) :=
    (D.plaque_contDiff c).differentiable (by simp) _
  have hX : HasDerivAt (fun u : ℝ => D.plaque c (u, t)) (fderiv ℝ (D.plaque c) (x, t) (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have hT : HasDerivAt (fun u : ℝ => D.plaque c (x, u)) (fderiv ℝ (D.plaque c) (x, t) (0, 1)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  set L₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set L₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set L₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have eX : ∀ u ∈ Icc (0 : ℝ) 1, D.plaque c (u, t) = (1 / 2, ρ u, η t) :=
    fun u hu => hplaque (u, t) ⟨hu, hq.2⟩
  have eT : ∀ u ∈ Icc (0 : ℝ) 1, D.plaque c (x, u) = (1 / 2, ρ x, η u) :=
    fun u hu => hplaque (x, u) ⟨hq.1, hu⟩
  have x1 : (fderiv ℝ (D.plaque c) (x, t) (1, 0)).1 = 0 := by
    rw [← hX.deriv]
    exact apply_deriv_eq_zero_of_eqOn L₁ (b := 1 / 2) hX.differentiableAt hq.1
      fun u hu => by simp [L₁, eX u hu]
  have x2 : 0 ≤ (fderiv ℝ (D.plaque c) (x, t) (1, 0)).2.1 := by
    rw [← hX.deriv]
    exact apply_deriv_nonneg_of_monotoneOn L₂ hX.differentiableAt hq.1 hρ
      fun u hu => by simp [L₂, eX u hu]
  have x3 : (fderiv ℝ (D.plaque c) (x, t) (1, 0)).2.2 = 0 := by
    rw [← hX.deriv]
    exact apply_deriv_eq_zero_of_eqOn L₃ (b := η t) hX.differentiableAt hq.1
      fun u hu => by simp [L₃, eX u hu]
  have t1 : (fderiv ℝ (D.plaque c) (x, t) (0, 1)).1 = 0 := by
    rw [← hT.deriv]
    exact apply_deriv_eq_zero_of_eqOn L₁ (b := 1 / 2) hT.differentiableAt hq.2
      fun u hu => by simp [L₁, eT u hu]
  have t2 : (fderiv ℝ (D.plaque c) (x, t) (0, 1)).2.1 = 0 := by
    rw [← hT.deriv]
    exact apply_deriv_eq_zero_of_eqOn L₂ (b := ρ x) hT.differentiableAt hq.2
      fun u hu => by simp [L₂, eT u hu]
  refine ⟨_, lt_of_le_of_ne x2 fun h => ?_, _, D.plaque_upward c (x, t) hq, fun w => ?_⟩
  · have h0 : fderiv ℝ (D.plaque c) (x, t) (1, 0) = fderiv ℝ (D.plaque c) (x, t) 0 := by
      rw [map_zero]
      exact Prod.ext x1 (Prod.ext h.symm x3)
    exact one_ne_zero (congrArg Prod.fst (D.plaque_immersion c (x, t) hq h0))
  · have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [x1, x3, t1, t2, mul_comm]

/-- The height of a coupon with horizontal and vertical sides increases from its bottom base to
its top base. -/
theorem strictMonoOn_of_plaque_upright {c : Fin D.graph.coupons} {ρ η : ℝ → ℝ}
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) :
    StrictMonoOn η (Icc 0 1) := by
  have hder : ∀ v, HasDerivAt (fun v => (D.plaque c (0, v)).2.2)
      (fderiv ℝ (D.plaque c) (0, v) (0, 1)).2.2 v := fun v =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt v
      (((D.plaque_contDiff c).differentiable (by simp) (0, v)).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v (0 : ℝ)).prodMk (hasDerivAt_id v)))
  have hm : StrictMonoOn (fun v => (D.plaque c (0, v)).2.2) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun v _ => (hder v).continuousAt.continuousWithinAt) fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(hder v).deriv]
    exact D.plaque_upward c _ ⟨⟨le_rfl, zero_le_one⟩, hv.1.le, hv.2.le⟩
  exact hm.congr fun v hv => by
    change (D.plaque c (0, v)).2.2 = η v
    rw [hplaque (0, v) ⟨by simp, hv⟩]

/-- The height at a parameter of a ribbon at a time of the blend. -/
def heightBlend (σ : Fin D.graph.ribbons → Bool) (t : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  (1 - t) * (D.strand r s).2.2 + t * stackLegHeight (σ r) s

/-- A ribbon at a time of the blend with paths. -/
def strandBlend (σ : Fin D.graph.ribbons → Bool) (η : ℝ → ℝ)
    (P : Fin D.graph.ribbons → ℝ → ℝ) (t : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - t) • D.strand r s +
    t • (1 / 2, P r (blendTime η t (σ r) (heightBlend D σ t r s)), stackLegHeight (σ r) s)

/-- The diagram has the one coupon `c`, in the plane of the centres with horizontal and vertical
sides of profiles `ρ` and `η`; every ribbon `r` rises straight over `y r` with the heights `h r`,
framed towards the viewer, between a point of the face on its side `σ r` and the base on that
side, and the legs of a base are ordered as their places. -/
structure IsStraightCoupon (c : Fin D.graph.coupons) (σ : Fin D.graph.ribbons → Bool)
    (y : Fin D.graph.ribbons → ℝ) (h : Fin D.graph.ribbons → ℝ → ℝ) (ρ η : ℝ → ℝ) : Prop where
  /-- There is no other coupon. -/
  eq_coupon : ∀ c', c' = c
  /-- The side of a ribbon is that of its base. -/
  mem_legs_iff : ∀ r top, (r, !top) ∈ D.graph.legs c top ↔ σ r = top
  /-- The legs of a base are the ends turned to it. -/
  leg_eq : ∀ top b, b ∈ D.graph.legs c top → b = (b.1, !top)
  /-- The heights increase. -/
  height_mono : ∀ r, StrictMonoOn (h r) (Icc 0 1)
  /-- The ribbons rise straight. -/
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s)
  /-- The ribbons are framed towards the viewer. -/
  framing_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0)
  /-- The profile along the bases increases. -/
  width_mono : StrictMonoOn ρ (Icc 0 1)
  /-- The coupon has horizontal and vertical sides in the plane of the centres. -/
  plaque_eq : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)
  /-- The end on the side of a ribbon is free, the other one sits on the base of its side. -/
  end_spec : ∀ r, D.graph.IsFree (r, σ r) ∧ η (level (σ r)) = h r (level (!σ r)) ∧
    h r (level (σ r)) = level (σ r) ∧ ∃ x ∈ Ioo (0 : ℝ) 1, ρ x = y r
  /-- The legs are ordered as their places. -/
  sorted : ∀ top, (D.graph.legs c top).Pairwise (fun b b' => y b.1 < y b'.1)
  /-- The free end of a ribbon is a point of the face of its side. -/
  exists_point : ∀ r, ∃ a ∈ (if σ r then B else A).pts, a.1 = (1 / 2, y r) ∧ a.2.1 = (1, 0) ∧
    D.colouring.ribbon r = a.2.2.1 ∧ a.2.2.2 = D.graph.dir r

/-- Paths for the legs in a stack: they stand over the places near the faces, end in the middle
half and keep the order of the legs of each side. -/
structure IsStackPaths (σ : Fin D.graph.ribbons → Bool) (y : Fin D.graph.ribbons → ℝ)
    (P : Fin D.graph.ribbons → ℝ → ℝ) : Prop where
  /-- The paths are smooth. -/
  contDiff : ∀ r, ContDiff ℝ ∞ (P r)
  /-- The paths stay in the unit interval. -/
  mem : ∀ r z, P r z ∈ Ioo (0 : ℝ) 1
  /-- The paths stand over the places near the faces. -/
  eq_of_near : ∀ r z, |z - level (σ r)| ≤ 1 / 12 → P r z = y r
  /-- The paths end in the middle half. -/
  base_mem : ∀ r, P r (baseHeight (σ r)) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  /-- The paths keep the order of the places. -/
  lt_of_lt : ∀ r r', σ r = σ r' → y r < y r' → ∀ z, P r z < P r' z

namespace IsStraightCoupon

variable {D} {c : Fin D.graph.coupons} {σ : Fin D.graph.ribbons → Bool}
  {y : Fin D.graph.ribbons → ℝ} {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
  {P : Fin D.graph.ribbons → ℝ → ℝ} {t : ℝ}

/-- The places of the ribbons are in the unit interval. -/
theorem place_mem (hD : IsStraightCoupon D c σ y h ρ η) (r : Fin D.graph.ribbons) :
    y r ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, ha, hap, -⟩ := hD.exists_point r
  have := ((if σ r then B else A).mem_openSquare a ha).2
  rwa [hap] at this

/-- The blended heights of the bases are inside the cube. -/
theorem baseBlend_mem (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (top : Bool) : baseBlend η t top ∈ Ioo (0 : ℝ) 1 := by
  have hq : ((0 : ℝ), level top) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, level_mem_Icc top⟩
  have hin := D.plaque_mem_openCube c _ hq
  rw [hD.plaque_eq _ hq] at hin
  exact MovingPoints.combo_mem_Ioo hin.2 (by cases top <;> norm_num [baseHeight]) ht.1 ht.2

/-- A blended height of a base is not that of its face. -/
theorem baseBlend_sub_ne (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (top : Bool) : baseBlend η t top - level top ≠ 0 := by
  have h1 := hD.baseBlend_mem ht top
  cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
    intro h <;> linarith [h1.1, h1.2]

/-- The blended profile along the sides increases. -/
theorem strictMonoOn_sideBlend (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun u => (1 - t) * η u + t * (1 / 3 + 1 / 12 * u)) (Icc 0 1) := by
  intro x hx x' hx' hxx'
  have := convex_Ioi (0 : ℝ)
    (sub_pos.2 (strictMonoOn_of_plaque_upright D hD.plaque_eq hx hx' hxx'))
    (sub_pos.2 (show (1 / 3 + 1 / 12 * x : ℝ) < 1 / 3 + 1 / 12 * x' by linarith))
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_sub, mem_Ioi] at this
  change _ < _
  linarith

/-- The blended profile along the bases increases. -/
theorem strictMonoOn_widthBlend (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => (1 - t) * ρ x + t * (1 / 4 + 1 / 2 * x)) (Icc 0 1) := by
  intro x hx x' hx' hxx'
  have := convex_Ioi (0 : ℝ) (sub_pos.2 (hD.width_mono hx hx' hxx'))
    (sub_pos.2 (show (1 / 4 + 1 / 2 * x : ℝ) < 1 / 4 + 1 / 2 * x' by linarith))
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_sub, mem_Ioi] at this
  change _ < _
  linarith

/-- The blended profile at the bases. -/
theorem sideBlend_level (η : ℝ → ℝ) (t : ℝ) (top : Bool) :
    (1 - t) * η (level top) + t * (1 / 3 + 1 / 12 * level top) = baseBlend η t top := by
  simp only [baseBlend]
  cases top <;> norm_num [level, baseHeight]

/-- The bottom base stays below the top base. -/
theorem baseBlend_lt (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1) :
    baseBlend η t false < baseBlend η t true := by
  rw [← sideBlend_level, ← sideBlend_level]
  exact hD.strictMonoOn_sideBlend ht (level_mem_Icc _) (level_mem_Icc _) (by norm_num [level])

/-- A blended ribbon runs from the face to the blended base of its side. -/
theorem heightBlend_level (hD : IsStraightCoupon D c σ y h ρ η) (t : ℝ)
    (r : Fin D.graph.ribbons) : heightBlend D σ t r (level (σ r)) = level (σ r) ∧
      heightBlend D σ t r (level (!σ r)) = baseBlend η t (σ r) := by
  obtain ⟨-, hb, hf, -⟩ := hD.end_spec r
  simp only [heightBlend, baseBlend, hD.strand_eq r _ (level_mem_Icc _), hf, ← hb]
  cases hs : σ r <;> simp [stackLegHeight, level, baseHeight]

/-- The blended height of a ribbon increases. -/
theorem strictMonoOn_heightBlend (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (r : Fin D.graph.ribbons) : StrictMonoOn (heightBlend D σ t r) (Icc 0 1) := by
  intro x hx x' hx' hxx'
  have hz : stackLegHeight (σ r) x < stackLegHeight (σ r) x' := by
    cases σ r <;> simp only [stackLegHeight, Bool.false_eq_true, if_false, if_true] <;> linarith
  have := convex_Ioi (0 : ℝ) (sub_pos.2 (hD.height_mono r hx hx' hxx')) (sub_pos.2 hz)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_sub, mem_Ioi] at this
  simp only [heightBlend, hD.strand_eq r x hx, hD.strand_eq r x' hx']
  linarith

/-- A blended ribbon stays on its side of the coupon. -/
theorem heightBlend_side (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    if σ r then baseBlend η t true ≤ heightBlend D σ t r s
      else heightBlend D σ t r s ≤ baseBlend η t false := by
  have h1 := (hD.heightBlend_level t r).2
  cases hσr : σ r <;> rw [hσr] at h1 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at h1 ⊢
  · rw [← h1, level_true]
    exact (hD.strictMonoOn_heightBlend ht r).monotoneOn hs (by norm_num) hs.2
  · rw [← h1, level_false]
    exact (hD.strictMonoOn_heightBlend ht r).monotoneOn (by norm_num) hs hs.1

/-- A blended ribbon at a parameter. -/
theorem strandBlend_eq (hD : IsStraightCoupon D c σ y h ρ η) (t : ℝ) (r : Fin D.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    strandBlend D σ η P t r s =
      (1 / 2, pathBlend σ η y P t r (heightBlend D σ t r s), heightBlend D σ t r s) := by
  simp only [strandBlend, pathBlend, heightBlend, hD.strand_eq r s hs]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
    ring
  · simp
  · simp

/-- The blended coupon at a point. -/
theorem plaqueBlend_eq (hD : IsStraightCoupon D c σ y h ρ η) (t : ℝ) (c' : Fin D.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (1 - t) • D.plaque c' q + t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q =
      (1 / 2, (1 - t) * ρ q.1 + t * (1 / 4 + 1 / 2 * q.1),
        (1 - t) * η q.2 + t * (1 / 3 + 1 / 12 * q.2)) := by
  rw [hD.eq_coupon c', hD.plaque_eq q hq]
  ext <;> simp [flatPlaque]; ring

/-- The blended ribbons are framed towards the viewer. -/
theorem framingBlend_eq (hD : IsStraightCoupon D c σ y h ρ η) (t : ℝ) (r : Fin D.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - t) • D.framing r s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by
  rw [hD.framing_eq r s hs, ← add_smul]
  simp

/-- A blended ribbon is smooth. -/
theorem contDiff_strandBlend (hP : IsStackPaths D σ y P) (t : ℝ) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (strandBlend D σ η P t r) := by
  have hH : ContDiff ℝ ∞ (heightBlend D σ t r) :=
    (contDiff_const.mul (D.strand_contDiff r).snd.snd).add
      (contDiff_const.mul (contDiff_stackLegHeight _))
  exact ((D.strand_contDiff r).const_smul (1 - t)).add ((contDiff_const.prodMk
    (((hP.contDiff r).comp (contDiff_const.add ((hH.sub contDiff_const).mul
      contDiff_const))).prodMk (contDiff_stackLegHeight _))).const_smul t)

/-- A blended ribbon rises. -/
theorem deriv_strandBlend (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (ht : t ∈ Icc (0 : ℝ) 1) (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ, ∃ a > (0 : ℝ), deriv (strandBlend D σ η P t r) s = (0, d, a) := by
  obtain ⟨a, ha, he⟩ :=
    deriv_strand_of_upright D (hD.height_mono r).monotoneOn (hD.strand_eq r) hs
  obtain ⟨k, hk, hZk⟩ := hasDerivAt_stackLegHeight (σ r) s
  have hH : ContDiff ℝ ∞ (heightBlend D σ t r) :=
    (contDiff_const.mul (D.strand_contDiff r).snd.snd).add
      (contDiff_const.mul (contDiff_stackLegHeight _))
  have hc : ContDiff ℝ ∞ fun s => P r (blendTime η t (σ r) (heightBlend D σ t r s)) :=
    (hP.contDiff r).comp (contDiff_const.add ((hH.sub contDiff_const).mul contDiff_const))
  have h1 := ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  have h2 := (hc.differentiable (by simp) s).hasDerivAt
  have h3 : HasDerivAt (strandBlend D σ η P t r) _ s := (h1.const_smul (1 - t)).add
    (((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h2.prodMk hZk)).const_smul t)
  refine ⟨t * deriv (fun s => P r (blendTime η t (σ r) (heightBlend D σ t r s))) s,
    (1 - t) • a + t • k, convex_Ioi (0 : ℝ) ha hk (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
  rw [h3.deriv, he]
  simp

/-- The blended coupon stretches both of its parameters. -/
theorem fderiv_plaqueBlend (hD : IsStraightCoupon D c σ y h ρ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (c' : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ w : ℝ × ℝ,
      fderiv ℝ (fun q => (1 - t) • D.plaque c' q +
        t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q) q w = (0, a * w.1, b * w.2) := by
  cases hD.eq_coupon c'
  obtain ⟨a, ha, b, hb, he⟩ :=
    fderiv_plaque_of_upright D hD.width_mono.monotoneOn hD.plaque_eq hq
  refine ⟨(1 - t) • a + t • (1 / 2 : ℝ),
    convex_Ioi (0 : ℝ) ha (by norm_num : (0 : ℝ) < 1 / 2) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t), (1 - t) • b + t • (1 / 12 : ℝ),
    convex_Ioi (0 : ℝ) hb (by norm_num : (0 : ℝ) < 1 / 12) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t), fun w => ?_⟩
  have h1 := (D.plaque_contDiff c).differentiable (by simp) q
  have h2 : DifferentiableAt ℝ (flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12)) q :=
    (contDiff_flatPlaque _ _ _).differentiable (by simp) q
  rw [fderiv_fun_add (h1.fun_const_smul _) (h2.fun_const_smul _),
    fderiv_fun_const_smul h1, fderiv_fun_const_smul h2]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, he, fderiv_flatPlaque]
  ext <;> simp <;> ring

/-- The blended places keep their order. -/
theorem pathBlend_lt (hP : IsStackPaths D σ y P) (ht : t ∈ Icc (0 : ℝ) 1)
    {r r' : Fin D.graph.ribbons} (he : σ r = σ r') (hlt : y r < y r') (z : ℝ) :
    pathBlend σ η y P t r z < pathBlend σ η y P t r' z := by
  have := convex_Ioi (0 : ℝ) (sub_pos.2 hlt)
    (sub_pos.2 (hP.lt_of_lt r r' he hlt (blendTime η t (σ r) z))) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_sub, mem_Ioi] at this
  simp only [pathBlend, ← he]
  linarith

/-- Near the face a blended place is the place. -/
theorem pathBlend_of_near (hP : IsStackPaths D σ y P) {r : Fin D.graph.ribbons} {z : ℝ}
    (hz : |blendTime η t (σ r) z - level (σ r)| ≤ 1 / 12) : pathBlend σ η y P t r z = y r := by
  simp only [pathBlend, hP.eq_of_near r _ hz]
  ring

/-- Every leg has its place on the blended base. -/
theorem exists_base_place (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (ht : t ∈ Icc (0 : ℝ) 1) (r : Fin D.graph.ribbons) : ∃ x ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ρ x + t * (1 / 4 + 1 / 2 * x) =
        pathBlend σ η y P t r (baseBlend η t (σ r)) := by
  obtain ⟨x, hx, hxy⟩ := (hD.end_spec r).2.2.2
  obtain ⟨b1, b2⟩ := hP.base_mem r
  have l1 := convex_Ioi (0 : ℝ)
    (sub_pos.2 (hxy ▸ hD.width_mono (by norm_num) (Ioo_subset_Icc_self hx) hx.1))
    (sub_pos.2 b1) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have l2 := convex_Ioi (0 : ℝ)
    (sub_pos.2 (hxy ▸ hD.width_mono (Ioo_subset_Icc_self hx) (by norm_num) hx.2))
    (sub_pos.2 b2) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hc' : ContinuousOn (fun x => (1 - t) * ρ x + t * (1 / 4 + 1 / 2 * x)) (Icc 0 1) := by
    have hc0 : ContinuousOn ρ (Icc 0 1) := by
      refine ((D.plaque_contDiff c).continuous.snd.fst.comp
        (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn.congr fun u hu => ?_
      simp [hD.plaque_eq (u, 0) ⟨hu, by simp⟩]
    fun_prop
  have hb : blendTime η t (σ r) (baseBlend η t (σ r)) = baseHeight (σ r) := by
    simp only [blendTime]
    have := hD.baseBlend_sub_ne ht (σ r)
    field_simp
    ring
  refine intermediate_value_Ioo zero_le_one hc' ?_
  simp only [smul_eq_mul, mul_sub, mem_Ioi] at l1 l2
  simp only [pathBlend, hb]
  constructor <;> linarith

/-- The free ends are on the sides of their ribbons. -/
theorem eq_side_of_isFree (hD : IsStraightCoupon D c σ y h ρ η)
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) : b.2 = σ b.1 := by
  by_contra hne
  have : b.2 = !σ b.1 := by revert hne; cases b.2 <;> cases σ b.1 <;> simp
  exact hb.2 c (σ b.1) (by rw [← Prod.mk.eta (p := b), this]; exact (hD.mem_legs_iff _ _).2 rfl)

/-- The blended ribbons are embedded and disjoint. -/
theorem strandBlend_injective (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (ht : t ∈ Icc (0 : ℝ) 1) {r r' : Fin D.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e : strandBlend D σ η P t r s = strandBlend D σ η P t r' s') :
    r = r' ∧ s = s' := by
  rw [hD.strandBlend_eq t r hs, hD.strandBlend_eq t r' hs'] at e
  obtain ⟨-, e⟩ := Prod.mk.inj e
  obtain ⟨ey, eh⟩ := Prod.mk.inj e
  have hσe : σ r = σ r' := by
    by_contra hne
    have h1 := hD.heightBlend_side ht r hs
    have h2 := hD.heightBlend_side ht r' hs'
    have h3 := hD.baseBlend_lt ht
    cases hσr : σ r <;> cases hσr' : σ r' <;> simp only [hσr, hσr', Bool.false_eq_true,
      if_true, if_false, not_true] at h1 h2 hne <;> linarith
  obtain rfl : r = r' := by
    rw [eh] at ey
    rcases lt_trichotomy (y r) (y r') with hlt | heq | hgt
    · exact absurd ey (pathBlend_lt hP ht hσe hlt _).ne
    · exact (D.strand_injective r r' (level (σ r)) (level (σ r')) (level_mem_Icc _)
        (level_mem_Icc _) (by
          rw [hD.strand_eq r _ (level_mem_Icc _), hD.strand_eq r' _ (level_mem_Icc _),
            (hD.end_spec r).2.2.1, (hD.end_spec r').2.2.1, heq, hσe])).1
    · exact absurd ey (pathBlend_lt hP ht hσe.symm hgt _).ne'
  exact ⟨rfl, (hD.strictMonoOn_heightBlend ht r).injOn hs hs' eh⟩

/-- A blended ribbon meets the blended coupon only with its base end, on the base of its side. -/
theorem strandBlend_eq_plaqueBlend (hD : IsStraightCoupon D c σ y h ρ η)
    (ht : t ∈ Icc (0 : ℝ) 1) {r : Fin D.graph.ribbons} {c' : Fin D.graph.coupons} {s : ℝ}
    {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (e : strandBlend D σ η P t r s =
      (1 - t) • D.plaque c' q + t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q) :
    s = level (!σ r) ∧ q.2 = level (σ r) := by
  rw [hD.strandBlend_eq t r hs, hD.plaqueBlend_eq t c' hq] at e
  have e2 : heightBlend D σ t r s = (1 - t) * η q.2 + t * (1 / 3 + 1 / 12 * q.2) :=
    congrArg (fun z => z.2.2) e
  have hEm := hD.strictMonoOn_sideBlend ht
  have l0 : baseBlend η t false ≤ (1 - t) * η q.2 + t * (1 / 3 + 1 / 12 * q.2) :=
    (sideBlend_level η t false).symm.le.trans
      (hEm.monotoneOn (level_mem_Icc _) hq.2 (by simpa [level] using hq.2.1))
  have l1 : (1 - t) * η q.2 + t * (1 / 3 + 1 / 12 * q.2) ≤ baseBlend η t true :=
    (hEm.monotoneOn hq.2 (level_mem_Icc _) (by simpa [level] using hq.2.2)).trans
      (sideBlend_level η t true).le
  have l2 := hD.heightBlend_side ht r hs
  have l3 := hD.baseBlend_lt ht
  refine ⟨(hD.strictMonoOn_heightBlend ht r).injOn hs (level_mem_Icc _) ?_,
    hEm.injOn hq.2 (level_mem_Icc _) ?_⟩
  · rw [(hD.heightBlend_level t r).2]
    cases hσr : σ r <;> simp only [hσr, Bool.false_eq_true, if_true, if_false] at l2 <;> linarith
  · show _ = (1 - t) * η (level (σ r)) + t * (1 / 3 + 1 / 12 * level (σ r))
    rw [sideBlend_level]
    cases hσr : σ r <;> simp only [hσr, Bool.false_eq_true, if_true, if_false] at l2 <;> linarith

/-- The blended legs sit on the blended bases in their order. -/
theorem legs_attached_blend (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (ht : t ∈ Icc (0 : ℝ) 1) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun (b : Fin D.graph.ribbons × Bool) (x : ℝ) =>
        IsLegAt (strandBlend D σ η P t b.1)
          (fun s => (1 - t) • D.framing b.1 s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (fun q => (1 - t) • D.plaque c q +
            t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q)
          b.2 top x) (D.graph.legs c top) xs := by
  choose X hX hXy using hD.exists_base_place hP ht
  have hmem : ∀ b ∈ D.graph.legs c top, σ b.1 = top := fun b hb =>
    (hD.mem_legs_iff _ _).1 (by rw [← hD.leg_eq top b hb]; exact hb)
  refine ⟨(D.graph.legs c top).map fun b => X b.1, ?_, ?_, ?_⟩
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    refine (hD.sorted top).imp_of_mem fun {b b'} hb hb' hlt => ?_
    have hs : σ b.1 = σ b'.1 := (hmem b hb).trans (hmem b' hb').symm
    have hl := pathBlend_lt (η := η) hP ht hs hlt (baseBlend η t (σ b.1))
    conv_rhs at hl => rw [hs]
    rw [← hXy b.1, ← hXy b'.1] at hl
    exact ((hD.strictMonoOn_widthBlend ht).lt_iff_lt (Ioo_subset_Icc_self (hX _))
      (Ioo_subset_Icc_self (hX _))).1 hl
  · intro x hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact hX _
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro b hb
    obtain ⟨r, e⟩ := b
    obtain rfl : σ r = top := hmem _ hb
    obtain rfl : e = !σ r := congrArg Prod.snd (hD.leg_eq _ _ hb)
    have hq : (X r, level (σ r)) ∈ unitSquare := ⟨Ioo_subset_Icc_self (hX r), level_mem_Icc _⟩
    have hs0 : level (!σ r) ∈ Icc (0 : ℝ) 1 := level_mem_Icc _
    obtain ⟨a, ha, b, hb', he⟩ := hD.fderiv_plaqueBlend ht c hq
    obtain ⟨d, k, hk, hd⟩ := hD.deriv_strandBlend hP ht r hs0
    refine ⟨?_, ⟨outward (σ r) * d / a, k / b, div_pos hk hb', ?_⟩, ?_⟩
    · change strandBlend D σ η P t r (level (!σ r)) = (1 - t) • D.plaque c (X r, level (σ r)) +
        t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) (X r, level (σ r))
      rw [hD.strandBlend_eq t r hs0, hD.plaqueBlend_eq t c hq, (hD.heightBlend_level t r).2,
        hXy r, sideBlend_level]
    · rw [hd, he, he]
      cases σ r <;> simp [outward, hb'.ne', ha.ne']
    · change 0 < det3 _ _ ((1 - t) • D.framing r (level (!σ r)) + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      rw [hD.framingBlend_eq t r hs0, he, he]
      simpa [det3] using mul_pos ha hb'

/-- A blended ribbon is inside the cube but at its free end. -/
theorem strandBlend_mem_openCube (hD : IsStraightCoupon D c σ y h ρ η)
    (hP : IsStackPaths D σ y P) (ht : t ∈ Icc (0 : ℝ) 1) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ level (σ r)) :
    strandBlend D σ η P t r s ∈ openCube := by
  rw [hD.strandBlend_eq t r hs]
  refine ⟨⟨⟨by norm_num, by norm_num⟩,
    MovingPoints.combo_mem_Ioo (hD.place_mem r) (hP.mem _ _) ht.1 ht.2⟩, ?_⟩
  have h1 := hD.heightBlend_level t r
  have h2 := hD.heightBlend_side ht r hs
  have h3 := hD.baseBlend_mem ht
  have hm := hD.strictMonoOn_heightBlend ht r
  cases hσr : σ r <;> rw [hσr] at h1 h2 hne <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at h1 h2
  · rw [level_false] at h1 hne
    exact ⟨h1.1 ▸ hm (by norm_num) hs (lt_of_le_of_ne hs.1 (Ne.symm hne)),
      lt_of_le_of_lt h2 (h3 false).2⟩
  · rw [level_true] at h1 hne
    exact ⟨lt_of_lt_of_le (h3 true).1 h2,
      h1.1 ▸ hm hs (by norm_num) (lt_of_le_of_ne hs.2 hne)⟩

/-- The blended coupon is inside the cube. -/
theorem plaqueBlend_mem_openCube (ht : t ∈ Icc (0 : ℝ) 1) (c' : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (1 - t) • D.plaque c' q + t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q ∈
      openCube := by
  have hD := D.plaque_mem_openCube c' q hq
  have hκm : flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q ∈ openCube := by
    refine flatPlaque_mem_openCube ?_ ?_ hq <;>
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      norm_num
  exact ⟨MovingPoints.combo_mem_openSquare hD.1 hκm.1 ht.1 ht.2,
    MovingPoints.combo_mem_Ioo hD.2 hκm.2 ht.1 ht.2⟩

/-- Near the face a blended ribbon stands over its point. -/
theorem eventually_near_face (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (t : ℝ) (r : Fin D.graph.ribbons) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level (σ r)), (strandBlend D σ η P t r s).1 = 1 / 2 ∧
      (strandBlend D σ η P t r s).2.1 = y r ∧
      (1 - t) • D.framing r s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by
  have hcont : Continuous fun s => blendTime η t (σ r) (heightBlend D σ t r s) :=
    continuous_const.add (((continuous_const.mul (D.strand_contDiff r).continuous.snd.snd).add
      (continuous_const.mul (contDiff_stackLegHeight _).continuous)).sub continuous_const |>.mul
        continuous_const)
  have hnear : ∀ᶠ s in 𝓝[Icc 0 1] (level (σ r)),
      |blendTime η t (σ r) (heightBlend D σ t r s) - level (σ r)| < 1 / 12 :=
    nhdsWithin_le_nhds ((((hcont.sub continuous_const).abs).tendsto (level (σ r))).eventually
      (gt_mem_nhds (by rw [Pi.sub_apply, (hD.heightBlend_level t r).1]; simp [blendTime])))
  filter_upwards [self_mem_nhdsWithin, hnear] with s hs hn
  rw [hD.strandBlend_eq t r hs]
  exact ⟨rfl, pathBlend_of_near hP hn.le, hD.framingBlend_eq t r hs⟩

/-- Every time of the blend is a diagram. -/
theorem exists_diagram_blend (hD : IsStraightCoupon D c σ y h ρ η) (hP : IsStackPaths D σ y P)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ S : Diagram A B, S.shape =
      ⟨D.graph, D.colouring, strandBlend D σ η P t,
        fun r s => (1 - t) • D.framing r s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)),
        fun c' q => (1 - t) • D.plaque c' q +
          t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q⟩ := by
  have hface : ∀ r, strandBlend D σ η P t r (level (σ r)) = (1 / 2, y r, level (σ r)) := fun r => by
    rw [hD.strandBlend_eq t r (level_mem_Icc _), (hD.heightBlend_level t r).1,
      pathBlend_of_near hP (by simp [blendTime])]
  refine ⟨{
    graph := D.graph
    colouring := D.colouring
    strand := strandBlend D σ η P t
    framing := fun r s => (1 - t) • D.framing r s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    plaque := fun c' q => (1 - t) • D.plaque c' q +
      t • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) q
    strand_contDiff := fun r => contDiff_strandBlend hP t r
    framing_contDiff := fun r => ((D.framing_contDiff r).const_smul (1 - t)).add contDiff_const
    plaque_contDiff := fun c' => ((D.plaque_contDiff c').const_smul (1 - t)).add
      ((contDiff_flatPlaque _ _ _).const_smul t)
    annular_periodic := fun r hr' => by simp [(hD.end_spec r).1.1] at hr'
    strand_injective := fun r r' s s' hs hs' e =>
      (hD.strandBlend_injective hP ht hs hs' e).imp id Or.inl
    plaque_mem_openCube := fun c' q hq => plaqueBlend_mem_openCube ht c' hq
    strand_mem_openCube := fun r s hs hf =>
      hD.strandBlend_mem_openCube hP ht hs (hf _ (hD.end_spec r).1)
    strand_plaque := fun r c' s q hs hq e => ⟨!σ r, σ r,
      hD.eq_coupon c' ▸ (hD.mem_legs_iff r _).2 rfl, hD.strandBlend_eq_plaqueBlend ht hs hq e⟩
    legs_attached := fun c' top => hD.eq_coupon c' ▸ hD.legs_attached_blend hP ht top
    boundary_covered := fun top a ha => ?_
    plaque_upward := fun c' q hq => ?_
    framing_independent := fun r s hs => ?_
    plaque_immersion := fun c' q hq => ?_
    plaque_injective := fun c' c'' q q' hq hq' e => ?_
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨⟨r, e⟩, hb, he⟩ := D.boundary_covered top a ha
    obtain rfl : e = σ r := hD.eq_side_of_isFree hb
    refine ⟨(r, σ r), hb, ?_⟩
    change D.strand r (level (σ r)) = _ at he
    rw [hD.strand_eq r _ (level_mem_Icc _), (hD.end_spec r).2.2.1] at he
    exact (hface r).trans he
  · obtain ⟨a, -, b, hb, he⟩ := hD.fderiv_plaqueBlend ht c' hq
    rw [he]
    simpa using hb
  · obtain ⟨d, a, ha, he⟩ := hD.deriv_strandBlend hP ht r hs
    rw [hD.framingBlend_eq t r hs, he, LinearIndependent.pair_iff]
    intro u w huw
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add,
      add_zero, Prod.mk_eq_zero] at huw
    exact ⟨(mul_eq_zero.1 huw.2.2).resolve_right ha.ne', huw.1⟩
  · obtain ⟨a, ha, b, hb, he⟩ := hD.fderiv_plaqueBlend ht c' hq
    refine (injective_iff_map_eq_zero _).2 fun w hw' => ?_
    rw [he] at hw'
    simp only [Prod.mk_eq_zero, mul_eq_zero, ha.ne', false_or, hb.ne', true_and] at hw'
    exact Prod.ext hw'.1 hw'.2
  · rw [hD.plaqueBlend_eq t c' hq, hD.plaqueBlend_eq t c'' hq'] at e
    obtain ⟨-, e⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨(hD.eq_coupon c').trans (hD.eq_coupon c'').symm,
      Prod.ext ((hD.strictMonoOn_widthBlend ht).injOn hq.1 hq'.1 e1)
        ((hD.strictMonoOn_sideBlend ht).injOn hq.2 hq'.2 e2)⟩
  · obtain ⟨r, e⟩ := b
    obtain rfl : e = σ r := hD.eq_side_of_isFree hb
    obtain ⟨a, ha, hap, hav, hcol, hdir⟩ := hD.exists_point r
    refine ⟨σ r, a, ha, hcol, ?_, ?_, ?_, ?_⟩
    · cases hσr : σ r <;> simp [RibbonGraphB.upward, hdir]
    · change strandBlend D σ η P t r (level (σ r)) = _
      rw [hface r, hap]
    · change (1 - t) • D.framing r (level (σ r)) + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
      rw [hD.framingBlend_eq t r (level_mem_Icc _), hav]
    · filter_upwards [hD.eventually_near_face hP t r] with s hs
      obtain ⟨h1, h2, h3⟩ := hs
      exact ⟨by rw [h1, hap], by rw [h2, hap],
        h3.trans (hD.framingBlend_eq t r (level_mem_Icc _)).symm⟩

/-- **Straight legs blend into stacked legs.** A coupon with straight legs is deformable into the
coupon of a stack with legs along given paths. -/
theorem exists_isDeformableTo_graphs (hD : IsStraightCoupon D c σ y h ρ η)
    (hP : IsStackPaths D σ y P) :
    ∃ E : Diagram A B, D.IsDeformableTo E ∧ E.shape = ⟨D.graph, D.colouring,
      fun r s => (1 / 2, P r (stackLegHeight (σ r) s), stackLegHeight (σ r) s),
      fun _ _ => (1, 0, 0), fun _ => flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12)⟩ := by
  have hfst : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  have hfst' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  let F : Family A B (Icc 0 1) :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => strandBlend D σ η P z.1 r z.2
      framing := fun r z => (1 - z.1) • D.framing r z.2 + z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      plaque := fun c' z => (1 - z.1) • D.plaque c' z.2 +
        z.1 • flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12) z.2
      strand_contDiffOn := fun r => by
        have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => D.strand r z.2 :=
          (D.strand_contDiff r).comp contDiff_snd
        have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ => stackLegHeight (σ r) z.2 :=
          (contDiff_stackLegHeight _).comp contDiff_snd
        have hHc : ContDiff ℝ ∞ fun z : ℝ × ℝ => heightBlend D σ z.1 r z.2 :=
          (hfst.mul hs.snd.snd).add (contDiff_fst.mul hz)
        have hEc : ContDiff ℝ ∞ fun z : ℝ × ℝ => baseBlend η z.1 (σ r) :=
          (hfst.mul contDiff_const).add (contDiff_fst.mul contDiff_const)
        have hψc : ContDiffOn ℝ ∞
            (fun z : ℝ × ℝ => blendTime η z.1 (σ r) (heightBlend D σ z.1 r z.2))
            (Icc 0 1 ×ˢ univ) :=
          contDiffOn_const.add (((hHc.sub contDiff_const).contDiffOn).mul
            (contDiffOn_const.div (hEc.sub contDiff_const).contDiffOn
              fun z hz => hD.baseBlend_sub_ne hz.1 (σ r)))
        exact (hfst.smul hs).contDiffOn.add (contDiff_fst.contDiffOn.smul
          (contDiffOn_const.prodMk (((hP.contDiff r).comp_contDiffOn hψc).prodMk hz.contDiffOn)))
      framing_contDiffOn := fun r => ((hfst.smul ((D.framing_contDiff r).comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const)).contDiffOn
      plaque_contDiffOn := fun c' => ((hfst'.smul ((D.plaque_contDiff c').comp contDiff_snd)).add
        (contDiff_fst.smul ((contDiff_flatPlaque _ _ _).comp contDiff_snd))).contDiffOn
      exists_diagram := fun _ ht => hD.exists_diagram_blend hP ht }
  have e0 : D = F.diagram 0 (left_mem_Icc.2 zero_le_one) :=
    F.eq_diagram _ (by simp [F, strandBlend, Family.shapeAt, shape])
  refine ⟨F.diagram 1 (right_mem_Icc.2 zero_le_one), ?_, ?_⟩
  · conv_lhs => rw [e0]
    exact F.isDeformableTo
  · rw [F.shape_diagram]
    have hψ1 : ∀ r z, blendTime η 1 (σ r) z = z := fun r z => by
      have hne : baseHeight (σ r) - level (σ r) ≠ 0 := by
        cases σ r <;> norm_num [baseHeight, level]
      have he1 : baseBlend η 1 (σ r) = baseHeight (σ r) := by simp [baseBlend]
      simp only [blendTime, he1, div_self hne]
      ring
    simp [F, Family.shapeAt, strandBlend, heightBlend, hψ1]

end IsStraightCoupon

end Diagrams

end LatticeConjectures.Skein

end
