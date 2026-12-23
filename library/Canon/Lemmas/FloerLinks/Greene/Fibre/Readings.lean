/-
The four circles of the fibres of genus one read in the two sides of the splitting.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.ReadingsPlane
import Canon.Lemmas.FloerLinks.Greene.Fibre.ReadingsSurface

/-!
# The four circles in the two sides

Each of the four circles of the surface crosses the real axis of the reading of either side
twice.  So the arms at `(1, 0, 0)`, and the two side circles at `(-1/3, 0, 0)`, are free bases of
both fundamental groups, whatever the two signs are, and their windings about the two missing
points are known: about `(0, 1)` they are `(-sa, 0)` and `(-sb, -sb)` on the first side and
`(1, 1)` and `(0, 1)` on the second.

## Main results

* `FloerLinks.Greene.Fibre.phaseZero`, `phaseOne`: the directions from the two missing points.
* `FloerLinks.Greene.Fibre.exists_basis_arms_one`, `exists_basis_arms_two`,
  `exists_basis_sides_one`, `exists_basis_sides_two`: the bases.
* `FloerLinks.Greene.Fibre.hasWinding_arms_one`, `hasWinding_arms_two`: the windings.
-/

open Set Function Surface Surface.PointPush Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene.Fibre

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

/-! ### Maps of the plane without two points -/

/-- The direction from `0`. -/
def phaseZero : C(↥twicePuncturedPlane, Circle) :=
  ⟨fun z => unit z (mem_twicePuncturedPlane.1 z.2).1, continuous_unit continuous_subtype_val _⟩

/-- The direction from `1`. -/
def phaseOne : C(↥twicePuncturedPlane, Circle) :=
  ⟨fun z => unit ((z : ℂ) - 1) (sub_ne_zero.2 (mem_twicePuncturedPlane.1 z.2).2),
    continuous_unit (continuous_subtype_val.sub continuous_const) _⟩

/-- The shift of the interval stays in the twice punctured plane. -/
theorem intervalShift_mem (z : ↥twicePuncturedPlane) :
    (1 - (z : ℂ))⁻¹ ∈ twicePuncturedPlane := by
  obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 z.2
  refine mem_twicePuncturedPlane.2 ⟨inv_ne_zero (sub_ne_zero.2 (Ne.symm h1)), fun h => h0 ?_⟩
  have := inv_eq_one.1 h
  linear_combination -this

/-- The map `z ↦ 1 / (1 - z)`, which permutes the three intervals. -/
def intervalShift : C(↥twicePuncturedPlane, ↥twicePuncturedPlane) :=
  ⟨fun z => ⟨(1 - (z : ℂ))⁻¹, intervalShift_mem z⟩,
    Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).inv₀ fun z =>
      sub_ne_zero.2 (Ne.symm (mem_twicePuncturedPlane.1 z.2).2)) _⟩

/-- It keeps the side of the real line. -/
theorem exists_im_intervalShift (z : ↥twicePuncturedPlane) :
    ∃ κ : ℝ, 0 < κ ∧ (intervalShift z : ℂ).im = κ * (z : ℂ).im := by
  have h := sub_ne_zero.2 (Ne.symm (mem_twicePuncturedPlane.1 z.2).2)
  refine ⟨(Complex.normSq (1 - (z : ℂ)))⁻¹, inv_pos.2 (Complex.normSq_pos.2 h), ?_⟩
  simp [intervalShift, Complex.inv_im]
  ring

/-- It moves each interval to the next. -/
theorem re_intervalShift {z : ↥twicePuncturedPlane} (h : (z : ℂ).im = 0) :
    (intervalShift z : ℂ).im = 0 ∧
      ((z : ℂ).re < 0 → 0 < (intervalShift z : ℂ).re ∧ (intervalShift z : ℂ).re < 1) ∧
      (0 < (z : ℂ).re → (z : ℂ).re < 1 → 1 < (intervalShift z : ℂ).re) ∧
      (1 < (z : ℂ).re → (intervalShift z : ℂ).re < 0) := by
  have e : (intervalShift z : ℂ) = (((1 - (z : ℂ).re)⁻¹ : ℝ) : ℂ) := by
    have : (z : ℂ) = ((z : ℂ).re : ℂ) := Complex.ext rfl (by simpa using h)
    show (1 - (z : ℂ))⁻¹ = _
    rw [this]
    push_cast
    rfl
  rw [e, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, fun a => ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩,
    fun a b => (one_lt_inv₀ (by linarith)).2 (by linarith), fun a => inv_lt_zero.2 (by linarith)⟩

/-- The two windings of a curve crossing the real line twice. -/
theorem hasWinding_phases {X : Type*} [TopologicalSpace X] (Ψ : C(X, ↥twicePuncturedPlane))
    (γ : C(ℝ, X)) (hp : Periodic γ (2 * π)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (him : ∀ t, ∃ κ : ℝ, 0 < κ ∧ (Ψ (γ t) : ℂ).im = κ * (s * Real.sin t)) {d₀ d₁ : ℤ}
    (h₀ : 0 < (Ψ (γ 0) : ℂ).re ∧ (Ψ (γ π) : ℂ).re < 0 ∧ d₀ = s ∨
      (Ψ (γ 0) : ℂ).re < 0 ∧ 0 < (Ψ (γ π) : ℂ).re ∧ d₀ = -s ∨
      0 < (Ψ (γ 0) : ℂ).re * (Ψ (γ π) : ℂ).re ∧ d₀ = 0)
    (h₁ : 1 < (Ψ (γ 0) : ℂ).re ∧ (Ψ (γ π) : ℂ).re < 1 ∧ d₁ = s ∨
      (Ψ (γ 0) : ℂ).re < 1 ∧ 1 < (Ψ (γ π) : ℂ).re ∧ d₁ = -s ∨
      0 < ((Ψ (γ 0) : ℂ).re - 1) * ((Ψ (γ π) : ℂ).re - 1) ∧ d₁ = 0) :
    HasWinding (fun t => phaseZero (Ψ (γ t))) d₀ ∧ HasWinding (fun t => phaseOne (Ψ (γ t))) d₁ := by
  have hc : Continuous fun t => (Ψ (γ t) : ℂ) := by fun_prop
  have hcp : Periodic (fun t => (Ψ (γ t) : ℂ)) (2 * π) := fun t => by
    show (Ψ (γ (t + 2 * π)) : ℂ) = _
    rw [hp t]
  refine ⟨hasWinding_unit_of_crossing hc hcp
      (fun t => (mem_twicePuncturedPlane.1 (Ψ (γ t)).2).1) hs him h₀,
    hasWinding_unit_of_crossing (f := fun t => (Ψ (γ t) : ℂ) - 1) (hc.sub continuous_const)
      (fun t => by show (Ψ (γ (t + 2 * π)) : ℂ) - 1 = _; rw [hp t])
      (fun t => sub_ne_zero.2 (mem_twicePuncturedPlane.1 (Ψ (γ t)).2).2) hs
      (fun t => by simpa using him t) ?_⟩
  simpa [sub_pos, sub_neg] using h₁

/-- The two generators of a basis may be exchanged. -/
theorem exists_mulEquiv_swap {X : Type*} [TopologicalSpace X] {x y : X} (h : x = y)
    (p : Path x x) (q : Path y y)
    (he : ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup X y,
      e (FreeGroup.of 0) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∧
        e (FreeGroup.of 1) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.cast h.symm h.symm))) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup X x,
      e (FreeGroup.of 0) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∧
        e (FreeGroup.of 1) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.cast h h)) := by
  subst h
  obtain ⟨e, h0, h1⟩ := he
  refine ⟨(FreeGroup.freeGroupCongr (Equiv.swap 0 1)).trans e, ?_, ?_⟩
  · show e (FreeGroup.map (Equiv.swap 0 1) (FreeGroup.of 0)) = _
    simpa using h1
  · show e (FreeGroup.map (Equiv.swap 0 1) (FreeGroup.of 1)) = _
    simpa using h0

/-! ### The circles -/

/-- The real points of the four circles. -/
theorem circle_ends (s : ℝ) :
    (armA s 0 = !₂[1, 0, 0] ∧ armA s π = !₂[-2 / 3, 0, 0]) ∧
      (armB s 0 = !₂[1, 0, 0] ∧ armB s π = !₂[1 / 3, 0, 0]) ∧
      (sideA s 0 = !₂[-1 / 3, 0, 0] ∧ sideA s π = !₂[-1, 0, 0]) ∧
      (sideB s π = !₂[-1 / 3, 0, 0] ∧ sideB s (π + π) = !₂[2 / 3, 0, 0]) := by
  have h : Real.sin (π + π) = 0 ∧ Real.cos (π + π) = 1 := by simp [← two_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> norm_num [armA, armB, sideA, sideB, liftedCircle, h])

variable {c r K A₀ B₀ s : ℝ}

/-- A circle of the surface seen in the first side. -/
theorem im_innerMap_circle (hK : 0 < K) (h : |B₀| < A₀)
    (hm : ∀ t, liftedCircle c r K A₀ B₀ s t ∈ Surface.standard 2) (γ : C(ℝ, sideOne))
    (hγ : ∀ t, (γ t : S3) = exteriorMap (liftedCircle c r K A₀ B₀ s t)) (t : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ (innerMap (γ t) : ℂ).im = κ * (s * Real.sin t) := by
  obtain ⟨κ, hκ, e⟩ := exists_im_innerMap
    (smoothHandlebody_subset_exteriorDomain (le_of_eq (hm t))) (exteriorMap_mem_inter (hm t)).1
  refine ⟨κ * (K * √(A₀ + B₀ * Real.cos t)),
    mul_pos hκ (mul_pos hK (Real.sqrt_pos.2 (radicand_pos h t))), ?_⟩
  rw [show γ t = ⟨_, (exteriorMap_mem_inter (hm t)).1⟩ from Subtype.ext (hγ t), e,
    (liftedCircle_apply c r K A₀ B₀ s t).2.2]
  ring

/-- A circle of the surface seen in the second side. -/
theorem im_outerMap_circle (hr : 0 < r)
    (hm : ∀ t, liftedCircle c r K A₀ B₀ s t ∈ Surface.standard 2) (γ : C(ℝ, sideTwo))
    (hγ : ∀ t, (γ t : S3) = exteriorMap (liftedCircle c r K A₀ B₀ s t)) (t : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ (outerMap (γ t) : ℂ).im = κ * Real.sin t := by
  obtain ⟨κ, hκ, e⟩ := exists_im_outerMap
    (smoothHandlebody_subset_exteriorDomain (le_of_eq (hm t))) (exteriorMap_mem_inter (hm t)).2
  refine ⟨κ * r, mul_pos hκ hr, ?_⟩
  rw [show γ t = ⟨_, (exteriorMap_mem_inter (hm t)).2⟩ from Subtype.ext (hγ t), e,
    (liftedCircle_apply c r K A₀ B₀ s t).2.1]
  ring

/-- A real point of a curve seen in the first side. -/
theorem innerMap_eq_crossing {y : sideOne} {x : ℝ} (hy : (y : S3) = exteriorMap !₂[x, 0, 0]) :
    ((x = 1 ∨ x = -1) → (innerMap y : ℂ).re < 0) ∧
      ((x = -1 / 3 ∨ x = -2 / 3) → 0 < (innerMap y : ℂ).re ∧ (innerMap y : ℂ).re < 1) ∧
      ((x = 1 / 3 ∨ x = 2 / 3) → 1 < (innerMap y : ℂ).re) := by
  have h : exteriorMap !₂[x, 0, 0] ∈ sideOne := hy ▸ y.2
  rw [show y = ⟨_, h⟩ from Subtype.ext hy]
  exact innerMap_crossing rfl h

/-- A real point of a curve seen in the second side. -/
theorem outerMap_eq_crossing {y : sideTwo} {x : ℝ} (hy : (y : S3) = exteriorMap !₂[x, 0, 0]) :
    ((x = -1 ∨ x = -2 / 3) → (outerMap y : ℂ).re < 0) ∧
      ((x = -1 / 3 ∨ x = 1 / 3) → 0 < (outerMap y : ℂ).re ∧ (outerMap y : ℂ).re < 1) ∧
      ((x = 1 ∨ x = 2 / 3) → 1 < (outerMap y : ℂ).re) := by
  have h : exteriorMap !₂[x, 0, 0] ∈ sideTwo := hy ▸ y.2
  rw [show y = ⟨_, h⟩ from Subtype.ext hy]
  exact outerMap_crossing rfl h

variable {sa sb : ℤ}

/-- The real square of a sign and of its negative is one. -/
theorem sq_cast_eq_one {n : ℤ} (h : n = 1 ∨ n = -1) : (n : ℝ) ^ 2 = 1 ∧ (-(n : ℝ)) ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- Where the two arms are in the first side. -/
theorem readings_arms_one (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (A B : C(ℝ, sideOne))
    (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) :
    ((∀ t, ∃ κ : ℝ, 0 < κ ∧ (innerMap (A t) : ℂ).im = κ * (sa * Real.sin t)) ∧
        ∀ t, ∃ κ : ℝ, 0 < κ ∧ (innerMap (B t) : ℂ).im = κ * (sb * Real.sin t)) ∧
      (innerMap (A 0) : ℂ).re < 0 ∧ (innerMap (B 0) : ℂ).re < 0 ∧
      (0 < (innerMap (A π) : ℂ).re ∧ (innerMap (A π) : ℂ).re < 1) ∧
      1 < (innerMap (B π) : ℂ).re := by
  obtain ⟨⟨a0, aπ⟩, -⟩ := circle_ends (sa : ℝ)
  obtain ⟨-, ⟨b0, bπ⟩, -⟩ := circle_ends (sb : ℝ)
  exact ⟨⟨im_innerMap_circle (by norm_num) (by norm_num) (armA_mem (sq_cast_eq_one ha).1) A hA,
      im_innerMap_circle (by norm_num) (by norm_num) (armB_mem (sq_cast_eq_one hb).1) B hB⟩,
    (innerMap_eq_crossing ((hA 0).trans (congrArg _ a0))).1 (.inl rfl),
    (innerMap_eq_crossing ((hB 0).trans (congrArg _ b0))).1 (.inl rfl),
    (innerMap_eq_crossing ((hA π).trans (congrArg _ aπ))).2.1 (.inr rfl),
    (innerMap_eq_crossing ((hB π).trans (congrArg _ bπ))).2.2 (.inl rfl)⟩

/-- Where the two arms are in the second side. -/
theorem readings_arms_two (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (A B : C(ℝ, sideTwo))
    (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) :
    ((∀ t, ∃ κ : ℝ, 0 < κ ∧ (outerMap (A t) : ℂ).im = κ * Real.sin t) ∧
        ∀ t, ∃ κ : ℝ, 0 < κ ∧ (outerMap (B t) : ℂ).im = κ * Real.sin t) ∧
      1 < (outerMap (A 0) : ℂ).re ∧ 1 < (outerMap (B 0) : ℂ).re ∧
      (outerMap (A π) : ℂ).re < 0 ∧
      0 < (outerMap (B π) : ℂ).re ∧ (outerMap (B π) : ℂ).re < 1 := by
  obtain ⟨⟨a0, aπ⟩, -⟩ := circle_ends (sa : ℝ)
  obtain ⟨-, ⟨b0, bπ⟩, -⟩ := circle_ends (sb : ℝ)
  exact ⟨⟨im_outerMap_circle (by norm_num) (armA_mem (sq_cast_eq_one ha).1) A hA,
      im_outerMap_circle (by norm_num) (armB_mem (sq_cast_eq_one hb).1) B hB⟩,
    (outerMap_eq_crossing ((hA 0).trans (congrArg _ a0))).2.2 (.inl rfl),
    (outerMap_eq_crossing ((hB 0).trans (congrArg _ b0))).2.2 (.inl rfl),
    (outerMap_eq_crossing ((hA π).trans (congrArg _ aπ))).1 (.inr rfl),
    (outerMap_eq_crossing ((hB π).trans (congrArg _ bπ))).2.1 (.inr rfl)⟩

/-- **The windings of the arms in the first side.** -/
theorem hasWinding_arms_one (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (A B : C(ℝ, sideOne))
    (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) :
    (HasWinding (fun t => phaseZero (innerMap (A t))) (-sa) ∧
        HasWinding (fun t => phaseOne (innerMap (A t))) 0) ∧
      HasWinding (fun t => phaseZero (innerMap (B t))) (-sb) ∧
        HasWinding (fun t => phaseOne (innerMap (B t))) (-sb) := by
  obtain ⟨⟨ia, ib⟩, a0, b0, ⟨aπ, aπ'⟩, bπ⟩ := readings_arms_one ha hb A B hA hB
  have pA : Periodic A (2 * π) := fun t => Subtype.ext <| by
    rw [hA, hA, armA, periodic_liftedCircle]
  have pB : Periodic B (2 * π) := fun t => Subtype.ext <| by
    rw [hB, hB, armB, periodic_liftedCircle]
  exact ⟨hasWinding_phases innerMap A pA ha ia (.inr (.inl ⟨a0, aπ, rfl⟩))
      (.inr (.inr ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), rfl⟩)),
    hasWinding_phases innerMap B pB hb ib (.inr (.inl ⟨b0, by linarith, rfl⟩))
      (.inr (.inl ⟨by linarith, bπ, rfl⟩))⟩

/-- **The windings of the arms in the second side.** -/
theorem hasWinding_arms_two (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (A B : C(ℝ, sideTwo))
    (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) :
    (HasWinding (fun t => phaseZero (outerMap (A t))) 1 ∧
        HasWinding (fun t => phaseOne (outerMap (A t))) 1) ∧
      HasWinding (fun t => phaseZero (outerMap (B t))) 0 ∧
        HasWinding (fun t => phaseOne (outerMap (B t))) 1 := by
  obtain ⟨⟨ia, ib⟩, a0, b0, aπ, bπ, bπ'⟩ := readings_arms_two ha hb A B hA hB
  have pA : Periodic A (2 * π) := fun t => Subtype.ext <| by
    rw [hA, hA, armA, periodic_liftedCircle]
  have pB : Periodic B (2 * π) := fun t => Subtype.ext <| by
    rw [hB, hB, armB, periodic_liftedCircle]
  exact ⟨hasWinding_phases outerMap A pA (s := 1) (.inl rfl) (by simpa using ia)
      (.inl ⟨by linarith, aπ, rfl⟩) (.inl ⟨a0, by linarith, rfl⟩),
    hasWinding_phases outerMap B pB (s := 1) (.inl rfl) (by simpa using ib)
      (.inr (.inr ⟨mul_pos (by linarith) bπ, rfl⟩)) (.inl ⟨b0, bπ', rfl⟩)⟩

/-- **The arms are a free basis of the group of the first side.** -/
theorem exists_basis_arms_one (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideOne)) (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) (pA : Periodic A (2 * π))
    (pB : Periodic B (2 * π)) (hAB : A 0 = B 0) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup sideOne (A 0),
      e (FreeGroup.of 0) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
        e (FreeGroup.of 1) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB)) := by
  obtain ⟨⟨ia, ib⟩, a0, b0, ⟨aπ, aπ'⟩, bπ⟩ := readings_arms_one ha hb A B hA hB
  obtain ⟨⟨a₀, ha₀, i0⟩, ⟨a₁, ha₁, i1⟩⟩ := ia π, ib π
  have z : ∀ {γ : C(ℝ, sideOne)} {t κ : ℝ} {n : ℤ},
      (innerMap (γ t) : ℂ).im = κ * (n * Real.sin t) → Real.sin t = 0 →
        (innerMap (γ t) : ℂ).im = 0 := fun h h' => by rw [h, h', mul_zero, mul_zero]
  have im' : ∀ (γ : C(ℝ, sideOne)) {n : ℤ},
      (∀ t, ∃ κ : ℝ, 0 < κ ∧ (innerMap (γ t) : ℂ).im = κ * (n * Real.sin t)) → ∀ t, ∃ κ : ℝ,
        0 < κ ∧ ((intervalShift.comp innerMap) (γ t) : ℂ).im = κ * (n * Real.sin t) :=
      fun γ _ h t => by
    obtain ⟨κ, hκ, e⟩ := h t
    obtain ⟨μ, hμ, e'⟩ := exists_im_intervalShift (innerMap (γ t))
    exact ⟨μ * κ, mul_pos hμ hκ, by rw [ContinuousMap.comp_apply, e', e, mul_assoc]⟩
  refine exists_mulEquiv_swap hAB _ _ (exists_mulEquiv_periodLoop isSmoothHandlebody_sideOne
    (intervalShift.comp innerMap) B A pB pA hAB.symm ?_ hb ha (im' B ib) (im' A ia) ?_ ?_)
  · obtain ⟨κ, -, e⟩ := ib 0
    exact (re_intervalShift (z e Real.sin_zero)).2.1 b0
  · exact (re_intervalShift (z i1 Real.sin_pi)).2.2.2 bπ
  · exact (re_intervalShift (z i0 Real.sin_pi)).2.2.1 aπ aπ'

/-- **The arms are a free basis of the group of the second side.** -/
theorem exists_basis_arms_two (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideTwo)) (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) (pA : Periodic A (2 * π))
    (pB : Periodic B (2 * π)) (hAB : A 0 = B 0) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup sideTwo (A 0),
      e (FreeGroup.of 0) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
        e (FreeGroup.of 1) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB)) := by
  obtain ⟨⟨ia, ib⟩, a0, b0, aπ, bπ, bπ'⟩ := readings_arms_two ha hb A B hA hB
  obtain ⟨⟨a₀, ha₀, i0⟩, ⟨a₁, ha₁, i1⟩⟩ := ia π, ib π
  have z : ∀ {γ : C(ℝ, sideTwo)} {t κ : ℝ},
      (outerMap (γ t) : ℂ).im = κ * Real.sin t → Real.sin t = 0 →
        (outerMap (γ t) : ℂ).im = 0 := fun h h' => by rw [h, h', mul_zero]
  have im' : ∀ (γ : C(ℝ, sideTwo)),
      (∀ t, ∃ κ : ℝ, 0 < κ ∧ (outerMap (γ t) : ℂ).im = κ * Real.sin t) → ∀ t, ∃ κ : ℝ,
        0 < κ ∧ (((intervalShift.comp intervalShift).comp outerMap) (γ t) : ℂ).im =
          κ * (((1 : ℤ) : ℝ) * Real.sin t) := fun γ h t => by
    obtain ⟨κ, hκ, e⟩ := h t
    obtain ⟨μ, hμ, e'⟩ := exists_im_intervalShift (outerMap (γ t))
    obtain ⟨ν, hν, e''⟩ := exists_im_intervalShift (intervalShift (outerMap (γ t)))
    refine ⟨ν * μ * κ, mul_pos (mul_pos hν hμ) hκ, ?_⟩
    simp only [ContinuousMap.comp_apply, e'', e', e]
    push_cast
    ring
  refine exists_mulEquiv_swap hAB _ _ (exists_mulEquiv_periodLoop isSmoothHandlebody_sideTwo
    ((intervalShift.comp intervalShift).comp outerMap) B A pB pA hAB.symm ?_ (sA := 1) (sB := 1)
      (.inl rfl) (.inl rfl) (im' B ib) (im' A ia) ?_ ?_)
  · obtain ⟨κ, -, e⟩ := ib 0
    have h := re_intervalShift (z e Real.sin_zero)
    exact (re_intervalShift h.1).2.1 (h.2.2.2 b0)
  · have h := re_intervalShift (z i1 Real.sin_pi)
    exact (re_intervalShift h.1).2.2.2 (h.2.2.1 bπ bπ')
  · have h := re_intervalShift (z i0 Real.sin_pi)
    exact (re_intervalShift h.1).2.2.1 (h.2.1 aπ).1 (h.2.1 aπ).2

/-- **The side circles are a free basis of the group of the first side.** -/
theorem exists_basis_sides_one (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideOne)) (hA : ∀ t, (A t : S3) = exteriorMap (sideA (-sa) t))
    (hB : ∀ t, (B t : S3) = exteriorMap (sideB (-sb) (t + π))) (pA : Periodic A (2 * π))
    (pB : Periodic B (2 * π)) (hAB : A 0 = B 0) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup sideOne (A 0),
      e (FreeGroup.of 0) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
        e (FreeGroup.of 1) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB)) := by
  obtain ⟨-, -, ⟨a0, aπ⟩, -⟩ := circle_ends (-(sa : ℝ))
  obtain ⟨-, -, -, ⟨-, bπ⟩⟩ := circle_ends (-(sb : ℝ))
  refine exists_mulEquiv_periodLoop isSmoothHandlebody_sideOne innerMap A B pA pB hAB
    ((innerMap_eq_crossing ((hA 0).trans (congrArg _ a0))).2.1 (.inl rfl))
    (sA := -sa) (sB := sb) (by omega) hb (fun t => ?_) (fun t => ?_)
    ((innerMap_eq_crossing ((hA π).trans (congrArg _ aπ))).1 (.inr rfl))
    ((innerMap_eq_crossing ((hB π).trans (congrArg _ bπ))).2.2 (.inr rfl))
  · push_cast
    exact im_innerMap_circle (by norm_num) (by norm_num) (sideA_mem (sq_cast_eq_one ha).2) A hA t
  · obtain ⟨κ, hκ, e⟩ := im_innerMap_circle (by norm_num) (by norm_num)
      (sideB_mem (sq_cast_eq_one hb).2) (B.comp ⟨fun t => t - π, by fun_prop⟩)
      (fun t => by simp [hB, sideB]) (t + π)
    refine ⟨κ, hκ, ?_⟩
    simpa [Real.sin_add_pi] using e

/-- **The side circles are a free basis of the group of the second side.** -/
theorem exists_basis_sides_two (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideTwo)) (hA : ∀ t, (A t : S3) = exteriorMap (sideA (-sa) t))
    (hB : ∀ t, (B t : S3) = exteriorMap (sideB (-sb) (t + π))) (pA : Periodic A (2 * π))
    (pB : Periodic B (2 * π)) (hAB : A 0 = B 0) :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup sideTwo (A 0),
      e (FreeGroup.of 0) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodLoop A pA)) ∧
        e (FreeGroup.of 1) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((periodLoop B pB).cast hAB hAB)) := by
  obtain ⟨-, -, ⟨a0, aπ⟩, -⟩ := circle_ends (-(sa : ℝ))
  obtain ⟨-, -, -, ⟨-, bπ⟩⟩ := circle_ends (-(sb : ℝ))
  refine exists_mulEquiv_periodLoop isSmoothHandlebody_sideTwo outerMap A B pA pB hAB
    ((outerMap_eq_crossing ((hA 0).trans (congrArg _ a0))).2.1 (.inl rfl))
    (sA := 1) (sB := -1) (.inl rfl) (.inr rfl) (fun t => ?_) (fun t => ?_)
    ((outerMap_eq_crossing ((hA π).trans (congrArg _ aπ))).1 (.inl rfl))
    ((outerMap_eq_crossing ((hB π).trans (congrArg _ bπ))).2.2 (.inr rfl))
  · simpa using im_outerMap_circle (by norm_num) (sideA_mem (sq_cast_eq_one ha).2) A hA t
  · obtain ⟨κ, hκ, e⟩ := im_outerMap_circle (by norm_num)
      (sideB_mem (sq_cast_eq_one hb).2) (B.comp ⟨fun t => t - π, by fun_prop⟩)
      (fun t => by simp [hB, sideB]) (t + π)
    refine ⟨κ, hκ, ?_⟩
    simpa [Real.sin_add_pi] using e

end FloerLinks.Greene.Fibre

end
