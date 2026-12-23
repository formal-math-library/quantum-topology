/-
The relation between the holonomies of a twisted connection which is flat off a layer of loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Lifts
import Canon.Lemmas.FurtherProofs.PropertyP.End.Square
import Canon.Lemmas.FurtherProofs.PropertyP.End.Transport

/-!
# The holonomies of a solution

On an odd covering of the closed manifold of a knot let a twisted connection be flat off a layer of
loops over the rectangle, where its curvature is a multiple of an odd function of the holonomy.
Then the holonomies along the two circles of the torus part commute with the meridian, and their
commutator is minus the longitude times the exponential of the odd function.

## Main definitions and results

* `FurtherProofs.PropertyP.peripheral`: the boundary of the exterior.
* `FurtherProofs.PropertyP.IsCoordinates.commutator_eq`: the commutator.
* `FurtherProofs.PropertyP.IsCoordinates.commute`: the holonomies commute with the meridian.
* `FurtherProofs.PropertyP.IsCoordinates.holonomyHom_eq`: the representation of the group of
  the knot.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- The right side of the square by its height. -/
theorem im_edge_arctan {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.arctan x ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) ∧ (edge (Real.arctan x)).im = x := by
  have h : Real.arctan x ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact ⟨Real.arctan_strictMono.monotone hx.1, Real.arctan_strictMono.monotone hx.2⟩
  refine ⟨h, ?_⟩
  have h1 := re_edge_right h
  have h2 := Real.tan_arctan x
  rw [edge, re_squarePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  rw [edge, im_squarePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos x).ne'] at h2
  rw [h2, mul_left_comm, h1, mul_one]

/-- The exponential of an odd function at a conjugate of the inverse. -/
theorem exp_oddValue_conj (c : ℕ →₀ ℝ) (r : ℝ) (b m : unitary ℍ[ℝ]) :
    NormedSpace.exp (-r • oddValue c ((b⁻¹ * m⁻¹ * b : unitary ℍ[ℝ]) : ℍ[ℝ])) =
      (b⁻¹ : unitary ℍ[ℝ]) * NormedSpace.exp (r • oddValue c m) * b := by
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  have him : ∀ x : ℍ[ℝ], (star x).im = -x.im := fun x => by ext <;> simp
  have h2 : oddValue c (star (m : ℍ[ℝ])) = -oddValue c m := by
    simp only [oddValue, Finsupp.sum, ← star_pow, him, smul_neg, Finset.sum_neg_distrib]
  have h1 := oddValue_conj (c := c) b⁻¹ (star (m : ℍ[ℝ]))
  have hb : star ((b⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = (b : ℍ[ℝ]) := star_star (b : ℍ[ℝ])
  have h3 := NormedSpace.exp_conj ((b⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) (r • oddValue c m)
    (by rw [Unitary.coe_inv]; exact inv_ne_zero (norm_ne_zero_iff.1 (by simp)))
  rw [hb, h2] at h1
  rw [Unitary.coe_inv, inv_inv] at h3
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_inv,
    show ((m⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = star (m : ℍ[ℝ]) from rfl]
  rw [Unitary.coe_inv] at h1
  rw [h1, ← h3]
  simp

/-- The commutator from the relation of the transports round the square. -/
theorem commutator_eq_of_square {B P L u v V₀ V₁ : unitary ℍ[ℝ]} {Y : ℍ[ℝ]}
    (hvu : v * u⁻¹ = -(u⁻¹ * v))
    (h : (((P * v⁻¹)⁻¹ * (B * v⁻¹) : unitary ℍ[ℝ]) : ℍ[ℝ]) * (V₁⁻¹ * V₀ : unitary ℍ[ℝ]) =
      (((L * u⁻¹)⁻¹ * (1 * u⁻¹) : unitary ℍ[ℝ]) : ℍ[ℝ]) * (P⁻¹ * B : unitary ℍ[ℝ]) *
        ((B⁻¹ : unitary ℍ[ℝ]) * Y * B)) :
    ((P * u * (L * v) * (P * u)⁻¹ * (L * v)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      -(Y * (B * (V₀⁻¹ * V₁) * (v * B⁻¹ * v⁻¹) * L⁻¹ : unitary ℍ[ℝ])) := by
  have hY : Y =
      ((P * u * L * u⁻¹ * v * P⁻¹ * B * v⁻¹ * V₁⁻¹ * V₀ * B⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
    have h1 := congrArg (fun x => ((P * u * L * u⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * x *
      (B⁻¹ : unitary ℍ[ℝ])) h
    calc Y = ((P * u * L * u⁻¹ * ((L * u⁻¹)⁻¹ * (1 * u⁻¹) * (P⁻¹ * B) * B⁻¹) : unitary ℍ[ℝ]) :
          ℍ[ℝ]) * Y * ((B * B⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
          rw [mul_inv_cancel, show P * u * L * u⁻¹ * ((L * u⁻¹)⁻¹ * (1 * u⁻¹) * (P⁻¹ * B) * B⁻¹) = 1
            by group]
          simp
      _ = _ := by
        simpa only [Submonoid.coe_mul, mul_inv_rev, inv_inv, one_mul, mul_assoc] using h1.symm
  rw [hY, ← Submonoid.coe_mul, ← Unitary.coe_neg]
  refine congrArg Subtype.val ?_
  calc P * u * (L * v) * (P * u)⁻¹ * (L * v)⁻¹ = P * u * L * (v * u⁻¹) * P⁻¹ * (L * v)⁻¹ := by group
    _ = _ := by
      simp only [hvu, mul_neg, neg_mul]
      group

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (T : Knot.Tube K)

/-- The boundary of the exterior, in the coordinates meridian and longitude. -/
def peripheral : C(ℝ × ℝ, K.complement) :=
  ⟨fun z => ⟨T 0 (z.2, (Circle.exp z.1 : ℂ)), T.mem_complement 0 z.2 (Circle.coe_ne_zero _)⟩,
    ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩

variable {T} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A : Form N}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}
  {w₁ w₂ w : ℝ × ℝ → unitary ℍ[ℝ]}

/-- The longitude is the product of the four sides of the square. -/
theorem IsCoordinates.eq_mul (hco : IsCoordinates T π g h K₁ K₂ φ R) (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (h₁ : ∀ z, K₁ z ∈ flatPart e A) (h₂ : ∀ z, K₂ z ∈ flatPart e A)
    (hw₁ : IsTransportPotential e A K₁ w₁) (hw₂ : IsTransportPotential e A K₂ w₂)
    (hw : IsTransportPotential e A (R ∘ peripheral T) w) (h10 : w₁ (0, -1) = 1)
    (h20 : w₂ (0, -1) = 1) (h0 : w (0, -(3 * Real.pi / 4)) = 1) {v : unitary ℍ[ℝ]}
    (hv : (v : ℍ[ℝ]) = q h) :
    w (0, 5 * Real.pi / 4) = w₁ (0, 1) * ((w (0, -(Real.pi / 4)))⁻¹ * w (0, Real.pi / 4)) *
      (v * (w₁ (0, 1))⁻¹ * v⁻¹) * (w₂ (0, 1))⁻¹ := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hpi := Real.pi_pos
  let P (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) : Path ((0, f a) : ℝ × ℝ) (0, f b) :=
    { toFun := fun s => (0, f (a + (b - a) * s))
      continuous_toFun := continuous_const.prodMk (hf.comp (by fun_prop))
      source' := by simp
      target' := by simp }
  have hP : ∀ {a b : ℝ}, a ≤ b → ∀ s : unitInterval, a + (b - a) * s ∈ Icc a b := fun hab s =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab) s.2.1), by
      nlinarith [s.2.2, sub_nonneg.2 hab]⟩
  have hre : Continuous fun t => (edge t).re := Complex.continuous_re.comp continuous_edge
  have him : Continuous fun t => (edge t).im := Complex.continuous_im.comp continuous_edge
  have m1 : -(3 * Real.pi / 4) ≤ -(Real.pi / 4) := by linarith
  have m2 : -(Real.pi / 4) ≤ Real.pi / 4 := by linarith
  have m3 : Real.pi / 4 ≤ 3 * Real.pi / 4 := by linarith
  have m4 : 3 * Real.pi / 4 ≤ 5 * Real.pi / 4 := by linarith
  have e1 := hw₁.inv_mul_eq hA' K₁.continuous h₁ hw
    (P (fun t => (edge t).re) hre (-(3 * Real.pi / 4)) (-(Real.pi / 4)))
    (P id continuous_id (-(3 * Real.pi / 4)) (-(Real.pi / 4))) fun s =>
      hco.ext_bottom 0 _ (hP m1 s) _ rfl
  have e3 := hw₁.inv_mul_eq_smul ht hA K₁.continuous h₁ hw h hv
    (P (fun t => (edge t).re) hre (Real.pi / 4) (3 * Real.pi / 4))
    (P id continuous_id (Real.pi / 4) (3 * Real.pi / 4)) fun s =>
      hco.ext_top 0 _ (hP m3 s) _ rfl
  have e4 := hw₂.inv_mul_eq hA' K₂.continuous h₂ hw
    (P (fun t => (edge t).im) him (3 * Real.pi / 4) (5 * Real.pi / 4))
    (P id continuous_id (3 * Real.pi / 4) (5 * Real.pi / 4)) fun s =>
      hco.ext_left 0 _ (hP m4 s) _ rfl
  have r1 : (edge (-(3 * Real.pi / 4))).re = -1 := by
    rw [← edge_add, show -(3 * Real.pi / 4) + 2 * Real.pi = 5 * Real.pi / 4 by ring]
    exact re_edge_left (right_mem_Icc.2 m4)
  have r5 : (edge (5 * Real.pi / 4)).im = -1 := by
    rw [show 5 * Real.pi / 4 = -(3 * Real.pi / 4) + 2 * Real.pi by ring, edge_add]
    exact im_edge_bottom (left_mem_Icc.2 m1)
  simp only [id, r1, r5, re_edge_right (left_mem_Icc.2 m2), re_edge_right (right_mem_Icc.2 m2),
    re_edge_left (left_mem_Icc.2 m4), im_edge_top (right_mem_Icc.2 m3), h10, h20, h0, inv_one,
    one_mul, mul_one] at e1 e3 e4
  rw [← e4, ← e3, e1]
  group

/-- The holonomy at the corner of the rectangle. -/
theorem IsCoordinates.layerHolonomy_eq (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hA : InstantonFloer.Closed.IsConnection A) (h₁ : ∀ z, K₁ z ∈ flatPart e A)
    (hw₁ : IsTransportPotential e A K₁ w₁) (h10 : w₁ (0, -1) = 1)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) (p : ℝ) :
    layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) =
      (((w₁ (p, 1))⁻¹ * (w₁ (2 * Real.pi, -1))⁻¹ * w₁ (p, 1) : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  have hm : w₁ (p + 2 * Real.pi, 1) = w₁ (2 * Real.pi, -1) * w₁ (p, 1) := by
    simpa using hw₁.apply_comp hA K₁.continuous h₁ (s := fun z => (z.1 + 2 * Real.pi, z.2))
      (by fun_prop) (fun z => hco.fst_periodic z.1 z.2) h10 (p, 1)
  have hf : ContDiff ℝ ∞ fun r : ℝ => (p + r, (!₂[0, -(1 / 2)] : EuclideanSpace ℝ (Fin 2))) := by
    fun_prop
  rw [← mul_inv_rev, ← hm]
  exact hw₁.holonomy_eq hA K₁.continuous h₁ (hs.comp hf.contMDiff) (a := (p, 1))
    (b := (p + 2 * Real.pi, 1)) ⟨⟨fun s => (p + 2 * Real.pi * s, 1), by fun_prop⟩, by simp, by simp⟩
    fun s => by
      show K₁ _ = φ _
      rw [hco.rect_bottom]
      norm_num

/-- **The commutator.**  The holonomies along the two circles of the torus part commute with the
meridian, and their commutator is minus the longitude times the exponential of the odd function. -/
theorem IsCoordinates.commutator_eq (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (h₁ : ∀ z, K₁ z ∈ flatPart e A) (h₂ : ∀ z, K₂ z ∈ flatPart e A)
    (hR : ∀ x, R x ∈ flatPart e A)
    (hw₁ : IsTransportPotential e A K₁ w₁) (hw₂ : IsTransportPotential e A K₂ w₂)
    (hw : IsTransportPotential e A (R ∘ peripheral T) w) (h10 : w₁ (0, -1) = 1)
    (h20 : w₂ (0, -1) = 1) (h0 : w (0, -(3 * Real.pi / 4)) = 1) {u v : unitary ℍ[ℝ]}
    (hu : (u : ℍ[ℝ]) = q g) (hv : (v : ℍ[ℝ]) = q h)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {c : ℕ →₀ ℝ} {κ : ℝ × ℝ → ℝ}
    (hκ : Continuous κ)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ p x,
      layerCurvature e φ A (p, !₂[r, s]) (layerVec 0) (0, x) = 0)
    (hC' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      layerCurvature e φ A (0, !₂[r, s]) (layerVec 1) (layerVec 2) =
        -κ (r, s) • oddValue c (layerHolonomy e φ A (0, !₂[r, s]))) :
    (((w₁ (0, 3) * u) * (w₂ (0, 1) * v) * (w₁ (0, 3) * u)⁻¹ * (w₂ (0, 1) * v)⁻¹ :
      unitary ℍ[ℝ]) : ℍ[ℝ]) =
      -(NormedSpace.exp ((∫ s in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, κ (r, s)) •
        oddValue c (w₁ (2 * Real.pi, -1))) * w (0, 5 * Real.pi / 4)) := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hper : ∀ y, Function.Periodic (fun p => φ (p, y)) (2 * Real.pi) := fun y p =>
    hco.rect_periodic p y
  have hline : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => φ (0, !₂[a s, b s]) := fun {a b} ha hb => by
    have hf : ContDiff ℝ ∞ fun s => ((0 : ℝ), (!₂[a s, b s] : EuclideanSpace ℝ (Fin 2))) := by
      simp only [toLp_eq_add_smul]
      fun_prop
    exact hs.comp hf.contMDiff
  have hQ : Continuous (R ∘ peripheral T) := R.continuous.comp (peripheral T).continuous
  obtain ⟨B, hB, hB1⟩ := hw₁.exists_isSegmentTransport hA' K₁.continuous h₁
    (c := fun s => φ (0, !₂[s + 1 / 2, -(1 / 2)])) (hline (by fun_prop) (by fun_prop))
    (a := (0, 1)) (b := (0, 3))
    ⟨⟨fun s => (0, 2 - Real.cos (Real.pi * s)), by fun_prop⟩, by norm_num, by norm_num⟩
    fun s => by
      rw [sub_add_cancel]
      exact (hco.rect_bottom 0 s).symm
  obtain ⟨U, hU, hU1⟩ := (hw₁.smul ht hA K₁.continuous h₁ h hv).exists_isSegmentTransport hA'
    ((ht.contMDiff_smul h).continuous.comp K₁.continuous)
    (fun z => smul_mem_flatPart ht hA h (h₁ z))
    (c := fun s => φ (0, !₂[s + 1 / 2, 1 / 2])) (hline (by fun_prop) (by fun_prop))
    (a := (0, 1)) (b := (0, 3))
    ⟨⟨fun s => (0, 2 - Real.cos (Real.pi * s)), by fun_prop⟩, by norm_num, by norm_num⟩
    fun s => by
      rw [sub_add_cancel]
      exact (hco.rect_top 0 s).symm
  obtain ⟨W, hW, hW1⟩ := hw.exists_isSegmentTransport hA' hQ (fun z => hR _)
    (c := fun s => φ (0, !₂[0, s])) (hline (by fun_prop) (by fun_prop))
    (a := (0, -(Real.pi / 4))) (b := (0, Real.pi / 4))
    ⟨⟨fun s => (0, Real.arctan (2 * s - 1)), by fun_prop⟩, by norm_num, by norm_num⟩
    fun s => by
      obtain ⟨h3, h4⟩ := im_edge_arctan (x := 2 * s - 1)
        ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      refine (hco.ext_right 0 _ h3 _ rfl).trans ?_
      rw [h4, show (2 * (s : ℝ) - 1) / 2 = s - 1 / 2 by ring]
  obtain ⟨V, hV, hV1⟩ := (hw₂.smul ht hA K₂.continuous h₂ g hu).exists_isSegmentTransport hA'
    ((ht.contMDiff_smul g).continuous.comp K₂.continuous)
    (fun z => smul_mem_flatPart ht hA g (h₂ z))
    (c := fun s => φ (0, !₂[1, s])) (hline (by fun_prop) (by fun_prop))
    (a := (0, -1)) (b := (0, 1))
    ⟨⟨fun s => (0, 2 * s - 1), by fun_prop⟩, by norm_num, by norm_num⟩
    fun s => by
      rw [hco.rect_right, show 2 * ((s : ℝ) - 1 / 2) = 2 * s - 1 by ring]
      rfl
  have hH := hco.layerHolonomy_eq hA' h₁ hw₁ h10 hs 0
  have key := transport_square hs hper hA' hκ 0 hC hC' hB hU hW hV
  rw [hU1, hW1, hV1, hB1, hH, h20, exp_oddValue_conj] at key
  rw [hco.eq_mul ht hA h₁ h₂ hw₁ hw₂ hw h10 h20 h0 hv]
  have hvu : v * u⁻¹ = -(u⁻¹ * v) := by
    have h1 : u * v = -(v * u) := Subtype.ext (by
      simpa only [Unitary.coe_neg, Submonoid.coe_mul, hu, hv] using hq)
    calc v * u⁻¹ = u⁻¹ * (u * v) * u⁻¹ := by group
      _ = _ := by rw [h1, mul_neg, neg_mul]; group
  exact commutator_eq_of_square hvu key

/-- The holonomies along the two circles commute with the meridian. -/
theorem IsCoordinates.commute (hco : IsCoordinates T π g h K₁ K₂ φ R) (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (h₁ : ∀ z, K₁ z ∈ flatPart e A) (h₂ : ∀ z, K₂ z ∈ flatPart e A)
    (hw₁ : IsTransportPotential e A K₁ w₁) (hw₂ : IsTransportPotential e A K₂ w₂)
    (h10 : w₁ (0, -1) = 1) (h20 : w₂ (0, -1) = 1) {u v : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g)
    (hv : (v : ℍ[ℝ]) = q h) :
    Commute (w₁ (2 * Real.pi, -1)) (w₁ (0, 3) * u) ∧
      Commute (w₁ (2 * Real.pi, -1)) (w₂ (0, 1) * v) := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hm : w₂ (2 * Real.pi, -1) = w₁ (2 * Real.pi, -1) := by
    simpa [h10, h20] using hw₁.inv_mul_eq hA' K₁.continuous h₁ hw₂
      (a := (0, -1)) (b := (2 * Real.pi, -1)) (a' := (0, -1)) (b' := (2 * Real.pi, -1))
      ⟨⟨fun s => (2 * Real.pi * s, -1), by fun_prop⟩, by simp, by simp⟩
      ⟨⟨fun s => (2 * Real.pi * s, -1), by fun_prop⟩, by simp, by simp⟩
      fun s => (hco.fst_eq_snd _).symm
  have e1 := hw₁.apply_comp hA' K₁.continuous h₁ (s := fun z => (z.1 + 2 * Real.pi, z.2))
    (by fun_prop) (fun z => hco.fst_periodic z.1 z.2) h10 (0, 3)
  have e2 := hw₁.apply_comp_smul ht hA K₁.continuous h₁ g hu (s := fun z => (z.1, z.2 + 4))
    (by fun_prop) (fun z => hco.fst_add z.1 z.2) h10 (2 * Real.pi, -1)
  have e3 := hw₂.apply_comp hA' K₂.continuous h₂ (s := fun z => (z.1 + 2 * Real.pi, z.2))
    (by fun_prop) (fun z => hco.snd_periodic z.1 z.2) h20 (0, 1)
  have e4 := hw₂.apply_comp_smul ht hA K₂.continuous h₂ h hv (s := fun z => (z.1, z.2 + 2))
    (by fun_prop) (fun z => hco.snd_add z.1 z.2) h20 (2 * Real.pi, -1)
  norm_num [hm] at e1 e2 e3 e4
  constructor
  · rw [Commute, SemiconjBy, ← mul_assoc, ← e1, e2]
    group
  · rw [Commute, SemiconjBy, ← mul_assoc, ← e3, e4]
    group

/-- **The representation of the group of the knot** takes the meridian and the longitude to
conjugates of the inverses of the holonomies at the corner. -/
theorem IsCoordinates.holonomyHom_eq (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hA : InstantonFloer.Closed.IsConnection A) (h₁ : ∀ z, K₁ z ∈ flatPart e A)
    (hR : ∀ x, R x ∈ flatPart e A) (hw₁ : IsTransportPotential e A K₁ w₁)
    (hw : IsTransportPotential e A (R ∘ peripheral T) w) (h10 : w₁ (0, -1) = 1)
    (h0 : w (0, -(3 * Real.pi / 4)) = 1) {τ : PathTransport K.complement (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A R τ) :
    τ.holonomyHom (T.basePoint 0) (T.meridianClass 0) =
        (w (0, 0))⁻¹ * (w₁ (2 * Real.pi, -1))⁻¹ * w (0, 0) ∧
      τ.holonomyHom (T.basePoint 0) (T.parallelClass 0) =
        (w (0, 0))⁻¹ * (w (0, 5 * Real.pi / 4))⁻¹ * w (0, 0) := by
  have hQ : Continuous (R ∘ peripheral T) := R.continuous.comp (peripheral T).continuous
  have hpi := Real.pi_pos
  have m1 : -(3 * Real.pi / 4) ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4)) := ⟨le_rfl, by linarith⟩
  have r1 : (edge (-(3 * Real.pi / 4))).re = -1 := by
    rw [← edge_add, show -(3 * Real.pi / 4) + 2 * Real.pi = 5 * Real.pi / 4 by ring]
    exact re_edge_left ⟨by linarith, le_rfl⟩
  have hm : w (2 * Real.pi, -(3 * Real.pi / 4)) = w₁ (2 * Real.pi, -1) := by
    simpa [h10, h0] using hw₁.inv_mul_eq hA K₁.continuous h₁ hw
      (a := (0, -1)) (b := (2 * Real.pi, -1)) (a' := (0, -(3 * Real.pi / 4)))
      (b' := (2 * Real.pi, -(3 * Real.pi / 4)))
      ⟨⟨fun s => (2 * Real.pi * s, -1), by fun_prop⟩, by simp, by simp⟩
      ⟨⟨fun s => (2 * Real.pi * s, -(3 * Real.pi / 4)), by fun_prop⟩, by simp, by simp⟩
      fun s => (hco.ext_bottom _ _ m1 _ rfl).trans (by rw [r1]; rfl)
  have e1 := hw.apply_comp hA hQ (fun z => hR _) (s := fun z => (z.1 + 2 * Real.pi, z.2))
    (by fun_prop) (fun z => congrArg R (Subtype.ext (by
      show T 0 (z.2, (Circle.exp (z.1 + 2 * Real.pi) : ℂ)) = T 0 (z.2, (Circle.exp z.1 : ℂ))
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]))) h0 (0, 0)
  have e2 := hw.apply_comp hA hQ (fun z => hR _) (s := fun z => (z.1, z.2 + 2 * Real.pi))
    (by fun_prop) (fun z => congrArg R (Subtype.ext (T.periodic 0 z.2 _))) h0 (0, 0)
  simp only [zero_add, hm, show -(3 * Real.pi / 4) + 2 * Real.pi = 5 * Real.pi / 4 by ring] at e1 e2
  obtain ⟨τ', hτ', hτw⟩ := hw
  have loop : ∀ (γ' : Path (T.basePoint 0) (T.basePoint 0)) {b : ℝ × ℝ} (γ : Path (0, 0) b),
      (∀ s, γ' s = peripheral T (γ s)) → (τ.toFun γ')⁻¹ = (w b)⁻¹ * w (0, 0) := fun γ' b γ hγ => by
    rw [toFun_eq_of_eq hA hQ (fun z => hR _) hτ' hτ γ γ' fun s => congrArg R (hγ s),
      hτw γ fun _ => mem_univ _, mul_inv_rev, inv_inv]
  constructor
  · refine (loop (T.torusLoop 0 1 0) (b := (2 * Real.pi, 0))
      ⟨⟨fun s => (2 * Real.pi * s, 0), by fun_prop⟩, by simp, by simp⟩
      fun s => Subtype.ext ?_).trans (by rw [e1, mul_inv_rev])
    refine (T.coe_torusLoop_one_zero 0 s).trans ?_
    show _ = T 0 (0, (Circle.exp (2 * Real.pi * s) : ℂ))
    rw [Circle.coe_exp]
    push_cast
    rfl
  · refine (loop (T.torusLoop 0 0 1) (b := (0, 2 * Real.pi))
      ⟨⟨fun s => (0, 2 * Real.pi * s), by fun_prop⟩, by simp, by simp⟩
      fun s => Subtype.ext ?_).trans (by rw [e2, mul_inv_rev])
    refine (T.coe_torusLoop_zero_one 0 s).trans ?_
    show _ = T 0 (2 * Real.pi * s, (Circle.exp 0 : ℂ))
    rw [Circle.exp_zero, Circle.coe_one]

end FurtherProofs.PropertyP

end
