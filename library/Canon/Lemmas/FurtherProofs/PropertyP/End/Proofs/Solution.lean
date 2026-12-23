/-
Solutions of the perturbed equation of flatness on an odd covering of the closed manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerPoint
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Relation

/-!
# Solutions

The equation says that a twisted connection is flat off the translates of a layer of loops over the
rectangle, and that on the layer its curvature is dual to the direction of the loops, a multiple of
an odd function of the holonomy.  If no representation of the group of the knot lies on the graph of
the odd function, then every solution is flat, with holonomy `1` or `-1` round the loops.

## Main definitions and results

* `FurtherProofs.PropertyP.IsLayerConnection`: the connections which are flat off the layer and
  have no curvature along its loops.
* `FurtherProofs.PropertyP.IsLayerSolution`: the equation.
* `FurtherProofs.PropertyP.IsLayerSolution.layerHolonomy_eq`: the alternative.
* `FurtherProofs.PropertyP.IsLayerSolution.isFlat`: flatness.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

section Equation

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (e : OrientedFrame o)
  {G : Type*} [Group G] [MulAction G N]

/-- The twisted connection `A` is flat off the translates of the part of the layer `φ` over `C`, and
over the rectangle its curvature vanishes on the velocity of the loops. -/
structure IsLayerConnection (q : G → ℍ[ℝ]) (φ : ℝ × EuclideanSpace ℝ (Fin 2) → N)
    (C : Set (ℝ × ℝ)) (A : Form N) : Prop where
  isConnection : IsConnection (𝓡 3) q A
  starCurvature_eq_zero (x : N) :
    (∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ (p, !₂[r, s]) ≠ x) →
      ∀ a, starCurvature e A a x = 0
  layerCurvature_eq_zero (p r s : ℝ) : r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
    ∀ x, layerCurvature e φ A (p, !₂[r, s]) (layerVec 0) (0, x) = 0

/-- The twisted connection `A` is flat off the translates of the part of the layer `φ` over `C`, and
over the rectangle its curvature is dual to `k` times the velocity of the loops times the odd
function of the holonomy. -/
structure IsLayerSolution (q : G → ℍ[ℝ]) (φ : ℝ × EuclideanSpace ℝ (Fin 2) → N) (C : Set (ℝ × ℝ))
    (k : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℕ →₀ ℝ) (A : Form N) : Prop where
  isConnection : IsConnection (𝓡 3) q A
  starCurvature_eq_zero (x : N) :
    (∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ (p, !₂[r, s]) ≠ x) →
      ∀ a, starCurvature e A a x = 0
  starCurvature_apply (p r s : ℝ) : r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
    ∀ a, starCurvature e A a (φ (p, !₂[r, s])) =
      (k (p, !₂[r, s]) * layerCoeff e φ (p, !₂[r, s]) (layerVec 0) a) •
        oddValue c (layerHolonomy e φ A (p, !₂[r, s]))

variable {e} {φ : ℝ × EuclideanSpace ℝ (Fin 2) → N} {A : Form N}

/-- A curvature that is dual to the velocity of the loops, in the coordinates of the layer. -/
theorem layerCurvature_of_velocity (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hA : InstantonFloer.Closed.IsConnection A) {t : ℝ × EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    {X : ℍ[ℝ]}
    (h : ∀ a, starCurvature e A a (φ t) = (k * layerCoeff e φ t (layerVec 0) a) • X) :
    (∀ x, layerCurvature e φ A t (layerVec 0) (0, x) = 0) ∧
      layerCurvature e φ A t (layerVec 1) (layerVec 2) = (k * layerJacobian e φ t) • X := by
  have hsum : ∀ v w, layerCurvature e φ A t v w =
      (k * ∑ a, layerMinor e φ t v w a * layerCoeff e φ t (layerVec 0) a) • X := fun v w => by
    rw [layerCurvature_eq hs hA, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h a, smul_smul]
    congr 1
    ring
  refine ⟨fun x => ?_, ?_⟩
  · rw [hsum]
    convert zero_smul ℝ X
    simp only [Fin.sum_univ_three, layerMinor, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  · rw [hsum]
    congr 2
    simp only [layerJacobian, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three,
      layerMinor, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring

/-- Curvatures in the direction of the velocity of the loops vanish on it. -/
theorem IsLayerConnection.of_velocity
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {q : G → ℍ[ℝ]}
    (hA : IsConnection (𝓡 3) q A) {C : Set (ℝ × ℝ)}
    (h0 : ∀ x, (∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ (p, !₂[r, s]) ≠ x) →
      ∀ a, starCurvature e A a x = 0)
    (h : ∀ p r s : ℝ, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → ∃ (k : ℝ) (X : ℍ[ℝ]),
      ∀ a, starCurvature e A a (φ (p, !₂[r, s])) =
        (k * layerCoeff e φ (p, !₂[r, s]) (layerVec 0) a) • X) : IsLayerConnection e q φ C A :=
  ⟨hA, h0, fun p r s hr hs' => by
    obtain ⟨k, X, h1⟩ := h p r s hr hs'
    exact (layerCurvature_of_velocity hs (fun a => ⟨(hA a).1, (hA a).2.1⟩) h1).1⟩

/-- A parallel function that vanishes at a point of an interval vanishes on it. -/
theorem eq_zero_of_parallel {X a : ℝ → ℍ[ℝ]} {S : Set ℝ} (hS : Convex ℝ S)
    (hX : ∀ r ∈ S, HasDerivAt X (-⁅a r, X r⁆) r) (ha : ∀ r, (a r).re = 0) {r₀ r : ℝ} (h₀ : r₀ ∈ S)
    (hr : r ∈ S) (h : X r₀ = 0) : X r = 0 := by
  have hd : ∀ r ∈ S, HasDerivWithinAt (fun r => inner ℝ (X r) (X r)) 0 S r := fun r hr => by
    refine ((hX r hr).inner ℝ (hX r hr)).hasDerivWithinAt.congr_deriv ?_
    simp [Quaternion.inner_def, Ring.lie_def, ha r]
    ring
  have h1 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp) h₀ hr
  simpa [h] using h1

end Equation

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A : Form N}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}
  {C : Set (ℝ × ℝ)} {k : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℕ →₀ ℝ}

namespace IsLayerConnection

/-- The connection is flat near the points off the layer. -/
theorem mem_flatPart (hA : IsLayerConnection e q φ C A) (hp : IsQuotientCoveringMap π G)
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (hC : IsCompact C) {x : N}
    (hx : ∀ p r s : ℝ, (r, s) ∈ C → π (φ (p, !₂[r, s])) ≠ π x) : x ∈ flatPart e A := by
  let f : ℝ × ℝ × ℝ → Closed T := fun z => π (φ (z.1, !₂[z.2.1, z.2.2]))
  have hf : Continuous f := by
    refine hp.continuous.comp (φ.continuous.comp ?_)
    simp only [toLp_eq_add_smul]
    fun_prop
  have hZ : IsClosed (π ⁻¹' (f '' (Icc 0 (2 * Real.pi) ×ˢ C))) :=
    ((isCompact_Icc.prod hC).image hf).isClosed.preimage hp.continuous
  have hxZ : x ∉ π ⁻¹' (f '' (Icc 0 (2 * Real.pi) ×ˢ C)) := by
    rintro ⟨⟨p, r, s⟩, ⟨-, hrs⟩, he⟩
    exact hx p r s hrs he
  filter_upwards [hZ.isOpen_compl.mem_nhds hxZ] with y hy
  refine hA.starCurvature_eq_zero y fun g p r s hrs he => hy ?_
  obtain ⟨p', hp', hpp⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun p => φ (p, !₂[r, s])) (fun p => hco.rect_periodic p _) Real.two_pi_pos p
  refine ⟨(p', r, s), ⟨Ico_subset_Icc_self hp', hrs⟩, ?_⟩
  show π (φ (p', !₂[r, s])) = π y
  rw [← he, hp.map_smul, hpp]

/-- The connection is flat near the two circles and on the exterior. -/
theorem apply_mem_flatPart (hA : IsLayerConnection e q φ C A) (hp : IsQuotientCoveringMap π G)
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (hC : IsCompact C)
    (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) :
    (∀ z, K₁ z ∈ flatPart e A) ∧ (∀ z, K₂ z ∈ flatPart e A) ∧ ∀ x, R x ∈ flatPart e A := by
  have hcos : ∀ {r s : ℝ}, (r, s) ∈ C → -1 < Real.cos (Real.pi * r) ∧ Real.cos (Real.pi * r) < 1 :=
    fun {r s} hrs => by
    obtain ⟨h0, h1⟩ := (hC' hrs).1
    constructor
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by nlinarith [Real.pi_pos])
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
  refine ⟨fun z => hA.mem_flatPart hp hco hC fun p r s hrs he => ?_,
    fun z => hA.mem_flatPart hp hco hC fun p r s hrs he => ?_,
    fun x => hA.mem_flatPart hp hco hC fun p r s hrs he => ?_⟩
  · rw [hco.map_rect, hco.map_fst] at he
    have h1 := congrArg (torusCoord 2) (eq_of_side_eq (squareInTorus_layer_mem_piece _ r _)
      (squareInTorus_mem_piece_of_im _ (Or.inl rfl)) he)
    rw [squareInTorus, squareInTorus, torusCoord_two, torusCoord_two] at h1
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Real.pi * (2 * s) = Real.pi * (-1) + m * (2 * Real.pi) :=
      Circle.exp_eq_exp.1 h1
    have h2 : s = -(1 / 2) + m := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hm / 2)
    obtain ⟨h3, h4⟩ := (hC' hrs).2
    have h5 : (0 : ℝ) < m := by linarith
    have h6 : (m : ℝ) < 1 := by linarith
    norm_cast at h5 h6
    omega
  · rw [hco.map_rect, hco.map_snd] at he
    have h1 := congrArg (torusCoord 1) (eq_of_side_eq (squareInTorus_layer_mem_piece _ r _)
      (squareInTorus_mem_piece_of_re _ (by simp)) he)
    rw [squareInTorus, squareInTorus, torusCoord_one, torusCoord_one] at h1
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Real.pi / 2 * (2 - Real.cos (Real.pi * r)) =
      Real.pi / 2 * (-1) + m * (2 * Real.pi) := Circle.exp_eq_exp.1 h1
    have h2 : Real.cos (Real.pi * r) = 3 - 4 * m :=
      mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -2 * hm)
    obtain ⟨h3, h4⟩ := hcos hrs
    have h5 : (m : ℝ) < 1 := by linarith
    have h6 : (0 : ℝ) < m := by linarith
    norm_cast at h5 h6
    omega
  · rw [hco.map_rect, hco.map_ext] at he
    obtain ⟨h3, h4⟩ := hcos hrs
    obtain ⟨h5, h6⟩ := (hC' hrs).2
    let y : Icc (-1 : ℝ) 1 × (Circle × unitInterval) :=
      (⟨2 * s, by linarith, by linarith⟩, Circle.exp p,
        ⟨(1 - Real.cos (Real.pi * r)) / 2, by linarith, by linarith⟩)
    have h1 : side T (squareInTorus (Circle.exp p) ⟨2 - Real.cos (Real.pi * r), 2 * s⟩) =
        inclT y := by
      rw [side_of_mem T (squareInTorus_layer_mem_piece _ r _), inclT]
      refine congrArg _ (Subtype.ext (congrArg (fun x => torusPoint (Circle.exp p) (Circle.exp x)
        (Circle.exp (Real.pi * (2 * s)))) (?_ : Real.pi / 2 * (2 - Real.cos (Real.pi * r)) =
          Real.pi / 2 * (1 + 2 * ((1 - Real.cos (Real.pi * r)) / 2)))))
      ring
    obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT (he.symm.trans h1)
    have h7 : (1 - Real.cos (Real.pi * r)) / 2 = (sideLevel i : ℝ) := congrArg Subtype.val hi
    rw [sideLevel] at h7
    split_ifs at h7
    · have : (1 - Real.cos (Real.pi * r)) / 2 = 0 := h7
      linarith
    · have : (1 - Real.cos (Real.pi * r)) / 2 = 1 := h7
      linarith

/-- Over the rectangle the holonomy round the loops is that at the corner, if this is central. -/
theorem layerHolonomy_eq (hA : IsLayerConnection e q φ C A) (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {z : ℍ[ℝ]}
    (hz : ∀ x, x * z = z * x) (hm : ∀ p, layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) = z) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs' : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (p : ℝ) :
    layerHolonomy e φ A (p, !₂[r, s]) = z := by
  have hA' : InstantonFloer.Closed.IsConnection A :=
    fun a => ⟨(hA.isConnection a).1, (hA.isConnection a).2.1⟩
  have hper : ∀ y, Function.Periodic (fun p => φ (p, y)) (2 * Real.pi) := fun y p =>
    hco.rect_periodic p y
  have hb : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hlie : ∀ a x : ℍ[ℝ], -⁅a, x⁆ = -⁅a, x - z⁆ := fun a x => by
    rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, hz, sub_sub_sub_cancel_right]
  have h1 := eq_zero_of_parallel (convex_Icc 0 1) (fun r hr =>
    ((hasDerivAt_layerHolonomy hs hper hA' p (hasDerivAt_toLp_fst r _) fun p' =>
      hA.layerCurvature_eq_zero p' r _ hr hb _).sub_const z).congr_deriv (hlie _ _))
    (fun r => re_layerPullback hA' _ _) (left_mem_Icc.2 zero_le_one) hr (sub_eq_zero.2 (hm p))
  exact sub_eq_zero.1 (eq_zero_of_parallel (convex_Icc _ _) (fun s hs' =>
    ((hasDerivAt_layerHolonomy hs hper hA' p (hasDerivAt_toLp_snd r s) fun p' =>
      hA.layerCurvature_eq_zero p' r s hr hs' _).sub_const z).congr_deriv (hlie _ _))
    (fun s => re_layerPullback hA' _ _) hb hs' h1)

end IsLayerConnection

namespace IsLayerSolution

/-- The equation in the coordinates of the layer. -/
theorem layerCurvature_eq (hA : IsLayerSolution e q φ C k c A)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs' : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (p : ℝ) :
    (∀ x, layerCurvature e φ A (p, !₂[r, s]) (layerVec 0) (0, x) = 0) ∧
      layerCurvature e φ A (p, !₂[r, s]) (layerVec 1) (layerVec 2) =
        (k (p, !₂[r, s]) * layerJacobian e φ (p, !₂[r, s])) •
          oddValue c (layerHolonomy e φ A (p, !₂[r, s])) :=
  layerCurvature_of_velocity hs (fun a => ⟨(hA.isConnection a).1, (hA.isConnection a).2.1⟩)
    (hA.starCurvature_apply p r s hr hs')

/-- Solutions are flat off the layer and have no curvature along its loops. -/
theorem isLayerConnection (hA : IsLayerSolution e q φ C k c A)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) : IsLayerConnection e q φ C A :=
  .of_velocity hs hA.isConnection hA.starCurvature_eq_zero fun p r s hr hs' =>
    ⟨_, _, hA.starCurvature_apply p r s hr hs'⟩

/-- **The alternative.**  If no representation of the group of the knot lies on the graph of the odd
function, the holonomy of a solution round the loops at the corner is `1` or `-1`. -/
theorem layerHolonomy_eq (hA : IsLayerSolution e q φ C k c A) (hp : IsQuotientCoveringMap π G)
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (hq : q g * q h = -(q h * q g))
    (ht : IsTwist e.toFun q) (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hC : IsCompact C) (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) {κ : ℝ × ℝ → ℝ}
    (hκ : Continuous κ) (hκ1 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, κ (r, s) = 1)
    (hk : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      k (0, !₂[r, s]) * layerJacobian e φ (0, !₂[r, s]) = κ (r, s))
    (H : ¬ ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α)))) :
    ∃ z : ℍ[ℝ], (z = 1 ∨ z = -1) ∧ ∀ p, layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) = z := by
  have hA' : InstantonFloer.Closed.IsConnection A :=
    fun a => ⟨(hA.isConnection a).1, (hA.isConnection a).2.1⟩
  obtain ⟨h₁, h₂, hR⟩ := (hA.isLayerConnection hs).apply_mem_flatPart hp hco hC hC'
  have hQ : Continuous (R ∘ peripheral T) := R.continuous.comp (peripheral T).continuous
  obtain ⟨w₁, hw₁, h10⟩ := exists_isTransportPotential hA' K₁.continuous h₁ (0, -1)
  obtain ⟨w₂, hw₂, h20⟩ := exists_isTransportPotential hA' K₂.continuous h₂ (0, -1)
  obtain ⟨w, hw, h0⟩ := exists_isTransportPotential hA' hQ (fun z => hR _) (0, -(3 * Real.pi / 4))
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat hA' R.continuous hR
  have hunit : ∀ g : G, ∃ u : unitary ℍ[ℝ], (u : ℍ[ℝ]) = q g := fun g => by
    obtain ⟨u, hu⟩ := exists_unitary_eq (M := G) ht.norm_eq_one
    exact ⟨u g, hu g⟩
  obtain ⟨u, hu⟩ := hunit g
  obtain ⟨v, hv⟩ := hunit h
  obtain ⟨ha, hb⟩ := hco.commute ht hA.isConnection h₁ h₂ hw₁ hw₂ h10 h20 hu hv
  obtain ⟨e1, e2⟩ := hco.holonomyHom_eq hA' h₁ hR hw₁ hw h10 h0 hτ
  have key := hco.commutator_eq hq ht hA.isConnection h₁ h₂ hR hw₁ hw₂ hw h10 h20 h0 hu hv hs
    (κ := fun z => -κ z) hκ.neg (fun r hr s hs' p x => (hA.layerCurvature_eq hs hr hs' p).1 x)
    (fun r hr s hs' => by rw [(hA.layerCurvature_eq hs hr hs' 0).2, hk r hr s hs', neg_neg])
  simp only [intervalIntegral.integral_neg, hκ1, neg_smul, one_smul] at key
  have hcorner := hco.layerHolonomy_eq hA' h₁ hw₁ h10 hs
  rcases exists_conj_eq_of_commutator ha hb key with hm | hm | ⟨x, α, hx, hx'⟩
  · refine ⟨1, Or.inl rfl, fun p => ?_⟩
    rw [hcorner, show w₁ (2 * Real.pi, -1) = 1 from Subtype.ext hm]
    simp
  · refine ⟨-1, Or.inr rfl, fun p => ?_⟩
    rw [hcorner, show w₁ (2 * Real.pi, -1) = -1 from Subtype.ext hm]
    simp [Unitary.coe_neg]
  · have hconj : ∀ y z : unitary ℍ[ℝ], x * unitaryMatrix z * unitaryMatrix (z⁻¹ * y⁻¹ * z) *
        (x * unitaryMatrix z)⁻¹ = (x * unitaryMatrix y * x⁻¹)⁻¹ := fun y z => by
      simp only [map_mul, map_inv]
      group
    refine absurd ⟨unitaryMatrix.comp (τ.holonomyHom (T.basePoint 0)), x * unitaryMatrix (w (0, 0)),
      -α, ?_, ?_⟩ H
    · rw [MonoidHom.comp_apply, e1, hconj, hx, ← map_inv, ← Circle.exp_neg]
    · rw [MonoidHom.comp_apply, e2, hconj, hx', ← map_inv, ← Circle.exp_neg]
      refine congrArg _ (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
      simp only [Finsupp.sum, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]
      push_cast
      ring

/-- **A solution with holonomy `1` or `-1` round the loops at the corner is flat.** -/
theorem isFlat (hA : IsLayerSolution e q φ C k c A)
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (ht : IsTwist e.toFun q)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) {z : ℍ[ℝ]} (hz : z = 1 ∨ z = -1)
    (hm : ∀ p, layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) = z) (x : N) (a : Fin 3) :
    starCurvature e A a x = 0 := by
  by_cases hx : ∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ (p, !₂[r, s]) ≠ x
  · exact hA.starCurvature_eq_zero x hx a
  push Not at hx
  obtain ⟨g, p, r, s, hrs, rfl⟩ := hx
  have hr := Ioo_subset_Icc_self (hC' hrs).1
  have hs' := Ioo_subset_Icc_self (hC' hrs).2
  have h1 := (hA.isLayerConnection hs).layerHolonomy_eq hco hs
    (fun x => by rcases hz with rfl | rfl <;> simp) hm hr hs' p
  have h2 := hA.isConnection.isTwisted_curvature (he := e.isFrame) ht (a + 1) (a + 2) g
    (φ (p, !₂[r, s]))
  refine h2.trans ?_
  rw [show curvature e.isFrame A (a + 1) (a + 2) (φ (p, !₂[r, s])) = 0 from
    (hA.starCurvature_apply p r s hr hs' a).trans (by rw [h1, oddValue_eq_zero hz, smul_zero]),
    mul_zero, zero_mul]

end IsLayerSolution

end FurtherProofs.PropertyP

end
