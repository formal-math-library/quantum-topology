/-
Framed tangles as ribbon diagrams.
-/
import Canon.Lemmas.Kirby.DiskValue.Ringed
import Canon.Lemmas.FurtherNotions.KirbyValue.AnyDirections
import Canon.Lemmas.FurtherNotions.KirbyValue.Pieces
import Canon.Lemmas.Tangle.SlabOf

/-!
# Framed tangles as ribbon diagrams

A framed tangle is drawn as a ribbon diagram with ribbons of one colour.  More generally, the part
of a framed tangle in a box is a ribbon diagram if the tangle meets the bottom and the top of the
box vertically and does not meet the sides.

## Main definitions

* `Kirby.DiskValue.ribbons`: the ribbons along a framed tangle.

## Main results

* `Kirby.DiskValue.exists_diagram_of_box`: the part in a box.
* `Kirby.DiskValue.exists_diagram_between`, `Kirby.DiskValue.exists_diagram`: the ribbon diagram of
  a framed tangle.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] {a c : ℕ}

/-- The ribbons of the colour `X` along a framed tangle. -/
def ribbons (T : FramedTangleB a c) (X : V) : Figure V :=
  ({z | (z.1, z.2.1) ∈ T.orientedCarrier ∧ (z.1, z.2.2.1) ∈ halfPlanes T ∧ z.2.2.2 = X}, ∅)

/-- The framed points of the ribbons along a framed tangle are its half planes. -/
theorem image_ribbons (T : FramedTangleB a c) (X : V) :
    (fun z => (z.1, z.2.2.1)) '' (ribbons T X).1 = halfPlanes T := by
  ext q
  constructor
  · rintro ⟨z, ⟨-, hz, -⟩, rfl⟩
    exact hz
  · intro hq
    obtain ⟨-, v, -, hv, -⟩ := id hq
    exact ⟨(q.1, v, q.2, X), ⟨hv, hq, rfl⟩, rfl⟩

/-- The ribbons along a framed tangle, component by component. -/
theorem mem_ribbons_iff {T : FramedTangleB a c} {X : V}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} : z ∈ (ribbons T X).1 ↔
      ∃ κ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, z = (T.comp κ t,
        x • deriv (T.comp κ) t, y • T.compFrame κ t + k • deriv (T.comp κ) t, X) := by
  have hdom : ∀ (κ : Fin a ⊕ Fin c), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ familyDomain κ := by
    rintro (i | j) t ht
    exacts [ht, mem_univ t]
  constructor
  · rintro ⟨hv, ⟨ν, v, hν, hv', s, r, hs, e⟩, hX⟩
    obtain ⟨u, hu, k, hk, e'⟩ := T.exists_mem_jets_of_mem_orientedCarrier hv
    obtain ⟨l, -, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv hv'
    obtain ⟨κ, t, ht, e''⟩ := T.mem_jets_iff_comp.1 hu
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e''
    have h := T.eq_of_mem_framing_of_fst_eq hν
      (T.mem_framing_iff_comp.2 ⟨κ, t, hdom κ t ht, rfl⟩) e₁
    have e₂ : z.2.1 = k⁻¹ • deriv (T.comp κ) t := by
      rw [e', smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    refine ⟨κ, t, ht, k⁻¹, inv_pos.2 hk, s, hs, r * (l * k⁻¹), ?_⟩
    refine Prod.ext e₁ (Prod.ext e₂ (Prod.ext (Eq.trans e ?_) hX))
    simp only [e₂, (Prod.mk.inj h).2, smul_smul]
  · rintro ⟨κ, t, ht, x, hx, y, hy, k, rfl⟩
    have h := T.mem_orientedCarrier_iff_comp.2 ⟨κ, t, hdom κ t ht, x, hx, rfl⟩
    refine ⟨h, ⟨_, _, T.mem_framing_iff_comp.2 ⟨κ, t, hdom κ t ht, rfl⟩, h, y, k / x, hy, ?_⟩, rfl⟩
    rw [smul_smul, div_mul_cancel₀ _ hx.ne']

/-! ### Tangles in a column -/

/-- The coordinates of the box with the height `h`, the half depth `d` and the width `w` whose left
side is `x₀`. -/
def unitCoords (x₀ w d h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - p.2.1 / (2 * d), (p.1 - x₀) / w, p.2.2 / h)

section Column

variable {x₀ w d h : ℝ}

theorem contDiff_unitCoords : ContDiff ℝ ∞ (unitCoords x₀ w d h) := by
  unfold unitCoords
  fun_prop

theorem fderiv_unitCoords (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (unitCoords x₀ w d h) p v = (-v.2.1 / (2 * d), v.1 / w, v.2.2 / h) := by
  have h0 := hasFDerivAt_id (𝕜 := ℝ) p
  have h1 := ((h0.snd.fst.mul_const (2 * d)⁻¹).const_sub (1 / 2)).prodMk
    (((h0.fst.sub_const x₀).mul_const w⁻¹).prodMk (h0.snd.snd.mul_const h⁻¹))
  have e : unitCoords x₀ w d h = fun p : ℝ × ℝ × ℝ =>
      (1 / 2 - p.2.1 * (2 * d)⁻¹, (p.1 - x₀) * w⁻¹, p.2.2 * h⁻¹) := by
    ext1 p
    simp only [unitCoords, div_eq_mul_inv]
  rw [e]
  refine (congrArg (· v) h1.fderiv).trans ?_
  simp [div_eq_mul_inv, mul_comm]

theorem injective_unitCoords (hw : w ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
    Function.Injective (unitCoords x₀ w d h) := by
  intro p q e
  simp only [unitCoords, Prod.mk.injEq, sub_right_inj] at e
  obtain ⟨h1, h2, h3⟩ := e
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa using (div_left_inj' hw).1 h2
  · exact (div_left_inj' (mul_ne_zero two_ne_zero hd)).1 h1
  · exact (div_left_inj' hh).1 h3

end Column

section Diagram

variable [MonoidalCategory V] [RightRigidCategory V] {S : FramedTangleB a c} {x₀ w d ζ : ℝ} {X : V}

/-- A component of a tangle that does not meet two vertical planes stays between them or outside. -/
theorem comp_fst_mem_Ioo (hS : ∀ p ∈ S.carrier, p.1 ≠ x₀ ∧ p.1 ≠ x₀ + w) {κ : Fin a ⊕ Fin c}
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (S.comp κ s).1 ∈ Ioo x₀ (x₀ + w)) : (S.comp κ t).1 ∈ Ioo x₀ (x₀ + w) := by
  have hc : Continuous fun t => (S.comp κ t).1 := (S.comp_contDiff κ).continuous.fst
  refine isPreconnected_Icc.subset_left_of_subset_union (isOpen_Ioo.preimage hc)
    ((isOpen_Iio (a := x₀)).union (isOpen_Ioi (a := x₀ + w)) |>.preimage hc) ?_ (fun t ht => ?_)
    ⟨s, hs, h⟩ ht
  · refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro x ⟨h1, h2⟩ (h3 | h3)
    exacts [h1.not_gt h3, h2.not_gt h3]
  · obtain ⟨h1, h2⟩ := hS _ (S.mem_carrier_iff_comp.2 ⟨κ, t, ht, rfl⟩)
    rcases h1.lt_or_gt with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases h2.lt_or_gt with h2 | h2
      exacts [Or.inl ⟨h1, h2⟩, Or.inr (Or.inr h2)]

/-- The end points of the arcs. -/
theorem arc_level_mem (i : Fin a) (e : Bool) : S.arc i (level e) ∈ endLines S.width S.height := by
  cases e
  exacts [S.arc_zero_mem i, S.arc_one_mem i]

/-- Near an end at which the tangle is vertical and flat, an arc is a vertical segment with a
constant framing. -/
theorem eventually_arc_eq (hv : S.toTangleB.IsVerticalAt ζ) (hf : S.IsFlatAt ζ) {i : Fin a}
    {e : Bool} (hz : (S.arc i (level e)).2.2 = ζ) : ∀ᶠ t in 𝓝[Icc 0 1] (level e),
      (S.arc i t).1 = (S.arc i (level e)).1 ∧ (S.arc i t).2.1 = 0 ∧
        S.arcFrame i t = (0, -1, 0) := by
  obtain ⟨δ, hδ, h1⟩ := hv
  obtain ⟨δ', hδ', h2⟩ := hf
  have hc : Continuous fun t => (S.arc i t).2.2 := (S.arc_contDiff i).continuous.snd.snd
  have h3 : ∀ᶠ t in 𝓝 (level e), |(S.arc i t).2.2 - ζ| < min δ δ' := by
    have h4 := (hc.tendsto (level e)).eventually (Metric.ball_mem_nhds _ (lt_min hδ hδ'))
    simpa only [Metric.mem_ball, Real.dist_eq, hz] using h4
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h5 : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball (level e) ε,
      (S.arc i t).2.1 = 0 ∧ (deriv (S.arc i) t).1 = 0 ∧ S.arcFrame i t = (0, -1, 0) := by
    intro t ht
    have h6 := h4 t ht.2
    obtain ⟨h7, h8, -⟩ := h1 _ (Or.inl ⟨i, t, ht.1, rfl⟩) (h6.trans_le (min_le_left _ _))
    exact ⟨h7, h8, h2 _ (Or.inl ⟨i, t, ht.1, rfl⟩) (h6.trans_le (min_le_right _ _))⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)]
    with t ht ht'
  refine ⟨?_, (h5 t ⟨ht, ht'⟩).1, (h5 t ⟨ht, ht'⟩).2.2⟩
  have h6 : ∀ t, HasDerivAt (fun t => (S.arc i t).1) (deriv (S.arc i) t).1 t := fun t =>
    ((S.arc_contDiff i).differentiable (by simp) t).hasDerivAt.fst
  have h7 := ((convex_Icc (0 : ℝ) 1).inter
    (convex_ball (level e) ε)).norm_image_sub_le_of_norm_deriv_le
    (f := fun t => (S.arc i t).1) (C := 0) (fun t _ => (h6 t).differentiableAt)
    (fun t ht => by rw [(h6 t).deriv, (h5 t ht).2.1, norm_zero])
    ⟨level_mem_Icc e, Metric.mem_ball_self hε⟩ ⟨ht, ht'⟩
  rw [zero_mul] at h7
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)

end Diagram

section Box

variable [MonoidalCategory V] [RightRigidCategory V] {S : FramedTangleB a c} {x₀ w d : ℝ} {X : V}

/-- **Tangles in a column.**  The part of a framed tangle between two vertical planes, which it does
not meet, is a ribbon diagram between the ends of the arcs there. -/
theorem exists_diagram_of_column (hX : Xᘁ = X) (hv₀ : S.toTangleB.IsVerticalAt 0)
    (hv₁ : S.toTangleB.IsVerticalAt S.height) (hf₀ : S.IsFlatAt 0) (hf₁ : S.IsFlatAt S.height)
    (hw : 0 < w) (hd : 0 < d) (hS : ∀ p ∈ S.carrier, p.1 ≠ x₀ ∧ p.1 ≠ x₀ + w)
    (hS' : ∀ p ∈ S.carrier, p.1 ∈ Ioo x₀ (x₀ + w) → |p.2.1| < d) :
    ∃ (P : Bool → Boundary V) (D : Diagram (P false) (P true)), (∀ top, (P top).IsCentred ∧
        (P top).pts = {b | ∃ (i : Fin a) (e : Bool), (S.arc i 0).1 ∈ Ioo x₀ (x₀ + w) ∧
          (unitCoords x₀ w d S.height (S.arc i (level e))).2.2 = level top ∧
            b = ((1 / 2, (unitCoords x₀ w d S.height (S.arc i (level e))).2.1), (1, 0), X,
              e == top)}) ∧
      D.figure = Figure.map (unitCoords x₀ w d S.height)
        ({z | z ∈ (ribbons S X).1 ∧ z.1.1 ∈ Ioo x₀ (x₀ + w)}, ∅) := by
  have hh := S.height_pos
  set θ := unitCoords x₀ w d S.height with hθ
  set L := fderiv ℝ θ 0 with hLd
  have hL (p) : fderiv ℝ θ p = L := ContinuousLinearMap.ext fun v => by
    rw [hLd, hθ, fderiv_unitCoords, fderiv_unitCoords]
  have hLv (v) : L v = (-v.2.1 / (2 * d), v.1 / w, v.2.2 / S.height) := by
    rw [hLd, hθ, fderiv_unitCoords]
  have hθi : Function.Injective θ := injective_unitCoords hw.ne' hd.ne' hh.ne'
  have hLi : Function.Injective L := fun u v e => by
    simp only [hLv, Prod.mk.injEq, div_left_inj' hw.ne', div_left_inj' hh.ne',
      div_left_inj' (mul_pos two_pos hd).ne', neg_inj] at e
    exact Prod.ext e.2.1 (Prod.ext e.1 e.2.2)
  let ι := {κ : Fin a ⊕ Fin c // (S.comp κ 0).1 ∈ Ioo x₀ (x₀ + w)}
  have hι (r : ι) : ∀ t ∈ Icc (0 : ℝ) 1, (S.comp r.1 t).1 ∈ Ioo x₀ (x₀ + w) := fun t ht =>
    comp_fst_mem_Ioo hS ⟨le_rfl, zero_le_one⟩ ht r.2
  have hderiv (κ t) : deriv (fun t => θ (S.comp κ t)) t = L (deriv (S.comp κ) t) := by
    rw [← hL (S.comp κ t)]
    exact (((contDiff_unitCoords.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((S.comp_contDiff κ).differentiable (by simp) t).hasDerivAt).deriv
  have hθ2 {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) (hp' : p.1 ∈ Ioo x₀ (x₀ + w)) :
      ((θ p).1, (θ p).2.1) ∈ openSquare := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hS' p hp hp')
    have h3 : p.2.1 / (2 * d) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h4 : -(1 / 2) < p.2.1 / (2 * d) := by rw [lt_div_iff₀ (by positivity)]; linarith
    refine ⟨⟨?_, ?_⟩, div_pos (sub_pos.2 hp'.1) hw, (div_lt_one hw).2 (by linarith [hp'.2])⟩
    · show 0 < 1 / 2 - p.2.1 / (2 * d)
      linarith
    · show 1 / 2 - p.2.1 / (2 * d) < 1
      linarith
  have hend (i : Fin a) (e : Bool) : ∃ top, (S.arc i (level e)).2.2 = level top * S.height ∧
      θ (S.arc i (level e)) = (1 / 2, (θ (S.arc i (level e))).2.1, level top) := by
    obtain ⟨-, -, h1, h2⟩ := arc_level_mem (S := S) i e
    have h3 : (θ (S.arc i (level e))).1 = 1 / 2 := by simp [hθ, unitCoords, h1]
    rcases h2 with h2 | h2
    · exact ⟨false, h2.trans (zero_mul _).symm, Prod.ext h3 (Prod.ext rfl (by
        simp only [hθ, unitCoords, h2, zero_div]
        rfl))⟩
    · exact ⟨true, h2.trans (one_mul _).symm, Prod.ext h3 (Prod.ext rfl (by
        simp only [hθ, unitCoords, h2, div_self hh.ne']
        rfl))⟩
  have hflat {v : ℝ × ℝ × ℝ} (h : v = (0, -1, 0)) : (2 * d) • L v = (1, 0, 0) := by
    rw [h, hLv, neg_neg]
    exact Prod.ext (mul_one_div_cancel (mul_pos two_pos hd).ne') (Prod.ext (by simp) (by simp))
  have hnear (i : Fin a) (e : Bool) : ∀ᶠ t in 𝓝[Icc 0 1] (level e), (θ (S.arc i t)).1 = 1 / 2 ∧
      (θ (S.arc i t)).2.1 = (θ (S.arc i (level e))).2.1 ∧ S.arcFrame i t = (0, -1, 0) := by
    have key {ζ : ℝ} (hv : S.toTangleB.IsVerticalAt ζ) (hf : S.IsFlatAt ζ)
        (hz : (S.arc i (level e)).2.2 = ζ) := (eventually_arc_eq hv hf hz).mono fun t ht =>
      show (θ (S.arc i t)).1 = 1 / 2 ∧ (θ (S.arc i t)).2.1 = (θ (S.arc i (level e))).2.1 ∧
        S.arcFrame i t = (0, -1, 0) from
      ⟨by simp [hθ, unitCoords, ht.2.1], by simp [hθ, unitCoords, ht.1], ht.2.2⟩
    obtain ⟨-, -, -, h | h⟩ := arc_level_mem (S := S) i e
    exacts [key hv₀ hf₀ h, key hv₁ hf₁ h]
  let bd (top : Bool) : Boundary V :=
    { pts := {b | ∃ (i : Fin a) (e : Bool), (S.arc i 0).1 ∈ Ioo x₀ (x₀ + w) ∧
        (θ (S.arc i (level e))).2.2 = level top ∧
          b = ((1 / 2, (θ (S.arc i (level e))).2.1), (1, 0), X, e == top)}
      finite := by
        refine (finite_range fun x : Fin a × Bool =>
          (((1 / 2 : ℝ), (θ (S.arc x.1 (level x.2))).2.1), ((1 : ℝ), (0 : ℝ)), X,
            x.2 == top)).subset ?_
        rintro _ ⟨i, e, -, -, rfl⟩
        exact ⟨(i, e), rfl⟩
      mem_openSquare := by
        rintro _ ⟨i, e, hi, -, rfl⟩
        exact ⟨by norm_num, (hθ2 (S.mem_carrier_iff_comp.2 ⟨Sum.inl i, _, level_mem_Icc e, rfl⟩)
          (hι ⟨Sum.inl i, hi⟩ _ (level_mem_Icc e))).2⟩
      framing_ne_zero := by
        rintro _ ⟨i, e, -, -, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨i, e, -, he, rfl⟩ _ ⟨i', e', -, he', rfl⟩ e₀
        obtain ⟨top₁, -, h1⟩ := hend i e
        obtain ⟨top₂, -, h2⟩ := hend i' e'
        have h3 : θ (S.arc i (level e)) = θ (S.arc i' (level e')) := by
          refine Prod.ext ?_ (Prod.ext (congrArg Prod.snd e₀) (he.trans he'.symm))
          rw [h1, h2]
        obtain ⟨rfl, h4⟩ := S.arc_injective i i' _ (level_mem_Icc e) _ (level_mem_Icc e') (hθi h3)
        rw [level_injective h4] }
  let P : Pieces X (bd false) (bd true) ι Empty :=
    { annular := fun r => r.1.isRight
      strand := fun r t => θ (S.comp r.1 t)
      framing := fun r t => (2 * d) • L (S.compFrame r.1 t)
      plaque := fun c => c.elim
      place := fun _ => none
      place_injective := by simp
      place_mem := by simp
      annular_eq_false := by simp
      isLegAt := by simp
      strand_contDiff := fun r => contDiff_unitCoords.comp (S.comp_contDiff r.1)
      framing_contDiff := fun r => (L.contDiff.comp (S.compFrame_contDiff r.1)).const_smul _
      plaque_contDiff := fun c => c.elim
      framing_independent := fun r t ht => by
        refine LinearIndependent.pair_iff.2 fun x y e => ?_
        rw [hderiv, smul_smul, ← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L hLi] at e
        have h1 : y * (2 * d) = 0 := by
          by_contra h1
          refine S.compFrame_not_tangent (κ := r.1) (t := t) ?_ (-x / (y * (2 * d))) ?_
          · rcases r.1 with i | j
            exacts [ht, mem_univ t]
          · rw [← smul_right_inj h1, smul_smul, mul_div_cancel₀ _ h1, neg_smul]
            exact eq_neg_of_add_eq_zero_right e
        rw [h1, zero_smul, add_zero] at e
        exact ⟨(smul_eq_zero.1 e).resolve_right (S.comp_deriv_ne_zero r.1 ht),
          (mul_eq_zero.1 h1).resolve_right (by positivity)⟩
      plaque_immersion := fun c => c.elim
      plaque_upward := fun c => c.elim
      annular_periodic := by
        rintro ⟨i | j, hr⟩ h
        · simp at h
        · refine ⟨fun t => congrArg θ (S.circle_periodic j t), fun t => ?_⟩
          exact congrArg (fun v => (2 * d) • L v) (S.circleFrame_periodic j t)
      strand_injective := by
        rintro ⟨i | j, hr⟩ ⟨i' | j', hr'⟩ s hs s' hs' e
        · obtain ⟨rfl, h1⟩ := S.arc_injective i i' s hs s' hs' (hθi e)
          exact ⟨rfl, Or.inl h1⟩
        · exact absurd (hθi e) (S.arc_ne_circle i j' s hs s')
        · exact absurd (hθi e).symm (S.arc_ne_circle i' j s' hs' s)
        · obtain ⟨rfl, n, h1⟩ := S.circle_eq_imp (hθi e)
          refine ⟨rfl, ?_⟩
          have h2 : |(n : ℝ)| ≤ 1 := by
            rw [← h1, abs_le]
            constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
          have h3 : |n| ≤ 1 := by exact_mod_cast h2
          rcases eq_or_ne n 0 with h4 | h4
          · exact Or.inl (sub_eq_zero.1 (by rw [h1, h4, Int.cast_zero]))
          · refine Or.inr ⟨rfl, ?_⟩
            rw [h1]
            exact_mod_cast h3.antisymm (Int.one_le_abs h4)
      plaque_injective := fun c => c.elim
      strand_plaque := fun _ c => c.elim
      strand_mem_openCube := by
        rintro r s hs h
        have h1 : S.comp r.1 s ∈ openBox S.width S.height := by
          obtain ⟨i | j, hr⟩ := r
          · exact S.arc_mem_openBox i s ⟨lt_of_le_of_ne hs.1 (h false rfl rfl).symm,
              lt_of_le_of_ne hs.2 (h true rfl rfl)⟩
          · exact S.circle_mem_openBox j s
        exact ⟨hθ2 (S.mem_carrier_iff_comp.2 ⟨r.1, s, hs, rfl⟩) (hι r s hs),
          div_pos h1.2.2.2.2.1 hh, (div_lt_one hh).2 h1.2.2.2.2.2⟩
      plaque_mem_openCube := fun c => c.elim
      free_end := by
        rintro ⟨⟨i | j, hr⟩, e⟩ h -
        · obtain ⟨top, h1, h2⟩ := hend i e
          have h3 : (θ (S.arc i (level e))).2.2 = level top := by rw [h2]
          refine ⟨top, ((1 / 2, (θ (S.arc i (level e))).2.1), (1, 0), X, e == top), ?_, rfl, rfl,
            h2, ?_, ?_⟩
          · cases top
            exacts [⟨i, e, hr, h3, rfl⟩, ⟨i, e, hr, h3, rfl⟩]
          · exact hflat ((hnear i e).self_of_nhdsWithin (level_mem_Icc e)).2.2
          · filter_upwards [hnear i e] with t ht
            exact ⟨ht.1, ht.2.1, (hflat ht.2.2).trans
              (hflat ((hnear i e).self_of_nhdsWithin (level_mem_Icc e)).2.2).symm⟩
        · simp at h
      boundary_covered := by
        rintro (_ | _) _ ⟨i, e, hi, he, rfl⟩
        all_goals
          obtain ⟨top, -, h2⟩ := hend i e
          refine ⟨(⟨Sum.inl i, hi⟩, e), rfl, rfl, ?_⟩
          exact h2.trans (by rw [← he, h2]) }
  obtain ⟨D, hD⟩ := P.exists_diagram hX Empty.elim (fun c => c.elim) fun c => c.elim
  refine ⟨bd, D, fun top => ⟨?_, rfl⟩, hD.trans (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_)⟩
  · rintro _ ⟨i, e, -, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨r, s, hs, x, hx, y, hy, k, rfl⟩
    refine ⟨_, ⟨mem_ribbons_iff.2 ⟨r.1, s, hs, x, hx, y * (2 * d), by positivity, k, rfl⟩,
      hι r s hs⟩, ?_⟩
    simp only [hL, map_smul, map_add]
    show _ = (θ (S.comp r.1 s), x • deriv (fun t => θ (S.comp r.1 t)) s,
      y • (2 * d) • L (S.compFrame r.1 s) + k • deriv (fun t => θ (S.comp r.1 t)) s, X)
    rw [hderiv, smul_smul]
  · rintro ⟨_, ⟨hz, hz'⟩, rfl⟩
    obtain ⟨κ, t, ht, x, hx, y, hy, k, rfl⟩ := mem_ribbons_iff.1 hz
    refine ⟨⟨κ, comp_fst_mem_Ioo hS ht ⟨le_rfl, zero_le_one⟩ hz'⟩, t, ht, x, hx, y / (2 * d),
      by positivity, k, ?_⟩
    simp only [hL, map_smul, map_add]
    show _ = (θ (S.comp κ t), x • deriv (fun t => θ (S.comp κ t)) t,
      (y / (2 * d)) • (2 * d) • L (S.compFrame κ t) + k • deriv (fun t => θ (S.comp κ t)) t, X)
    rw [hderiv, smul_smul, div_mul_cancel₀ _ (by positivity)]
  · exact (range_eq_empty _).trans (image_empty _).symm

end Box

/-! ### Boxes in the cube -/

/-- The affine map of the unit cube onto the box with the corners `p` and `q`. -/
def cornerBox (p q u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + (q - p) * u

section BoxMap

variable (p q u : ℝ × ℝ × ℝ)

theorem hasFDerivAt_cornerBox :
    HasFDerivAt (cornerBox p q) (ContinuousLinearMap.mul ℝ (ℝ × ℝ × ℝ) (q - p)) u :=
  (ContinuousLinearMap.mul ℝ (ℝ × ℝ × ℝ) (q - p)).hasFDerivAt.const_add p

theorem fderiv_cornerBox (v : ℝ × ℝ × ℝ) : fderiv ℝ (cornerBox p q) u v = (q - p) * v :=
  congrArg (· v) (hasFDerivAt_cornerBox p q u).fderiv

theorem contDiff_cornerBox : ContDiff ℝ ∞ (cornerBox p q) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

variable {p q}

/-- The image of the unit cube is the box. -/
theorem image_cornerBox (h₁ : p.1 < q.1) (h₂ : p.2.1 < q.2.1) (h₃ : p.2.2 < q.2.2) :
    cornerBox p q '' Icc 0 1 = Icc p q := by
  have h₁' := sub_pos.2 h₁
  have h₂' := sub_pos.2 h₂
  have h₃' := sub_pos.2 h₃
  ext x
  constructor
  · rintro ⟨u, ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩, rfl⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [cornerBox, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub,
        Prod.snd_sub] <;> nlinarith
  · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    refine ⟨((x.1 - p.1) / (q.1 - p.1), (x.2.1 - p.2.1) / (q.2.1 - p.2.1),
      (x.2.2 - p.2.2) / (q.2.2 - p.2.2)), ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.2 a1) h₁'.le
    · exact div_nonneg (sub_nonneg.2 a2) h₂'.le
    · exact div_nonneg (sub_nonneg.2 a3) h₃'.le
    · exact (div_le_one h₁').2 (sub_le_sub_right b1 _)
    · exact (div_le_one h₂').2 (sub_le_sub_right b2 _)
    · exact (div_le_one h₃').2 (sub_le_sub_right b3 _)
    · simp only [cornerBox, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_sub, Prod.snd_sub]
      exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

end BoxMap

theorem contDiff_toCube : ContDiff ℝ ∞ toCube := by
  unfold toCube
  fun_prop

/-- The derivative of the coordinates of the cube. -/
theorem fderiv_toCube (p v : ℝ × ℝ × ℝ) : fderiv ℝ toCube p v = (-v.2.1 / 2, v.1, v.2.2) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have h1 : HasFDerivAt toCube _ p :=
    ((h.snd.fst.const_sub 1).mul_const (2 : ℝ)⁻¹).prodMk (h.fst.prodMk h.snd.snd)
  rw [h1.fderiv]
  simp [div_eq_inv_mul]

section

variable [MonoidalCategory V] [RightRigidCategory V] {T : FramedTangleB a c} {X : V}
  {p q : ℝ × ℝ × ℝ}

/-- **Tangles in a box.**  A framed tangle meets the bottom and the top of a box in the coordinates
of the cube vertically, and it does not meet the sides.  Then its part in the box is a ribbon
diagram. -/
theorem exists_diagram_of_box (hX : Xᘁ = X) (h₁ : p.1 < q.1) (h₂ : p.2.1 < q.2.1)
    (h₃ : p.2.2 < q.2.2) (hpq : p.1 + q.1 = 1) (hp : 0 ≤ p.2.2) (hq : q.2.2 ≤ T.height)
    (hv₀ : T.toTangleB.IsVerticalAt p.2.2) (hv₁ : T.toTangleB.IsVerticalAt q.2.2)
    (hf₀ : T.IsFlatAt p.2.2) (hf₁ : T.IsFlatAt q.2.2) (hT : ∀ x ∈ T.carrier,
      x.2.2 ∈ Icc p.2.2 q.2.2 → x.1 ≠ p.2.1 ∧ x.1 ≠ q.2.1 ∧
        (x.1 ∈ Ioo p.2.1 q.2.1 → |x.2.1| < q.1 - p.1)) :
    ∃ (A B : Boundary V) (D : Diagram A B), A.IsCentred ∧ B.IsCentred ∧ D.graph.coupons = 0 ∧
      IsColoured X D ∧ MeetsIn ((ribbons T X).map toCube) (cornerBox p q) D.figure := by
  obtain ⟨a', c', S, -, hh, ho, hf⟩ := FramedTangleB.exists_isSlabOf hp h₃ hq hv₀ hv₁ hf₀ hf₁
  have hc : ∀ x ∈ S.carrier, x + (0, 0, p.2.2) ∈ T.carrier ∧ x.2.2 + p.2.2 ∈ Icc p.2.2 q.2.2 := by
    intro x hx
    rw [← S.image_fst_orientedCarrier] at hx
    obtain ⟨⟨x, v⟩, h, rfl⟩ := hx
    obtain ⟨h4, h5⟩ := (ho x v).1 h
    exact ⟨T.image_fst_orientedCarrier.subset ⟨_, h4, rfl⟩, by linarith [h5.1], by linarith [h5.2]⟩
  have hv {ζ : ℝ} (h : T.toTangleB.IsVerticalAt (ζ + p.2.2)) : S.toTangleB.IsVerticalAt ζ :=
    isVerticalAt_of_forall_mem_orientedCarrier (fun x v h => ((ho x v).1 h).1) h
  have hf' {ζ : ℝ} (h : T.IsFlatAt (ζ + p.2.2)) : S.IsFlatAt ζ :=
    FramedTangleB.isFlatAt_of_forall_mem_framing (fun x v h => ((hf x v).1 h).1) h
  have hhq : S.height + p.2.2 = q.2.2 := by rw [hh, sub_add_cancel]
  obtain ⟨P, D, hP, hD⟩ := exists_diagram_of_column (S := S) (x₀ := p.2.1)
    (w := q.2.1 - p.2.1) (d := q.1 - p.1) hX (hv (by rwa [zero_add])) (hv (by rwa [hhq]))
    (hf' (by rwa [zero_add])) (hf' (by rwa [hhq])) (sub_pos.2 h₂) (sub_pos.2 h₁)
    (fun x hx => by
      obtain ⟨h4, h5⟩ := hc x hx
      obtain ⟨h6, h7, -⟩ := hT _ h4 h5
      simpa using And.intro h6 h7)
    (fun x hx hx' => by
      obtain ⟨h4, h5⟩ := hc x hx
      simpa using (hT _ h4 h5).2.2 (by simpa using hx'))
  refine ⟨_, _, D, (hP false).1, (hP true).1, ?_, ?_, ?_⟩
  · rw [Diagram.coupons_eq_zero_iff_figure, hD]
    exact image_empty _
  · rw [IsColoured, hD]
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    exact hz.2.2
  have hS : ∀ y, (y.1 - (0, 0, p.2.2), y.2) ∈ (ribbons S X).1 ↔
      y ∈ (ribbons T X).1 ∧ y.1.2.2 ∈ Icc p.2.2 q.2.2 := by
    intro y
    have e : y.1 - (0, 0, p.2.2) + (0, 0, p.2.2) = y.1 := sub_add_cancel _ _
    have e' : (y.1 - (0, 0, p.2.2)).2.2 ∈ Icc 0 (q.2.2 - p.2.2) ↔ y.1.2.2 ∈ Icc p.2.2 q.2.2 := by
      simp
    have e'' : (y.1 - (0, 0, p.2.2), y.2.2.1) ∈ halfPlanes S ↔
        (y.1, y.2.2.1) ∈ halfPlanes T ∧ y.1.2.2 ∈ Icc p.2.2 q.2.2 := by
      simp only [halfPlanes, mem_ofPred_eq, ho, hf, e, e']
      constructor
      · rintro ⟨ν, v, ⟨hν, h4⟩, ⟨hv, -⟩, h5⟩
        exact ⟨⟨ν, v, hν, hv, h5⟩, h4⟩
      · rintro ⟨⟨ν, v, hν, hv, h5⟩, h4⟩
        exact ⟨ν, v, ⟨hν, h4⟩, ⟨hv, h4⟩, h5⟩
    simp only [ribbons, mem_ofPred_eq, ho, e, e', e'']
    tauto
  have key : ∀ y ∈ (ribbons T X).1, toCube y.1 ∈ cornerBox p q '' Icc 0 1 ↔
      y.1.2.2 ∈ Icc p.2.2 q.2.2 ∧ y.1.1 ∈ Ioo p.2.1 q.2.1 := by
    intro y hy
    have h4 := hT y.1 (T.image_fst_orientedCarrier.subset ⟨_, hy.1, rfl⟩)
    rw [image_cornerBox h₁ h₂ h₃]
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
      obtain ⟨h5, h6, -⟩ := h4 ⟨a3, b3⟩
      exact ⟨⟨a3, b3⟩, lt_of_le_of_ne a2 h5.symm, lt_of_le_of_ne b2 h6⟩
    · rintro ⟨h5, h6⟩
      obtain ⟨h7, h8⟩ := abs_lt.1 ((h4 h5).2.2 h6)
      refine ⟨⟨?_, h6.1.le, h5.1⟩, ?_, h6.2.le, h5.2⟩ <;> simp only [toCube] <;> linarith
  have hmap : D.figure.map (cornerBox p q) =
      Figure.map toCube ({y | y ∈ (ribbons T X).1 ∧ toCube y.1 ∈ cornerBox p q '' Icc 0 1}, ∅) := by
    have e : cornerBox p q ∘ unitCoords p.2.1 (q.2.1 - p.2.1) (q.1 - p.1) S.height =
        toCube ∘ fun x => x + (0, 0, p.2.2) := by
      have h₁' := (sub_pos.2 h₁).ne'
      have h₂' := (sub_pos.2 h₂).ne'
      have h₃' := (sub_pos.2 h₃).ne'
      ext1 x
      simp only [cornerBox, unitCoords, toCube, Function.comp_apply, hh, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub, mul_div_cancel₀ _ h₂',
        mul_div_cancel₀ _ h₃']
      refine ⟨?_, by ring, by ring⟩
      field_simp
      linarith
    rw [hD, Figure.map_map (contDiff_unitCoords.differentiable (by simp))
      ((contDiff_cornerBox p q).differentiable (by simp)), e, ← Figure.map_map (by fun_prop)
        (contDiff_toCube.differentiable (by simp))]
    refine congrArg (Figure.map toCube) (Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩)
      (image_empty _))
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      have h4 := (hS (y.1 + (0, 0, p.2.2), y.2)).1 (by rwa [add_sub_cancel_right])
      have h5 := (key _ h4.1).2 ⟨h4.2, by simpa using hy'⟩
      refine ⟨by simpa [fderiv_add_const] using h4.1, ?_⟩
      exact h5
    · obtain ⟨h4, h5⟩ := (key z hz.1).1 hz.2
      refine ⟨(z.1 - (0, 0, p.2.2), z.2), ⟨(hS z).2 ⟨hz.1, h4⟩, by simpa using h5⟩, ?_⟩
      simp [fderiv_add_const]
  rw [MeetsIn, hmap]
  constructor
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
      exact ⟨y, ⟨hy, hy'⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hy'⟩
  · simp [Figure.map, ribbons]

/-- A framed tangle lies in its box and does not meet the sides. -/
theorem mem_of_mem_carrier {x : ℝ × ℝ × ℝ} (hx : x ∈ T.carrier) :
    x.1 ∈ Ioo 0 T.width ∧ |x.2.1| < 1 ∧ x.2.2 ∈ Icc 0 T.height := by
  rcases T.toTangleB.mem_openBox_or_mem_endLines hx with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨⟨h1, h2⟩, abs_lt.2 ⟨h3, h4⟩, h5.le, h6.le⟩
  · refine ⟨⟨h1, h2⟩, by simp [h3], ?_⟩
    rcases h4 with h4 | h4 <;> rw [h4]
    exacts [⟨le_rfl, T.height_pos.le⟩, ⟨T.height_pos.le, le_rfl⟩]

/-- **The ribbon diagram of a framed tangle** in the cube which is vertical near the ends goes
between the ends of the arcs. -/
theorem exists_diagram_between (hX : Xᘁ = X) (hw : T.width = 1) (hh : T.height = 1)
    (h : ∀ z, z = 0 ∨ z = 1 → T.toTangleB.IsVerticalAt z ∧ T.IsFlatAt z) :
    ∃ (P : Bool → Boundary V) (D : Diagram (P false) (P true)), (∀ top, (P top).IsCentred ∧
        (P top).pts = {b | ∃ i e, T.arc i (level e) = (b.1.2, 0, level top) ∧
          b = ((1 / 2, b.1.2), (1, 0), X, e == top)}) ∧ D.graph.coupons = 0 ∧ IsColoured X D ∧
      D.figure = (ribbons T X).map toCube ∧
        framedPoints D.figure = pushPair toCube '' halfPlanes T := by
  have hT : ∀ x ∈ T.carrier, x.1 ∈ Ioo 0 1 ∧ |x.2.1| < 1 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := mem_of_mem_carrier hx
    exact ⟨hw ▸ h1, h2⟩
  have e : unitCoords 0 1 1 T.height = toCube := funext fun p => by
    simp only [unitCoords, toCube, hh, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  obtain ⟨P, D, hP, hD⟩ := exists_diagram_of_column (S := T) (x₀ := 0) (w := 1) (d := 1) hX
    (h 0 (Or.inl rfl)).1 (h _ (Or.inr hh)).1 (h 0 (Or.inl rfl)).2 (h _ (Or.inr hh)).2 one_pos
    one_pos (fun x hx => by simpa using And.intro (hT x hx).1.1.ne' (hT x hx).1.2.ne)
    fun x hx _ => (hT x hx).2
  rw [e] at hP hD
  replace hD : D.figure = (ribbons T X).map toCube := by
    refine hD.trans (congrArg (Figure.map toCube) (Prod.ext (sep_eq_self_iff_mem_true.2 ?_) rfl))
    intro z hz
    simpa using (hT _ (T.image_fst_orientedCarrier.subset ⟨_, hz.1, rfl⟩)).1
  refine ⟨P, D, fun top => ⟨(hP top).1, (hP top).2.trans (Set.ext fun b => ⟨?_, ?_⟩)⟩, ?_, ?_, hD,
    ?_⟩
  · rintro ⟨i, s, -, h1, rfl⟩
    exact ⟨i, s, Prod.ext rfl (Prod.ext (arc_level_mem i s).2.2.1 h1), rfl⟩
  · rintro ⟨i, s, h1, h2⟩
    refine ⟨i, s, by simpa using (hT _ (T.arc_mem_carrier i ⟨le_rfl, zero_le_one⟩)).1, ?_, ?_⟩
    · rw [h1]
      rfl
    · rw [h1]
      exact h2
  · rw [Diagram.coupons_eq_zero_iff_figure, hD]
    exact image_empty _
  · rw [IsColoured, hD]
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2.2
  · rw [hD, framedPoints_map, framedPoints, image_ribbons]
    rfl

/-- **The ribbon diagram of a framed tangle** in the cube which is vertical near the ends. -/
theorem exists_diagram (hX : Xᘁ = X) (hw : T.width = 1) (hh : T.height = 1)
    (h : ∀ z, z = 0 ∨ z = 1 → T.toTangleB.IsVerticalAt z ∧ T.IsFlatAt z) :
    ∃ (A B : Boundary V) (D : Diagram A B), A.IsCentred ∧ B.IsCentred ∧ D.graph.coupons = 0 ∧
      IsColoured X D ∧ D.figure = (ribbons T X).map toCube ∧
        framedPoints D.figure = pushPair toCube '' halfPlanes T := by
  obtain ⟨P, D, hP, hD⟩ := exists_diagram_between hX hw hh h
  exact ⟨_, _, D, (hP false).1, (hP true).1, hD⟩

end

end Kirby.DiskValue

end
