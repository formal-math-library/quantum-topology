/-
Ribbon diagrams in an embedded cube.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.CubeArcs
import Canon.Lemmas.FurtherNotions.KirbyValue.Pieces

/-!
# Ribbon diagrams in an embedded cube

The cores of a family of bands in a manifold that cross an embedded cube from the bottom to the top,
and not through its sides, form a ribbon diagram over the square.

## Main definitions

* `FurtherNotions.KirbyValue.cubeRibbons`: the ribbons of the diagram.
* `FurtherNotions.KirbyValue.CubeArcs.boundary`: the points of the diagram at the bottom and at the top.
* `FurtherNotions.KirbyValue.CubeArcs.pieces`: the curves of the diagram.

## Main results

* `FurtherNotions.KirbyValue.IsTangleBox.exists_diagram`: the diagram.
-/

open Set Function Filter Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {Φ : ℝ × ℝ × ℝ → M} {O : Set (ℝ × ℝ × ℝ)} {g : Fin n → ℝ × ℝ → M}

/-- The ribbons of colour `X` in the cube along the cores of the family of bands `g`, read in the
coordinates `Φ`. -/
def cubeRibbons {C : Type*} (Φ : ℝ × ℝ × ℝ → M) (g : Fin n → ℝ × ℝ → M) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∃ τ ν, IsCubeFrame Φ g q τ ν ∧
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ, z = (q, a • τ, b • ν + k • τ, X)}

namespace CubeArcs

variable (S : CubeArcs Φ g)

/-- The end `e` of a curve that is not closed lies on the bottom or on the top of the cube. -/
theorem exists_level (h : IsTangleBox I Φ O g) {r : S.ι} (hr : S.annular r = false) (e : Bool) :
    ∃ top, S.curve r (level e) = (1 / 2, (S.curve r (level e)).2.1, level top) := by
  have he := level_mem_Icc e
  obtain ⟨c, -, hF⟩ := S.isCubeFrame r _ he
  have hI := S.mem_Icc r _ he
  have hs := h.mem_openSquare _ _ _ hF hI
  obtain ⟨top, htop⟩ : ∃ top, (S.curve r (level e)).2.2 = level top := by
    by_contra! h3
    exact ((S.mem_openCube_iff r _ he).1 ⟨hs, lt_of_le_of_ne hI.1.2.2 (h3 false).symm,
      lt_of_le_of_ne hI.2.2.2 (h3 true)⟩).resolve_left (by simp [hr]) e rfl
  obtain ⟨δ, hδ, hv⟩ := h.exists_vertical
  refine ⟨top, Prod.ext (hv _ _ _ hF hI ?_).1 (Prod.ext rfl htop)⟩
  rw [htop]
  cases top
  · exact fun h => hδ.not_ge h.1
  · exact fun h => hδ.not_ge (by simpa [level] using h.2)

/-- The end `e` of a curve that is not closed lies over the middle line of the square, on the bottom
or on the top of the cube. -/
theorem curve_level_eq (h : IsTangleBox I Φ O g) {r : S.ι} (hr : S.annular r = false) {e top : Bool}
    (he : (S.curve r (level e)).2.2 = level top) :
    S.curve r (level e) = (1 / 2, (S.curve r (level e)).2.1, level top) := by
  obtain ⟨top', h2⟩ := S.exists_level h hr e
  rw [← he]
  exact Prod.ext (Prod.ext_iff.1 h2).1 rfl

/-- The direction in which a curve leaves or enters the cube. -/
theorem outward_mul_deriv_pos (h : IsTangleBox I Φ O g) {r : S.ι} {e top : Bool}
    (he : (S.curve r (level e)).2.2 = level top) :
    0 < outward (e == top) * (deriv (S.curve r) (level e)).2.2 := by
  set d := (deriv (S.curve r) (level e)).2.2
  have hI := S.mem_Icc r _ (level_mem_Icc e)
  have h0 : d ≠ 0 := fun h0 => by
    obtain ⟨c, hc, hF⟩ := S.isCubeFrame r _ (level_mem_Icc e)
    obtain ⟨δ, hδ, hv⟩ := h.exists_vertical
    obtain ⟨-, h1, h2, -⟩ := hv _ _ _ hF hI <| by
      rw [he]
      cases top
      · exact fun h => hδ.not_ge h.1
      · exact fun h => hδ.not_ge (by simpa [level] using h.2)
    exact (h.linearIndependent hF (h.Icc_subset hI)).ne_zero 0
      (Prod.ext h1 (Prod.ext h2 (mul_eq_zero_of_right c h0)))
  have h1 : HasDerivAt (fun t => outward top *
      (level top - (S.curve r (level e - outward e * t)).2.2)) (outward (e == top) * d) 0 := by
    have h2 : HasDerivAt (fun σ => (S.curve r σ).2.2) d (level e - outward e * 0) := by
      rw [mul_zero, sub_zero]
      exact ((S.contDiff_curve r).differentiable (by simp) _).hasDerivAt.snd.snd
    have h3 := ((h2.comp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (outward e)).const_sub
      (level e))).const_sub (level top)).const_mul (outward top)
    refine h3.congr_deriv ?_
    cases e <;> cases top <;> simp [outward]
  refine lt_of_le_of_ne (ge_of_tendsto h1.tendsto_slope_zero_right ?_) ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h2 := S.mem_Icc r (level e - outward e * t) <| by
      cases e
      · simpa [level, outward] using ⟨ht.1.le, ht.2.le⟩
      · simpa [level, outward] using ⟨ht.2.le, ht.1.le⟩
    have h3 : (S.curve r (level e - outward e * 0)).2.2 = level top := by simpa using he
    rw [zero_add, h3, sub_self, mul_zero, sub_zero]
    refine mul_nonneg (inv_nonneg.2 ht.1.le) ?_
    cases top
    · simpa [level, outward] using h2.1.2.2
    · simpa [level, outward] using h2.2.2.2
  · refine (mul_ne_zero ?_ h0).symm
    cases e <;> cases top <;> simp [outward]

/-- The framings of the curves are made constant near the bottom and the top of the cube. -/
theorem exists_normal (h : IsTangleBox I Φ O g) : ∃ N : S.ι → ℝ → ℝ × ℝ × ℝ,
    (∀ r, ContDiff ℝ ∞ (N r)) ∧ (∀ r, S.annular r = true → Periodic (N r) 1) ∧
    (∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ∃ κ : ℝ,
      N r σ = β • S.normal r σ + κ • deriv (S.curve r) σ) ∧
    ∀ r e, S.annular r = false → ∀ᶠ σ in 𝓝[Icc 0 1] (level e), (S.curve r σ).1 = 1 / 2 ∧
      (S.curve r σ).2.1 = (S.curve r (level e)).2.1 ∧ N r σ = (1, 0, 0) := by
  obtain ⟨δ, hδ, hv⟩ := h.exists_vertical
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞))
    (s := Icc δ (1 - δ)) (t := Iic (δ / 2) ∪ Ici (1 - δ / 2)) isClosed_Icc
    (isClosed_Iic.union isClosed_Ici) (disjoint_left.2 fun z hz hz' => by
      rcases hz' with hz' | hz'
      · linarith [hz.1, mem_Iic.1 hz']
      · linarith [hz.2, mem_Ici.1 hz'])
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun r σ => S.normal r σ + χ (S.curve r σ).2.2 • ((1, 0, 0) - S.normal r σ), fun r =>
    (S.contDiff_normal r).add ((hχs.comp (S.contDiff_curve r).snd.snd).smul
      (contDiff_const.sub (S.contDiff_normal r))), fun r hr σ => ?_, fun r σ hσ => ?_,
        fun r e hr => ?_⟩
  · simp only [(S.periodic r hr).1 σ, (S.periodic r hr).2 σ]
  · obtain ⟨c, hc, hF⟩ := S.isCubeFrame r σ hσ
    have hI := S.mem_Icc r σ hσ
    by_cases hz : (S.curve r σ).2.2 ∈ Icc δ (1 - δ)
    · exact ⟨1, one_pos, 0, by simp [hχ0 hz]⟩
    obtain ⟨-, h1, h2, h3, h4⟩ := hv _ _ _ hF hI hz
    have h5 : (deriv (S.curve r) σ).2.2 ≠ 0 := fun h5 =>
      (h.linearIndependent hF (h.Icc_subset hI)).ne_zero 0 <|
        Prod.ext h1 (Prod.ext h2 (by simp [h5]))
    have h1 : (deriv (S.curve r) σ).1 = 0 := (mul_eq_zero.1 h1).resolve_left hc.ne'
    have h2 : (deriv (S.curve r) σ).2.1 = 0 := (mul_eq_zero.1 h2).resolve_left hc.ne'
    set ν := S.normal r σ
    set τ := deriv (S.curve r) σ
    set x := χ (S.curve r σ).2.2
    have hx : x ∈ Icc (0 : ℝ) 1 := hχ _
    refine ⟨((1 - x) * ν.1 + x) / ν.1, div_pos ?_ h3,
      ((1 - x) * ν.2.2 - ((1 - x) * ν.1 + x) / ν.1 * ν.2.2) / τ.2.2, ?_⟩
    · rcases hx.2.eq_or_lt with h6 | h6
      · simp [h6]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h6) h3) hx.1
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show ν.1 + x * (1 - ν.1) = ((1 - x) * ν.1 + x) / ν.1 * ν.1 + _ * τ.1
        rw [div_mul_cancel₀ _ h3.ne', h1]
        ring
      · show ν.2.1 + x * (0 - ν.2.1) = _ * ν.2.1 + _ * τ.2.1
        rw [h2, h4]
        ring
      · show ν.2.2 + x * (0 - ν.2.2) = _ * ν.2.2 + _ / τ.2.2 * τ.2.2
        rw [div_mul_cancel₀ _ h5]
        ring
  · obtain ⟨top, htop⟩ := S.exists_level h hr e
    have h1 : ∀ᶠ σ in 𝓝 (level e), (S.curve r σ).2.2 ∈ Iio (δ / 2) ∪ Ioi (1 - δ / 2) := by
      refine (S.contDiff_curve r).continuous.snd.snd.continuousAt.eventually_mem
        ((isOpen_Iio.union isOpen_Ioi).mem_nhds ?_)
      rw [htop]
      cases top
      · exact Or.inl (half_pos hδ)
      · exact Or.inr (by simpa [level] using half_pos hδ)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ σ ∈ Icc (0 : ℝ) 1 ∩ Metric.ball (level e) ε, (S.curve r σ).1 = 1 / 2 ∧
        (deriv (S.curve r) σ).2.1 = 0 := fun σ hσ => by
      obtain ⟨c, hc, hF⟩ := S.isCubeFrame r σ hσ.1
      obtain ⟨h4, -, h5, -⟩ := hv _ _ _ hF (S.mem_Icc r σ hσ.1) fun h4 => by
        rcases h2 σ hσ.2 with h5 | h5
        · linarith [h4.1, mem_Iio.1 h5]
        · linarith [h4.2, mem_Ioi.1 h5]
      exact ⟨h4, (mul_eq_zero.1 h5).resolve_left hc.ne'⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)]
      with σ hσ hσ'
    refine ⟨(h3 σ ⟨hσ, hσ'⟩).1, ?_, ?_⟩
    · have h4 : ∀ σ, HasDerivAt (fun σ => (S.curve r σ).2.1) (deriv (S.curve r) σ).2.1 σ := fun σ =>
        ((S.contDiff_curve r).differentiable (by simp) σ).hasDerivAt.snd.fst
      have h5 := ((convex_Icc (0 : ℝ) 1).inter
        (convex_ball (level e) ε)).norm_image_sub_le_of_norm_deriv_le
        (f := fun σ => (S.curve r σ).2.1) (C := 0) (fun σ _ => (h4 σ).differentiableAt)
        (fun σ hσ => by rw [(h4 σ).deriv, (h3 σ hσ).2, norm_zero])
        ⟨level_mem_Icc e, Metric.mem_ball_self hε⟩ ⟨hσ, hσ'⟩
      rw [zero_mul] at h5
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
    · have h4 : χ (S.curve r σ).2.2 = 1 :=
        hχ1 (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self (h2 σ hσ'))
      rw [h4, one_smul, add_sub_cancel]

variable {C : Type*} (X : C)

/-- The ends of the curves on the bottom of the cube (`top = false`) or on its top, with the colour
`X`. -/
def boundary (h : IsTangleBox I Φ O g) (top : Bool) : Boundary C where
  pts := {a | ∃ r e, S.annular r = false ∧ (S.curve r (level e)).2.2 = level top ∧
    a = ((1 / 2, (S.curve r (level e)).2.1), (1, 0), X, e == top)}
  finite := by
    have := S.finite
    refine (finite_range fun x : S.ι × Bool => (((1 / 2 : ℝ), (S.curve x.1 (level x.2)).2.1),
      ((1 : ℝ), (0 : ℝ)), X, x.2 == top)).subset ?_
    rintro _ ⟨r, e, -, -, rfl⟩
    exact ⟨(r, e), rfl⟩
  mem_openSquare := by
    rintro _ ⟨r, e, -, -, rfl⟩
    obtain ⟨c, -, hF⟩ := S.isCubeFrame r _ (level_mem_Icc e)
    exact ⟨by norm_num, (h.mem_openSquare _ _ _ hF (S.mem_Icc r _ (level_mem_Icc e))).2⟩
  framing_ne_zero := by
    rintro _ ⟨r, e, -, -, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨r, e, hr, he, rfl⟩ _ ⟨r', e', hr', he', rfl⟩ e₀
    have h1 : (S.curve r (level e)).2.1 = (S.curve r' (level e')).2.1 := congrArg Prod.snd e₀
    have h2 : S.curve r (level e) = S.curve r' (level e') := by
      rw [S.curve_level_eq h hr he, S.curve_level_eq h hr' he', h1]
    obtain ⟨rfl, h3⟩ := S.eq_of_eq r r' _ (level_mem_Icc e) _ (level_mem_Icc e') h2
    rw [level_injective (h3.resolve_right (by simp [hr]))]

/-- The points of the boundaries are the places at which the cores meet the bottom and the top. -/
theorem boundary_pts (h : IsTangleBox I Φ O g) (top : Bool) : (S.boundary X h top).pts =
    {a | ∃ y ∈ Icc (0 : ℝ) 1, ∃ σ τ ν, IsCubeFrame Φ g (1 / 2, y, level top) τ ν ∧
      0 < outward σ * τ.2.2 ∧ a = ((1 / 2, y), (1, 0), X, σ)} := by
  ext a
  constructor
  · rintro ⟨r, e, hr, he, rfl⟩
    obtain ⟨c, hc, hF⟩ := S.isCubeFrame r _ (level_mem_Icc e)
    have hI := S.mem_Icc r _ (level_mem_Icc e)
    refine ⟨_, ⟨hI.1.2.1, hI.2.2.1⟩, _, _, _, S.curve_level_eq h hr he ▸ hF, ?_, rfl⟩
    exact (mul_pos hc (S.outward_mul_deriv_pos h he)).trans_eq (mul_left_comm _ _ _)
  · rintro ⟨y, hy, σ, τ, ν, hF, hσ, rfl⟩
    have ht := level_mem_Icc top
    obtain ⟨r, x, hx, c, hc, h1, rfl, rfl⟩ := S.exists_eq _ τ ν hF
      ⟨⟨by norm_num, hy.1, ht.1⟩, by norm_num, hy.2, ht.2⟩
    have h2 : S.curve r x ∉ openCube := fun h2 => by
      rw [h1] at h2
      cases top
      · exact h2.2.1.ne rfl
      · exact h2.2.2.ne rfl
    rw [S.mem_openCube_iff r x hx] at h2
    push Not at h2
    obtain ⟨h3, e, rfl⟩ := h2
    have he : (S.curve r (level e)).2.2 = level top := by rw [h1]
    have h4 := S.outward_mul_deriv_pos h he
    refine ⟨r, e, by simpa using h3, he, ?_⟩
    have h5 : σ = (e == top) := by
      by_contra h5
      have h6 : outward σ = -outward (e == top) := by
        rw [Bool.eq_not.2 h5]
        cases e <;> cases top <;> simp [outward]
      have h7 : outward σ * (c * (deriv (S.curve r) (level e)).2.2) =
        -(c * (outward (e == top) * (deriv (S.curve r) (level e)).2.2)) := by rw [h6]; ring
      have h8 : 0 < outward σ * (c * (deriv (S.curve r) (level e)).2.2) := hσ
      linarith [mul_pos hc h4]
    rw [h5, h1]

/-- The curves of a tangle, as pieces of a ribbon diagram. -/
def pieces (h : IsTangleBox I Φ O g) {N : S.ι → ℝ → ℝ × ℝ × ℝ} (h1 : ∀ r, ContDiff ℝ ∞ (N r))
    (h2 : ∀ r, S.annular r = true → Periodic (N r) 1)
    (h3 : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ∃ κ : ℝ,
      N r σ = β • S.normal r σ + κ • deriv (S.curve r) σ)
    (h4 : ∀ r e, S.annular r = false → ∀ᶠ σ in 𝓝[Icc 0 1] (level e), (S.curve r σ).1 = 1 / 2 ∧
      (S.curve r σ).2.1 = (S.curve r (level e)).2.1 ∧ N r σ = (1, 0, 0)) :
    Pieces X (S.boundary X h false) (S.boundary X h true) S.ι Empty where
  annular := S.annular
  strand := S.curve
  framing := N
  plaque c := c.elim
  place _ := none
  place_injective := by simp
  place_mem := by simp
  annular_eq_false := by simp
  isLegAt := by simp
  strand_contDiff := S.contDiff_curve
  framing_contDiff := h1
  plaque_contDiff c := c.elim
  framing_independent r σ hσ := by
    obtain ⟨β, hβ, κ, e⟩ := h3 r σ hσ
    obtain ⟨c, hc, hF⟩ := S.isCubeFrame r σ hσ
    have h5 := LinearIndependent.pair_iff.1
      (h.linearIndependent hF (h.Icc_subset (S.mem_Icc r σ hσ)))
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨h6, h7⟩ := h5 ((a + b * κ) / c) (b * β) (by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne', ← hab, e]
      module)
    have h8 : b = 0 := (mul_eq_zero.1 h7).resolve_right hβ.ne'
    exact ⟨by simpa [h8, hc.ne'] using h6, h8⟩
  plaque_immersion c := c.elim
  plaque_upward c := c.elim
  annular_periodic r hr := ⟨(S.periodic r hr).1, h2 r hr⟩
  strand_injective := S.eq_of_eq
  plaque_injective c := c.elim
  strand_plaque _ c := c.elim
  strand_mem_openCube r σ hσ h' := (S.mem_openCube_iff r σ hσ).2 <| by
    cases hr : S.annular r
    exacts [Or.inr fun e => h' e hr rfl, Or.inl rfl]
  plaque_mem_openCube c := c.elim
  free_end := by
    rintro ⟨r, e⟩ hr -
    obtain ⟨top, he⟩ := S.exists_level h hr e
    have he' : (S.curve r (level e)).2.2 = level top := (Prod.ext_iff.1 (Prod.ext_iff.1 he).2).2
    have hN : N r (level e) = (1, 0, 0) :=
      ((h4 r e hr).self_of_nhdsWithin (level_mem_Icc e)).2.2
    refine ⟨top, ((1 / 2, (S.curve r (level e)).2.1), (1, 0), X, e == top), ?_, rfl, rfl, he, hN,
      ?_⟩
    · cases top
      exacts [⟨r, e, hr, he', rfl⟩, ⟨r, e, hr, he', rfl⟩]
    · exact (h4 r e hr).mono fun σ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2.trans hN.symm⟩
  boundary_covered := by
    rintro (_ | _) _ ⟨r, e, hr, he, rfl⟩
    all_goals exact ⟨(r, e), hr, rfl, S.curve_level_eq h hr he⟩

end CubeArcs

/-- **Tangles in an embedded cube.**  The parts of the cores in the cube form a ribbon diagram
without coupons, all ribbons having the colour `X`. -/
theorem IsTangleBox.exists_diagram [T2Space M] (h : IsTangleBox I Φ O g) {C : Type*} [Category C]
    [MonoidalCategory C] [RightRigidCategory C] {X : C} (hX : Xᘁ = X) :
    ∃ (A B : Boundary C) (D : Diagram A B),
      (∀ top, (if top then B else A).pts = {a | ∃ y ∈ Icc (0 : ℝ) 1, ∃ σ τ ν,
        IsCubeFrame Φ g (1 / 2, y, level top) τ ν ∧ 0 < outward σ * τ.2.2 ∧
          a = ((1 / 2, y), (1, 0), X, σ)}) ∧
      D.figure = (cubeRibbons Φ g X, ∅) := by
  obtain ⟨S⟩ := h.nonempty_cubeArcs
  have := S.finite
  obtain ⟨N, h1, h2, h3, h4⟩ := S.exists_normal h
  obtain ⟨D, hD⟩ := (S.pieces X h h1 h2 h3 h4).exists_diagram hX Empty.elim (fun c => c.elim)
    fun c => c.elim
  refine ⟨_, _, D, fun top => ?_, hD.trans (Prod.ext ?_ (range_eq_empty _))⟩
  · rw [← S.boundary_pts X h top]
    cases top <;> rfl
  ext z
  constructor
  · rintro ⟨r, σ, hσ, a, ha, b, hb, k, rfl⟩
    obtain ⟨β, hβ, κ, e⟩ := h3 r σ hσ
    obtain ⟨c, hc, hF⟩ := S.isCubeFrame r σ hσ
    refine ⟨_, S.mem_Icc r σ hσ, _, _, hF, a / c, div_pos ha hc, b * β, mul_pos hb hβ,
      (b * κ + k) / c, ?_⟩
    show (S.curve r σ, a • deriv (S.curve r) σ, b • N r σ + k • deriv (S.curve r) σ, X) = _
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne', e]
    congr 3
    module
  · rintro ⟨q, hq, τ, ν, hF, a, ha, b, hb, k, rfl⟩
    obtain ⟨r, σ, hσ, c, hc, rfl, rfl, rfl⟩ := S.exists_eq q τ ν hF hq
    obtain ⟨β, hβ, κ, e⟩ := h3 r σ hσ
    refine ⟨r, σ, hσ, a * c, mul_pos ha hc, b / β, div_pos hb hβ, k * c - b / β * κ, ?_⟩
    show _ = (S.curve r σ, _ • deriv (S.curve r) σ, _ • N r σ + _ • deriv (S.curve r) σ, X)
    rw [e, smul_smul]
    congr 3
    rw [smul_add, ← mul_smul (b / β) β, div_mul_cancel₀ _ hβ.ne']
    module

end FurtherNotions.KirbyValue

end
