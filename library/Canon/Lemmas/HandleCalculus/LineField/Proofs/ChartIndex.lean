/-
Indices read in a given chart.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.IndexExists

/-!
# Indices in a given chart

Let a cube `g` show the polyhedron as the plane of the first two coordinates and contain a disc of
that plane in the image of the interior of a surface `C`.  Round a circle of this disc the pairs
pushed off the surface lift to two curves near the circle, for all short pushes, and the logarithm
of the product of their normal coordinates changes by one amount, the same for all concentric
circles, which gives the index in this chart.  So isolated singular points have indices.

## Main definitions

* `HandleCalculus.LineField.circlePoint`: the points of a circle in the plane of a chart.
* `HandleCalculus.LineField.IsDiscChart`: the chart of a disc of the surface.

## Main results

* `HandleCalculus.LineField.IsDiscChart.exists_circle_lifts`: the lifts along the circle.
* `HandleCalculus.LineField.IsDiscChart.exists_annulus_product`: the product over an annulus.
* `HandleCalculus.LineField.IsDiscChart.hasIndexAt`: the index from such lifts.
* `HandleCalculus.LineField.exists_hasIndexAt`: the index exists.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

open scoped Real

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] {W X : Set E} {k : ℕ}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {g : (Fin 4 → ℝ) → E} {x : Fin k → ℝ} {r : ℝ}

/-- The point at the time `t` of the circle of radius `r` in the plane of a chart. -/
def circlePoint (r t : ℝ) : Fin 4 → ℝ :=
  sheetPoint (r * Complex.exp ((2 * π * t : ℝ) * Complex.I))

/-- The cube `g` shows `X` as the plane, and the surface `C`, mapped by `f`, covers the closed
disc of radius `r` of the plane by the interior points, `x` over the centre. -/
structure IsDiscChart (W X : Set E) (C B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (g : (Fin 4 → ℝ) → E) (x : Fin k → ℝ) (r : ℝ) : Prop where
  continuousOn : ContinuousOn g (Icc (-1) 1)
  injOn : InjOn g (Icc (-1) 1)
  image_subset : g '' Icc (-1) 1 ⊆ W
  mem_nhds : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖q‖ ≤ r → g '' Icc (-1) 1 ∈ 𝓝[W] g q
  mem_iff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0
  pos : 0 < r
  le_one : r ≤ 1
  center : g 0 = f x
  mem : x ∈ C \ B
  compact : IsCompact C
  continuousOn_map : ContinuousOn f C
  injOn_map : InjOn f (C \ B)
  mapsTo : MapsTo f C (X ∩ W)
  avoid : ∀ y ∈ B, ∀ u ∈ closedBall (0 : ℂ) r, f y ≠ g (sheetPoint u)
  cover : ∀ u ∈ closedBall (0 : ℂ) r, ∃ y ∈ C, f y = g (sheetPoint u)

/-- The norm of a point of the plane of a chart. -/
theorem norm_sheetPoint_le (u : ℂ) : ‖sheetPoint u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => by
    fin_cases i <;> simp [sheetPoint, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

/-- Points of the cube with small plane coordinate. -/
theorem sheetPoint_mem {u : ℂ} (hu : ‖u‖ ≤ 1) : sheetPoint u ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
  mem_cube_of_norm_le ((norm_sheetPoint_le u).trans hu)

theorem normalCoord_sheetPoint (u : ℂ) : normalCoord (sheetPoint u) = 0 := by
  apply Complex.ext <;> simp [normalCoord, sheetPoint]

theorem continuous_circlePoint (r : ℝ) : Continuous (circlePoint r) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [circlePoint, sheetPoint] <;> fun_prop

/-- The circle lies in the disc. -/
theorem norm_circleParam {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

namespace IsDiscChart

variable (h : IsDiscChart W X C B f g x r)
include h

/-- The coordinates are continuous on the image. -/
theorem continuousOn_coord : ContinuousOn (cubeCoord g) (g '' Icc (-1) 1) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (Icc (-1) 1 ∩ t),
    ((isCompact_Icc.inter_right ht).image_of_continuousOn
      (h.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, p, hp, rfl⟩
    exact ⟨⟨p, ⟨hp, by simpa [cubeCoord, h.injOn.leftInvOn_invFunOn hp] using hy⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
    exact ⟨by simpa [cubeCoord, h.injOn.leftInvOn_invFunOn hp] using hpt, p, hp, rfl⟩

/-- The coordinates invert the cube. -/
theorem coord_apply {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) : cubeCoord g (g q) = q :=
  h.injOn.leftInvOn_invFunOn hq

/-- A smaller disc. -/
theorem mono {r' : ℝ} (hr' : r' ∈ Ioc 0 r) : IsDiscChart W X C B f g x r' where
  continuousOn := h.continuousOn
  injOn := h.injOn
  image_subset := h.image_subset
  mem_nhds q hq hn := h.mem_nhds q hq (hn.trans hr'.2)
  mem_iff := h.mem_iff
  pos := hr'.1
  le_one := hr'.2.trans h.le_one
  center := h.center
  mem := h.mem
  compact := h.compact
  continuousOn_map := h.continuousOn_map
  injOn_map := h.injOn_map
  mapsTo := h.mapsTo
  avoid y hy u hu := h.avoid y hy u (closedBall_subset_closedBall hr'.2 hu)
  cover u hu := h.cover u (closedBall_subset_closedBall hr'.2 hu)

/-- The surface points over the closed disc depend continuously on it, `x` over the centre only. -/
theorem exists_preimage : ∃ Y : ℂ → Fin k → ℝ, ContinuousOn Y (closedBall 0 r) ∧
    ∀ u ∈ closedBall (0 : ℂ) r, Y u ∈ C \ B ∧ f (Y u) = g (sheetPoint u) ∧ (Y u = x → u = 0) := by
  set D := g '' (sheetPoint '' closedBall (0 : ℂ) r)
  have hsp : Continuous sheetPoint := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [sheetPoint] <;> fun_prop
  have hcube : ∀ v ∈ closedBall (0 : ℂ) r, sheetPoint v ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun v hv =>
    sheetPoint_mem ((mem_closedBall_zero_iff.1 hv).trans h.le_one)
  have hDc : IsCompact D := ((isCompact_closedBall _ _).image hsp).image_of_continuousOn
    (h.continuousOn.mono (image_subset_iff.2 hcube))
  set K := C ∩ f ⁻¹' D
  have hK : IsCompact K := h.compact.of_isClosed_subset
    (h.continuousOn_map.preimage_isClosed_of_isClosed h.compact.isClosed hDc.isClosed)
    inter_subset_left
  have hKB : K ⊆ C \ B := by
    rintro y ⟨hy, _, ⟨v, hv, rfl⟩, hvy⟩
    exact ⟨hy, fun hyB => h.avoid y hyB v hv hvy.symm⟩
  classical
  let Y : ℂ → Fin k → ℝ := fun u => if hu : u ∈ closedBall (0 : ℂ) r then
    (h.cover u hu).choose else x
  have hY : ∀ u ∈ closedBall (0 : ℂ) r, Y u ∈ C ∧ f (Y u) = g (sheetPoint u) := fun u hu => by
    simp only [Y, dif_pos hu]
    exact (h.cover u hu).choose_spec
  have hYK : ∀ u ∈ closedBall (0 : ℂ) r, Y u ∈ K := fun u hu =>
    ⟨(hY u hu).1, sheetPoint u, ⟨u, hu, rfl⟩, (hY u hu).2.symm⟩
  refine ⟨Y, continuousOn_iff_continuous_domRestrict.2 ?_, fun u hu =>
    ⟨hKB (hYK u hu), (hY u hu).2, fun e => ?_⟩⟩
  · have := isCompact_iff_compactSpace.1 hK
    let Y' : closedBall (0 : ℂ) r → K := fun u => ⟨Y u, hYK u u.2⟩
    have hemb : IsInducing fun w : K => f w :=
      ((h.continuousOn_map.mono inter_subset_left).domRestrict.isClosedEmbedding
        fun v w e => Subtype.ext (h.injOn_map (hKB v.2) (hKB w.2) e)).isInducing
    refine continuous_subtype_val.comp (f := Y') (hemb.continuous_iff.2 ?_)
    simp only [Function.comp_def, Y', fun u : closedBall (0 : ℂ) r => (hY u u.2).2]
    exact h.continuousOn.comp_continuous (hsp.comp continuous_subtype_val) fun u => hcube _ u.2
  · have h2 := h.injOn (hcube u hu) ⟨by intro i; simp, by intro i; simp⟩
      ((hY u hu).2.symm.trans (e ▸ h.center.symm))
    have h3 := congrArg planeCoord h2
    rwa [planeCoord_sheetPoint, show planeCoord 0 = 0 from Complex.ext rfl rfl] at h3

/-- The surface points over the circle. -/
theorem exists_param : ∃ y : ℝ → Fin k → ℝ, Continuous y ∧ (∀ t, y t ∈ C \ B) ∧
    (∀ t, y t ≠ x) ∧ (∀ t, f (y t) = g (circlePoint r t)) ∧ y 0 = y 1 := by
  obtain ⟨Y, hYc, hY⟩ := h.exists_preimage
  let u : ℝ → ℂ := fun t => r * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have hu : ∀ t, u t ∈ closedBall (0 : ℂ) r := fun t =>
    mem_closedBall_zero_iff.2 (norm_circleParam h.pos t).le
  refine ⟨Y ∘ u, hYc.comp_continuous (by fun_prop) hu, fun t => (hY _ (hu t)).1, fun t e => ?_,
    fun t => (hY _ (hu t)).2.1, by simp [u, Complex.exp_two_pi_mul_I]⟩
  exact h.pos.ne ((norm_circleParam h.pos t).symm.trans (by rw [show (r : ℂ) *
    Complex.exp ((2 * π * t : ℝ) * Complex.I) = u t from rfl, (hY _ (hu t)).2.2 e, norm_zero])).symm

/-- Over an annulus, for short pushes, the product of the normal coordinates is one continuous
function without zeros of the point and the length. -/
theorem exists_annulus_product {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hP : ∀ y ∈ C, y ∉ B → y ≠ x → HasPairs W X f C P y) {r' : ℝ} (hr' : 0 < r') :
    ∃ ε > (0 : ℝ), ∃ Φ : ℂ × ℝ → ℂ,
      ContinuousOn Φ ((closedBall 0 r \ ball 0 r') ×ˢ Ioc 0 ε) ∧
      (∀ p ∈ (closedBall (0 : ℂ) r \ ball 0 r') ×ˢ Ioc 0 ε, Φ p ≠ 0) ∧
      ∀ u ∈ closedBall (0 : ℂ) r \ ball 0 r', ∀ y ∈ C \ B, f y = g (sheetPoint u) →
        ∀ s, ∀ a ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ b ∈ Icc (-1 : Fin 4 → ℝ) 1,
          P y s = s(g a, g b) → normalCoord a * normalCoord b = Φ (u, s) := by
  obtain ⟨Y, hYc, hY⟩ := h.exists_preimage
  set A := closedBall (0 : ℂ) r \ ball 0 r'
  let ν : E → ℂ := fun e => normalCoord (cubeCoord g e)
  let Φ : ℂ × ℝ → ℂ := fun p =>
    Sym2.lift ⟨fun e e' => ν e * ν e', fun _ _ => mul_comm _ _⟩ (P (Y p.1) p.2)
  have hνc : ContinuousOn ν (g '' Icc (-1) 1) :=
    continuous_normalCoord.comp_continuousOn h.continuousOn_coord
  have hν : ∀ e ∈ g '' Icc (-1) 1, e ∉ X → ν e ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ hX h0
    simp only [ν, h.coord_apply hp] at h0
    exact hX ((h.mem_iff p hp).2 h0)
  have hloc : ∀ u ∈ A, ∀ᶠ z : ℝ × ℂ in 𝓝 (0, u), 0 < z.1 → z.2 ∈ A →
      ContinuousWithinAt Φ (A ×ˢ Ioi 0) (z.2, z.1) ∧ Φ (z.2, z.1) ≠ 0 := by
    intro u hu
    obtain ⟨hYC, hfY, hYx⟩ := hY u hu.1
    have hne : Y u ≠ x := fun e => hu.2 (by rw [hYx e]; exact mem_ball_self hr')
    obtain ⟨O, hO, huO, hOsub⟩ := mem_nhdsWithin.1 (h.mem_nhds _
      (sheetPoint_mem ((mem_closedBall_zero_iff.1 hu.1).trans h.le_one))
      ((norm_sheetPoint_le u).trans (mem_closedBall_zero_iff.1 hu.1)))
    obtain ⟨N, hN, ε₀, hε₀, L, hL, -, hLO, hLP⟩ :=
      (hP _ hYC.1 hYC.2 hne).exists_mapsTo hYC.1 hO (hfY.symm ▸ huO)
    obtain ⟨M, hM, huM, hMsub⟩ := mem_nhdsWithin.1 ((hYc.mono sdiff_subset u hu).preimage_mem_nhdsWithin'
      (nhdsWithin_mono _ (image_subset_iff.2 fun v hv => (hY v hv.1).1.1) hN))
    refine eventually_of_mem ((isOpen_Iio.prod hM).mem_nhds
      (show (0, u) ∈ Iio ε₀ ×ˢ M from ⟨hε₀, huM⟩)) fun z hz hz1 hz2 => ?_
    have hmem : ∀ p ∈ (M ∩ A) ×ˢ Ioo 0 ε₀, (Y p.1, p.2) ∈ N ×ˢ Ioc 0 ε₀ :=
      fun p hp => ⟨hMsub hp.1, hp.2.1, hp.2.2.le⟩
    have key : ∀ p ∈ (M ∩ A) ×ˢ Ioo 0 ε₀, ((L (Y p.1, p.2)).1 ∈ g '' Icc (-1) 1 ∧
        (L (Y p.1, p.2)).1 ∉ X) ∧ ((L (Y p.1, p.2)).2 ∈ g '' Icc (-1) 1 ∧
        (L (Y p.1, p.2)).2 ∉ X) ∧ Φ p = ν (L (Y p.1, p.2)).1 * ν (L (Y p.1, p.2)).2 := fun p hp => by
      obtain ⟨h1, h2, h3, -⟩ := hLP _ (hmem p hp).1 _ (hmem p hp).2
      have hb := hLO (prod_mono_right Ioc_subset_Icc_self (hmem p hp))
      exact ⟨⟨hOsub ⟨hb.1, h1.1⟩, h1.2⟩, ⟨hOsub ⟨hb.2, h2.1⟩, h2.2⟩, by simp [Φ, h3]⟩
    have hp : (z.2, z.1) ∈ (M ∩ A) ×ˢ Ioo 0 ε₀ := ⟨⟨hz.2, hz2⟩, hz1, hz.1⟩
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩ := key _ hp
    refine ⟨?_, h3 ▸ mul_ne_zero (hν _ h1 h1') (hν _ h2 h2')⟩
    have hLc : ContinuousOn (fun p : ℂ × ℝ => L (Y p.1, p.2)) ((M ∩ A) ×ˢ Ioo 0 ε₀) :=
      hL.comp (((hYc.mono fun v hv => hv.2.1).comp continuousOn_fst fun p hp => hp.1).prodMk
        continuousOn_snd) fun p hp => prod_mono_right Ioc_subset_Icc_self (hmem p hp)
    have hΦ := ((hνc.comp (continuous_fst.comp_continuousOn hLc) fun p hp => (key p hp).1.1).mul
      (hνc.comp (continuous_snd.comp_continuousOn hLc) fun p hp => (key p hp).2.1.1)).congr
        fun p hp => (key p hp).2.2
    refine (hΦ _ hp).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hM.prod isOpen_Iio).mem_nhds (show (z.2, z.1) ∈ M ×ˢ Iio ε₀ from ⟨hz.2, hz.1⟩))]
      with p hp hp'
    exact ⟨⟨hp'.1, hp.1⟩, hp.2, hp'.2⟩
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1
    (((isCompact_closedBall (0 : ℂ) r).diff isOpen_ball).eventually_forall_of_forall_eventually
      (P := fun (s : ℝ) u => 0 < s → u ∈ A → ContinuousWithinAt Φ (A ×ˢ Ioi 0) (u, s) ∧
        Φ (u, s) ≠ 0) hloc)
  have hgood : ∀ p ∈ A ×ˢ Ioc 0 (ε / 2), ContinuousWithinAt Φ (A ×ˢ Ioi 0) p ∧ Φ p ≠ 0 :=
    fun p hp => hev (y := p.2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp.2.1]; linarith [hp.2.2]) _ hp.1 hp.2.1 hp.1
  refine ⟨ε / 2, half_pos hε, Φ, fun p hp => (hgood p hp).1.mono
    (prod_mono_right fun s hs => hs.1), fun p hp => (hgood p hp).2,
    fun u hu y hy hfy s a ha b hb he => ?_⟩
  have hyY : Y u = y := h.injOn_map (hY u hu.1).1 hy ((hY u hu.1).2.1.trans hfy.symm)
  simp [Φ, ν, hyY, he, h.coord_apply ha, h.coord_apply hb]

/-- **Lifts along the circle.**  For every bound `η` and all short pushes the pairs over the circle
lift to two curves within `η` of it, off the plane, which return as a pair; the logarithm of the
product of their normal coordinates changes by one amount `L` for all of them. -/
theorem exists_circle_lifts {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hP : ∀ y ∈ C, y ∉ B → y ≠ x → HasPairs W X f C P y) {y : ℝ → Fin k → ℝ} (hy : Continuous y)
    (hyC : ∀ t, y t ∈ C \ B) (hyx : ∀ t, y t ≠ x) (hfy : ∀ t, f (y t) = g (circlePoint r t))
    (hy01 : y 0 = y 1) :
    ∃ L : ℂ, ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ε,
      ∃ a b : unitInterval → Fin 4 → ℝ, Continuous a ∧ Continuous b ∧
        (a 1 = a 0 ∧ b 1 = b 0 ∨ a 1 = b 0 ∧ b 1 = a 0) ∧
        (∀ t : unitInterval, a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧
          ‖a t - circlePoint r t‖ < η ∧ ‖b t - circlePoint r t‖ < η ∧
          normalCoord (a t) ≠ 0 ∧ normalCoord (b t) ≠ 0 ∧
          P (y t) s = s(g (a t), g (b t))) ∧
        Complex.logChange (fun t => normalCoord (a t) * normalCoord (b t)) = L := by
  classical
  set q := circlePoint r
  have hqn : ∀ t, ‖q t‖ ≤ r := fun t =>
    (norm_sheetPoint_le _).trans (norm_circleParam h.pos t).le
  have hq : ∀ t, q t ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun t =>
    sheetPoint_mem ((norm_circleParam h.pos t).le.trans h.le_one)
  -- local lifts with a bound
  let Good : ℝ → ℝ × ℝ → Prop := fun η p => ∃ M, IsOpen M ∧ p ∈ M ∧ ∃ A : ℝ × ℝ → E × E,
    ContinuousOn A (M ∩ univ ×ˢ Ioi 0) ∧ ∀ w ∈ M ∩ univ ×ˢ Ioi 0,
      ((A w).1 ∈ g '' Icc (-1) 1 ∧ (A w).1 ∉ X ∧ ‖cubeCoord g (A w).1 - q w.1‖ < η) ∧
      ((A w).2 ∈ g '' Icc (-1) 1 ∧ (A w).2 ∉ X ∧ ‖cubeCoord g (A w).2 - q w.1‖ < η) ∧
        P (y w.1) w.2 = s((A w).1, (A w).2)
  have hgood : ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) 1,
      Good η (t, s) := by
    intro η hη
    have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), Good η (z.2, z.1) := by
      intro t _
      obtain ⟨O₁, hO₁, htO₁, hO₁sub⟩ := mem_nhdsWithin.1 (h.mem_nhds _ (hq t) (hqn t))
      obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1 h.continuousOn_coord _
        (isOpen_ball (x := q t) (ε := η / 2))
      have htO₂ : g (q t) ∈ O₂ := (hO₂eq.subset
        ⟨by rw [mem_preimage, h.coord_apply (hq t)]; exact mem_ball_self (half_pos hη),
          mem_image_of_mem g (hq t)⟩).1
      obtain ⟨M₀, hM₀, ε₀, hε₀, A, hA, -, hAO, hAP⟩ :=
        (hP _ (hyC t).1 (hyC t).2 (hyx t)).exists_mapsTo (hyC t).1 (hO₁.inter hO₂)
          (show f (y t) ∈ O₁ ∩ O₂ by rw [hfy]; exact ⟨htO₁, htO₂⟩)
      obtain ⟨M₁, hM₁, htM₁, hsub⟩ := mem_nhdsWithin.1 hM₀
      set M₂ : Set ℝ := y ⁻¹' M₁ ∩ q ⁻¹' ball (q t) (η / 2)
      have hM₂ : IsOpen M₂ := (hy.isOpen_preimage _ hM₁).inter
        ((continuous_circlePoint r).isOpen_preimage _ isOpen_ball)
      refine eventually_of_mem ((isOpen_Iio.prod hM₂).mem_nhds
        (show (0, t) ∈ Iio ε₀ ×ˢ M₂ from ⟨hε₀, htM₁, mem_ball_self (half_pos hη)⟩)) fun z hz => ?_
      have hmem : ∀ w ∈ M₂ ×ˢ Iio ε₀ ∩ univ ×ˢ Ioi 0, (y w.1, w.2) ∈ M₀ ×ˢ Ioc 0 ε₀ :=
        fun w hw => ⟨hsub ⟨hw.1.1.1, (hyC _).1⟩, hw.2.2, hw.1.2.le⟩
      refine ⟨M₂ ×ˢ Iio ε₀, hM₂.prod isOpen_Iio, ⟨hz.2, hz.1⟩,
        fun w => A (y w.1, w.2), hA.comp ((hy.comp continuous_fst).prodMk
          continuous_snd).continuousOn fun w hw => prod_mono_right Ioc_subset_Icc_self (hmem w hw),
        fun w hw => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hAP _ (hmem w hw).1 _ (hmem w hw).2
      have hb := hAO (prod_mono_right Ioc_subset_Icc_self (hmem w hw))
      have key : ∀ e ∈ O₁ ∩ O₂, e ∈ W \ X → e ∈ g '' Icc (-1) 1 ∧ e ∉ X ∧
          ‖cubeCoord g e - q w.1‖ < η := fun e he heW => by
        have hi : e ∈ g '' Icc (-1) 1 := hO₁sub ⟨he.1, heW.1⟩
        have h4 : cubeCoord g e ∈ ball (q t) (η / 2) := (hO₂eq.superset ⟨he.2, hi⟩).1
        have h5 : q w.1 ∈ ball (q t) (η / 2) := hw.1.1.2
        refine ⟨hi, heW.2, ?_⟩
        rw [← dist_eq_norm]
        rw [mem_ball] at h4 h5
        linarith [dist_triangle_right (cubeCoord g e) (q w.1) (q t)]
      exact ⟨key _ hb.1 h1, key _ hb.2 h2, h3.1⟩
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1
      (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun s t => Good η (t, s)) hloc)
    refine ⟨ε / 2, half_pos hε, fun s hs => hev ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  obtain ⟨ε₁, hε₁, hgood₁⟩ := hgood 1 one_pos
  let ν : E → ℂ := fun e => normalCoord (cubeCoord g e)
  have hν : ∀ e ∈ g '' Icc (-1) 1, e ∉ X → ν e ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ hX h0
    simp only [ν, h.coord_apply hp] at h0
    exact hX ((h.mem_iff p hp).2 h0)
  let Φ : ℝ × ℝ → ℂ := fun p =>
    Sym2.lift ⟨fun e e' => ν e * ν e', fun _ _ => mul_comm _ _⟩ (P (y p.1) p.2)
  set D := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) ε₁
  have hΦ0 : ∀ p ∈ D, Φ p ≠ 0 := fun p hp => by
    obtain ⟨M, -, hpM, A, -, hAP⟩ := hgood₁ p.2 hp.2 p.1 hp.1
    obtain ⟨h1, h2, h3⟩ := hAP p ⟨hpM, mem_univ _, hp.2.1⟩
    simpa [Φ, h3] using mul_ne_zero (hν _ h1.1 h1.2.1) (hν _ h2.1 h2.2.1)
  have hνc : ContinuousOn ν (g '' Icc (-1) 1) :=
    continuous_normalCoord.comp_continuousOn h.continuousOn_coord
  have hΦc : ContinuousOn Φ D := fun p hp => by
    obtain ⟨M, hM, hpM, A, hA, hAP⟩ := hgood₁ p.2 hp.2 p.1 hp.1
    have hc : ContinuousOn (fun w => ν (A w).1 * ν (A w).2) (M ∩ univ ×ˢ Ioi 0) :=
      (hνc.comp (continuous_fst.comp_continuousOn hA) fun w hw => (hAP w hw).1.1).mul
        (hνc.comp (continuous_snd.comp_continuousOn hA) fun w hw => (hAP w hw).2.1.1)
    have hmem : p ∈ M ∩ univ ×ˢ Ioi 0 := ⟨hpM, mem_univ _, hp.2.1⟩
    refine ((hc.congr fun w hw => ?_) p hmem).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hM.mem_nhds hpM))
        (mem_of_superset self_mem_nhdsWithin fun w hw => ⟨mem_univ _, hw.2.1⟩))
    simp [Φ, (hAP w hw).2.2]
  let Γ : ℝ → unitInterval → ℂ := fun s t => Φ (t, s)
  have hconst : ∀ s ∈ Ioc (0 : ℝ) ε₁, Complex.logChange (Γ s) = Complex.logChange (Γ ε₁) := by
    intro s hs
    have hmem : ∀ w : unitInterval × unitInterval,
        ((w.1 : ℝ), s + w.2 * (ε₁ - s)) ∈ D := fun w => by
      have h0 := w.2.2.1
      have h1 := w.2.2.2
      refine ⟨w.1.2, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    have key := Complex.logChange_boundary
      (G := fun w : unitInterval × unitInterval => Φ (w.1, s + w.2 * (ε₁ - s)))
      (hΦc.comp_continuous (by fun_prop) hmem) fun w => hΦ0 _ (hmem w)
    have e0 : (fun u : unitInterval => Φ (((0 : unitInterval) : ℝ), s + u * (ε₁ - s))) =
        fun u : unitInterval => Φ (((1 : unitInterval) : ℝ), s + u * (ε₁ - s)) :=
      funext fun u => by simp [Φ, hy01]
    simp only [e0] at key
    have e1 : (fun t : unitInterval => Φ ((t : ℝ), s + ((0 : unitInterval) : ℝ) * (ε₁ - s))) = Γ s := by
      funext t; simp [Γ]
    have e2 : (fun t : unitInterval => Φ ((t : ℝ), s + ((1 : unitInterval) : ℝ) * (ε₁ - s))) = Γ ε₁ := by
      funext t; simp [Γ]
    rw [e1, e2] at key
    linear_combination key
  refine ⟨Complex.logChange (Γ ε₁), fun η hη => ?_⟩
  obtain ⟨ε, hε, hgoodη⟩ := hgood η hη
  refine ⟨min ε ε₁, lt_min hε hε₁, fun s hs => ?_⟩
  have hsη : s ∈ Ioc (0 : ℝ) ε := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hs₁ : s ∈ Ioc (0 : ℝ) ε₁ := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  obtain ⟨A, hA, hAP⟩ := exists_continuousOn_lift_sym2 (P := fun t => P (y t) s) zero_le_one
    fun t ht => by
      obtain ⟨M, hM, hpM, A, hA, hAP⟩ := hgoodη s hsη t ht
      have hcs : Continuous fun u : ℝ => (u, s) := by fun_prop
      exact ⟨_, (hM.preimage hcs).mem_nhds hpM, fun u => A (u, s),
        hA.comp hcs.continuousOn fun u hu => ⟨hu.1, mem_univ _, hs.1⟩,
        fun u hu => (hAP _ ⟨hu.1, mem_univ _, hs.1⟩).2.2⟩
  have hAmem : ∀ t ∈ Icc (0 : ℝ) 1,
      ((A t).1 ∈ g '' Icc (-1) 1 ∧ (A t).1 ∉ X ∧ ‖cubeCoord g (A t).1 - q t‖ < η) ∧
      ((A t).2 ∈ g '' Icc (-1) 1 ∧ (A t).2 ∉ X ∧ ‖cubeCoord g (A t).2 - q t‖ < η) := fun t ht => by
    obtain ⟨M, -, hpM, A', -, hAP'⟩ := hgoodη s hsη t ht
    obtain ⟨h1, h2, h3⟩ := hAP' (t, s) ⟨hpM, mem_univ _, hs.1⟩
    rcases Sym2.eq_iff.1 ((hAP t ht).symm.trans h3) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
  refine ⟨fun t => cubeCoord g (A t).1, fun t => cubeCoord g (A t).2,
    h.continuousOn_coord.comp_continuous
      (continuous_fst.comp (hA.comp_continuous continuous_subtype_val fun t => t.2))
      fun t => (hAmem _ t.2).1.1,
    h.continuousOn_coord.comp_continuous
      (continuous_snd.comp (hA.comp_continuous continuous_subtype_val fun t => t.2))
      fun t => (hAmem _ t.2).2.1, ?_, fun t => ?_, ?_⟩
  · have e := (hAP 1 (right_mem_Icc.2 zero_le_one)).symm.trans
      ((congrArg (fun z => P z s) hy01.symm).trans (hAP 0 (left_mem_Icc.2 zero_le_one)))
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, h1, h2, and_self, true_or, or_true]
  · obtain ⟨⟨⟨p, hp, hpe⟩, hpX, hpn⟩, ⟨p', hp', hpe'⟩, hpX', hpn'⟩ := hAmem t t.2
    simp only [← hpe, ← hpe', h.coord_apply hp, h.coord_apply hp'] at hpn hpn' ⊢
    exact ⟨hp, hp', hpn, hpn', fun h0 => hpX (hpe ▸ (h.mem_iff p hp).2 h0),
      fun h0 => hpX' (hpe' ▸ (h.mem_iff p' hp').2 h0), (hAP t t.2).trans (by rw [hpe, hpe'])⟩
  · rw [← hconst s hs₁]
    congr 1
    funext t
    simp [Γ, Φ, ν, hAP t t.2]

/-- The surface near the point, as a part for an adapted chart. -/
theorem exists_isAdaptedChart [NormedSpace ℝ E] (hg : IsPLEmbeddingOn (Icc (-1) 1) g) :
    ∃ N : Set (Fin k → ℝ), IsAdaptedChart W X C f x g N ∧ N ⊆ C \ B ∧
      (∀ y ∈ N, ∃ u ∈ closedBall (0 : ℂ) r, f y = g (sheetPoint u)) ∧
      ∀ u ∈ closedBall (0 : ℂ) r, ∃ y ∈ N, f y = g (sheetPoint u) := by
  have h0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := ⟨by intro i; simp, by intro i; simp⟩
  have hnhd : g '' Icc (-1) 1 ∈ 𝓝[W] f x := h.center ▸ h.mem_nhds 0 h0 (by simpa using h.pos.le)
  set N := {y ∈ C | ∃ u ∈ closedBall (0 : ℂ) r, f y = g (sheetPoint u)}
  have hNB : N ⊆ C \ B := fun y hy => ⟨hy.1, fun hyB => by
    obtain ⟨u, hu, e⟩ := hy.2
    exact h.avoid y hyB u hu e⟩
  obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1 h.continuousOn_coord _
    (isOpen_ball (x := (0 : Fin 4 → ℝ)) (ε := r / 2))
  have hxO₂ : f x ∈ O₂ := h.center ▸ (hO₂eq.subset
    ⟨by rw [mem_preimage, h.coord_apply h0]; exact mem_ball_self (half_pos h.pos),
      mem_image_of_mem g h0⟩).1
  have hNn : N ∈ 𝓝[C] x := by
    obtain ⟨O₁, hO₁, hxO₁, hO₁sub⟩ := mem_nhdsWithin.1 hnhd
    filter_upwards [self_mem_nhdsWithin,
      (h.continuousOn_map x h.mem.1).preimage_mem_nhdsWithin ((hO₁.inter hO₂).mem_nhds ⟨hxO₁, hxO₂⟩)]
      with y hyC hy
    have hfy : f y ∈ g '' Icc (-1) 1 := hO₁sub ⟨hy.1, (h.mapsTo hyC).2⟩
    obtain ⟨p, hp, hpe⟩ := hfy
    have hn : normalCoord p = 0 := (h.mem_iff p hp).1 (hpe ▸ (h.mapsTo hyC).1)
    have hpr : p ∈ ball (0 : Fin 4 → ℝ) (r / 2) := by
      have := (hO₂eq.superset ⟨hy.2, ⟨p, hp, hpe⟩⟩).1
      rwa [mem_preimage, ← hpe, h.coord_apply hp] at this
    have hp2 : p = sheetPoint (planeCoord p) := by
      have h2 := congrArg Complex.re hn
      have h3 := congrArg Complex.im hn
      simp [normalCoord] at h2 h3
      funext i
      fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
    refine ⟨hyC, planeCoord p, ?_, by rw [← hp2, hpe]⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hpn := mem_ball_zero_iff.1 hpr
    have := norm_le_pi_norm p 0
    have := norm_le_pi_norm p 1
    simp only [planeCoord, Real.norm_eq_abs] at *
    linarith
  refine ⟨N, ⟨hg, h.image_subset, hnhd, h.center, fun y hy => hy.1, hNn,
    fun a ha b hb e => h.injOn_map (hNB ha) (hNB hb) e, fun y hy => ?_, fun q hq hqX => ?_⟩, hNB,
    fun y hy => hy.2, fun u hu => ?_⟩
  · obtain ⟨u, hu, e⟩ := hy.2
    exact ⟨_, sheetPoint_mem ((mem_closedBall_zero_iff.1 hu).trans h.le_one),
      normalCoord_sheetPoint u, e.symm⟩
  · exact congrArg Complex.im ((h.mem_iff q hq).1 hqX)
  · obtain ⟨y, hy, e⟩ := h.cover u hu
    exact ⟨y, ⟨hy, u, hu, e⟩, e⟩

end IsDiscChart

/-- **The index from the lifts.**  If for all short pushes there are lifts along the circle with
the change `L` of the logarithm of the product, the index in the chart is `im L / 4 π`: the
smaller circles give the same change. -/
theorem IsDiscChart.hasIndexAt [NormedSpace ℝ E] [DecidableEq E] {Wc : SimplicialComplex ℝ E}
    (ω : Wc.Orientation 4) (h : IsDiscChart Wc.space X C B f g x r) (hg : ω.IsPositiveCube g)
    {S : Finset (Fin k → ℝ)} (hS : ∀ u ∈ closedBall (0 : ℂ) r, ∀ y ∈ C, y ∈ S →
      f y = g (sheetPoint u) → y = x)
    {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hP : ∀ y ∈ C, y ∉ B → y ≠ x → HasPairs Wc.space X f C P y)
    {y : ℝ → Fin k → ℝ} (hyC : ∀ t, y t ∈ C \ B)
    (hfy : ∀ t, f (y t) = g (circlePoint r t)) {L : ℂ}
    (hL : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ a b : unitInterval → Fin 4 → ℝ, Continuous a ∧ Continuous b ∧
      (∀ t : unitInterval, a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧ normalCoord (a t) ≠ 0 ∧
        normalCoord (b t) ≠ 0 ∧ P (y t) s = s(g (a t), g (b t))) ∧
      Complex.logChange (fun t => normalCoord (a t) * normalCoord (b t)) = L) :
    HasIndexAt ω X C B f P S x (L.im / (4 * π)) := by
  obtain ⟨N, hN, hNB, hNu, hcov⟩ := h.exists_isAdaptedChart hg.1
  refine ⟨g, N, r, hN, hg, ⟨h.pos, h.le_one⟩, fun z hz => ⟨(hNB hz).2, fun hzS => ?_⟩,
    fun q hq => hcov q hq, fun r' hr' => ?_⟩
  · obtain ⟨u, hu, e⟩ := hNu z hz
    exact hS u hu z (hNB hz).1 hzS e
  obtain ⟨ε, hε, Φ, hΦc, hΦ0, hΦ⟩ := h.exists_annulus_product hP hr'.1
  obtain ⟨y', hy', hy'C, hy'x, hfy', hy'01⟩ := (h.mono hr').exists_param
  obtain ⟨L', hL'⟩ := (h.mono hr').exists_circle_lifts hP hy' hy'C hy'x hfy' hy'01
  obtain ⟨ε', hε', hlift⟩ := hL' 1 one_pos
  let c : ℝ → ℝ → ℂ := fun ρ t => ρ * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have hc : ∀ ρ ∈ Icc r' r, ∀ t, c ρ t ∈ closedBall (0 : ℂ) r \ ball 0 r' := fun ρ hρ t => by
    have := norm_circleParam (hr'.1.trans_le hρ.1) t
    exact ⟨mem_closedBall_zero_iff.2 (this.le.trans hρ.2),
      fun hb => (mem_ball_zero_iff.1 hb).not_ge (hρ.1.trans this.ge)⟩
  filter_upwards [hL, Ioc_mem_nhdsGT (lt_min hε hε')] with s hab hs
  obtain ⟨a₁, b₁, -, -, hab₁, hlog₁⟩ := hab
  obtain ⟨a, b, ha, hb, -, hab, hlog'⟩ := hlift s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hs' : s ∈ Ioc (0 : ℝ) ε := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  -- the two circles bound an annulus
  have hLL' : L' = L := by
    let G : unitInterval × unitInterval → ℂ := fun w =>
      Φ (c (r' + w.2 * (r - r')) w.1, s)
    have hmem : ∀ w : unitInterval × unitInterval,
        (c (r' + w.2 * (r - r')) w.1, s) ∈ (closedBall (0 : ℂ) r \ ball 0 r') ×ˢ Ioc 0 ε := by
      refine fun w => ⟨hc _ ⟨?_, ?_⟩ _, hs'⟩ <;>
        nlinarith [w.2.2.1, w.2.2.2, hr'.2]
    have hGc : Continuous G := hΦc.comp_continuous (by fun_prop) hmem
    have key := Complex.logChange_boundary (G := G) hGc fun w => hΦ0 _ (hmem w)
    have e0 : (fun u : unitInterval => G ((0 : unitInterval), u)) =
        fun u : unitInterval => G ((1 : unitInterval), u) :=
      funext fun u => by simp [G, c, Complex.exp_two_pi_mul_I]
    have e1 : (fun t : unitInterval => G (t, 0)) =
        fun t => normalCoord (a t) * normalCoord (b t) := by
      funext t
      obtain ⟨hat, hbt, -, -, -, -, hPt⟩ := hab t
      rw [hΦ (c r' t) (hc r' ⟨le_rfl, hr'.2⟩ t) (y' t) (hy'C t) (hfy' t) s _ hat _ hbt hPt]
      simp [G]
    have e2 : (fun t : unitInterval => G (t, 1)) =
        fun t => normalCoord (a₁ t) * normalCoord (b₁ t) := by
      funext t
      obtain ⟨hat, hbt, -, -, hPt⟩ := hab₁ t
      rw [hΦ (c r t) (hc r ⟨hr'.2, le_rfl⟩ t) (y t) (hyC t) (hfy t) s _ hat _ hbt hPt]
      simp [G]
    simp only [e0] at key
    rw [e1, e2, hlog', hlog₁] at key
    linear_combination key
  have hpc : Continuous fun t => normalCoord (a t) * normalCoord (b t) :=
    (continuous_normalCoord.comp ha).mul (continuous_normalCoord.comp hb)
  have hne : ∀ t, normalCoord (a t) * normalCoord (b t) ≠ 0 := fun t =>
    mul_ne_zero (hab t).2.2.2.2.1 (hab t).2.2.2.2.2.1
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hpc hne
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), pr t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  refine ⟨y', a ∘ pr, b ∘ pr, fun t => (ℓ (pr t)).im, (ha.comp continuous_projIcc).continuousOn,
    (hb.comp continuous_projIcc).continuousOn,
    (Complex.continuous_im.comp (hℓ.comp continuous_projIcc)).continuousOn, ?_, fun t ht => ?_⟩
  · rw [← hLL', ← hlog', Complex.logChange_eq hℓ hexp, Complex.sub_im]
    field_simp
    simp [pr]
  · obtain ⟨hat, hbt, -, -, hna, hnb, hPt⟩ := hab (pr t)
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ closedBall (0 : ℂ) r, f (y' t) = g (sheetPoint u) :=
      ⟨_, mem_closedBall_zero_iff.2 ((norm_circleParam hr'.1 t).le.trans hr'.2), hfy' t⟩
    obtain ⟨w, hw, hwe⟩ := hcov u hu
    have hwy : w = y' t := h.injOn_map (hNB hw) (hy'C t) (hwe.trans hue.symm)
    refine ⟨hwy ▸ hw, ?_, hat, hbt, ?_, mul_ne_zero hna hnb, ?_⟩
    · rw [hfy']
      simp [circlePoint, sheetPoint, Complex.exp_re, Complex.exp_im]
    · simpa [Function.comp_apply, hpr t ht] using hPt
    · simp only [Function.comp_apply, ← hexp, Complex.norm_exp, Complex.ofReal_exp,
        ← Complex.exp_add, Complex.re_add_im]

variable [NormedSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]
  {Wc : SimplicialComplex ℝ E} {x₀ : E} {Cc : SimplicialComplex ℝ (Fin k → ℝ)}

/-- Pairs pushed off a cut-open surface away from finitely many interior points have an index at
each of them. -/
theorem exists_hasIndexAt (ω : Wc.Orientation 4) (hW : Wc.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X Wc.space) (h : IsCutSurface X (regionAt X x₀) Cc f)
    {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)}
    (hS : ↑S ⊆ Cc.space \ (Cc.boundary 2).space)
    (hP : ∀ y ∈ Cc.space, y ∉ (Cc.boundary 2).space → y ∉ S →
      HasPairs Wc.space X f Cc.space P y)
    (hx : x ∈ S) :
    ∃ c, HasIndexAt ω X Cc.space (Cc.boundary 2).space f P S x c := by
  classical
  obtain ⟨hxC, hxB⟩ := hS hx
  obtain ⟨g, κ, O, N₁, hc₁, hxN₁, hg0, hκ⟩ := exists_isSheetChart ω hW hX h hxC
  obtain rfl := hκ.2 hxB
  -- the part of the surface free of the boundary and of the other singular points
  set B' := (Cc.boundary 2).space ∪ ↑(S.erase x)
  have hB' : IsClosed B' := ((h.manifold.1.subset fun _ hs => hs.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.union (S.erase x).finite_toSet.isClosed
  have hc := hc₁.mono hB'.isOpen_compl
  set N := N₁ ∩ B'ᶜ
  have hxN : x ∈ N := ⟨hxN₁, by simp [B', hxB]⟩
  have hp0 : sheetParam g f x = 0 := by
    rw [sheetParam, ← hg0, hc.patch.coord_apply (by simp)]
    apply Complex.ext <;> simp [planeCoord]
  obtain ⟨r₀, hr₀, hcov⟩ := hc.exists_preimage h hxN (hc.mem_nhds x hxN)
  have hfxO : g 0 ∈ O := hg0.symm ▸ (hc.mem x hxN).1.1
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.mem_nhds_iff.1
    (((hc.patch.isPositive.1.continuousOn 0 (by simp)).continuousAt
      (by rw [← closedBall_zero_one_eq]; exact closedBall_mem_nhds _ one_pos)).preimage_mem_nhds
        (hc.patch.isOpen.mem_nhds hfxO))
  set r := min (min r₀ r₁) 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrr₀ : r < r₀ := by linarith [min_le_left (min r₀ r₁) 1, min_le_left r₀ r₁]
  have hrr₁ : r < r₁ := by linarith [min_le_left (min r₀ r₁) 1, min_le_right r₀ r₁]
  have hcover : ∀ u ∈ closedBall (0 : ℂ) r, ∃ w ∈ N, f w = g (sheetPoint u) := fun u hu => by
    obtain ⟨w, hw, e⟩ := hcov u (by rw [hp0]; exact closedBall_subset_ball hrr₀ hu)
      (by simp [sideFun])
    exact ⟨w, hw.1, by rw [← (hc.param_spec hw.1).2.1, e]⟩
  have hchart : IsDiscChart Wc.space X Cc.space B' f g x r :=
    { continuousOn := hc.patch.isPositive.1.continuousOn
      injOn := hc.patch.isPositive.1.1
      image_subset := hc.patch.image_subset
      mem_nhds := fun q _ hn => mem_nhdsWithin.2 ⟨O, hc.patch.isOpen,
        hr₁O (mem_ball_zero_iff.2 (hn.trans_lt hrr₁)), hc.patch.inter_subset_image⟩
      mem_iff := fun q hq => by
        rw [hc.patch.mem_iff q hq, mem_sideModel_zero]
        exact ⟨fun ⟨h3, h2⟩ => Complex.ext h2 h3,
          fun e => ⟨congrArg Complex.im e, congrArg Complex.re e⟩⟩
      pos := hr0
      le_one := by linarith [min_le_right (min r₀ r₁) 1]
      center := hg0
      mem := ⟨hxC, hxN.2⟩
      compact := h.isCompact_space
      continuousOn_map := h.continuousOn
      injOn_map := h.interior.injOn.mono (sdiff_subset_sdiff_right subset_union_left)
      mapsTo := fun y hy => ⟨map_mem_of_mem_space h hy, hc.patch.subset (map_mem_of_mem_space h hy)⟩
      avoid := fun y hy u hu e => by
        obtain ⟨w, hw, hwe⟩ := hcover u hu
        have hwi : w ∈ Cc.space \ (Cc.boundary 2).space :=
          ⟨hc.subset hw, fun hb => hw.2 (.inl hb)⟩
        rcases hy with hy | hy
        · refine (h.boundary hy).2 ?_
          rw [e, ← hwe]
          exact regionAt_subset (h.interior.mapsTo hwi)
        · refine hw.2 (.inr ?_)
          rwa [h.interior.injOn hwi (hS (Finset.mem_of_mem_erase hy)) (hwe.trans e.symm)]
      cover := fun u hu => (hcover u hu).imp fun w hw => ⟨hc.subset hw.1, hw.2⟩ }
  have hP' : ∀ y ∈ Cc.space, y ∉ B' → y ≠ x → HasPairs Wc.space X f Cc.space P y :=
    fun y hy hyB hne => hP y hy (fun hb => hyB (.inl hb))
      fun hyS => hyB (.inr (Finset.mem_erase.2 ⟨hne, hyS⟩))
  obtain ⟨y, hy, hyC, hyx, hfy, hy01⟩ := hchart.exists_param
  obtain ⟨L, hL⟩ := hchart.exists_circle_lifts hP' hy hyC hyx hfy hy01
  obtain ⟨ε, hε, hlift⟩ := hL 1 one_pos
  obtain ⟨g', N', r', hN', hpos, hr', hfree, hdisc, hev⟩ :=
    hchart.hasIndexAt ω hc.patch.isPositive (S := S)
      (fun u hu z hz hzS e => by_contra fun hne =>
        hchart.avoid z (.inr (Finset.mem_erase.2 ⟨hne, hzS⟩)) u hu e)
      hP' hyC hfy (L := L) (eventually_of_mem (Ioc_mem_nhdsGT hε) fun s hs => by
        obtain ⟨a, b, ha, hb, -, hab, hlog⟩ := hlift s hs
        exact ⟨a, b, ha, hb, fun t => ⟨(hab t).1, (hab t).2.1, (hab t).2.2.2.2⟩, hlog⟩)
  exact ⟨_, g', N', r', hN', hpos, hr',
    fun z hz => ⟨fun hb => (hfree z hz).1 (.inl hb), (hfree z hz).2⟩, hdisc, hev⟩

end HandleCalculus.LineField

end
