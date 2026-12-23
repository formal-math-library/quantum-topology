/-
The loops of the picture in a layer along the boundary torus.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Push
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Torus
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints

/-!
# The loops in a layer along the boundary

The two loops of the picture keep off the marked disc. In a layer along the boundary the isotopy
of the picture draws the annuli from the loops at the top to the axes at the bottom; off them the
layer is an open box over the square, and the marked disc at the top is a disc in its top face.

## Main definitions

* `FloerTheory.BorderedUniqueness.layerPoint`: the layer in the coordinates of the plane, moved
  along the isotopy.

## Main results

* `FloerTheory.BorderedUniqueness.apply_shears_zero_notMem`: the loops miss the marked disc.
* `FloerTheory.BorderedUniqueness.exists_markedLift`: the marked disc in the open square.
* `FloerTheory.BorderedUniqueness.isPreconnected_markedComplement_sdiff`: the loops do not separate the
  rest of the boundary.
* `FloerTheory.BorderedUniqueness.exists_layerAnnuli`: the annuli.
-/

open scoped Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The time zero carries the lines of the grid to the loops. -/
theorem exists_shears_zero_mem_curveLine {x : ℝ × ℝ}
    (hx : (∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n) :
    ∃ κ : Fin 4, (κ = 0 ∨ κ = 1) ∧ shears 0 x ∈ curveLine κ := by
  rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine ⟨0, .inl rfl, mem_curveLine_zero.2 ⟨n, ?_⟩⟩
    have h0 : x.1 = 0 + (n : ℤ) := by simp [hn]
    simp only [shears_apply, h0, upright_add_int, upright_low (t := (0 : ℝ)) ⟨le_rfl, by norm_num⟩]
    simp
  · exact ⟨1, .inr rfl, n, by simpa [curveCoord] using hn⟩

/-- A point of the grid is a translate of a point of an axis. -/
theorem exists_isTranslate_axisPoint {x : ℝ × ℝ} (hx : (∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n) :
    ∃ s t, IsTranslate x (axisPoint s t) := by
  rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨0, x.2, n, 0, Prod.ext (by simp [axisPoint, hn]) (by simp [axisPoint])⟩
  · exact ⟨1, x.1, 0, n, Prod.ext (by simp [axisPoint]) (by simp [axisPoint, hn])⟩

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}
  (hφ : IsBorderedStructure bd φ)

include hφ

/-- The marked disc lies over the square of half side `1/4`. -/
theorem exists_torusCoord_of_mem_markedDisc {x : ℝ × ℝ}
    (hx : φ x ∈ torusParametrisation φ '' Surface.markedDisc torusCircle) :
    ∃ i j : ℤ, max |x.1 - i| |x.2 - j| ≤ 1 / 4 := by
  obtain ⟨_, ⟨r, t, hr, rfl⟩, he⟩ := hx
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  have hn := Gluing.norm_polar (θ := 2 * π * t) hr.1
  rw [torusCircle.polar_eq_planePoint hr1,
    torusParametrisation_planePoint hφ (hn.trans_le hr1.2)] at he
  obtain ⟨i, j, hij⟩ := (apply_eq_iff_isTranslate hφ _ _).1 he.symm
  refine ⟨i, j, ?_⟩
  rw [hij]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, max_abs_torusCoord, hn]
  linarith [hr.2]

/-- **The loops miss the marked disc.** -/
theorem apply_shears_zero_notMem {x : ℝ × ℝ} (hx : (∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n) :
    φ (shears 0 x) ∉ torusParametrisation φ '' Surface.markedDisc torusCircle := fun hm => by
  obtain ⟨κ, hκ, hc⟩ := exists_shears_zero_mem_curveLine hx
  obtain ⟨i, j, hij⟩ := exists_torusCoord_of_mem_markedDisc hφ hm
  linarith [loop_outside hκ hc i j]

omit hφ in
/-- Outside the marked disc is its complement. -/
theorem mem_markedComplement_of_notMem {z : torusCircle.Surface}
    (hz : z ∉ Surface.markedDisc torusCircle) : z ∈ Surface.markedComplement torusCircle := by
  rw [markedComplement_eq]
  rintro ⟨w, hw, rfl⟩
  have hw' := mem_ball_zero_iff.1 hw
  refine hz ⟨‖w‖, Complex.arg w / (2 * π), ⟨norm_nonneg _, hw'.le⟩, ?_⟩
  rw [torusCircle.polar_eq_planePoint ⟨norm_nonneg _, hw'.le.trans (by norm_num)⟩,
    mul_div_cancel₀ _ (by positivity), Complex.norm_mul_exp_arg_mul_I]

/-- The plane lifts to the surface of the torus circle. -/
theorem exists_planeLift [T2Space M] : ∃ Q : ℝ × ℝ → torusCircle.Surface,
    Continuous Q ∧ (∀ x, torusParametrisation φ (Q x) = φ x) ∧ Surjective Q := by
  have hψ := isEmbedding_torusParametrisation hφ
  have hr : ∀ x, φ x ∈ range (torusParametrisation φ) := fun x =>
    (range_torusParametrisation hφ).symm ▸ hφ.range_eq.le (mem_range_self x)
  choose Q hQ using hr
  have hQc : Continuous Q := hψ.continuous_iff.2 (hφ.continuous.congr fun x => (hQ x).symm)
  refine ⟨Q, hQc, hQ, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hφ.range_eq.ge ((range_torusParametrisation hφ).le (mem_range_self z))
  exact ⟨x, hψ.injective ((hQ x).trans hx)⟩

/-- **The marked disc in the open square**, in the coordinates that straighten the loops. -/
theorem exists_markedLift [T2Space M] {μ : E2 → torusCircle.Surface}
    (hμ : Gluing.IsMarkedDisc torusCircle μ) :
    ∃ m : E2 → ℝ × ℝ, ContinuousOn m (closedBall 0 1) ∧ InjOn m (closedBall 0 1) ∧
      MapsTo m (closedBall 0 1) (Ioo 0 1 ×ˢ Ioo 0 1) ∧
      ∀ z ∈ closedBall (0 : E2) 1, φ (shears 0 (m z)) = torusParametrisation φ (μ z) := by
  classical
  -- the disc of the polygon over the marked disc
  let p : closedBall (0 : ℂ) (1 / 2) → torusCircle.Surface := fun w => torusCircle.planePoint w
  have hp : IsEmbedding p := by
    have : CompactSpace (closedBall (0 : ℂ) (1 / 2)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact ((torusCircle.continuousOn_planePoint.comp_continuous continuous_subtype_val fun w =>
      closedBall_subset_closedBall (by norm_num) w.2).isClosedEmbedding fun v w he => Subtype.ext
        (torusCircle.eq_of_planePoint_eq ((mem_closedBall_zero_iff.1 v.2).trans_lt (by norm_num))
          ((mem_closedBall_zero_iff.1 w.2).trans (by norm_num)) he)).isEmbedding
  have hex : ∀ z : closedBall (0 : E2) 1, ∃ w, p w = μ z := fun z => by
    obtain ⟨r, t, hr, he⟩ := hμ.image_eq.le (mem_image_of_mem μ z.2)
    refine ⟨⟨_, mem_closedBall_zero_iff.2
      ((Gluing.norm_polar (θ := 2 * π * t) hr.1).trans_le hr.2)⟩,
      ?_⟩
    rw [he, torusCircle.polar_eq_planePoint ⟨hr.1, hr.2.trans (by norm_num)⟩]
  choose w hw using hex
  have hwc : Continuous w := hp.continuous_iff.2
    (hμ.isSeamDisc.continuousOn_map.domRestrict.congr fun z => (hw z).symm)
  have hwφ : ∀ z, φ (torusCoord (w z)) = torusParametrisation φ (μ z) := fun z => by
    rw [← hw z]
    exact (torusParametrisation_planePoint hφ
      ((mem_closedBall_zero_iff.1 (w z).2).trans (by norm_num))).symm
  let v : closedBall (0 : E2) 1 → ℝ × ℝ := fun z => (shears 0).symm (torusCoord (w z))
  have hvc : Continuous v := (shears 0).symm.continuous.comp
    (continuous_torusCoord.comp (continuous_subtype_val.comp hwc))
  have hgrid : ∀ z, ¬((∃ n : ℤ, (v z).1 = n) ∨ ∃ n : ℤ, (v z).2 = n) := fun z hg => by
    refine apply_shears_zero_notMem hφ hg ⟨μ z, hμ.image_eq ▸ mem_image_of_mem μ z.2, ?_⟩
    rw [Homeomorph.apply_symm_apply, hwφ]
  have : PreconnectedSpace (closedBall (0 : E2) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hfloor : ∀ {f : closedBall (0 : E2) 1 → ℝ}, Continuous f → (∀ z n, f z ≠ (n : ℤ)) →
      ∀ a b, f a - ⌊f b⌋ ∈ Ioo (0 : ℝ) 1 := fun {f} hf hn a b => by
    have hc := (isPreconnected_range hf).ordConnected
    have key : ∀ {x y}, ⌊f x⌋ < ⌊f y⌋ → False := fun {x y} hxy => by
      have h1 : f x < (⌊f y⌋ : ℝ) := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast hxy)
      obtain ⟨z, hz⟩ := hc.out (mem_range_self x) (mem_range_self y)
        ⟨h1.le, Int.floor_le _⟩
      exact hn z _ hz
    rw [← (le_antisymm (not_lt.1 key) (not_lt.1 key) : ⌊f a⌋ = ⌊f b⌋)]
    exact ⟨by
      rcases (Int.floor_le (f a)).eq_or_lt with h | h
      · exact absurd h.symm (hn a _)
      · linarith, by linarith [Int.lt_floor_add_one (f a)]⟩
  let o : closedBall (0 : E2) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let m₀ : closedBall (0 : E2) 1 → ℝ × ℝ := fun z =>
    v z + (((-⌊(v o).1⌋ : ℤ) : ℝ), ((-⌊(v o).2⌋ : ℤ) : ℝ))
  let m : E2 → ℝ × ℝ := fun z => if hz : z ∈ closedBall (0 : E2) 1 then m₀ ⟨z, hz⟩ else 0
  have hm : ∀ z (hz : z ∈ closedBall (0 : E2) 1), m z = m₀ ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hmφ : ∀ z ∈ closedBall (0 : E2) 1, φ (shears 0 (m z)) = torusParametrisation φ (μ z) := by
    intro z hz
    rw [hm z hz, ← hwφ ⟨z, hz⟩]
    refine (apply_eq_iff_isTranslate hφ _ _).2 ⟨-⌊(v o).1⌋, -⌊(v o).2⌋, ?_⟩
    simp only [m₀, shears_add_int, v, Homeomorph.apply_symm_apply]
  refine ⟨m, ?_, fun a ha b hb e => ?_, fun z hz => ?_, hmφ⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hvc.add continuous_const).congr fun z => (hm z z.2).symm
  · refine (hμ.isSeamDisc.eq_or_of_apply_eq ha hb
      ((isEmbedding_torusParametrisation hφ).injective ?_)).resolve_right fun ⟨s, _⟩ => s.elim
    rw [← hmφ a ha, ← hmφ b hb, e]
  · rw [hm z hz]
    have h1 := hfloor hvc.fst (fun z n e => hgrid z (.inl ⟨n, e⟩)) ⟨z, hz⟩ o
    have h2 := hfloor hvc.snd (fun z n e => hgrid z (.inr ⟨n, e⟩)) ⟨z, hz⟩ o
    simp only [m₀, mem_prod, Prod.fst_add, Prod.snd_add, Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨h1, h2⟩

/-- The loops are the image of the grid. -/
theorem apply_shears_zero_mem_iff (x : ℝ × ℝ) :
    φ (shears 0 x) ∈ ⋃ s, range (fun t => φ (shears 0 (axisPoint s t))) ↔
      (∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n := by
  have heq := apply_eq_iff_isTranslate hφ
  constructor
  · intro hx
    obtain ⟨s, t, hst⟩ := mem_iUnion.1 hx
    obtain ⟨i, j, hij⟩ := (heq _ _).1 hst.symm
    rw [← shears_add_int, (shears 0).injective.eq_iff] at hij
    rw [hij]
    fin_cases s
    exacts [.inl ⟨i, by simp [axisPoint]⟩, .inr ⟨j, by simp [axisPoint]⟩]
  · intro hx
    obtain ⟨s, t, i, j, hij⟩ := exists_isTranslate_axisPoint hx
    exact mem_iUnion.2 ⟨s, t, ((heq _ _).2 ⟨i, j, by rw [hij, shears_add_int]⟩).symm⟩

/-- **The loops do not separate the boundary outside the marked disc.** -/
theorem isPreconnected_markedComplement_sdiff [T2Space M] :
    IsPreconnected (Surface.markedComplement torusCircle \
      torusParametrisation φ ⁻¹' ⋃ s, range fun t => φ (shears 0 (axisPoint s t))) := by
  have heq := apply_eq_iff_isTranslate hφ
  have hψ := isEmbedding_torusParametrisation hφ
  have hgrid := apply_shears_zero_mem_iff hφ
  set L : Set M := ⋃ s, range fun t => φ (shears 0 (axisPoint s t)) with hL
  have hmem : ∀ x, φ x ∈ bd := fun x => hφ.range_eq.le (mem_range_self x)
  let q : ℝ × ℝ → bd := fun x => ⟨φ (shears 0 x), hmem _⟩
  have hq : Continuous q := (hφ.continuous.comp (shears 0).continuous).subtype_mk _
  have hqs : Surjective q := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hφ.range_eq.ge hy
    exact ⟨(shears 0).symm x, Subtype.ext (by simp [q])⟩
  -- off the loops the boundary is an open square
  let O : Set bd := {y | (y : M) ∉ L}
  have hΓ : IsOpen {x : ℝ × ℝ | ¬((∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n)} := by
    have hZ : IsClosed {r : ℝ | ∃ n : ℤ, r = n} := by
      convert Int.isClosedEmbedding_coe_real.isClosed_range using 1
      ext r
      simp [eq_comm]
    exact ((hZ.preimage continuous_fst).union (hZ.preimage continuous_snd)).isOpen_compl
  have hO : IsOpen O := by
    convert isOpen_preimage_image hφ ((shears 0).isOpenMap _ hΓ) using 1
    ext y
    obtain ⟨x, rfl⟩ := hqs y
    refine ⟨fun h => ⟨_, ⟨x, fun hx => h ((hgrid x).2 hx), rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨x', hx', rfl⟩, he⟩ hx
    exact hx' ((hgrid x').1 (he ▸ hx))
  have hOc : IsPreconnected O := by
    convert (isPreconnected_Ioo.prod isPreconnected_Ioo).image q (hq.continuousOn
      (s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) using 1
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hqs y
      have hx : ¬_ := (hgrid x).not.1 hy
      have hf : ∀ {r : ℝ}, (¬∃ n : ℤ, r = n) → Int.fract r ∈ Ioo (0 : ℝ) 1 := fun {r} hr =>
        ⟨(Int.fract_nonneg r).lt_of_ne fun h => hr ⟨⌊r⌋, by linarith [Int.floor_add_fract r]⟩,
          Int.fract_lt_one r⟩
      refine ⟨(Int.fract x.1, Int.fract x.2), ⟨hf fun h => hx (.inl h), hf fun h => hx (.inr h)⟩,
        Subtype.ext ((heq _ _).2 ⟨-⌊x.1⌋, -⌊x.2⌋, ?_⟩)⟩
      rw [← shears_add_int]
      exact congrArg _ (Prod.ext (by simp [Int.fract, sub_eq_add_neg])
        (by simp [Int.fract, sub_eq_add_neg]))
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩ hx
      have key : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → ¬∃ n : ℤ, c = n := by
        rintro _ hc ⟨n, rfl⟩
        have h1 : (0 : ℤ) < n := by exact_mod_cast hc.1
        have h2 : n < (1 : ℤ) := by exact_mod_cast hc.2
        omega
      exact ((hgrid x).1 hx).elim (key h1) (key h2)
  -- the marked disc is a disc in the square
  have hn : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖(13 / 25 : ℝ) • z‖ ≤ 13 / 25 := fun {z} hz => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hp : ∀ {z : ℂ}, ‖z‖ ≤ 1 → φ (torusCoord ((13 / 25 : ℝ) • z)) =
      torusParametrisation φ (torusCircle.planePoint ((13 / 25 : ℝ) • z)) := fun {z} hz =>
    (torusParametrisation_planePoint hφ ((hn hz).trans (by norm_num))).symm
  obtain ⟨c, hc, hcs⟩ := exists_torusChart hφ (f := fun z : ℂ => torusCoord ((13 / 25 : ℝ) • z))
    (continuous_torusCoord.comp (continuous_const_smul _)).continuousOn fun z hz w hw h => by
      have hz' := (mem_ball_zero_iff.1 hz).le
      have hw' := (mem_ball_zero_iff.1 hw).le
      have h' := (heq _ _).2 h
      rw [hp hz', hp hw'] at h'
      exact smul_right_injective _ (by norm_num : (13 / 25 : ℝ) ≠ 0) (torusCircle.eq_of_planePoint_eq
        ((hn hz').trans_lt (by norm_num)) ((hn hw').trans (by norm_num)) (hψ.injective h'))
  have hcO : c.source ⊆ O := fun y hy hyL => by
    have hy' : c y ∈ ball (0 : ℂ) 1 := hc ▸ c.map_source hy
    rw [← c.left_inv hy, hcs _ hy'] at hyL
    obtain ⟨s, t, hst⟩ := mem_iUnion.1 hyL
    obtain ⟨i, j, hij⟩ := (heq _ _).1 hst
    obtain ⟨κ, hκ, hl⟩ := exists_shears_zero_mem_curveLine
      ((hgrid (axisPoint s t)).1 (mem_iUnion.2 ⟨s, t, rfl⟩))
    have := loop_outside hκ hl i j
    rw [hij, Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_sub_cancel_right,
      max_abs_torusCoord, norm_smul, Real.norm_of_nonneg (by norm_num)] at this
    linarith [mem_ball_zero_iff.1 hy']
  have h1 := FloerAnalysis.Stab.isPreconnected_sdiff_disc c hc (r := 25 / 26) (by norm_num)
    (by norm_num) hO hOc hcO
  have h2 : IsPreconnected (O \ c.symm '' ball 0 (25 / 26)) := by
    refine h1.subset_closure (sdiff_subset_sdiff_right (image_mono ball_subset_closedBall))
      fun x hx => ?_
    by_cases hxK : x ∈ c.symm '' closedBall 0 (25 / 26)
    swap
    · exact subset_closure ⟨hx.1, hxK⟩
    obtain ⟨z, hz, rfl⟩ := hxK
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
    have hzc : z ∈ closure (ball (0 : ℂ) 1 ∩ (closedBall 0 (25 / 26))ᶜ) := by
      refine isOpen_ball.inter_closure ⟨hz1, ?_⟩
      rw [closure_compl, interior_closedBall _ (by norm_num)]
      exact fun h => hx.2 ⟨z, h, rfl⟩
    have hct : ∀ {v : ℂ}, v ∈ ball (0 : ℂ) 1 → v ∈ c.target := fun h => hc ▸ h
    refine closure_mono ?_
      ((c.continuousAt_symm (hct hz1)).continuousWithinAt.mem_closure_image hzc)
    rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩
    refine ⟨hcO (c.map_target (hct hw)), ?_⟩
    rintro ⟨v, hv, hvw⟩
    exact hwK (c.symm.injOn (hct (closedBall_subset_ball (by norm_num) hv)) (hct hw) hvw ▸ hv)
  rw [← hψ.isInducing.isPreconnected_image]
  convert h2.image Subtype.val continuous_subtype_val.continuousOn using 1
  rw [markedComplement_eq]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzL⟩, rfl⟩
    have hb : torusParametrisation φ z ∈ bd := range_torusParametrisation hφ ▸ mem_range_self z
    refine ⟨⟨_, hb⟩, ⟨hzL, ?_⟩, rfl⟩
    rintro ⟨w, hw, he⟩
    have hw1 := ball_subset_ball (by norm_num : (25 / 26 : ℝ) ≤ 1) hw
    have h := congrArg Subtype.val he
    rw [hcs w hw1, hp (mem_ball_zero_iff.1 hw1).le] at h
    refine hz ⟨_, ?_, hψ.injective h⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.1 hw]
  · rintro ⟨⟨_, hy⟩, ⟨hyL, hyK⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (range_torusParametrisation hφ).ge hy
    refine ⟨z, ⟨?_, hyL⟩, rfl⟩
    rintro ⟨w, hw, rfl⟩
    have hw' : (25 / 13 : ℝ) • w ∈ ball (0 : ℂ) (25 / 26) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hw]
    have hw1 := ball_subset_ball (by norm_num : (25 / 26 : ℝ) ≤ 1) hw'
    refine hyK ⟨_, hw', Subtype.ext ?_⟩
    rw [hcs _ hw1, hp (mem_ball_zero_iff.1 hw1).le, smul_smul]
    norm_num

omit hφ

/-- The layer in the coordinates of the plane: at the height `t` the point over the image of `x` by
the isotopy at the time `1 - t`. -/
def layerPoint (Κ : torusCircle.Surface × ℝ → M) (Q : ℝ × ℝ → torusCircle.Surface)
    (p : (ℝ × ℝ) × ℝ) : M :=
  Κ (Q (shears (1 - p.2) p.1), p.2)

variable {Κ : torusCircle.Surface × ℝ → M} {push : M → M} {Q : ℝ × ℝ → torusCircle.Surface}
  (hp : IsPush (torusParametrisation φ) Κ push) (hQ : ∀ x, torusParametrisation φ (Q x) = φ x)

include hp

/-- It is continuous. -/
theorem continuousOn_layerPoint (hQc : Continuous Q) :
    ContinuousOn (layerPoint Κ Q) (univ ×ˢ Icc (0 : ℝ) 1) :=
  hp.continuousOn_layer.comp ((hQc.comp (continuous_shears.comp
      ((continuous_const.sub continuous_snd).prodMk continuous_fst))).prodMk
    continuous_snd).continuousOn fun _ hq => ⟨mem_univ _, hq.2⟩

include hQ

/-- At the top are the loops. -/
theorem layerPoint_one (x : ℝ × ℝ) : layerPoint Κ Q (x, 1) = push (φ (shears 0 x)) := by
  rw [layerPoint, sub_self, ← hp.apply_boundary, hQ]

/-- At the bottom is the parametrisation. -/
theorem layerPoint_zero (x : ℝ × ℝ) : layerPoint Κ Q (x, 0) = φ x := by
  rw [layerPoint, sub_zero, shears_one, hp.apply_zero, hQ]

/-- It meets the pushed space only at the top. -/
theorem apply_eq_layerPoint_iff {y : M} {x : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    push y = layerPoint Κ Q (x, t) ↔ t = 1 ∧ y = φ (shears 0 x) := by
  rw [layerPoint, hp.apply_eq_layer_iff ht]
  refine and_congr_right fun h => ?_
  simp only [h, sub_self, hQ]

/-- It meets the boundary only at the bottom. -/
theorem layerPoint_mem_iff (hφ : IsBorderedStructure bd φ) {x : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : layerPoint Κ Q (x, t) ∈ bd ↔ t = 0 := by
  refine ⟨fun hm => ?_, fun h => h ▸ ?_⟩
  · obtain ⟨z, hz⟩ := (range_torusParametrisation hφ).ge hm
    rw [← hp.apply_zero z] at hz
    exact (congrArg Prod.snd (hp.injOn_layer
      (show (z, (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ z, le_rfl, zero_le_one⟩)
      (show (Q (shears (1 - t) x), t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, ht⟩) hz)).symm
  · rw [layerPoint_zero hp hQ]
    exact hφ.range_eq.le (mem_range_self x)

/-- It takes each point once up to the translations of the lattice. -/
theorem layerPoint_eq_iff [T2Space M] (hφ : IsBorderedStructure bd φ) {x x' : ℝ × ℝ} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    layerPoint Κ Q (x, t) = layerPoint Κ Q (x', t') ↔ t = t' ∧ IsTranslate x x' := by
  constructor
  · intro he
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (hp.injOn_layer
      (show (Q (shears (1 - t) x), t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, ht⟩)
      (show (Q (shears (1 - t') x'), t') ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, ht'⟩) he)
    obtain ⟨i, j, hij⟩ := (apply_eq_iff_isTranslate hφ _ _).1
      ((hQ _).symm.trans ((congrArg (torusParametrisation φ) h1).trans (hQ _)))
    rw [← shears_add_int] at hij
    exact ⟨rfl, i, j, (shears (1 - t)).injective hij⟩
  · rintro ⟨rfl, i, j, rfl⟩
    rw [layerPoint, layerPoint]
    congr 2
    refine (isEmbedding_torusParametrisation hφ).injective ?_
    rw [hQ, hQ]
    exact (apply_eq_iff_isTranslate hφ _ _).2 ⟨i, j, shears_add_int _ x' i j⟩

/-- **The annuli**: the layer over the axes. -/
theorem exists_layerAnnuli [T2Space M] (hφ : IsBorderedStructure bd φ) (hQc : Continuous Q) :
    ∃ G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M, (∀ s, IsEmbedding (G s)) ∧
      (∀ s (t : ℝ) (r : Icc (0 : ℝ) 1),
        G s (Circle.exp (2 * π * t), r) = layerPoint Κ Q (axisPoint s t, 1 - r)) ∧
      ∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2 := by
  have hI : ∀ r : Icc (0 : ℝ) 1, (1 - r : ℝ) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
  let τ : Circle → ℝ := fun u => Complex.arg u / (2 * π)
  have hτ : ∀ u, Circle.exp (2 * π * τ u) = u := fun u => by
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hexp : ∀ {a b : ℝ}, Circle.exp (2 * π * a) = Circle.exp (2 * π * b) ↔
      ∃ n : ℤ, a = b + n := fun {a b} => by
    rw [Circle.exp_eq_exp]
    exact exists_congr fun n => ⟨fun h => mul_left_cancel₀ (by positivity : (2 * π) ≠ 0)
      (h.trans (by ring)), fun h => by rw [h]; ring⟩
  have haxis : ∀ s {a b : ℝ} {n : ℤ}, a = b + n → IsTranslate (axisPoint s a) (axisPoint s b) := by
    rintro s a b n rfl
    fin_cases s
    · exact ⟨0, n, by simp [axisPoint]⟩
    · exact ⟨n, 0, by simp [axisPoint]⟩
  let G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M := fun s p =>
    layerPoint Κ Q (axisPoint s (τ p.1), 1 - p.2)
  have hG : ∀ s (t : ℝ) (r : Icc (0 : ℝ) 1),
      G s (Circle.exp (2 * π * t), r) = layerPoint Κ Q (axisPoint s t, 1 - r) := fun s t r => by
    obtain ⟨n, hn⟩ := hexp.1 (hτ (Circle.exp (2 * π * t)))
    exact (layerPoint_eq_iff hp hQ hφ (hI r) (hI r)).2 ⟨rfl, haxis s hn⟩
  have hGc : ∀ s, Continuous (G s) := fun s => by
    have hq : IsOpenQuotientMap (Prod.map (fun t : ℝ => Circle.exp (2 * π * t))
        (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) :=
      IsOpenQuotientMap.prodMap ⟨fun u => ⟨τ u, hτ u⟩, Circle.exp.continuous.comp (by fun_prop),
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
          (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap⟩ .id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have he : G s ∘ Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id =
        fun p : ℝ × Icc (0 : ℝ) 1 => layerPoint Κ Q (axisPoint s p.1, 1 - p.2) :=
      funext fun p => hG s p.1 p.2
    rw [he]
    refine (continuousOn_layerPoint hp hQc).comp_continuous
      (.prodMk ?_ (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
      fun p => ⟨mem_univ _, hI p.2⟩
    unfold axisPoint
    split_ifs <;> fun_prop
  refine ⟨G, fun s => ((hGc s).isClosedEmbedding ?_).isEmbedding, hG, fun x y => ?_⟩
  · intro p q he
    obtain ⟨h1, i, j, hij⟩ := (layerPoint_eq_iff hp hQ hφ (hI p.2) (hI q.2)).1 he
    refine Prod.ext ?_ (Subtype.ext (by linarith))
    rw [← hτ p.1, ← hτ q.1, hexp]
    fin_cases s
    · exact ⟨j, by simpa [axisPoint] using congrArg Prod.snd hij⟩
    · exact ⟨i, by simpa [axisPoint] using congrArg Prod.fst hij⟩
  · have h1 : (1 : Circle) = Circle.exp (2 * π * 0) := by simp
    change layerPoint Κ Q _ = layerPoint Κ Q _ ↔ _
    rw [layerPoint_eq_iff hp hQ hφ (hI x.2) (hI y.2), sub_right_inj, ← Subtype.ext_iff]
    constructor
    · rintro ⟨hr, i, j, hij⟩
      have e1 := congrArg Prod.fst hij
      have e2 := congrArg Prod.snd hij
      simp [axisPoint] at e1 e2
      refine ⟨?_, ?_, hr⟩
      · rw [← hτ x.1, h1, hexp]
        exact ⟨j, by simpa using e2⟩
      · rw [← hτ y.1, h1, hexp]
        exact ⟨-i, by push_cast; linarith⟩
    · rintro ⟨hx, hy, hr⟩
      rw [← hτ x.1, h1, hexp] at hx
      rw [← hτ y.1, h1, hexp] at hy
      obtain ⟨n, hn⟩ := hx
      obtain ⟨n', hn'⟩ := hy
      exact ⟨hr, -n', n, Prod.ext (by simp [axisPoint, hn']) (by simp [axisPoint, hn])⟩

end FloerTheory.BorderedUniqueness

end
