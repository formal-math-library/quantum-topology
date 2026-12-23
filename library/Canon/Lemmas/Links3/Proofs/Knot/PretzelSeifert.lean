import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Basic
import Canon.Lemmas.FurtherTheory.CrosscapFilling
import Canon.Lemmas.Knot.PretzelCover.Cover
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry
import Canon.Surface.LegoGraph.Witnesses.FusionCharts

/-!
# The double branched cover of a pretzel knot as a Seifert manifold

`Knot.PretzelCover.space` is the product of the 2-sphere and the circle with three fibres refilled.
For parameters `p₀`, `p₁`, `p₂` other than zero it is the Seifert manifold
`M(0, 0; 1/p₀, 1/p₁, 1/p₂)`.  A parameter zero would give the slope `1/0`, which is no rational
number.  Orientations are not compared: the slopes `-1/p₀`, `-1/p₁`, `-1/p₂` give the same space.

The sphere without three discs is the annulus with one hole: a homeomorphism of the plane stretches
the annulus with one hole so that its circles become those of the discs in
`CassonGordon.exists_isPantsSphere`.

## Main results

* `Published3.Links.PretzelSeifert.isSeifertManifold_space`
* `Published3.Links.PretzelSeifert.isSeifertManifold_iff`
-/

open CassonGordon Knot Knot.PretzelCover Manifold3 Metric Set Topology
open FurtherProofs.GraphManifold (mem_pants boundaryCircle_zero boundaryCircle_one
  boundaryCircle_two)
open Surface.FusionWitness

noncomputable section

namespace Published3.Links.PretzelSeifert

/-! ### The pair of pants in the plane -/

/-- A radial stretching moves the circle of radius `r₀` to that of radius `r₁` and fixes the plane
outside the disc of radius `s`. -/
private theorem stretch_cases {a : ℂ} {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hs : r₀ < s)
    (hs' : r₁ < s) (z : ℂ) : (r₁ ≤ ‖stretch a r₀ r₁ s z - a‖ ↔ r₀ ≤ ‖z - a‖) ∧
      (stretch a r₀ r₁ s z = z ∨ ‖stretch a r₀ r₁ s z - a‖ < s ∧ ‖z - a‖ < s) := by
  have key : ∀ {r₀ r₁ : ℝ} (_ : 0 < r₀) (_ : 0 < r₁) (_ : r₀ < s) (z : ℂ), ‖z - a‖ < r₀ →
      ‖stretch a r₀ r₁ s z - a‖ < r₁ := fun {r₀ r₁} h0 h1 hs z h => by
    rw [stretch_of_le h0 hs h.le, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ h0]
    exact mul_lt_mul_of_pos_left h h1
  have hinv := stretch_stretch (a := a) h0 h1 hs hs' z
  refine ⟨not_lt.symm.trans ((not_congr ⟨fun h => hinv ▸ key h1 h0 hs' _ h, key h0 h1 hs z⟩).trans
    not_lt), ?_⟩
  by_cases h : s ≤ ‖z - a‖
  · exact Or.inl (stretch_of_ge hs h)
  by_cases h' : s ≤ ‖stretch a r₀ r₁ s z - a‖
  · rw [stretch_of_ge hs' h'] at hinv
    exact Or.inl hinv
  · exact Or.inr ⟨not_le.1 h', not_le.1 h⟩

/-- The pair of pants, moved by a homeomorphism of the plane. -/
private theorem exists_planeHomeo : ∃ h : ℂ ≃ₜ ℂ,
    (∀ z, z ∈ holedAnnulus 1 ↔ 1 / 8 ≤ ‖h z‖ ∧ ‖h z‖ ≤ 8 ∧ 1 / 8 ≤ ‖h z - 1‖) ∧
      ∀ u : Circle, h (2 * u) = 8 * u ∧ h (1 / 4 * u) = 1 / 8 * u ∧
        h (3 / 4 + 1 / 4 * u) = 1 + 1 / 8 * u := by
  have e1 : (0 : ℝ) < 1 / 3 := by norm_num
  have e2 : (0 : ℝ) < 1 / 8 := by norm_num
  have e3 : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  have e4 : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have e5 : (0 : ℝ) < 9 / 2 := by norm_num
  have e6 : (0 : ℝ) < 3 / 2 := by norm_num
  have e7 : (9 / 2 : ℝ) < 8 := by norm_num
  have e8 : (3 / 2 : ℝ) < 8 := by norm_num
  refine ⟨(Homeomorph.mulLeft₀ 4 (by norm_num)).trans ((stretchHomeo 0 e5 e6 e7 e8).trans
    ((stretchHomeo 0 e1 e2 e3 e4).trans (stretchHomeo 1 e1 e2 e3 e4))), fun z => ?_, fun u => ?_⟩
  · have tri : ∀ x : ℂ, 1 ≤ ‖x‖ + ‖x - 1‖ ∧ ‖x‖ ≤ ‖x - 1‖ + 1 := fun x => by
      have h1 := norm_sub_le x (x - 1)
      have h2 := norm_add_le (x - 1) 1
      rw [sub_sub_cancel, norm_one] at h1
      rw [sub_add_cancel, norm_one] at h2
      exact ⟨h1, h2⟩
    set x := stretch 0 (9 / 2) (3 / 2) 8 (4 * z) with hx
    set y := stretch 0 (1 / 3) (1 / 8) (1 / 2) x with hy
    set w := stretch 1 (1 / 3) (1 / 8) (1 / 2) y with hw
    show _ ↔ 1 / 8 ≤ ‖w‖ ∧ ‖w‖ ≤ 8 ∧ 1 / 8 ≤ ‖w - 1‖
    have h1 : z ∈ holedAnnulus 1 ↔ 1 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 8 ∧ 1 / 3 ≤ ‖x - 1‖ := by
      have h4 : ‖4 * z‖ = 4 * ‖z‖ := by simp
      obtain ⟨h, h'⟩ := stretch_cases (a := 0) e5 e6 e7 e8 (4 * z)
      rw [← hx, sub_zero, sub_zero, h4] at h h'
      rw [mem_pants]
      rcases le_total ‖4 * z‖ (9 / 2) with hz | hz
      · have hxz : x = 4 / 3 * z := by
          rw [hx, stretch_of_le e5 e7 (by rwa [sub_zero])]
          push_cast
          ring
        have h5 : ‖x‖ = 4 / 3 * ‖z‖ := by simp [hxz]
        have h6 : ‖x - 1‖ = 4 / 3 * ‖z - 3 / 4‖ := by
          rw [hxz, show 4 / 3 * z - 1 = 4 / 3 * (z - 3 / 4) by ring]
          simp
        rw [h4] at hz
        rw [h5, h6]
        exact ⟨fun g => ⟨by linarith [g.1], by linarith, by linarith [g.2.2]⟩,
          fun g => ⟨by linarith [g.1], by linarith, by linarith [g.2.2]⟩⟩
      · rw [h4] at hz
        have h5 := h.2 hz
        have h6 := norm_sub_norm_le z (3 / 4)
        norm_num at h6
        refine ⟨fun g => ⟨by linarith, ?_, by linarith [(tri x).2]⟩,
          fun g => ⟨by linarith, ?_, by linarith⟩⟩
        · obtain h' | h' := h'
          · rw [h', h4]
            linarith [g.2.1]
          · exact h'.1.le
        · obtain h' | h' := h'
          · have := g.2.1
            rw [h', h4] at this
            linarith
          · linarith [h'.2]
    have h2 : 1 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 8 ∧ 1 / 3 ≤ ‖x - 1‖ ↔
        1 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 8 ∧ 1 / 3 ≤ ‖y - 1‖ := by
      obtain ⟨h, h'⟩ := stretch_cases (a := 0) e1 e2 e3 e4 x
      rw [← hy, sub_zero, sub_zero] at h
      rw [h]
      refine and_congr_right fun _ => ?_
      rw [← hy, sub_zero, sub_zero] at h'
      obtain h' | ⟨h1, h2⟩ := h'
      · rw [h']
      · exact iff_of_true ⟨by linarith, by linarith [(tri x).1]⟩
          ⟨by linarith, by linarith [(tri y).1]⟩
    rw [h1, h2]
    obtain ⟨h, h'⟩ := stretch_cases (a := 1) e1 e2 e3 e4 y
    rw [← hw] at h h'
    rw [h, ← and_assoc, ← and_assoc]
    refine and_congr_left fun _ => ?_
    obtain h' | ⟨h1, h2⟩ := h'
    · rw [h']
    · exact iff_of_true ⟨by linarith [(tri y).1], by linarith [(tri y).2]⟩
        ⟨by linarith [(tri w).1], by linarith [(tri w).2]⟩
  · have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    have h1 := norm_sub_norm_le (8 * (u : ℂ)) 1
    have h2 := norm_sub_norm_le 1 (1 / 8 * (u : ℂ))
    have h3 := norm_sub_norm_le 1 (-(1 / 3 * (u : ℂ)))
    rw [norm_sub_rev] at h2
    rw [sub_neg_eq_add] at h3
    norm_num [hu] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · show stretch 1 _ _ _ (stretch 0 _ _ _ (stretch 0 _ _ _ (4 * (2 * u)))) = _
      rw [show 4 * (2 * (u : ℂ)) = 8 * u by ring, stretch_of_ge e7 (by simp [hu]),
        stretch_of_ge (a := 0) e3 (by norm_num [hu]), stretch_of_ge e3 (by linarith)]
    · show stretch 1 _ _ _ (stretch 0 _ _ _ (stretch 0 _ _ _ (4 * (1 / 4 * u)))) = _
      have s1 : stretch 0 (9 / 2) (3 / 2) 8 (4 * (1 / 4 * (u : ℂ))) = 1 / 3 * u := by
        rw [stretch_of_le e5 e7 (by norm_num [hu])]
        push_cast
        ring
      have s2 : stretch 0 (1 / 3) (1 / 8) (1 / 2) (1 / 3 * (u : ℂ)) = 1 / 8 * u := by
        rw [stretch_of_le e1 e3 (by norm_num [hu])]
        push_cast
        ring
      rw [s1, s2, stretch_of_ge e3 (by linarith)]
    · show stretch 1 _ _ _ (stretch 0 _ _ _ (stretch 0 _ _ _ (4 * (3 / 4 + 1 / 4 * u)))) = _
      have s1 : stretch 0 (9 / 2) (3 / 2) 8 (4 * (3 / 4 + 1 / 4 * (u : ℂ))) = 1 + 1 / 3 * u := by
        rw [stretch_of_le e5 e7]
        · push_cast
          ring
        · have := norm_add_le (3 : ℂ) u
          rw [hu] at this
          norm_num at this
          rw [show 4 * (3 / 4 + 1 / 4 * (u : ℂ)) - 0 = 3 + u by ring]
          linarith
      rw [s1, stretch_of_ge (a := 0) e3 (by rw [sub_zero]; linarith), stretch_of_le e1 e3]
      · push_cast
        ring
      · norm_num [hu]

/-! ### The pair of pants in the sphere -/

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)

include hσ hσ1 in
/-- The sphere without the three discs is a pair of pants, with the coordinates of the discs on its
boundary circles. -/
private theorem exists_spherePants : ∃ B : holedAnnulus 1 → sphereTwo, Continuous B ∧
    Function.Injective B ∧ range B = {q : sphereTwo | ∀ i, 1 / 2 ≤ discRadius σ i q} ∧
      ∀ i (u : Circle), (B (boundaryCircle 1 i u) : ℂ × ℝ) = disc σ i ((u⁻¹ : Circle) / 2) := by
  obtain ⟨k, hk⟩ := exists_isPantsSphere hσ hσ1
  obtain ⟨h, hh, hu⟩ := exists_planeHomeo
  obtain ⟨π, hπ⟩ := FurtherProofs.GraphManifold.exists_pants_perm (Equiv.addRight 1)
  have hmem : ∀ z : holedAnnulus 1, h z ≠ 0 ∧ h z ≠ 1 := fun z => by
    obtain ⟨h1, -, h2⟩ := (hh z).1 z.2
    exact ⟨norm_pos_iff.1 (by linarith), sub_ne_zero.1 (norm_pos_iff.1 (by linarith))⟩
  refine ⟨fun z => ⟨k (h (π z)), (hk.mem (hmem _)).1⟩, ?_, ?_, ?_, fun i u => ?_⟩
  · exact (hk.continuousOn.comp_continuous (h.continuous.comp (continuous_subtype_val.comp
      π.continuous)) fun z => hmem _).subtype_mk _
  · exact fun z z' e => π.injective (Subtype.ext (h.injective
      (hk.injOn (hmem _) (hmem _) (congrArg Subtype.val e))))
  · ext q
    constructor
    · rintro ⟨z, rfl⟩ i
      by_contra! hr
      obtain ⟨hB, hB0⟩ := hk.mem (hmem (π z))
      obtain ⟨h1, h2, h3⟩ := (hh (π z)).1 (π z).2
      have hn := norm_discCoord hσ hσ1 hB (hr.trans (by norm_num))
      have hw : discCoord σ i (k (h (π z))) ≠ 0 := norm_ne_zero_iff.1 (hn ▸ hB0 i)
      have hd := hk.point_eq i _ hw (by rw [hn]; linarith)
      rw [disc_discCoord hσ hB] at hd
      generalize discCoord σ i (k (h (π z))) = w at hn hw hd
      have hn2 : ‖w‖ < 1 / 2 := hn ▸ hr
      have hn4 : ‖w / 4‖ < 1 / 8 := by
        rw [norm_div, RCLike.norm_ofNat]
        linarith
      have hw4 : w / 4 ≠ 0 := div_ne_zero hw (by norm_num)
      have hne : ∀ v : ℂ, ‖v‖ = 1 → w / 4 ≠ v := fun v hv e => by
        rw [e, hv] at hn4
        norm_num at hn4
      fin_cases i
      · have he : w / 4 = h (π z) := hk.injOn ⟨hw4, hne 1 (by simp)⟩ (hmem _) hd
        rw [← he] at h1
        exact h1.not_gt hn4
      · have he : 1 + w / 4 = h (π z) := hk.injOn ⟨fun e => hne (-1) (by simp)
          (eq_neg_of_add_eq_zero_right e), fun e => hw4 (by simpa using e)⟩ (hmem _) hd
        rw [← he, add_sub_cancel_left] at h3
        exact h3.not_gt hn4
      · have he : (w / 4)⁻¹ = h (π z) := hk.injOn ⟨inv_ne_zero hw4, fun e => hne 1 (by simp)
          (inv_eq_one.1 e)⟩ (hmem _) hd
        rw [← he, norm_inv, inv_le_comm₀ (norm_pos_iff.2 hw4) (by norm_num)] at h2
        linarith
    · intro hq
      obtain ⟨x, hx, hxq⟩ := hk.image_eq.superset ⟨q.2, fun i => by linarith [hq i]⟩
      have hfar : ∀ i (w : ℂ), w ≠ 0 → x = (PantsCentre.endOf i).point (w / 4) → 1 / 2 ≤ ‖w‖ := by
        rintro i w hw rfl
        by_contra! hn
        rw [hk.point_eq i w hw (by linarith)] at hxq
        have := hq i
        rw [← hxq, discRadius_disc hσ hσ1 i (by linarith)] at this
        linarith
      have h1 := hfar 0 (4 * x) (mul_ne_zero (by norm_num) hx.1) (by
        show x = 4 * x / 4
        ring)
      have h2 := hfar 1 (4 * (x - 1)) (mul_ne_zero (by norm_num) (sub_ne_zero.2 hx.2)) (by
        show x = 1 + 4 * (x - 1) / 4
        ring)
      have h3 := hfar 2 (4 * x⁻¹) (mul_ne_zero (by norm_num) (inv_ne_zero hx.1)) (by
        show x = (4 * x⁻¹ / 4)⁻¹
        rw [mul_div_cancel_left₀ _ (by norm_num), inv_inv])
      rw [norm_mul, RCLike.norm_ofNat] at h1 h2 h3
      have hz : h.symm x ∈ holedAnnulus 1 := by
        rw [hh, h.apply_symm_apply]
        refine ⟨by linarith, ?_, by linarith⟩
        rw [norm_inv] at h3
        have := (le_inv_comm₀ (show (0 : ℝ) < 1 / 8 by norm_num) (norm_pos_iff.2 hx.1)).1
          (by linarith)
        linarith
      refine ⟨π.symm ⟨_, hz⟩, Subtype.ext ?_⟩
      show k (h (π (π.symm ⟨_, hz⟩))) = q
      rw [π.apply_symm_apply, h.apply_symm_apply, hxq]
  · show k (h (π (boundaryCircle 1 i u))) = _
    have hw : ((u⁻¹ : Circle) : ℂ) / 2 ≠ 0 := div_ne_zero (Circle.coe_ne_zero _) two_ne_zero
    rw [hπ, ← hk.point_eq i _ hw (by norm_num [Circle.norm_coe])]
    refine congrArg k ?_
    fin_cases i
    · show h (boundaryCircle 1 1 u) = ((u⁻¹ : Circle) : ℂ) / 2 / 4
      rw [boundaryCircle_one, (hu u⁻¹).2.1]
      ring
    · show h (boundaryCircle 1 2 u) = 1 + ((u⁻¹ : Circle) : ℂ) / 2 / 4
      rw [boundaryCircle_two, (hu u⁻¹).2.2]
      ring
    · show h (boundaryCircle 1 0 u) = (((u⁻¹ : Circle) : ℂ) / 2 / 4)⁻¹
      rw [boundaryCircle_zero, (hu u).1, Circle.coe_inv]
      field_simp
      norm_num

/-! ### The gluing -/

variable {p : Fin 3 → ℤ}

include hσ hσ1 in
/-- A point common to the outer part and to a solid torus lies on the boundary torus. -/
private theorem norm_eq_one_of_piece_eq {x : outerPart σ} {i : Fin 3}
    {y : closedBall (0 : ℂ) 1 × Circle} (h : piece σ p (Sum.inl x) = piece σ p (Sum.inr (i, y))) :
    ‖(y.1 : ℂ)‖ = 1 := by
  have h1 : outerScale σ x.1.1 = cutoff ‖(halfPoint y).1‖ :=
    congrArg (fun e : Ambient => e.1.2.2.2) (congrArg Subtype.val h)
  rw [(outerScale_eq_one_iff hσ hσ1 x.1.1.2).2 x.2] at h1
  have h2 := cutoff_eq_one_iff.1 h1.symm
  rw [halfPoint, norm_div, RCLike.norm_ofNat] at h2
  linarith [mem_closedBall_zero_iff.1 y.1.2]

include hσ hσ1 in
/-- The glued space is the Seifert manifold over the sphere with the slopes `1/p₀`, `1/p₁`,
`1/p₂`. -/
theorem isSeifertManifold_space (hp : ∀ i, p i ≠ 0) :
    IsSeifertManifold 0 0 [1 / (p 0 : ℚ), 1 / (p 1 : ℚ), 1 / (p 2 : ℚ)] (space σ p) := by
  obtain ⟨B, hBc, hBi, hBr, hB⟩ := exists_spherePants hσ hσ1
  have hmem : ∀ x : holedAnnulus 1 × Circle, (B x.1, x.2⁻¹) ∈ outerPart σ := fun x =>
    hBr.subset (mem_range_self x.1)
  let j : holedAnnulus 1 × Circle → space σ p := fun x =>
    piece σ p (Sum.inl ⟨(B x.1, x.2⁻¹), hmem x⟩)
  have key : ∀ i (a b : Circle), piece σ p (Sum.inr (i, TwoBridgeCover.boundary a b)) =
      j (boundaryCircle 1 i (b * a ^ p i)⁻¹, a⁻¹) := fun i a b => by
    obtain ⟨x, hx, h, -⟩ := exists_boundary_glue (p := p) hσ hσ1 i a b
    rw [h]
    refine congrArg _ (congrArg Sum.inl (Subtype.ext (hx.trans ?_)))
    refine Prod.ext (Subtype.ext ((hB _ _).trans ?_).symm) (inv_inv a).symm
    rw [inv_inv]
    rfl
  -- the solid tori, reflected where the twist is positive
  let f : Fin 3 → closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle := fun i x =>
    if 0 < p i then TwoBridgeCover.flip x else x
  have hff : ∀ i x, f i (f i x) = x := fun i x => by
    simp only [f]
    split_ifs
    · exact Prod.ext (Subtype.ext (by simp)) (by simp)
    · rfl
  have hfn : ∀ i x, ‖((f i x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ := fun i x => by
    simp only [f]
    split_ifs
    · simp
    · rfl
  have hfc : ∀ i, Continuous (f i) := fun i => by
    by_cases hi : 0 < p i
    · simp only [f, hi, if_true]
      unfold TwoBridgeCover.flip
      fun_prop
    · simp only [f, hi, if_false]
      exact continuous_id
  let G : Fin 3 → closedBall (0 : ℂ) 1 × Circle → space σ p := fun i x =>
    piece σ p (Sum.inr (i, f i x))
  have : CompactSpace (holedAnnulus 1) := FurtherProofs.GraphManifold.compactSpace_pants
  have hpc := continuous_piece (p := p) hσ hσ1
  have hbd : ∀ i, G i '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' boundaryTorus 1 i := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have h := key i ⟨_, mem_sphere_zero_iff_norm.2 ((hfn i x).trans hx)⟩ (f i x).2
      exact ⟨_, mem_range_self _, h.symm⟩
    · rintro _ ⟨⟨_, t⟩, ⟨u, rfl⟩, rfl⟩
      refine ⟨f i (TwoBridgeCover.boundary t⁻¹ (u⁻¹ * (t⁻¹ ^ p i)⁻¹)),
        (hfn i _).trans (Circle.norm_coe _), ?_⟩
      have h := key i t⁻¹ (u⁻¹ * (t⁻¹ ^ p i)⁻¹)
      rw [inv_mul_cancel_right, inv_inv, inv_inv] at h
      simp only [G, hff]
      exact h
  refine isSeifertManifold_three_of_gluing (j := j) (G := G) (r := fun i => 1 / (p i : ℚ))
    ⟨?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, hbd, fun i u => ?_⟩
  · refine (hpc.comp (continuous_inl.comp (Continuous.subtype_mk ((hBc.comp continuous_fst).prodMk
      continuous_snd.inv) _))).isClosedEmbedding fun x y h => ?_
    have h' := Prod.ext_iff.1 (congrArg Subtype.val (piece_inl_inj h))
    exact Prod.ext (hBi h'.1) (inv_injective h'.2)
  · refine (hpc.comp (continuous_inr.comp (continuous_const.prodMk (hfc i)))).isClosedEmbedding
      fun x y h => ?_
    rw [← hff i x, ← hff i y, (piece_inr_inj h).2]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik (piece_inr_inj hy).1.symm
  · refine eq_univ_of_forall fun e => ?_
    obtain ⟨x | ⟨i, x⟩, rfl⟩ := surjective_piece hσ hσ1 e
    · obtain ⟨z, hz⟩ := hBr.superset x.2
      have h : (⟨(B z, x.1.2⁻¹⁻¹), hmem (z, x.1.2⁻¹)⟩ : outerPart σ) = x :=
        Subtype.ext (Prod.ext hz (inv_inv _))
      exact Or.inl ⟨(z, x.1.2⁻¹), congrArg (fun x => piece σ p (Sum.inl x)) h⟩
    · refine Or.inr (mem_iUnion.2 ⟨i, f i x, ?_⟩)
      simp only [G, hff]
  · refine Subset.antisymm ?_ (subset_inter (image_subset_range _ _)
      ((hbd i).superset.trans (image_subset_range _ _)))
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    refine (hbd i).subset ⟨y, (hfn i y).symm.trans ?_, hy⟩
    have h : piece σ p (Sum.inl ⟨(B x.1, x.2⁻¹), hmem x⟩) = piece σ p (Sum.inr (i, f i y)) :=
      hy.symm
    exact norm_eq_one_of_piece_eq hσ hσ1 h
  · have hr : slopeCurve (boundaryCircle 1 i) (1 / (p i : ℚ)) u =
        (boundaryCircle 1 i (u ^ (p i).natAbs), u ^ (p i).sign) := by
      rw [slopeCurve, one_div, Rat.inv_intCast_num, Rat.inv_intCast_den, if_neg (hp i)]
    have hf : f i (solidTorusMeridian u) = TwoBridgeCover.boundary (u ^ (p i).sign)⁻¹ 1 := by
      rcases lt_trichotomy (p i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h, zpow_neg_one, inv_inv]
        exact if_neg h.not_gt
      · exact absurd h (hp i)
      · rw [Int.sign_eq_one_of_pos h, zpow_one]
        refine (if_pos h).trans (Prod.ext (Subtype.ext ?_) inv_one)
        exact (Circle.coe_inv_eq_conj u).symm
    have h := key i (u ^ (p i).sign)⁻¹ 1
    rw [← hf, one_mul, inv_zpow, inv_inv, inv_inv, ← zpow_mul, Int.sign_mul_self_eq_natAbs,
      zpow_natCast] at h
    exact h.trans (congrArg j hr.symm)

include hσ hσ1 in
/-- **The double branched cover as a Seifert manifold.**  For parameters other than zero the spaces
`M(0, 0; 1/p₀, 1/p₁, 1/p₂)` are those homeomorphic to the glued space. -/
theorem isSeifertManifold_iff (hp : ∀ i, p i ≠ 0) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 0 [1 / (p 0 : ℚ), 1 / (p 1 : ℚ), 1 / (p 2 : ℚ)] X ↔
      Nonempty (space σ p ≃ₜ X) :=
  FurtherTheory.CrosscapFilling.iff_nonempty_homeomorph (isSeifertManifold_space hσ hσ1 hp)

end Published3.Links.PretzelSeifert
