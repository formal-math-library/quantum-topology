/-
Isotopic ribbon diagrams can be deformed into each other, between arbitrary objects.
-/
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Isotopies are deformations

An isotopy of ribbon diagrams moves space and carries the first diagram, at each time, onto the
figure of some diagram. These diagrams, in the graph and the parametrisation of the first one, form
a smooth family, so isotopic diagrams can be deformed into each other. For centred bottoms and tops
this is `RibbonGraphB.Diagram.IsotopicB.isDeformableTo`; here the points of the bottom and of the
top may have any positions and any framing vectors. The framing of a moved ribbon is the unit normal
part of the moved framing, multiplied by a number that interpolates between the lengths of the
framing vectors at the two ends of the ribbon.

## Main results

* `FurtherNotions.RibbonIsotopy.isDeformableTo_of_isIsotopy`: an isotopy gives a deformation.
* `FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic`: isotopic diagrams can be deformed into
  each other.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram FurtherNotions.CouponTurn
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.RibbonIsotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-! ### Free ends -/

/-- The unit normal part of a vector over a horizontal vector, with respect to a vertical velocity,
multiplied by the length of the horizontal vector. -/
theorem smul_imageFrame_of_vertical {x b c : ℝ} {v : ℝ × ℝ} (hx : x ≠ 0) (hb : 0 < b)
    (hv : v ≠ 0) :
    √(dot3 (v.1, v.2, 0) (v.1, v.2, 0)) • imageFrame (0, 0, x) (b * v.1, b * v.2, c) 0 =
      (v.1, v.2, 0) := by
  have hw : normalPart (0, 0, x) (b * v.1, b * v.2, c) =
      (x * x * b) • ((v.1, v.2, 0) : ℝ × ℝ × ℝ) := by
    simp only [normalPart, dot3, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  have hpos : 0 < x * x * b := mul_pos (mul_self_pos.2 hx) hb
  have hd : 0 < dot3 (v.1, v.2, 0) (v.1, v.2, 0) := dot3_self_pos fun h => hv
    (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
  have e : dot3 ((x * x * b) • ((v.1, v.2, 0) : ℝ × ℝ × ℝ)) ((x * x * b) • (v.1, v.2, 0)) + 0 =
      (x * x * b) * (x * x * b) * dot3 (v.1, v.2, 0) (v.1, v.2, 0) := by
    simp only [dot3, Prod.smul_mk, smul_eq_mul]
    ring
  have hone : √(dot3 (v.1, v.2, 0) (v.1, v.2, 0)) *
      (x * x * b * √(dot3 (v.1, v.2, 0) (v.1, v.2, 0)))⁻¹ * (x * x * b) = 1 := by
    have := Real.sqrt_pos.2 hd
    field_simp
  rw [imageFrame, hw, e, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hpos.le, smul_smul,
    smul_smul, hone, one_smul]

variable {D E : Diagram A B} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Free ends of the image**, at a point with any framing vector: a ribbon of `D` with a free end
at a point of the bottom or top is carried by `Θ` to a curve that ends vertically at that point, for
every framing that near the end is the unit normal part of the image of the framing, multiplied by
the length of the framing vector of the point. -/
theorem isVerticalEnd_image (hΘ : ContDiff ℝ ∞ Θ) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hfig : E.figure = D.figure.map Θ) {r : Fin D.graph.ribbons} {e top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts)
    (hend : IsVerticalEnd (D.strand r) (D.framing r) e top a.1 a.2.1) {F : ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e), F s =
      √(dot3 (D.framing r (level e)) (D.framing r (level e))) •
        imageFrame (deriv (fun s => Θ (D.strand r s)) s)
          (fderiv ℝ Θ (D.strand r s) (D.framing r s)) 0) :
    IsVerticalEnd (fun s => Θ (D.strand r s)) F e top a.1 a.2.1 := by
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have ha0 : a.2.1 ≠ 0 := by
    cases top
    · exact A.framing_ne_zero a ha
    · exact B.framing_ne_zero a ha
  obtain ⟨hP, hfr, -⟩ := hend
  have hΘP : Θ (D.strand r (level e)) = (a.1.1, a.1.2, level top) := by
    rw [hP]
    exact hfix _ (face_notMem_openCube a.1 top)
  -- the ribbon of `E` that ends at the same point
  obtain ⟨b', hb', hb'P⟩ := E.boundary_covered top a ha
  obtain ⟨top', a', ha', -, -, hend'⟩ := E.free_end b' hb'
  have h1 : ((a'.1.1, a'.1.2, level top') : ℝ × ℝ × ℝ) = (a.1.1, a.1.2, level top) := by
    rw [← hend'.1, hb'P]
  have htop : top' = top := level_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
  subst htop
  have ha'a : a' = a := Boundary.position_injective _ a' ha' a ha
    (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1))
  subst ha'a
  obtain ⟨-, hfr0, hev⟩ := hend'
  obtain ⟨U, hU, hUe, hUsub⟩ := mem_nhdsWithin.1 hev
  have hstar := eventually_exists_strand_eq hΘ.continuous hfig hb' (hΘP.trans hb'P.symm) hU hUe
  -- on the end piece the ribbon of `E` is vertical, with constant framing
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ σ ∈ U ∩ Icc (0 : ℝ) 1, Θ (D.strand r s) = E.strand b'.1 σ) →
      (Θ (D.strand r s)).1 = a'.1.1 ∧ (Θ (D.strand r s)).2.1 = a'.1.2 ∧
        √(dot3 (D.framing r (level e)) (D.framing r (level e))) •
          imageFrame (deriv (fun s => Θ (D.strand r s)) s)
            (fderiv ℝ Θ (D.strand r s) (D.framing r s)) 0 = (a'.2.1.1, a'.2.1.2, 0) := by
    rintro s hs ⟨σ, hσ, heq⟩
    obtain ⟨g1, g2, g3⟩ := hUsub hσ
    refine ⟨by rw [heq]; exact g1, by rw [heq]; exact g2, ?_⟩
    have hvert : (deriv (E.strand b'.1) σ).1 = 0 ∧ (deriv (E.strand b'.1) σ).2.1 = 0 := by
      refine deriv_vertical_of_eventually ((E.strand_contDiff b'.1).differentiable (by simp))
        hσ.2 (p := a'.1) ?_
      have hmem : U ∩ Icc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] σ :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hσ.1)) self_mem_nhdsWithin
      filter_upwards [hmem] with τ hτ
      exact ⟨(hUsub hτ).1, (hUsub hτ).2.1⟩
    obtain ⟨r', s', hs', k, hk, b₂, hb₂, c₂, hp, hvel, hfr', -⟩ :=
      exists_strand_eq_of_figure_eq_map hfig r hs
    obtain ⟨rfl, hd, hf⟩ := E.eq_of_strand_eq hs' hσ.2 (hp.symm.trans heq)
    have hu0 : deriv (E.strand b'.1) σ ≠ 0 := E.deriv_strand_ne_zero b'.1 hσ.2
    have hu3 : (deriv (E.strand b'.1) σ).2.2 ≠ 0 := fun h3 =>
      hu0 (Prod.ext hvert.1 (Prod.ext hvert.2 h3))
    have hu : deriv (E.strand b'.1) σ = (0, 0, (deriv (E.strand b'.1) σ).2.2) :=
      Prod.ext hvert.1 (Prod.ext hvert.2 rfl)
    have hEf : E.framing b'.1 s' = (a'.2.1.1, a'.2.1.2, 0) := by
      rw [hf, g3, hfr0]
    -- the velocity of the image is vertical
    have hv : deriv (fun s => Θ (D.strand r s)) s =
        (0, 0, outward (D.graph.dir r) * (k * outward (E.graph.dir b'.1)) *
          (deriv (E.strand b'.1) σ).2.2) := by
      rw [deriv_comp_space hΘd.differentiableAt
        ((D.strand_contDiff r).differentiable (by simp)).differentiableAt]
      have h2 : fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) =
          outward (D.graph.dir r) •
            fderiv ℝ Θ (D.strand r s) (outward (D.graph.dir r) • deriv (D.strand r) s) := by
        rw [map_smul, smul_smul, outward_mul_self, one_smul]
      rw [h2, hvel, hd, smul_smul, hu]
      simp
    have hν : fderiv ℝ Θ (D.strand r s) (D.framing r s) =
        (b₂ * a'.2.1.1, b₂ * a'.2.1.2, c₂ * (deriv (E.strand b'.1) σ).2.2) := by
      rw [hfr', hEf, hd, hu]
      simp
    rw [hv, hν, hfr]
    exact smul_imageFrame_of_vertical (mul_ne_zero (mul_ne_zero (outward_ne_zero _)
      (mul_ne_zero hk.ne' (outward_ne_zero _))) hu3) hb₂ ha0
  have hend0 := key (level e) (level_mem_Icc e) (hstar.self_of_nhdsWithin (level_mem_Icc e))
  have hF0 := (hF.self_of_nhdsWithin (level_mem_Icc e)).trans hend0.2.2
  refine ⟨hΘP, hF0, ?_⟩
  filter_upwards [hstar, hF, self_mem_nhdsWithin] with s hs hFs hs01
  obtain ⟨k1, k2, k3⟩ := key s hs01 hs
  exact ⟨k1, k2, by rw [hFs, k3, hF0]⟩

/-! ### The length of the framing -/

/-- The length given to the framing of the ribbon `r` of `D` when the ribbon is moved: near each
end, the length of the framing vector at this end; for an annulus, one. -/
def frameLength (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  if D.graph.annular r = true then 1 else
    (1 - smoothStep (1 / 3) (2 / 3) s) * √(dot3 (D.framing r 0) (D.framing r 0)) +
      smoothStep (1 / 3) (2 / 3) s * √(dot3 (D.framing r 1) (D.framing r 1))

/-- The length of the framing vector at an end of a ribbon is positive. -/
theorem sqrt_dot3_framing_pos (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < √(dot3 (D.framing r s) (D.framing r s)) :=
  Real.sqrt_pos.2 (dot3_self_pos ((D.framing_independent r s hs).ne_zero 1))

/-- The length given to the moved framing is positive. -/
theorem frameLength_pos (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) :
    0 < frameLength D r s := by
  unfold frameLength
  split_ifs
  · exact one_pos
  · have h0 := sqrt_dot3_framing_pos D r (left_mem_Icc.2 zero_le_one)
    have h1 := sqrt_dot3_framing_pos D r (right_mem_Icc.2 zero_le_one)
    have hs := smoothStep_nonneg (1 / 3) (2 / 3) s
    rcases (smoothStep_le_one (1 / 3) (2 / 3) s).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h0) (mul_nonneg hs h1.le)
    · rw [h]
      simpa using h1

/-- The length given to the moved framing depends smoothly on the place along the ribbon. -/
theorem contDiff_frameLength (D : Diagram A B) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (frameLength D r) := by
  unfold frameLength
  have h := contDiff_smoothStep (1 / 3) (2 / 3)
  split_ifs <;> fun_prop

/-- Near a free end the length is that of the framing vector at this end. -/
theorem eventually_frameLength_eq (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e), frameLength D r s =
      √(dot3 (D.framing r (level e)) (D.framing r (level e))) := by
  have h : ¬ D.graph.annular r = true := by simp [hr]
  cases e
  · filter_upwards [Iio_mem_nhds (show level false < 1 / 3 by norm_num [level])] with s hs
    rw [frameLength, if_neg h, smoothStep_of_le (by norm_num) (le_of_lt hs)]
    simp [level]
  · filter_upwards [Ioi_mem_nhds (show 2 / 3 < level true by norm_num [level])] with s hs
    rw [frameLength, if_neg h, smoothStep_of_ge (by norm_num) (le_of_lt hs)]
    simp [level]

/-! ### The image of a diagram -/

/-- **The image of a diagram between arbitrary objects.** Let `Θ` be a smooth map of space that is
injective on the points of `D`, fixes the complement of the open cube and carries the figure of `D`
onto the figure of some diagram. The image is the diagram with the graph and the colouring of `D`
whose ribbons and coupons are those of `D` moved by `Θ`. -/
def image (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hfix : ∀ p, p ∉ openCube → Θ p = p) (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) :
    Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := Θ (D.strand r s)
  framing r s := frameLength D r s • D.imageFraming Θ r s
  plaque c q := Θ (D.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb']; exact hfix _ (face_notMem_openCube a.1 top)⟩
  plaque_upward c q hq := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨c', hκ, -⟩ := exists_plaque_eq_of_figure_eq_map hfig c
    rw [← fderiv_plaque_eq_of_eqOn (hΘ.differentiable (by simp)) hκ hq]
    exact E.plaque_upward c' q hq
  strand_contDiff r := hΘ.comp (D.strand_contDiff r)
  framing_contDiff r := by
    obtain ⟨E, hfig⟩ := hE
    exact (contDiff_frameLength D r).smul (contDiff_imageFraming hΘ hfig r)
  plaque_contDiff c := hΘ.comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    obtain ⟨E, hfig⟩ := hE
    have h := linearIndependent_imageFrame
      (linearIndependent_deriv_image (hΘ.differentiable (by simp)) hfig r hs)
    rw [← D.imageFraming_of_mem Θ r hs] at h
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 h x (y * frameLength D r s)
      (by rwa [mul_smul])
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right (frameLength_pos D r s).ne'⟩
  plaque_immersion c q hq := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨c', hκ, -⟩ := exists_plaque_eq_of_figure_eq_map hfig c
    rw [← fderiv_plaque_eq_of_eqOn (hΘ.differentiable (by simp)) hκ hq]
    exact E.plaque_immersion c' q hq
  annular_periodic r hr := by
    refine ⟨fun s => by simp only [(D.annular_periodic r hr).1 s], fun s => ?_⟩
    simp only [frameLength, if_pos hr, D.imageFraming_periodic Θ hr s]
  strand_injective r r' s s' hs hs' h :=
    D.strand_injective r r' s s' hs hs'
      (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
  plaque_injective c c' q q' hq hq' h :=
    D.plaque_injective c c' q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') h)
  strand_plaque r c s q hs hq h :=
    D.strand_plaque r c s q hs hq
      (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c hq) h)
  legs_attached c top := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    obtain ⟨k1, k2, k3⟩ := isLegAt_image (hΘ.differentiable (by simp)) hfig
      (h2 x (List.of_mem_zip hbx).2) (h3.2 hbx) (D.imageFraming_of_mem Θ b.1 (level_mem_Icc b.2))
    refine ⟨k1, k2, ?_⟩
    rw [det3_smul_right]
    exact mul_pos (frameLength_pos D b.1 _) k3
  strand_mem_openCube r s hs h := by
    obtain ⟨E, hfig⟩ := hE
    exact apply_mem_openCube_of_figure_eq_map hinj hfix hfig (D.strand_mem_support r hs)
      (D.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq := by
    obtain ⟨E, hfig⟩ := hE
    exact apply_mem_openCube_of_figure_eq_map hinj hfix hfig (D.plaque_mem_support c hq)
      (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    refine ⟨top, a, ha, h1, h2, isVerticalEnd_image hΘ hfix hfig ha h3 ?_⟩
    filter_upwards [nhdsWithin_le_nhds (eventually_frameLength_eq D hb.1 b.2),
      self_mem_nhdsWithin] with s hs hs01
    rw [hs, D.imageFraming_of_mem Θ b.1 hs01]

/-- **The figure of the image of a diagram is the image of its figure.** -/
theorem figure_image (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hfix : ∀ p, p ∉ openCube → Θ p = p) (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) :
    (image D hΘ hinj hfix hE).figure = D.figure.map Θ := by
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  obtain ⟨E, hfig⟩ := id hE
  have hd : ∀ (r : Fin D.graph.ribbons) (s : ℝ), deriv (fun s => Θ (D.strand r s)) s =
      fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) := fun r s =>
    deriv_comp_space hΘd.differentiableAt
      ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
  -- on `[0, 1]` the framing of the image is a positive multiple of the image of the framing,
  -- up to a multiple of the velocity
  have key : ∀ (r : Fin D.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ,
      frameLength D r s • D.imageFraming Θ r s = β • fderiv ℝ Θ (D.strand r s) (D.framing r s) +
        γ • fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) := by
    intro r s hs
    obtain ⟨β, hβ, γ, hγ⟩ := imageFrame_eq_smul_add (linearIndependent_deriv_image hΘd hfig r hs)
    refine ⟨frameLength D r s * β, mul_pos (frameLength_pos D r s) hβ, frameLength D r s * γ, ?_⟩
    rw [D.imageFraming_of_mem Θ r hs, hγ, hd, smul_add, smul_smul, smul_smul]
  have hfigure : (image D hΘ hinj hfix hE).strandFigure =
      {z | ∃ r : Fin D.graph.ribbons, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (Θ (D.strand r s), (a * outward (D.graph.dir r)) • deriv (fun s => Θ (D.strand r s)) s,
          b • (frameLength D r s • D.imageFraming Θ r s) +
            c • deriv (fun s => Θ (D.strand r s)) s, D.colouring.ribbon r)} := rfl
  refine Prod.ext ?_ ?_
  · show (image D hΘ hinj hfix hE).strandFigure = _
    rw [hfigure]
    ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨β, hβ, γ, hγ⟩ := key r s hs
      refine ⟨(D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (b * β) • D.framing r s + (b * γ + c) • deriv (D.strand r) s, D.colouring.ribbon r),
        ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ, b * γ + c, rfl⟩, ?_⟩
      rw [hd, hγ]
      simp only [map_add, map_smul, smul_add, smul_smul, add_smul, add_assoc]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨β, hβ, γ, hγ⟩ := key r s hs
      refine ⟨r, s, hs, a, ha, b / β, div_pos hb hβ, c - b / β * γ, ?_⟩
      rw [hd, hγ]
      simp only [map_add, map_smul, smul_add, smul_smul, sub_smul, div_mul_cancel₀ b hβ.ne']
      abel_nf
  · show (image D hΘ hinj hfix hE).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

/-! ### Isotopies are deformations -/

/-- **An isotopy gives a deformation**: the images of the first diagram at the times of the isotopy
form a smooth family of diagrams on one coloured graph. -/
theorem isDeformableTo_of_isIsotopy {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsIsotopy H D D') : D.IsDeformableTo D' := by
  let S : ∀ t ∈ Icc (0 : ℝ) 1, Diagram A B := fun t ht =>
    image D (hH.contDiff_apply t) (hH.injOn ht) (hH.apply_of_notMem_openCube t)
      (hH.exists_figure_eq ht)
  have hS : ∀ t ht, (S t ht).figure = D.figure.map (H t) := fun t ht => figure_image D _ _ _ _
  let F : Diagram.Family A B (Icc (0 : ℝ) 1) :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r p => H p.1 (D.strand r p.2)
      framing := fun r p => frameLength D r p.2 • D.imageFraming (H p.1) r p.2
      plaque := fun c p => H p.1 (D.plaque c p.2)
      strand_contDiffOn := fun r => (contDiff_strand_family D hH.1 r).contDiffOn
      framing_contDiffOn := fun r => ((contDiff_frameLength D r).comp contDiff_snd).contDiffOn.smul
        (contDiffOn_imageFraming_family hH.1 (fun t ht => hH.exists_figure_eq ht) r)
      plaque_contDiffOn := fun c => (contDiff_plaque_family D hH.1 c).contDiffOn
      exists_diagram := fun t ht => ⟨S t ht, rfl⟩ }
  have h0 : D.figure = (F.diagram 0 (left_mem_Icc.2 zero_le_one)).figure := by
    rw [← F.eq_diagram (D := S 0 (left_mem_Icc.2 zero_le_one)) (left_mem_Icc.2 zero_le_one) rfl,
      hS 0 (left_mem_Icc.2 zero_le_one), show H 0 = id from funext hH.2.1, Figure.map_id]
  obtain ⟨E, -, hE, h⟩ := exists_image_of_isIsotopy hH
  obtain ⟨ρ, T, hT⟩ := exists_turn h
  have h1 : (F.diagram 1 (right_mem_Icc.2 zero_le_one)).figure = E.figure := by
    rw [← F.eq_diagram (D := S 1 (right_mem_Icc.2 zero_le_one)) (right_mem_Icc.2 zero_le_one) rfl,
      hS 1 (right_mem_Icc.2 zero_le_one), hE]
  exact ((isDeformableTo_of_figure_eq h0).trans F.isDeformableTo).trans
    ((isDeformableTo_of_figure_eq h1).trans
      ((isDeformableTo_turn T).trans (isDeformableTo_of_figure_eq hT)))

/-- **Isotopic diagrams can be deformed into each other**, between arbitrary objects. -/
theorem isDeformableTo_of_isomorphic {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.IsDeformableTo D' := by
  induction h with
  | rel _ _ h =>
    obtain ⟨_, hH⟩ | ⟨E, E', hE, h, hE'⟩ := h
    · exact isDeformableTo_of_isIsotopy hH
    · exact (isDeformableTo_of_figure_eq hE.symm).trans
        (.trans (Relation.EqvGen.rel _ _ (Or.inr h)) (isDeformableTo_of_figure_eq hE'))
  | refl _ => exact IsDeformableTo.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FurtherNotions.RibbonIsotopy
