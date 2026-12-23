/-
The ball with one vertex and any number of edges to the sphere.
-/
import Canon.Lemmas.DGGPR.TripodSpine

/-!
# Stars in the ball

The unit ball with a coupon at the centre and `n` ribbons from its top base to `n` marked points of
the sphere, as a decorated cobordism out of the empty surface.  It is drawn by the map of the cube
into the ball that draws the tripod, so its complement is the product of the sphere without the
marked points and `[0, 1)`, for every number `n` of edges.

## Main definitions and results

* `FurtherTheory.BallStar.ballStar`: the cobordism.
* `FurtherTheory.BallStar.exists_homeomorph_compl_ballStar`: the product structure.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP CGP.UnitBall Filter DGGPR
open DGGPR.Tripod (space domain offset core profile cap topVector topPoint fan plaque)

noncomputable section

universe v u

namespace FurtherTheory.BallStar

variable {n : ℕ}

/-- The graph: `n` ribbons directed upwards from the top base of one coupon. -/
abbrev graph (n : ℕ) : RibbonGraphB where
  ribbons := n
  coupons := 1
  dir := fun _ => true
  annular := fun _ => false
  legs := fun _ top => if top then (List.finRange n).map fun i => (i, false) else []
  legs_nodup := fun _ top => by
    cases top
    · simp
    · exact (List.nodup_finRange n).map fun i j h => congrArg Prod.fst h
  legs_disjoint := fun c top c' top' h => by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

/-- The free bases are the upper ends of the ribbons. -/
theorem isFree_iff (b : Fin n × Bool) : (graph n).IsFree b ↔ b.2 = true := by
  obtain ⟨i, e⟩ := b
  refine ⟨fun h => ?_, fun h => ⟨rfl, fun c top => ?_⟩⟩
  · have := h.2 (0 : Fin 1) true
    cases e <;> simp_all
  · obtain rfl : e = true := h
    cases top <;> simp

/-- The position of a ribbon across the square. -/
def place (i : Fin n) : ℝ :=
  1 / 4 + ((i : ℕ) + 1) / (2 * (n + 1))

/-- The ribbons are in order. -/
theorem strictMono_place : StrictMono (place : Fin n → ℝ) := fun i j h => by
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  simp only [place]
  gcongr

/-- The ribbons stand over the middle half of the square. -/
theorem place_mem (i : Fin n) : place i ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h2 : (((i : ℕ) : ℝ) + 1) / (2 * (n + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : 0 ≤ (((i : ℕ) : ℝ) + 1) / (2 * (n + 1)) := by positivity
  exact ⟨by simp only [place]; linarith, by simp only [place]; linarith⟩

/-- The ribbons: vertical segments from the coupon to the top face. -/
abbrev strand (i : Fin n) : ℝ → ℝ × ℝ × ℝ :=
  vsegment (1 / 2, place i) (3 / 4) 1

/-- The squares of the offsets of the places are small. -/
theorem sq_place_le (i : Fin n) : ((1 / 2 : ℝ) - 1 / 2) ^ 2 + (place i - 1 / 2) ^ 2 < 1 := by
  have := place_mem i
  nlinarith [this.1, this.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the top face. -/
def boundary (X : Fin n → C) : Boundary C where
  pts := range fun i => ((1 / 2, place i), (1, 0), X i, true)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    have := place_mem i
    simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simp only [Prod.mk.injEq, true_and] at h
    rw [strictMono_place.injective h]

/-- The drawing of the star, its coupon coloured by `f`. -/
def diagram (X : Fin n → C) (f : 𝟙_ C ⟶ (graph n).baseColour X 0 true) :
    Diagram (Boundary.empty : Boundary C) (boundary X) where
  graph := graph n
  colouring :=
    { ribbon := X
      coupon := fun c => match c with
        | ⟨0, _⟩ => f }
  strand := strand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => plaque
  boundary_covered := by
    intro top a ha
    cases top
    · simp [Boundary.empty] at ha
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(i, true), (isFree_iff _).2 rfl, ?_⟩
      simp [strand, vsegment, level]
  plaque_upward := fun _ q _ => by
    rw [fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro i s _
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := fun _ h => absurd h (by simp)
  strand_injective := by
    intro i j s s' _ _ h
    simp only [strand, vsegment, Prod.mk.injEq] at h
    exact ⟨strictMono_place.injective h.2.1, Or.inl (by linarith [h.2.2])⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := by
    intro i c s q hs hq h
    simp only [strand, vsegment, plaque, flatPlaque, Prod.mk.injEq] at h
    refine ⟨false, true, by simp, ?_, ?_⟩ <;>
      simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      linarith [h.2.2, hs.1, hq.2.2]
  legs_attached := by
    intro c top
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
    refine ⟨(List.finRange n).map fun i => (place i - 1 / 8) / (3 / 4), ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      exact (List.sortedLT_finRange n).pairwise.imp fun h => by
        have := strictMono_place h
        gcongr
    · intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      have := place_mem i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp only [if_true, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro i _
      exact isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _ rfl
        (by simp only; ring) (by norm_num [level]) (by norm_num [outward])
  strand_mem_openCube := by
    intro i s hs h
    have h1 : s < 1 := lt_of_le_of_ne hs.2 (h true ((isFree_iff _).2 rfl))
    have := place_mem i
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, strand, vsegment]
    exact ⟨⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩, by linarith [hs.1],
      by linarith⟩
  plaque_mem_openCube := fun _ q hq => flatPlaque_mem_openCube
    (by simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num)
    (by simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num) hq
  free_end := by
    rintro ⟨i, e⟩ hb
    obtain rfl : e = true := (isFree_iff _).1 hb
    refine ⟨true, _, ⟨i, rfl⟩, rfl, rfl, ?_⟩
    exact isVerticalEnd_vsegment (1 / 2, place i) (1, 0) (3 / 4) 1 true true (by simp [level])

/-- Inside the cube the drawing is in the domain of the map. -/
theorem support_diagram_subset (X : Fin n → C) (f : 𝟙_ C ⟶ (graph n).baseColour X 0 true) :
    (diagram X f).support ∩ openCube ⊆ domain := by
  rintro p ⟨hp, hc⟩
  rcases hp with hp | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    have := place_mem (n := n) i
    have h1 := hc.2.2
    simp only [diagram, strand, vsegment] at h1
    simp only [domain, diagram, strand, vsegment, offset, mem_ofPred_eq, abs_lt]
    exact ⟨by norm_num, ⟨by linarith [this.1], by linarith [this.2]⟩, by linarith [hs.1],
      by linarith⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [domain, diagram, plaque, flatPlaque, offset, mem_ofPred_eq, abs_lt]
    exact ⟨by norm_num, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### The graph in Euclidean space -/

/-- The point of the sphere at the end of a ribbon. -/
abbrev tip (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  topVector (1 / 2, place i)

variable (n) in
/-- The image of the whole graph: the coupon and the radial segments. -/
def figure : Set (EuclideanSpace ℝ (Fin 3)) :=
  fan ∪ ⋃ i : Fin n, (fun l : ℝ => l • tip i) '' Icc (1 / 2 : ℝ) 1

/-- Half of each tip is on the coupon. -/
theorem half_tip_mem_fan (i : Fin n) : (1 / 2 : ℝ) • tip i ∈ fan := by
  have := place_mem i
  refine ⟨(place i - 1 / 2, 1 / 2), ⟨⟨by linarith [this.1], by linarith [this.2]⟩, by norm_num,
    le_rfl⟩, ?_⟩
  ext k
  have h2 : profile 2⁻¹ = 2⁻¹ := Tripod.profile_of_ge (by norm_num)
  fin_cases k <;> simp [topVector, h2]

/-- The graph is star-shaped about the centre. -/
theorem starConvex_figure : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 3)) (figure n) := by
  rw [starConvex_zero_iff]
  rintro z (hz | hz) μ hμ0 hμ1
  · exact Or.inl (Tripod.smul_mem_fan hz ⟨hμ0, hμ1⟩)
  · obtain ⟨i, l, hl, rfl⟩ := mem_iUnion.1 hz
    rw [smul_smul]
    rcases le_or_gt (1 / 2) (μ * l) with h | h
    · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨h, by nlinarith [hl.1, hl.2]⟩, rfl⟩)
    · refine Or.inl ?_
      have := Tripod.smul_mem_fan (half_tip_mem_fan i) (μ := 2 * (μ * l))
        ⟨by nlinarith [hl.1], by linarith⟩
      rwa [smul_smul, show 2 * (μ * l) * (1 / 2) = μ * l by ring] at this

/-- The graph is closed. -/
theorem isClosed_figure : IsClosed (figure n) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image (by fun_prop)).isClosed)
  refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
  have := Tripod.contDiff_profile.continuous
  fin_cases k <;> simp [cap] <;> fun_prop

/-- On the sphere the graph has only the tips. -/
theorem mem_figure_of_mem_sphere {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1) :
    z ∈ figure n ↔ ∃ i : Fin n, z = tip i := by
  constructor
  · rintro (h | h)
    · exact absurd hz (Tripod.norm_lt_of_mem_fan h).ne
    · obtain ⟨i, l, hl, rfl⟩ := mem_iUnion.1 h
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hl.1]),
        Tripod.norm_topVector (sq_place_le i).le, mul_one] at hz
      exact ⟨i, by simp [hz]⟩
  · rintro ⟨i, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨i, 1, by norm_num, one_smul _ _⟩)

/-! ### The cobordism -/

variable (B : UnitBall.Model)

/-- The marked point at the end of a ribbon of the star. -/
def mark (X : Fin n → C) (i : Fin n) :
    DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := topPoint (1 / 2, place i)
  positive := true
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) topPoint (1 / 2, place i) (1, 0)
  vec_ne_zero := Tripod.mfderiv_topPoint_ne_zero (sq_place_le i)
  colour := X i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the marks are different. -/
theorem injective_pt_mark (X : Fin n → C) : Function.Injective fun i => (mark X i).pt :=
  fun i j h => by
  have h' : (topPoint (1 / 2, place i)).1 = (topPoint (1 / 2, place j)).1 := congrArg Subtype.val h
  rw [Tripod.coe_topPoint (sq_place_le i).le, Tripod.coe_topPoint (sq_place_le j).le] at h'
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h'
  simp [topVector] at this
  exact strictMono_place.injective this

/-- The sphere with `n` marked points. -/
def starSurface (X : Fin n → C) : DGGPR.DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range (mark X)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [injective_pt_mark X h]

/-- The ball with the star, its vertex coloured by `f`, of weight `w`. -/
def ballStar (X : Fin n → C) (f : 𝟙_ C ⟶ (graph n).baseColour X 0 true) (w : ℤ) :
    DGGPR.DecoratedCobordism (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)
      (starSurface X) where
  toBordismB := B.W
  graph :=
    { bottom := Boundary.empty
      top := boundary X
      diagram := diagram X f
      nhd := domain
      chart := fun _ p => B.σ (space p)
      isOpen_nhd := Tripod.isOpen_domain
      support_subset_nhd := support_diagram_subset X f
      contMDiffOn_chart := fun _ => B.contMDiffOn_σ.comp
        (contMDiffOn_iff_contDiffOn.2 Tripod.contDiffOn_space) fun p hp => Tripod.space_mem_ball hp
      injOn_chart := fun _ p hp q hq h => by
        have h' := congrArg B.ι h
        rw [B.ι_σ (Tripod.space_mem_ball hp).le, B.ι_σ (Tripod.space_mem_ball hq).le] at h'
        exact Tripod.injOn_space hp hq h'
      preservesAt_chart := fun _ p hp => by
        have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (space p) :=
          (B.contMDiffOn_σ.contMDiffAt
            (Model.isOpen_openBall.mem_nhds (Tripod.space_mem_ball hp))).mdifferentiableAt (by simp)
        exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ (Tripod.space_mem_ball hp))
          (Pants.preservesAt_of_det3_fderiv_pos (Tripod.det3_fderiv_space_pos hp)) hσ
          ((Tripod.contDiffOn_space.contDiffAt (Tripod.isOpen_domain.mem_nhds hp)).differentiableAt
            (by simp)).mdifferentiableAt
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, productEnd i⟩
      marks_top := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, productEnd i⟩ }
  weight := w
where
  /-- Near the top face the map is a product with the collar over the marks. -/
  productEnd (i : Fin n) : ∃ _ : domain.Nonempty,
      IsProductEnd B.W.outCollar domain (fun p => B.σ (space p)) true
        ((1 / 2, place i), (1, 0), X i, true) (mark X i) := by
    refine ⟨⟨(1 / 2, 1 / 2, 3 / 4), by norm_num [domain, offset]⟩, rfl, rfl, topPoint,
      fun u => 1 - u / 2, openSquare, 1 / 16, isOpen_Ioo.prod isOpen_Ioo, ?_, by norm_num,
      Continuous.continuousOn (by fun_prop), fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      ?_, rfl, rfl, ?_⟩
    · have := place_mem i
      exact ⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩
    · have hk : ContinuousAt (fun u : ℝ => 1 - u / 2) 0 := by fun_prop
      have hk' := hk.tendsto
      norm_num at hk'
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [level] using hk')
    · rintro q ⟨⟨ha, hb⟩, hc, hd⟩ u ⟨hu0, hu1⟩
      have hmem : ((q.1, q.2, 1 - u / 2) : ℝ × ℝ × ℝ) ∈ domain := by
        simp only [domain, offset, mem_ofPred_eq, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine ⟨hmem, ?_⟩
      have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu0.le
      have hr := Tripod.sq_add_sq_lt hmem.1 hmem.2.1
      simp only [offset] at hr
      have hι : B.ι (B.W.outCollar (Manifold.halfLineMk u, topPoint q)) =
          space (q.1, q.2, 1 - u / 2) := by
        rw [B.ι_outCollar _ (by rw [hcoord]; linarith) _, hcoord, Tripod.coe_topPoint (by linarith)]
        simp only [space, core, offset, topVector, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, show 2 * (1 - u / 2) - 1 = 1 - u by ring,
          Tripod.profile_of_ge (show 1 / 2 ≤ 1 - u by linarith)]
      change B.σ (space (q.1, q.2, 1 - u / 2)) = _
      rw [← hι, B.σ_ι]

/-- The points of the star in the ball. -/
theorem mem_support_ballStar_iff (X : Fin n → C) (f : 𝟙_ C ⟶ (graph n).baseColour X 0 true)
    (w : ℤ) (x : B.W.carrier) :
    x ∈ (ballStar B X f w).graph.support ↔ (homeomorphClosedBall B x).1 ∈ figure n := by
  have hne : domain.Nonempty := ⟨(1 / 2, 1 / 2, 3 / 4), by norm_num [domain, offset]⟩
  have hread : ∀ p ∈ domain, (homeomorphClosedBall B (B.σ (space p))).1 =
      !₂[(space p).1, (space p).2.1, (space p).2.2] := fun p hp => by
    simp [homeomorphClosedBall, B.ι_σ (Tripod.space_mem_ball hp).le]
  have hend : ∀ i, (homeomorphClosedBall B (B.W.outEnd (mark X i).pt)).1 = tip i := fun i => by
    show !₂[_, _, _] = _
    rw [B.ι_outEnd, show (mark X i).pt = topPoint (1 / 2, place i) from rfl,
      Tripod.coe_topPoint (sq_place_le i).le]
    ext k
    fin_cases k <;> rfl
  have hstrand : ∀ i : Fin n, ∀ s ∈ Ico (0 : ℝ) 1,
      strand i s ∈ (diagram X f).support ∩ openCube ∧
        (homeomorphClosedBall B (B.σ (space (strand i s)))).1 = ((1 + s) / 2) • tip i := by
    intro i s hs
    have hm : strand i s ∈ (diagram X f).support ∩ openCube :=
      ⟨Or.inl (mem_iUnion.2 ⟨i, s, ⟨hs.1, hs.2.le⟩, rfl⟩),
        (diagram X f).strand_mem_openCube i s ⟨hs.1, hs.2.le⟩ fun e he => by
          have he' : e = true := (isFree_iff _).1 he
          subst he'
          simpa [level] using hs.2.ne⟩
    refine ⟨hm, ?_⟩
    rw [hread _ (support_diagram_subset X f hm)]
    have h2 : 2 * (3 / 4 + (1 - 3 / 4) * s) - 1 = (1 + s) / 2 := by ring
    ext k
    fin_cases k <;>
      simp [-one_div, space, core, offset, strand, vsegment, topVector, h2,
        Tripod.profile_of_ge (show 1 / 2 ≤ (1 + s) / 2 by linarith [hs.1])]
  have hplaque : ∀ q ∈ unitSquare, (homeomorphClosedBall B (B.σ (space (plaque q)))).1 =
      !₂[0, profile (q.2 / 2) * (3 / 4 * q.1 - 3 / 8),
        q.2 / 2 * cap 0 (3 / 4 * q.1 - 3 / 8)] := by
    intro q hq
    have hm : plaque q ∈ (diagram X f).support ∩ openCube :=
      ⟨Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩),
        (diagram X f).plaque_mem_openCube (0 : Fin 1) q hq⟩
    rw [hread _ (support_diagram_subset X f hm)]
    have h2 : 2 * (1 / 2 + 1 / 4 * q.2) - 1 = q.2 / 2 := by ring
    have h3 : 1 / 8 + 3 / 4 * q.1 - 1 / 2 = 3 / 4 * q.1 - 3 / 8 := by ring
    ext k
    fin_cases k <;> simp [-one_div, space, core, offset, plaque, flatPlaque, h2, h3]
  constructor
  · rintro ((h | ⟨x, ⟨p, hp, -⟩, -⟩) | ⟨x, ⟨p, ⟨i, rfl⟩, rfl⟩, rfl⟩)
    · obtain ⟨h', p, ⟨(hp | hp), hc⟩, rfl⟩ := mem_iUnion.1 h
      · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
        have hs1 : s < 1 := by
          have := hc.2.2
          simp only [ballStar, diagram, strand, vsegment] at this
          linarith
        refine Or.inr (mem_iUnion.2 ⟨i, (1 + s) / 2, ?_, ((hstrand i s ⟨hs.1, hs1⟩).2).symm⟩)
        constructor <;> linarith [hs.1]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        refine Or.inl ⟨(3 / 4 * q.1 - 3 / 8, q.2 / 2), ?_, (hplaque q hq).symm⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact hp.elim
    · refine Eq.mpr (congrArg (· ∈ figure n) (hend i)) ?_
      exact (mem_figure_of_mem_sphere (Tripod.norm_topVector (sq_place_le i).le)).2 ⟨i, rfl⟩
  · have hinj := fun {a b : B.W.carrier}
        (h : (homeomorphClosedBall B a).1 = (homeomorphClosedBall B b).1) =>
      (homeomorphClosedBall B).injective (Subtype.ext h)
    rintro (⟨⟨y, t⟩, ⟨hy, ht⟩, h⟩ | h)
    · simp only [mem_Icc] at hy ht
      have hq : ((y + 3 / 8) * (4 / 3), 2 * t) ∈ unitSquare :=
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, plaque ((y + 3 / 8) * (4 / 3), 2 * t),
        ⟨Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), _, hq, rfl⟩),
          (diagram X f).plaque_mem_openCube (0 : Fin 1) _ hq⟩, hinj ?_⟩))
      rw [← h]
      refine (hplaque _ hq).trans ?_
      rw [show (3 : ℝ) / 4 * ((y + 3 / 8) * (4 / 3)) - 3 / 8 = y by ring,
        show 2 * t / 2 = t by ring]
    · obtain ⟨i, l, hl, h⟩ := mem_iUnion.1 h
      rcases eq_or_lt_of_le hl.2 with h1 | h1
      · refine Or.inr ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hinj ?_⟩
        rw [← h, h1]
        exact (hend i).trans (one_smul ℝ _).symm
      · have hs : 2 * l - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith⟩
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, _, (hstrand i _ hs).1, hinj ?_⟩))
        rw [← h]
        exact (hstrand i _ hs).2.trans (by rw [add_sub_cancel, mul_div_cancel_left₀ l two_ne_zero])

/-- Off the star the ball is the sphere without the marks times `[0, 1)`. -/
theorem exists_homeomorph_compl_ballStar (X : Fin n → C)
    (f : 𝟙_ C ⟶ (graph n).baseColour X 0 true) (w : ℤ) :
    ∃ h : {x : (ballStar B X f w).toBordismB.carrier //
          x ∉ (ballStar B X f w).graph.support} ≃ₜ
        {p : (starSurface X).surface.carrier //
          p ∉ DGGPR.MarkedPoint.pt '' (starSurface X).marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = (ballStar B X f w).toBordismB.outEnd p.1 →
        h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨h, hh⟩ := (starConvex_figure (n := n)).exists_homeomorph_closedBall_sdiff'
    isClosed_figure (Or.inl Tripod.zero_mem_fan)
  have hmarks : ∀ p : (starSurface X).surface.carrier,
      p ∈ DGGPR.MarkedPoint.pt '' (starSurface X).marks ↔ p.1 ∈ figure n := fun p => by
    rw [mem_figure_of_mem_sphere (mem_sphere_zero_iff_norm.1 p.2)]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, Tripod.coe_topPoint (sq_place_le i).le⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, Subtype.ext ((Tripod.coe_topPoint (sq_place_le i).le).trans hi.symm)⟩
  let e₁ : {x : (ballStar B X f w).toBordismB.carrier //
        x ∉ (ballStar B X f w).graph.support} ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ figure n) :=
    { toFun := fun x => ⟨(homeomorphClosedBall B x.1).1, (homeomorphClosedBall B x.1).2,
        fun hx => x.2 ((mem_support_ballStar_iff B X f w x.1).2 hx)⟩
      invFun := fun y => ⟨(homeomorphClosedBall B).symm ⟨y.1, y.2.1⟩, fun hy => y.2.2 (by
        have := (mem_support_ballStar_iff B X f w _).1 hy
        rwa [Homeomorph.apply_symm_apply] at this)⟩
      left_inv := fun x => Subtype.ext ((homeomorphClosedBall B).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (by
        show ((homeomorphClosedBall B) ((homeomorphClosedBall B).symm _)).1 = y.1
        rw [Homeomorph.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp
        ((homeomorphClosedBall B).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((homeomorphClosedBall B).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  let e₂ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ figure n) × ↥(Ico (0 : ℝ) 1) ≃ₜ
      {p : (starSurface X).surface.carrier //
        p ∉ DGGPR.MarkedPoint.pt '' (starSurface X).marks} × ↥(Ico (0 : ℝ) 1) :=
    Homeomorph.prodCongr
      { toFun := fun p => ⟨⟨p.1, p.2.1⟩, fun hp => p.2.2 ((hmarks ⟨p.1, p.2.1⟩).1 hp)⟩
        invFun := fun p => ⟨p.1.1, p.1.2, fun hp => p.2 ((hmarks p.1).2 hp)⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val : Continuous (Subtype.val :
            ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → EuclideanSpace ℝ (Fin 3))).comp
            (continuous_subtype_val : Continuous (Subtype.val :
              {p : (starSurface X).surface.carrier //
                p ∉ DGGPR.MarkedPoint.pt '' (starSurface X).marks} →
                (starSurface X).surface.carrier)) }
      (Homeomorph.refl _)
  refine ⟨(e₁.trans h).trans e₂, fun x p hxp => ?_⟩
  have hx : (homeomorphClosedBall B x.1).1 = p.1.1 := by
    have hι : B.ι x.1 = (p.1.1 0, p.1.1 1, p.1.1 2) := by rw [hxp]; exact B.ι_outEnd p.1
    show !₂[(B.ι x.1).1, (B.ι x.1).2.1, (B.ι x.1).2.2] = p.1.1
    rw [hι]
    ext i
    fin_cases i <;> rfl
  have hmem := (e₁ x).2
  have e : e₁ x = ⟨p.1.1, hx ▸ hmem⟩ := Subtype.ext hx
  show e₂ (h (e₁ x)) = _
  rw [e, hh ⟨p.1.1, p.1.2, fun hp => p.2 ((hmarks p.1).2 hp)⟩]
  rfl

end FurtherTheory.BallStar

end
