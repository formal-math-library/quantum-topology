/-
The diagrams whose average is a band of a simple loop lie in the interior of an annular
neighbourhood of the loop.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Thickening
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.MarkedSurface.LoopBand

/-!
# Band diagrams in an open ring

A band diagram of a loop `L` is drawn in a closed annular neighbourhood of `L`, and its joining
arcs may touch the two boundary circles of the neighbourhood.  The surface is a plane near the
points of the diagram, so the neighbourhood can be enlarged there: a homeomorphism of the surface
moves the touching points of the boundary circles away from the loop and fixes the marked points
and a smaller annulus that contains the loop and the strands.  In the larger neighbourhood the
diagram lies in the interior.

## Main statements

* `FurtherNotions.LoopClass.exists_hasPush_of_isCompact`: a compact part of the boundary circle of a
  disc can be pushed out of the disc, away from a closed set, if the surface is a plane near it.
* `FurtherNotions.LoopClass.isDisk_sector`: the part of an annular neighbourhood over an arc of the
  circle is a disc.
* `FurtherNotions.LoopClass.exists_isOpenBandDiagram`: every band diagram lies in the interior of
  some annular neighbourhood of the loop.
-/

open Set Topology Real MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S]

/-! ### Pushing a part of a circle out of its disc -/

/-- A point of the boundary circle of a disc which has a planar chart and is not in a closed set
`T₀` has a neighbourhood whose points on the circle are moved out of the disc by a push which
fixes `T₀`. -/
theorem exists_hasPush_of_chart [T2Space S] {T₀ B C : Set S} (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hT₀ : IsClosed T₀) {y : S} (hy : y ∈ C) (hyT : y ∉ T₀)
    (e : OpenPartialHomeomorph S ℂ) (hye : y ∈ e.source) : ∃ U ∈ 𝓝 y, HasPush T₀ B C U := by
  obtain ⟨c, hc, hc0⟩ := hB.exists_isCircleParam hy
  have hπ := Real.pi_pos
  have hcπ : c π ≠ y := by
    rw [← hc0]
    intro h
    have h1 := hc.eq_of_abs_sub_lt h (by rw [sub_zero, abs_of_pos hπ]; linarith)
    linarith
  -- a round disc of the chart which avoids the closed set and the opposite point
  have hN : IsClosed (T₀ ∪ {c π}) := hT₀.union isClosed_singleton
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' (T₀ ∪ {c π})ᶜ :=
    ⟨e.map_source hye, by
      rw [mem_preimage, e.left_inv hye]
      exact fun h => h.elim hyT fun h => hcπ h.symm⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_inter_preimage_symm hN.isOpen_compl).mem_nhds hmem)
  have hQt : Metric.closedBall (e y) r ⊆ e.target := fun z hz => (hrsub hz).1
  have hφ := isDiscChart_of_chart e (isCompact_closedBall (e y) r) hQt
  have hGN : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, x ∉ T₀ ∪ {c π} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrsub hz).2
  have hGs : e.symm '' Metric.closedBall (e y) r ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hQt hz)
  have hGQ : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, e x ∈ Metric.closedBall (e y) r := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.right_inv (hQt hz)]
  have hV : IsOpen (e.symm '' Metric.ball (e y) r) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hQt)
  have hVG : e.symm '' Metric.ball (e y) r ⊆ e.symm '' Metric.closedBall (e y) r :=
    image_mono Metric.ball_subset_closedBall
  have hyV : y ∈ e.symm '' Metric.ball (e y) r := ⟨e y, Metric.mem_ball_self hr, e.left_inv hye⟩
  have hVball : ∀ x ∈ e.symm '' Metric.ball (e y) r, e x ∈ Metric.ball (e y) r := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.right_inv (hQt (Metric.ball_subset_closedBall hz))]
  have hfr : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, x ∉ e.symm '' Metric.ball (e y) r →
      e x ∈ frontier (Metric.closedBall (e y) r) := by
    intro x hx hxV
    rw [frontier_closedBall _ hr.ne', mem_sphere_iff_norm, ← dist_eq_norm]
    refine le_antisymm (Metric.mem_closedBall.1 (hGQ x hx)) (not_lt.1 fun hlt => ?_)
    exact hxV ⟨e x, Metric.mem_ball.2 hlt, e.left_inv (hGs hx)⟩
  -- the first exits of the circle from the disc, in both directions
  have hexit : ∀ c' : ℝ → S, Continuous c' → c' 0 = y → c' π = c π →
      ∃ τ ∈ Ioo 0 π, c' τ ∈ e.symm '' Metric.closedBall (e y) r ∧
        c' τ ∉ e.symm '' Metric.ball (e y) r ∧
        ∀ s ∈ Ico 0 τ, c' s ∈ e.symm '' Metric.ball (e y) r := by
    intro c' hc' h0 hπ'
    obtain ⟨τ, hτ, hτV, hτs⟩ := exists_first_exit hc' hV (h0 ▸ hyV) hπ.le
      (hπ' ▸ fun h => hGN _ (hVG h) (Or.inr rfl))
    have hτG : c' τ ∈ e.symm '' Metric.closedBall (e y) r := by
      have h1 : c' '' closure (Ico 0 τ) ⊆ closure (e.symm '' Metric.closedBall (e y) r) :=
        (image_closure_subset_closure_image hc').trans (closure_mono (by
          rintro _ ⟨s, hs, rfl⟩
          exact hVG (hτs s hs)))
      rw [closure_Ico hτ.1.ne, hφ.isCompact.isClosed.closure_eq] at h1
      exact h1 ⟨τ, ⟨hτ.1.le, le_rfl⟩, rfl⟩
    refine ⟨τ, ⟨hτ.1, lt_of_le_of_ne hτ.2 fun h => ?_⟩, hτG, hτV, hτs⟩
    rw [h, hπ'] at hτG
    exact hGN _ hτG (Or.inr rfl)
  obtain ⟨τ₁, hτ₁, h₁G, h₁V, h₁s⟩ := hexit c hc.continuous hc0 rfl
  obtain ⟨τ₂, hτ₂, h₂G, h₂V, h₂s⟩ := hexit (fun τ => c (-τ)) hc.neg.continuous
    (by simp [hc0]) (by
      have h := hc.periodic (-π)
      rw [← h]
      congr 1
      ring)
  have hV' : ∀ τ ∈ Ioo (-τ₂) τ₁, c τ ∈ e.symm '' Metric.ball (e y) r := by
    intro τ hτ
    rcases le_or_gt 0 τ with h | h
    · exact h₁s τ ⟨h, hτ.2⟩
    · have h' := h₂s (-τ) ⟨by linarith, by linarith [hτ.1]⟩
      simpa using h'
  have hG' : c '' Icc (-τ₂) τ₁ ⊆ e.symm '' Metric.closedBall (e y) r := by
    rintro _ ⟨τ, hτ, rfl⟩
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h]
      exact h₂G
    rcases hτ.2.eq_or_lt with h' | h'
    · rw [h']
      exact h₁G
    · exact hVG (hV' τ ⟨h, h'⟩)
  have hαβ : -τ₂ < τ₁ := by linarith [hτ₂.1, hτ₁.1]
  have hβ : τ₁ < -τ₂ + 2 * π := by linarith [hτ₂.2, hτ₁.2]
  have hne : e (c (-τ₂)) ≠ e (c τ₁) := fun h => by
    have h1 := hc.injOn hβ ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ (e.injOn (hGs h₂G) (hGs h₁G) h)
    linarith
  have hint : interior (Metric.closedBall (e y) r) = Metric.ball (e y) r :=
    interior_closedBall _ hr.ne'
  have hpush : HasPush T₀ B C (c '' Ioo (-τ₂) τ₁ \ {c (-τ₂)}) :=
    hφ.hasPush_arc (convex_closedBall _ _) ⟨e y, by rw [hint]; exact Metric.mem_ball_self hr⟩
      hB hBo hc hαβ hβ hG' (hfr _ h₂G h₂V) (hfr _ h₁G h₁V)
      (fun τ hτ => by rw [hint]; exact hVball _ (hV' τ hτ))
      (by rw [hint]; exact openSegment_subset_ball_of_ne (hGQ _ h₂G) (hGQ _ h₁G) hne)
      hT₀ ⟨le_rfl, hαβ.le⟩ fun x hx => absurd (Or.inl hx.1) (hGN x (hG' hx.2))
  refine ⟨(c '' Icc τ₁ (-τ₂ + 2 * π))ᶜ,
    (isCompact_Icc.image hc.continuous).isClosed.isOpen_compl.mem_nhds ?_,
    hpush.mono fun y' hy'U hy'C _ => ?_⟩
  · rintro ⟨τ, hτ, h⟩
    rw [← hc0] at h
    have h1 := hc.eq_of_abs_sub_lt h (abs_lt.2
      ⟨by linarith [hτ.1, hτ₁.1], by linarith [hτ.2, hτ₂.1]⟩)
    linarith [hτ.1, hτ₁.1]
  · rcases hc.subset_union hβ.le hy'C with h | h
    · refine ⟨h, fun h0 => ?_⟩
      obtain ⟨τ, hτ, rfl⟩ := h
      have h1 := hc.injOn hβ (Ioo_subset_Icc_self hτ) ⟨le_rfl, hαβ.le⟩ h0
      exact hτ.1.ne' h1
    · exact absurd h hy'U

/-- **Pushing a part of a circle out of its disc.**  Let `K` be a compact part of the boundary
circle of a disc with open interior, `T₀` a closed set that does not meet `K`, and let the points
of `K` have planar charts.  Then some homeomorphism fixes the points of `T₀`, enlarges the disc,
leaves every point of the circle fixed or moves it out of the disc, and moves the points of `K`
out of the disc. -/
theorem exists_hasPush_of_isCompact [T2Space S] {T₀ B C K : Set S} (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hT₀ : IsClosed T₀) (hK : IsCompact K) (hKC : K ⊆ C)
    (hKT : Disjoint K T₀) (hpl : ∀ y ∈ K, ∃ e : OpenPartialHomeomorph S ℂ, y ∈ e.source) :
    HasPush T₀ B C K :=
  hK.induction_on (p := HasPush T₀ B C) hasPush_empty
    (fun _ _ hst h => h.mono fun _ hy _ _ => hst hy) (fun _ _ hs ht => hs.union ht)
    fun y hy => by
      obtain ⟨e, he⟩ := hpl y hy
      obtain ⟨U, hU, h⟩ :=
        exists_hasPush_of_chart hB hBo hT₀ (hKC hy) (hKT.notMem_of_mem_left hy) e he
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩

/-! ### The discs of an annular neighbourhood -/

/-- A compact convex subset of the plane with nonempty interior is a disc, with its frontier as
the boundary circle. -/
theorem isDisk_of_convex {Q : Set ℂ} (hQc : Convex ℝ Q) (hQ : IsCompact Q)
    (hQi : (interior Q).Nonempty) : IsDisk Q (frontier Q) := by
  obtain ⟨h, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hQc hQi hQ.isBounded
  have h4 := isDisk_closedBall.image h.symm
  rwa [← h2, ← h3, ← image_comp, ← image_comp, h.symm_comp_self, image_id, image_id,
    hQ.isClosed.closure_eq] at h4

/-- The part of a closed annular neighbourhood over the arc of the angles of absolute value at
most `θ < π` is a disc.  Its boundary circle consists of the points over the two ends of the arc
and of the points on the boundary circles of the neighbourhood. -/
theorem isDisk_sector [T2Space S] {M L : Set S} {φ : Circle × ℝ → S}
    (hφ : IsAnnularNeighbourhood M L φ) {θ : ℝ} (h0 : 0 < θ) (hθ : θ < π) :
    IsDisk (φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ q.2 ∈ Icc (-1 : ℝ) 1})
      (φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧
        (|(q.1 : ℂ).arg| = θ ∨ |q.2| = 1)}) := by
  have harg : ∀ z ∈ Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1, (Circle.exp z.re : ℂ).arg = z.re := by
    intro z hz
    exact Circle.arg_exp (by linarith [hz.1.1]) (by linarith [hz.1.2])
  have hinv : ∀ q : Circle × ℝ, |(q.1 : ℂ).arg| ≤ θ → q.2 ∈ Icc (-1 : ℝ) 1 →
      (⟨(q.1 : ℂ).arg, q.2⟩ : ℂ) ∈ Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1 :=
    fun q h1 h2 => ⟨abs_le.1 h1, h2⟩
  have hfr : ∀ z, z ∈ frontier (Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1) ↔
      z ∈ Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1 ∧ (|z.re| = θ ∨ |z.im| = 1) := by
    intro z
    rw [Complex.frontier_reProdIm, frontier_Icc (show -θ ≤ θ by linarith),
      frontier_Icc (show (-1 : ℝ) ≤ 1 by norm_num), closure_Icc, closure_Icc, abs_eq h0.le,
      abs_eq zero_le_one]
    simp only [mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩)
      · exact ⟨⟨h1, by constructor <;> linarith⟩, Or.inr (Or.inr h2)⟩
      · exact ⟨⟨h1, by constructor <;> linarith⟩, Or.inr (Or.inl h2)⟩
      · exact ⟨⟨by constructor <;> linarith, h2⟩, Or.inl (Or.inr h1)⟩
      · exact ⟨⟨by constructor <;> linarith, h2⟩, Or.inl (Or.inl h1)⟩
    · rintro ⟨⟨h1, h2⟩, (h | h) | (h | h)⟩
      · exact Or.inr ⟨Or.inr h, h2⟩
      · exact Or.inr ⟨Or.inl h, h2⟩
      · exact Or.inl ⟨h1, Or.inr h⟩
      · exact Or.inl ⟨h1, Or.inl h⟩
  have hQ : IsDisk (Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1) (frontier (Icc (-θ) θ ×ℂ Icc (-1 : ℝ) 1)) := by
    refine isDisk_of_convex (((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm))
      (isCompact_Icc.reProdIm isCompact_Icc) ⟨0, ?_⟩
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨⟨by simpa using h0, by simpa using h0⟩, by norm_num⟩
  have hcont : ContinuousOn φ (univ ×ˢ Icc (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hφ.1.continuous
  have hinj : InjOn φ (univ ×ˢ Icc (-1 : ℝ) 1) := injOn_iff_injective.2 hφ.1.injective
  have h := hQ.image_of_injOn (ψ := fun z => φ (Circle.exp z.re, z.im))
    (hcont.comp (by fun_prop) fun z hz => ⟨mem_univ _, hz.2⟩) (by
      intro z hz w hw hzw
      have h1 := hinj (show (Circle.exp z.re, z.im) ∈ _ from ⟨mem_univ _, hz.2⟩)
        (show (Circle.exp w.re, w.im) ∈ _ from ⟨mem_univ _, hw.2⟩) hzw
      refine Complex.ext ?_ (congrArg Prod.snd h1)
      rw [← harg z hz, ← harg w hw]
      exact congrArg (fun q : Circle × ℝ => (q.1 : ℂ).arg) h1)
  convert h using 1
  · ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨_, hinv q h1 h2, by simp [Circle.exp_arg]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(Circle.exp z.re, z.im), ⟨?_, hz.2⟩, rfl⟩
      change |(Circle.exp z.re : ℂ).arg| ≤ θ
      rw [harg z hz]
      exact abs_le.2 hz.1
  · ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨_, (hfr _).2 ⟨hinv q h1 h2, h3⟩, by simp [Circle.exp_arg]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, h3⟩ := (hfr z).1 hz
      refine ⟨(Circle.exp z.re, z.im), ⟨?_, hz.2, ?_⟩, rfl⟩
      · change |(Circle.exp z.re : ℂ).arg| ≤ θ
        rw [harg z hz]
        exact abs_le.2 hz.1
      · change |(Circle.exp z.re : ℂ).arg| = θ ∨ |z.im| = 1
        rwa [harg z hz]

/-! ### Band diagrams in the interior of an annular neighbourhood -/

/-- The subset `D` of `S` is a band diagram of the loop `L` of the marked surface `(S, M)` in the
*interior* of the annular neighbourhood parametrised by `φ`: the strands are the parts of the
level circles of the heights `t j` over the angles of absolute value at least `θ`, and the joining
arcs `γ j`, from the end of the strand `j` over `-θ` to the end of the strand `σ j` over `θ`, lie
in the part of the open annulus over the angles of absolute value less than `θ'`, where
`θ < θ' < π`.  An arc meets the strands only at its end points, no arc crosses itself, and two
arcs cross at most once. -/
structure IsOpenBandDiagram (M L : Set S) (φ : Circle × ℝ → S) (θ θ' : ℝ) {k : ℕ}
    (t : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) (γ : Fin k → unitInterval → S) (D : Set S) :
    Prop where
  /-- The map `φ` parametrises an annular neighbourhood of the loop. -/
  isAnnularNeighbourhood : IsAnnularNeighbourhood M L φ
  /-- The half-width of the gap is positive. -/
  pos : 0 < θ
  /-- The arcs have room beside the gap. -/
  lt : θ < θ'
  /-- The arcs do not reach the angle `π`. -/
  lt_pi : θ' < π
  /-- The heights of the strands increase. -/
  strictMono : StrictMono t
  /-- The strands lie in the open annulus. -/
  mem_Ioo : ∀ j, t j ∈ Ioo (-1 : ℝ) 1
  /-- The set `D` is a curve diagram. -/
  isCurveDiagram : IsCurveDiagram M D
  /-- The joining arcs are continuous. -/
  continuous : ∀ j, Continuous (γ j)
  /-- No joining arc crosses itself. -/
  injective : ∀ j, Function.Injective (γ j)
  /-- The arc `j` begins at the end of the strand `j` over the angle `-θ`. -/
  arc_zero : ∀ j, γ j 0 = φ (Circle.exp (-θ), t j)
  /-- The arc `j` ends at the end of the strand `σ j` over the angle `θ`. -/
  arc_one : ∀ j, γ j 1 = φ (Circle.exp θ, t (σ j))
  /-- The joining arcs lie in an open sector of the open annulus. -/
  arc_mem : ∀ j s, γ j s ∈ φ '' {q | |(q.1 : ℂ).arg| < θ' ∧ q.2 ∈ Ioo (-1 : ℝ) 1}
  /-- The joining arcs meet the strands only at their end points. -/
  arc_strand : ∀ j s, γ j s ∈ φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} → s = 0 ∨ s = 1
  /-- Two joining arcs have at most one common point. -/
  subsingleton : ∀ i j, i ≠ j → (range (γ i) ∩ range (γ j)).Subsingleton
  /-- Two joining arcs cross transversally. -/
  transverse : ∀ i j, i ≠ j → Transverse M (range (γ i)) (range (γ j))
  /-- The diagram consists of the strands and of the joining arcs. -/
  eq_union : D = φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ∪ ⋃ j, range (γ j)

/-- **Band diagrams in the interior of an annular neighbourhood.**  Every band diagram of a loop
of a Hausdorff surface with a closed set of marked points lies in the interior of some larger
annular neighbourhood of the loop, which has the same strands. -/
theorem exists_isOpenBandDiagram [T2Space S] {M L : Set S} (hM : IsClosed M)
    {φ : Circle × ℝ → S} {θ : ℝ} {k : ℕ} {t : Fin k → ℝ} {σ : Equiv.Perm (Fin k)} {D : Set S}
    (h : IsBandDiagram M L φ θ t σ D) :
    ∃ (φ' : Circle × ℝ → S) (θ' : ℝ) (γ : Fin k → unitInterval → S),
      IsOpenBandDiagram M L φ' θ θ' t σ γ D := by
  obtain ⟨hφ, h0, hθ, ht, ht1, hD, γ, hγ, hγ2, hDeq⟩ := h
  have hinj : InjOn φ (univ ×ˢ Icc (-1 : ℝ) 1) := injOn_iff_injective.2 hφ.1.injective
  have hcont : ContinuousOn φ (univ ×ˢ Icc (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hφ.1.continuous
  have hclosed : ∀ A : Set (Circle × ℝ), IsClosed A → A ⊆ univ ×ˢ Icc (-1 : ℝ) 1 →
      IsCompact (φ '' A) := fun A hA hA1 =>
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset hA hA1).image_of_continuousOn
      (hcont.mono hA1)
  have harg : Continuous fun q : Circle × ℝ => |(q.1 : ℂ).arg| :=
    continuous_abs_arg.comp continuous_fst
  -- a level that bounds the heights of the strands
  obtain ⟨a, hat, ha0, ha1⟩ : ∃ a : ℝ, (∀ j, |t j| < a) ∧ 0 < a ∧ a < 1 := by
    have h1 : ∀ᶠ a in 𝓝[<] (1 : ℝ), ∀ j, |t j| < a := Filter.eventually_all.2 fun j =>
      Filter.mem_of_superset (Ioo_mem_nhdsLT (abs_lt.2 (ht1 j))) fun a ha => ha.1
    exact (h1.and (Ioo_mem_nhdsLT one_pos)).exists
  -- the disc that is enlarged
  set θ' := (θ + π) / 2 with hθ'
  have hθθ' : θ < θ' := by linarith
  have hθ'π : θ' < π := by linarith
  have hB := isDisk_sector hφ (h0.trans hθθ') hθ'π
  set B := φ '' {q | |(q.1 : ℂ).arg| ≤ θ' ∧ q.2 ∈ Icc (-1 : ℝ) 1}
  set C := φ '' {q | |(q.1 : ℂ).arg| ≤ θ' ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧
    (|(q.1 : ℂ).arg| = θ' ∨ |q.2| = 1)}
  have hBo : IsOpen (B \ C) := by
    have h1 : B \ C = φ '' univ ×ˢ Ioo (-1 : ℝ) 1 \
        φ '' {q | θ' ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ Icc (-1 : ℝ) 1} := by
      ext p
      constructor
      · rintro ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hqC⟩
        have hq3 : |(q.1 : ℂ).arg| ≠ θ' := fun h => hqC ⟨q, ⟨hq1, hq2, Or.inl h⟩, rfl⟩
        have hq4 : |q.2| ≠ 1 := fun h => hqC ⟨q, ⟨hq1, hq2, Or.inr h⟩, rfl⟩
        refine ⟨⟨q, ⟨mem_univ _, abs_lt.1 ((abs_le.2 hq2).lt_of_ne hq4)⟩, rfl⟩, ?_⟩
        rintro ⟨q', ⟨hq1', hq2'⟩, hqq'⟩
        rw [hinj ⟨mem_univ _, hq2'⟩ ⟨mem_univ _, hq2⟩ hqq'] at hq1'
        exact hq3 (le_antisymm hq1 hq1')
      · rintro ⟨⟨q, ⟨-, hq2⟩, rfl⟩, hq3⟩
        have hq4 : |(q.1 : ℂ).arg| < θ' :=
          not_le.1 fun h => hq3 ⟨q, ⟨h, Ioo_subset_Icc_self hq2⟩, rfl⟩
        refine ⟨⟨q, ⟨hq4.le, Ioo_subset_Icc_self hq2⟩, rfl⟩, ?_⟩
        rintro ⟨q', ⟨-, hq2', hq'⟩, hqq'⟩
        rw [hinj ⟨mem_univ _, hq2'⟩ ⟨mem_univ _, Ioo_subset_Icc_self hq2⟩ hqq'] at hq'
        exact hq'.elim hq4.ne (abs_lt.2 hq2).ne
    rw [h1]
    refine hφ.2.1.sdiff (hclosed _ ?_ fun q hq => ⟨mem_univ _, hq.2⟩).isClosed
    exact (isClosed_le continuous_const harg).inter (isClosed_Icc.preimage continuous_snd)
  -- the part of the boundary circles that the diagram touches, and the part that is fixed
  have hK : IsCompact (D ∩ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ |q.2| = 1}) := by
    refine hD.isCompact.inter_right (hclosed _ ?_ fun q hq =>
      ⟨mem_univ _, abs_le.1 hq.2.le⟩).isClosed
    exact (isClosed_le harg continuous_const).inter
      (isClosed_eq (continuous_abs.comp continuous_snd) continuous_const)
  have hT₀ : IsClosed (M ∪ φ '' univ ×ˢ Icc (-a) a) :=
    hM.union (hclosed _ (isClosed_univ.prod isClosed_Icc) (prod_mono_right
      (Icc_subset_Icc (by linarith) ha1.le))).isClosed
  have hmark : ∀ q : Circle × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → φ q ∉ M := fun q hq =>
    hφ.2.2.1.notMem_of_mem_left ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  have hKC : D ∩ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ |q.2| = 1} ⊆ C := by
    rintro _ ⟨-, q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨q, ⟨hq1.trans hθθ'.le, abs_le.1 hq2.le, Or.inr hq2⟩, rfl⟩
  have hKT : Disjoint (D ∩ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ |q.2| = 1})
      (M ∪ φ '' univ ×ˢ Icc (-a) a) := by
    rw [disjoint_left]
    rintro _ ⟨-, q, ⟨hq1, hq2⟩, rfl⟩ (hq | ⟨q', ⟨-, hq'⟩, hqq'⟩)
    · exact hmark q (abs_le.1 hq2.le) hq
    · rw [hinj ⟨mem_univ _, Icc_subset_Icc (by linarith) ha1.le hq'⟩
        ⟨mem_univ _, abs_le.1 hq2.le⟩ hqq'] at hq'
      linarith [abs_le.2 hq']
  obtain ⟨g, hgT, hgB, hgC, hgK⟩ := exists_hasPush_of_isCompact hB hBo hT₀ hK hKC hKT (by
    rintro _ ⟨hqD, q, ⟨hq1, hq2⟩, rfl⟩
    rcases hD.unmarked _ hqD (hmark q (abs_le.1 hq2.le)) with ⟨e, he, -⟩ | ⟨e, he, -⟩
    exacts [⟨e, he⟩, ⟨e, he⟩])
  have hfix : ∀ q : Circle × ℝ, |q.2| ≤ a → g (φ q) = φ q := fun q hq =>
    hgT _ (Or.inr ⟨q, ⟨mem_univ _, abs_le.1 hq⟩, rfl⟩)
  have hstrand : (g ∘ φ) '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} =
      φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} := by
    refine image_congr fun q hq => ?_
    obtain ⟨j, hj⟩ := hq.2
    exact hfix q (hj ▸ (hat j).le)
  refine ⟨g ∘ φ, θ', γ, ⟨g.isEmbedding.comp hφ.1, ?_, ?_, ?_⟩, h0, hθθ', hθ'π, ht, ht1, hD,
    fun j => (hγ j).1, fun j => (hγ j).2.1, fun j => ?_, fun j => ?_, fun j s => ?_,
    fun j s hs => (hγ j).2.2.2.2.2 s (hstrand ▸ hs), fun i j hij => (hγ2 i j hij).1,
    fun i j hij => (hγ2 i j hij).2, hstrand ▸ hDeq⟩
  · rw [image_comp]
    exact g.isOpenMap _ hφ.2.1
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hqM
    have h1 : g (φ q) = φ q := g.injective (hgT _ (Or.inl hqM))
    exact hmark q hq.2 (h1 ▸ hqM)
  · rw [← hφ.2.2.2]
    refine image_congr fun q hq => hfix q ?_
    rw [show q.2 = 0 from hq.2, abs_zero]
    exact ha0.le
  · exact (hγ j).2.2.1.trans (hfix _ (hat j).le).symm
  · exact (hγ j).2.2.2.1.trans (hfix _ (hat (σ j)).le).symm
  · obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := (hγ j).2.2.2.2.1 s
    have hsB : γ j s ∈ B := hq ▸ ⟨q, ⟨hq1.trans hθθ'.le, hq2⟩, rfl⟩
    obtain ⟨_, ⟨b, ⟨hb1, hb2⟩, rfl⟩, hb⟩ := hgB hsB
    refine ⟨b, ?_, hb⟩
    by_contra hbo
    have hb3 : |(b.1 : ℂ).arg| = θ' ∨ |b.2| = 1 := by
      by_contra! h1
      exact hbo ⟨hb1.lt_of_ne h1.1, abs_lt.1 ((abs_le.2 hb2).lt_of_ne h1.2)⟩
    -- a point of the boundary circle of the disc that is carried into the disc is fixed
    have h1 : φ b = γ j s := ((hgC _ ⟨b, ⟨hb1, hb2, hb3⟩, rfl⟩).resolve_right
      (not_not.2 (hb ▸ hsB))).symm.trans hb
    have h2 : b = q := hinj ⟨mem_univ _, hb2⟩ ⟨mem_univ _, hq2⟩ (h1.trans hq.symm)
    have h3 : φ b ∈ D ∩ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ |q.2| = 1} := by
      refine ⟨?_, b, ⟨h2 ▸ hq1, hb3.resolve_left fun h => ?_⟩, rfl⟩
      · rw [h1, hDeq]
        exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
      · rw [h2] at h
        exact (hq1.trans_lt hθθ').ne h
    exact hgK _ h3 (hKC h3) (hKT.notMem_of_mem_left h3) (hb ▸ hsB)

end FurtherNotions.LoopClass
