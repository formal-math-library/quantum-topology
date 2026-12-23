/-
The models of empty bigons and squares in the proofs and the official empty polygons.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.Links2.Proofs.PolygonModels.Disc

/-!
# Models of empty polygons

The proofs describe an empty bigon or square between two generators by a model: a disc chart with
the angles of its corners, a curve for every side, and the common points of the generators outside
the disc.  The official notion `FloerAnalysis.IsEmptyPolygon` is a condition on a domain.  The
official empty bigons and squares are the indicators of the models without basepoints inside.

## Main statements

* `Published2.Links.PolygonModels.isEmptyPolygon_one_iff`: empty bigons.
* `Published2.Links.PolygonModels.isEmptyPolygon_two_iff`: empty squares.
-/

open FloerAnalysis FloerAnalysis.Cells FloerAnalysis.NICE HeegaardFloer Metric Set
open SymmetricProductSpace (points)

noncomputable section

namespace Published2.Links.PolygonModels

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d k : ℕ}
  {P : CurvePair S d} {x y : SymmetricProductSpace S d} {w : Fin k → S} {f : S → ℤ}

omit [RiemannSurface S] in
/-- For basepoints off the curves, an empty polygon is a polygon domain that vanishes at them. -/
theorem isEmptyPolygon_iff (hw : ∀ i, w i ∈ P.off) {n : ℕ} :
    IsEmptyPolygon (P.circles false) (P.circles true) w n x y f ↔
      IsPolygonDomain (P.circles false) (P.circles true) n x y f ∧ ∀ i, f (w i) = 0 := by
  refine and_congr_right fun h => ⟨?_, fun h0 => ?_⟩
  · rintro ⟨φ, hφ, hφw⟩ i
    exact ((hφ (w i) (hw i) 0).1 ((hφw i 0).2 rfl)).symm
  · obtain ⟨φ, hφ⟩ := h.1
    exact ⟨φ, hφ, fun i n => (hφ (w i) (hw i) n).trans (by rw [h0])⟩

/-- A point off the curves is not on the boundary of an embedded polygon. -/
theorem notMem_image_closedBall_iff {C : DiscChart S} (h : P.IsPolygonDisc f C.param)
    (hf₁ : ∀ q ∈ P.off, q ∈ C.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ C.param '' closedBall 0 1 → f q = 0) {q : S} (hq : q ∈ P.off) :
    q ∉ C.param '' closedBall 0 1 ↔ f q = 0 := by
  refine ⟨hf₀ q hq, fun h0 ⟨ζ, hζ, hζq⟩ => ?_⟩
  rcases (mem_closedBall.1 hζ).lt_or_eq with h1 | h1
  · exact zero_ne_one (h0.symm.trans (hf₁ q hq ⟨ζ, h1, hζq⟩))
  · exact P.notMem_off_of_mem_frontier h.const (hζq ▸ h.mem_frontier h1) hq

/-- A function of the disc of a bigon model is an embedded polygon with two corners. -/
theorem isPolygonDisc_of_bigonModel (M : BigonModel (P.circles false) (P.circles true) x y)
    (hf : P.IsRegionConstant f) (hf₁ : ∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0) :
    P.IsPolygonDisc f M.chart.param ∧ {p : P.Crossing | P.IsCorner f p}.ncard = 2 := by
  have hT : ∀ a b : ℝ, arc a b ⊆ sphere (0 : ℂ) 1 := fun a b ζ hζ =>
    mem_sphere_zero_iff_norm.2 (norm_of_mem_arc hζ)
  have h := isPolygonDisc_of_sides M.chart hf hf₁ hf₀ fun ζ hζ => by
    rcases mem_arc_or_mem_arc M.φ₀ M.φ₁ (mem_sphere_zero_iff_norm.1 hζ) with h | h
    · exact ⟨false, M.i, _, hT _ _, h, M.side, M.side_open⟩
    · exact ⟨true, M.j, _, hT _ _, h, M.side', M.side_open'⟩
  have hu : ∀ ζ ∈ arc M.φ₀ M.φ₁, M.chart.param ζ ∈ P.union false := fun ζ hζ =>
    mem_iUnion.2 ⟨M.i, M.side ζ hζ⟩
  have hu' : ∀ ζ ∈ arc M.φ₁ (M.φ₀ + 2 * Real.pi), M.chart.param ζ ∈ P.union true := fun ζ hζ =>
    mem_iUnion.2 ⟨M.j, M.side' ζ hζ⟩
  have hc₀ : P.IsCornerAt f M.chart.param M.φ₀ :=
    isCornerAt_of_arcs h (A := M.φ₁ - 2 * Real.pi) (by linarith [M.lt']) M.lt (c := true)
      (by rwa [← Corners.arc_add_two_pi, sub_add_cancel]) hu
  have hc₁ : P.IsCornerAt f M.chart.param M.φ₁ :=
    isCornerAt_of_arcs h M.lt M.lt' (c := false) hu hu'
  refine ⟨h, (ncard_isCorner h (a := M.φ₀) (t := {M.φ₀, M.φ₁}) fun s => ?_).trans
    (Finset.card_pair M.lt.ne)⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    exacts [⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, hc₀⟩, ⟨⟨M.lt.le, M.lt'⟩, hc₁⟩]
  · rintro ⟨hs, hc⟩
    by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.2 with h1 | h1
    · exact not_isCornerAt_of_arc h ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), h1⟩ hu hc
    · exact not_isCornerAt_of_arc h ⟨h1, hs.2⟩ hu' hc

/-- A function of the disc of a square model is an embedded polygon with four corners. -/
theorem isPolygonDisc_of_squareModel (M : SquareModel (P.circles false) (P.circles true) x y)
    (hf : P.IsRegionConstant f) (hf₁ : ∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0) :
    P.IsPolygonDisc f M.chart.param ∧ {p : P.Crossing | P.IsCorner f p}.ncard = 4 := by
  obtain ⟨C, ⟨θ₀, θ₁, θ₂, θ₃, h01, h12, h23, h30⟩, _, _, R, _, _, _, i, j, k, l, _, _, s₀, s₂, s₁,
    s₃, o₀, o₂, o₁, o₃⟩ := M
  dsimp only at *
  have hT : ∀ a b : ℝ, arc a b ⊆ sphere (0 : ℂ) 1 := fun a b ζ hζ =>
    mem_sphere_zero_iff_norm.2 (norm_of_mem_arc hζ)
  have h : P.IsPolygonDisc f C.param := isPolygonDisc_of_sides C hf hf₁ hf₀ fun ζ hζ => by
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := exists_circlePoint_eq θ₀ (mem_sphere_zero_iff_norm.1 hζ)
    rcases le_total t θ₁ with h1 | h1
    · exact ⟨false, i, _, hT _ _, ⟨t, ⟨ht, h1⟩, rfl⟩, s₀, o₀⟩
    rcases le_total t θ₂ with h2 | h2
    · exact ⟨true, k, _, hT _ _, ⟨t, ⟨h1, h2⟩, rfl⟩, s₁, o₁⟩
    rcases le_total t θ₃ with h3 | h3
    · exact ⟨false, j, _, hT _ _, ⟨t, ⟨h2, h3⟩, rfl⟩, s₂, o₂⟩
    · exact ⟨true, l, _, hT _ _, ⟨t, ⟨h3, ht'.le⟩, rfl⟩, s₃, o₃⟩
  have u₀ : ∀ ζ ∈ arc θ₀ θ₁, C.param ζ ∈ P.union false := fun ζ hζ => mem_iUnion.2 ⟨i, s₀ ζ hζ⟩
  have u₁ : ∀ ζ ∈ arc θ₁ θ₂, C.param ζ ∈ P.union true := fun ζ hζ => mem_iUnion.2 ⟨k, s₁ ζ hζ⟩
  have u₂ : ∀ ζ ∈ arc θ₂ θ₃, C.param ζ ∈ P.union false := fun ζ hζ => mem_iUnion.2 ⟨j, s₂ ζ hζ⟩
  have u₃ : ∀ ζ ∈ arc θ₃ (θ₀ + 2 * Real.pi), C.param ζ ∈ P.union true := fun ζ hζ =>
    mem_iUnion.2 ⟨l, s₃ ζ hζ⟩
  have c₀ : P.IsCornerAt f C.param θ₀ :=
    isCornerAt_of_arcs h (A := θ₃ - 2 * Real.pi) (by linarith) h01 (c := true)
      (by rwa [← Corners.arc_add_two_pi, sub_add_cancel]) u₀
  have c₁ : P.IsCornerAt f C.param θ₁ := isCornerAt_of_arcs h h01 h12 (c := false) u₀ u₁
  have c₂ : P.IsCornerAt f C.param θ₂ := isCornerAt_of_arcs h h12 h23 (c := true) u₁ u₂
  have c₃ : P.IsCornerAt f C.param θ₃ := isCornerAt_of_arcs h h23 h30 (c := false) u₂ u₃
  refine ⟨h, (ncard_isCorner h (a := θ₀) (t := {θ₀, θ₁, θ₂, θ₃}) fun s => ?_).trans ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨⟨le_rfl, by linarith⟩, c₀⟩, ⟨⟨by linarith, by linarith⟩, c₁⟩,
        ⟨⟨by linarith, by linarith⟩, c₂⟩, ⟨⟨by linarith, by linarith⟩, c₃⟩]
    · rintro ⟨hs, hc⟩
      by_contra hne
      simp only [not_or] at hne
      obtain ⟨n0, n1, n2, n3⟩ := hne
      rcases lt_or_gt_of_ne n1 with h1 | h1
      · exact not_isCornerAt_of_arc h ⟨lt_of_le_of_ne hs.1 (Ne.symm n0), h1⟩ u₀ hc
      rcases lt_or_gt_of_ne n2 with h2 | h2
      · exact not_isCornerAt_of_arc h ⟨h1, h2⟩ u₁ hc
      rcases lt_or_gt_of_ne n3 with h3 | h3
      · exact not_isCornerAt_of_arc h ⟨h2, h3⟩ u₂ hc
      · exact not_isCornerAt_of_arc h ⟨h3, hs.2⟩ u₃ hc
  · have h02 := h01.trans h12
    simp [Finset.card_insert_of_notMem, h01.ne, h02.ne, (h02.trans h23).ne, h12.ne,
      (h12.trans h23).ne, h23.ne]

/-- A point that is on the boundary of an embedded polygon or outside is not in its interior. -/
theorem notMem_interior {C : DiscChart S} (h : P.IsPolygonDisc f C.param) {q : S}
    (hq : (∃ t, q = C.param (circlePoint t)) ∨ q ∉ C.param '' closedBall 0 1) :
    q ∉ interior (P.polygonSet f) := by
  rcases hq with ⟨t, rfl⟩ | hq
  · exact (h.mem_frontier (mem_sphere_zero_iff_norm.2 (norm_circlePoint t))).2
  · exact fun hi => hq (h.image_closedBall ▸ interior_subset hi)

/-- **Empty bigons.**  Between two generators, with basepoints off the curves, a function is an
official empty bigon exactly when there is a bigon model of the proofs without basepoints in its
disc such that the function is one inside the disc and zero outside. -/
theorem isEmptyPolygon_one_iff [PreconnectedSpace S]
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hw : ∀ i, w i ∈ P.off) :
    IsEmptyPolygon (P.circles false) (P.circles true) w 1 x y f ↔
      ∃ M : BigonModel (P.circles false) (P.circles true) x y,
        (∀ i, w i ∉ M.chart.param '' closedBall 0 1) ∧
        (∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
        ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  rw [isEmptyPolygon_iff hw]
  constructor
  · rintro ⟨h, h0⟩
    obtain ⟨⟨φ, hφ⟩, -, ⟨Φ⟩, -⟩ := id h
    have : Nonempty S := ⟨(Φ.symm ⟨0, mem_closedBall_self zero_le_one⟩ : S)⟩
    obtain ⟨M, hf₁, hf₀⟩ := P.exists_bigonModel_of_isEmptyPolygon h hx hy
    have hd := (isPolygonDisc_of_bigonModel M (P.isRegionConstant_of_isDomain hφ) hf₁ hf₀).1
    exact ⟨M, fun i => (notMem_image_closedBall_iff hd hf₁ hf₀ (hw i)).2 (h0 i), hf₁, hf₀⟩
  · rintro ⟨M, hMw, hf₁, hf₀⟩
    have : Nonempty S := ⟨M.chart.param 0⟩
    have hcl : ∀ c i, IsClosed (P.circles c i) := fun c i =>
      (isCompact_range ((P.isCurveFamily c).continuous i)).isClosed
    obtain ⟨u, hW, -, hφ, -⟩ := exists_singleton_bigon M (hcl false) (hcl true)
      (P.isCurveFamily false).disjoint (P.isCurveFamily true).disjoint P.dense_off hf₁ hf₀
    obtain ⟨hd, hn⟩ :=
      isPolygonDisc_of_bigonModel M (P.isRegionConstant_of_isDomain hφ) hf₁ hf₀
    refine ⟨isPolygonDomain_of_isPolygonDisc hd hn ⟨_, hφ⟩ fun q hq => notMem_interior hd ?_,
      fun i => hf₀ _ (hw i) (hMw i)⟩
    rw [M.points_eq, M.points_eq', Multiset.mem_cons, Multiset.mem_cons] at hq
    rcases hq with (hq | hq) | hq | hq
    exacts [Or.inl ⟨_, hq⟩, Or.inr (M.rest_notMem q hq), Or.inl ⟨_, hq⟩,
      Or.inr (M.rest_notMem q hq)]

/-- **Empty squares.**  Between two generators, with basepoints off the curves, a function is an
official empty square exactly when there is a square model of the proofs without basepoints in its
disc such that the function is one inside the disc and zero outside. -/
theorem isEmptyPolygon_two_iff [PreconnectedSpace S]
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hw : ∀ i, w i ∈ P.off) :
    IsEmptyPolygon (P.circles false) (P.circles true) w 2 x y f ↔
      ∃ M : SquareModel (P.circles false) (P.circles true) x y,
        (∀ i, w i ∉ M.chart.param '' closedBall 0 1) ∧
        (∀ q ∈ P.off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
        ∀ q ∈ P.off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  rw [isEmptyPolygon_iff hw]
  constructor
  · rintro ⟨h, h0⟩
    obtain ⟨⟨φ, hφ⟩, -, ⟨Φ⟩, -⟩ := id h
    have : Nonempty S := ⟨(Φ.symm ⟨0, mem_closedBall_self zero_le_one⟩ : S)⟩
    obtain ⟨M, hf₁, hf₀⟩ := P.exists_squareModel_of_isEmptyPolygon h hx hy
    have hd := (isPolygonDisc_of_squareModel M (P.isRegionConstant_of_isDomain hφ) hf₁ hf₀).1
    exact ⟨M, fun i => (notMem_image_closedBall_iff hd hf₁ hf₀ (hw i)).2 (h0 i), hf₁, hf₀⟩
  · rintro ⟨M, hMw, hf₁, hf₀⟩
    have : Nonempty S := ⟨M.chart.param 0⟩
    have hcl : ∀ c i, IsClosed (P.circles c i) := fun c i =>
      (isCompact_range ((P.isCurveFamily c).continuous i)).isClosed
    obtain ⟨u, hW, -, hφ, -⟩ := exists_singleton_square M (hcl false) (hcl true)
      (P.isCurveFamily false).disjoint (P.isCurveFamily true).disjoint P.dense_off hf₁ hf₀
    obtain ⟨hd, hn⟩ :=
      isPolygonDisc_of_squareModel M (P.isRegionConstant_of_isDomain hφ) hf₁ hf₀
    refine ⟨isPolygonDomain_of_isPolygonDisc hd hn ⟨_, hφ⟩ fun q hq => notMem_interior hd ?_,
      fun i => hf₀ _ (hw i) (hMw i)⟩
    rw [M.points_eq, M.points_eq'] at hq
    simp only [Multiset.mem_cons] at hq
    rcases hq with (hq | hq | hq) | hq | hq | hq
    exacts [Or.inl ⟨_, hq⟩, Or.inl ⟨_, hq⟩, Or.inr (M.rest_notMem q hq), Or.inl ⟨_, hq⟩,
      Or.inl ⟨_, hq⟩, Or.inr (M.rest_notMem q hq)]

end Published2.Links.PolygonModels

end
