/-
The plain pieces at a standard curl are two discs.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.LoopFoams
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The plain pieces at a standard curl

The plain piece that puts the loop of a standard curl in, or takes it out, is the strip over the
strand and the bowl of the membrane with the wall round it: two discs.

* `FoamCat.iUnion_hull_localPieces`: the points of the piece of a polygon step.
* `FoamCat.StandardCurl.support_cupTerm`, `FoamCat.StandardCurl.support_capTerm`: those of the two
  plain pieces.
* `FoamCat.StandardCurl.isSheetBeside_of_support`: a sheet beside a cup or cap.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.Triangulation

namespace FoamCat

/-- The points of the segments inside of a web. -/
def innerSupport (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  ⋃ s ∈ innerSegments U Γ, segment ℝ s.1 s.2.1

/-- A triangle at one height. -/
theorem hull_horizontal (a b c : ℝ × ℝ) (h : ℝ) :
    convexHull ℝ (Set.range ![(a, h), (b, h), (c, h)]) = convexHull ℝ {a, b, c} ×ˢ {h} := by
  have e : Set.range ![(a, h), (b, h), (c, h)] = ({a, b, c} : Set (ℝ × ℝ)) ×ˢ ({h} : Set ℝ) := by
    ext ⟨x, z⟩
    simp only [Set.mem_range, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
    · rintro ⟨rfl | rfl | rfl, rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [e, convexHull_prod, convexHull_singleton]

/-- **The points of the piece of a step round a polygon in the disc**: walls over the segments
inside and the membrane. -/
theorem iUnion_hull_localPieces {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)}
    {W : FoamBetween Γ Γ'} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ} (h : IsPolygonShaped W P C m)
    (hU : Convex ℝ U) (hP : ∀ j, P j ∈ U) (hC : C ∈ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') :
    ⋃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1) =
      innerSupport U Γ ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪ innerSupport U Γ' ×ˢ Set.Icc (1 / 2 : ℝ) 1 ∪
        (⋃ k, convexHull ℝ {P k, P (k + 1), C}) ×ˢ {(1 / 2 : ℝ)} := by
  obtain ⟨φ, hφ⟩ := h.exists_numbering
  have piece : (⋃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1)) =
      ⋃ t ∈ {t | ∀ i, (polygonVertex Γ Γ' P C t i).1 ∈ U},
        convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨p, ⟨t, r, hall, hp, -⟩, hx⟩
      obtain ⟨t, rfl⟩ := φ.surjective t
      rw [(hφ t).1] at hall
      rw [hp, (hφ t).1] at hx
      refine ⟨t, hall, convexHull_mono ?_ hx⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, hall, hx⟩
      refine ⟨(fun i => W.vertex (φ t) (i + 0), W.thickness (W.toFoam.facet (φ t))),
        ⟨φ t, 0, by rwa [(hφ t).1], rfl, rfl⟩, ?_⟩
      simpa only [(hφ t).1, add_zero] using hx
  rw [piece]
  refine subset_antisymm (Set.iUnion₂_subset fun t hall => ?_) ?_
  · simp only [Set.mem_ofPred_eq] at hall
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonVertex_lower] at hall ⊢
      obtain ⟨hp, hq⟩ := (fan_dichotomy hU (hΓ e) (Or.inr ⟨rfl, rfl⟩) 0 (1 / 2) j).1.1 hall
      intro x hx
      obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm] at h₁
      rw [segment_eq_Icc (by norm_num)] at h₂
      exact .inl (.inl ⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, hp, hq, rfl⟩, h₁⟩, h₂⟩)
    · rw [polygonVertex_upper] at hall ⊢
      obtain ⟨hp, hq⟩ := (fan_dichotomy hU (hΓ' e) (Or.inl ⟨rfl, rfl⟩) 1 (1 / 2) j).1.1 hall
      intro x hx
      obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm ℝ (1 : ℝ), segment_eq_Icc (by norm_num)] at h₂
      exact .inl (.inr ⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, hp, hq, rfl⟩, h₁⟩, h₂⟩)
    · rw [polygonVertex_membrane, hull_horizontal]
      exact fun x hx => .inr ⟨Set.mem_iUnion.2 ⟨j, hx.1⟩, hx.2⟩
  · rintro ⟨x, z⟩ ((⟨hx, hz⟩ | ⟨hx, hz⟩) | ⟨hx, hz⟩)
    · obtain ⟨s, ⟨e, hp, hq, rfl⟩, hs⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0
        (1 / 2) (show (x, z) ∈ _ from ⟨by rwa [segment_symm],
          by rwa [segment_eq_Icc (by norm_num)]⟩))
      refine Set.mem_iUnion₂.2 ⟨polygonLower Γ Γ' n (e, j), fun i => ?_,
        by rwa [polygonVertex_lower]⟩
      rw [polygonVertex_lower]
      exact (fan_dichotomy hU (hΓ e) (Or.inr ⟨rfl, rfl⟩) 0 (1 / 2) j).1.2 ⟨hp, hq⟩ i
    · obtain ⟨s, ⟨e, hp, hq, rfl⟩, hs⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1
        (1 / 2) (show (x, z) ∈ _ from ⟨hs,
          by rwa [segment_symm, segment_eq_Icc (by norm_num)]⟩))
      refine Set.mem_iUnion₂.2 ⟨polygonUpper Γ Γ' n (e, j), fun i => ?_,
        by rwa [polygonVertex_upper]⟩
      rw [polygonVertex_upper]
      exact (fan_dichotomy hU (hΓ' e) (Or.inl ⟨rfl, rfl⟩) 1 (1 / 2) j).1.2 ⟨hp, hq⟩ i
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion₂.2 ⟨polygonMembrane Γ Γ' j, fun i => ?_, ?_⟩
      · rw [polygonVertex_membrane]
        fin_cases i
        exacts [hP j, hP (j + 1), hC]
      · rw [polygonVertex_membrane, hull_horizontal]
        exact ⟨hj, hz⟩

/-- The continuous image of a compact convex body in the plane, one to one on it, is a disc. -/
theorem nonempty_homeomorph_ball {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set (ℝ × ℝ)}
    (hK : Convex ℝ K) (hc : IsCompact K) (hne : (interior K).Nonempty) {f : ℝ × ℝ → X}
    (hf : Continuous f) (hinj : Set.InjOn f K) :
    Nonempty (f '' K ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hne
    hc.isBounded
  rw [hc.isClosed.closure_eq] at hg
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f K hinj)
    ((hf.comp continuous_subtype_val).subtype_mk _)).symm.trans
    ((g.image K).trans (Homeomorph.setCongr hg))⟩

namespace StandardCurl

variable {N : ℕ}

/-- The distance of the strand from the left edge, as a function of the height in the plane. -/
noncomputable def strandGraph (y : ℝ) : ℝ := max 3 (max (4 - y) y)

/-- The strand in the disc. -/
noncomputable def strandLine : Set (ℝ × ℝ) := (fun y => (strandGraph y, y)) '' Set.Icc (0 : ℝ) 4

/-- The gauge of the pentagon about its centre. -/
noncomputable def loopGauge (w : ℝ × ℝ) : ℝ :=
  max w.1 (max ((w.1 + w.2) / 2) (max ((-2 * w.1 + w.2) / 2)
    (max ((-2 * w.1 - w.2) / 2) ((w.1 - w.2) / 2))))

/-- The rim of the pentagon. -/
def rim : Set (ℝ × ℝ) := {x | loopGauge (x - centre) = 1}

/-- The pentagon. -/
def plate : Set (ℝ × ℝ) := {x | loopGauge (x - centre) ≤ 1}

/-- The gauge is homogeneous. -/
theorem loopGauge_smul {t : ℝ} (ht : 0 ≤ t) (w : ℝ × ℝ) : loopGauge (t • w) = t * loopGauge w := by
  simp only [loopGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_max_of_nonneg _ _ ht]
  ring_nf

/-- The sublevel sets of the gauge are convex. -/
theorem convex_loopGauge_le (r : ℝ) : Convex ℝ {w | loopGauge w ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, loopGauge, max_le_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hx
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left p₁ ha, mul_le_mul_of_nonneg_left p₂ ha,
      mul_le_mul_of_nonneg_left p₃ ha, mul_le_mul_of_nonneg_left p₄ ha,
      mul_le_mul_of_nonneg_left p₅ ha, mul_le_mul_of_nonneg_left q₁ hb,
      mul_le_mul_of_nonneg_left q₂ hb, mul_le_mul_of_nonneg_left q₃ hb,
      mul_le_mul_of_nonneg_left q₄ hb, mul_le_mul_of_nonneg_left q₅ hb]

/-- **Every point is in the cone over a side**, with weights summing to the gauge. -/
theorem exists_cone (w : ℝ × ℝ) : ∃ k : Fin 5, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = loopGauge w ∧
    w = s • (corners k - centre) + t • (corners (k + 1) - centre) := by
  obtain ⟨u, v⟩ := w
  set g := loopGauge (u, v) with hg
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ : u ≤ g ∧ (u + v) / 2 ≤ g ∧ (-2 * u + v) / 2 ≤ g ∧
      (-2 * u - v) / 2 ≤ g ∧ (u - v) / 2 ≤ g := by
    have := le_refl g
    rw [hg] at this ⊢
    simpa only [loopGauge, max_le_iff] using this
  have cases5 : g = (u + v) / 2 ∨ g = (-2 * u + v) / 2 ∨ g = (-2 * u - v) / 2 ∨ g = (u - v) / 2 ∨
      g = u := by
    rw [hg]
    simp only [loopGauge]
    rcases max_choice u (max ((u + v) / 2) (max ((-2 * u + v) / 2)
      (max ((-2 * u - v) / 2) ((u - v) / 2)))) with e | e <;> rw [e]
    · simp
    rcases max_choice ((u + v) / 2) (max ((-2 * u + v) / 2)
      (max ((-2 * u - v) / 2) ((u - v) / 2))) with e | e <;> rw [e]
    · simp
    rcases max_choice ((-2 * u + v) / 2) (max ((-2 * u - v) / 2) ((u - v) / 2)) with e | e <;>
      rw [e]
    · simp
    rcases max_choice ((-2 * u - v) / 2) ((u - v) / 2) with e | e <;> rw [e] <;> simp
  rcases cases5 with e | e | e | e | e
  · refine ⟨0, u, g - u, ?_, by linarith, by ring, ?_⟩
    · linarith
    · simp [corners, centre, pentagon, intPoint, Prod.ext_iff]
      linarith
  · refine ⟨1, g + u, -u, ?_, ?_, by ring, ?_⟩
    · linarith
    · linarith
    · simp [corners, centre, pentagon, intPoint, Prod.ext_iff]
      linarith
  · refine ⟨2, -u, g + u, ?_, ?_, by ring, ?_⟩
    · linarith
    · linarith
    · simp [corners, centre, pentagon, intPoint, Prod.ext_iff]
      linarith
  · refine ⟨3, g - u, u, ?_, ?_, by ring, ?_⟩
    · linarith
    · linarith
    · simp [corners, centre, pentagon, intPoint, Prod.ext_iff]
      linarith
  · refine ⟨4, (g - v) / 2, (g + v) / 2, ?_, ?_, by ring, ?_⟩
    · linarith
    · linarith
    · simp [corners, centre, pentagon, intPoint, Prod.ext_iff]
      constructor <;> linarith

/-- A side of the pentagon is on its rim. -/
theorem segment_subset_rim (k : Fin 5) : segment ℝ (corners k) (corners (k + 1)) ⊆ rim := by
  intro x hx
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hx
  show loopGauge _ = 1
  refine le_antisymm ?_ ?_
  · simp only [loopGauge, max_le_iff]
    fin_cases k <;> simp [corners, centre, pentagon, intPoint] <;> (try constructor) <;>
      (try constructor) <;> (try constructor) <;> (try constructor) <;> linarith
  · simp only [loopGauge, le_max_iff]
    fin_cases k <;> simp [corners, centre, pentagon, intPoint] <;> first
      | exact Or.inl (by linarith)
      | exact Or.inr (Or.inl (by linarith))
      | exact Or.inr (Or.inr (Or.inl (by linarith)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))

/-- The sides cover the rim. -/
theorem rim_eq : rim = ⋃ k, segment ℝ (corners k) (corners (k + 1)) := by
  refine subset_antisymm (fun x hx => ?_) (Set.iUnion_subset segment_subset_rim)
  obtain ⟨k, s, t, hs, ht, hst, hw⟩ := exists_cone (x - centre)
  rw [show loopGauge (x - centre) = 1 from hx] at hst
  refine Set.mem_iUnion.2 ⟨k, s, t, hs, ht, hst, ?_⟩
  rw [sub_eq_iff_eq_add] at hw
  rw [hw, show t = 1 - s by linarith]
  module

/-- The fan about the centre covers the pentagon. -/
theorem plate_eq : plate = ⋃ k, convexHull ℝ {corners k, corners (k + 1), centre} := by
  refine subset_antisymm (fun x hx => ?_) (Set.iUnion_subset fun k => convexHull_min ?_ ?_)
  · obtain ⟨k, s, t, hs, ht, hst, hw⟩ := exists_cone (x - centre)
    have hst' : s + t ≤ 1 := hst ▸ hx
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have mem := (convex_convexHull ℝ ({corners k, corners (k + 1), centre} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![s, t, 1 - s - t]) (z := ![corners k, corners (k + 1), centre])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [Fin.sum_univ_three]; simp)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    rw [Fin.sum_univ_three] at mem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at mem
    rw [sub_eq_iff_eq_add] at hw
    convert mem using 1
    rw [hw]
    module
  · rintro y (rfl | rfl | rfl)
    · exact le_of_eq (segment_subset_rim k (left_mem_segment ℝ _ _))
    · exact le_of_eq (segment_subset_rim k (right_mem_segment ℝ _ _))
    · show loopGauge (centre - centre) ≤ 1
      simp [loopGauge]
  · intro x hx y hy a b ha hb hab
    have := convex_loopGauge_le 1 (show x - centre ∈ {w | loopGauge w ≤ 1} from hx)
      (show y - centre ∈ {w | loopGauge w ≤ 1} from hy) ha hb hab
    show loopGauge _ ≤ 1
    simp only [Set.mem_ofPred_eq] at this
    convert this using 2
    rw [show b = 1 - a by linarith]
    module

/-- The strand in the disc is three segments. -/
theorem strandLine_eq : strandLine = segment ℝ (intPoint (4, 0)) (intPoint (3, 1)) ∪
    segment ℝ (intPoint (3, 1)) (intPoint (3, 3)) ∪
      segment ℝ (intPoint (3, 3)) (intPoint (4, 4)) := by
  ext ⟨x, y⟩
  simp only [strandLine, Set.mem_image, Set.mem_Icc, Prod.mk.injEq, Set.mem_union,
    segment_eq_image', intPoint]
  constructor
  · rintro ⟨y, ⟨h₀, h₁⟩, rfl, rfl⟩
    by_cases a : y ≤ 1
    · refine .inl (.inl ⟨y, ⟨h₀, a⟩, ?_⟩)
      ext <;> norm_num [strandGraph]
      rw [max_eq_left (by linarith : y ≤ 4 - y), max_eq_right (by linarith : (3 : ℝ) ≤ 4 - y)]
      ring
    by_cases b : y ≤ 3
    · refine .inl (.inr ⟨(y - 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩)
      ext <;> norm_num [strandGraph]
      exact ⟨by linarith, b⟩
    · refine .inr ⟨y - 3, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> norm_num [strandGraph]
      rw [max_eq_right (by linarith : 4 - y ≤ y), max_eq_right (by linarith : (3 : ℝ) ≤ y)]
  · rintro ((⟨t, ⟨h₀, h₁⟩, ht⟩ | ⟨t, ⟨h₀, h₁⟩, ht⟩) | ⟨t, ⟨h₀, h₁⟩, ht⟩) <;>
      norm_num at ht <;> obtain ⟨rfl, rfl⟩ := ht <;> refine ⟨_, ⟨?_, ?_⟩, ?_, rfl⟩ <;>
      try linarith
    · rw [strandGraph, max_eq_left (by linarith : t ≤ 4 - t),
        max_eq_right (by linarith : (3 : ℝ) ≤ 4 - t)]
      ring
    · rw [strandGraph, max_eq_left (max_le (by linarith) (by linarith))]
    · rw [strandGraph, max_eq_right (by linarith : 4 - (3 + t) ≤ 3 + t),
        max_eq_right (by linarith : (3 : ℝ) ≤ 3 + t)]

/-- The segments inside of the standard strand. -/
theorem innerSupport_strand : innerSupport disc (strand.resolution 0) = strandLine := by
  rw [strandLine_eq]
  have plain : ∀ e, strand.IsPlain e := fun e d => d.elim0
  have seg : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 →
      segment ℝ (intPoint (strandPoints e)) (intPoint (strandPoints (e + 1))) ⊆
        innerSupport disc (strand.resolution 0) := fun e he => by
    obtain ⟨i, hit, hih, -⟩ := ResolutionPieces.exists_segment strand 0 (.inl e)
      (by simp [DrawnDiagram.pieceThickness, plain])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit]; exact ((inDisc_strand e).2 he).1
    · rw [hih]; exact ((inDisc_strand e).2 he).2
    · simp only [hit, hih]; exact hx
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset
    (Set.union_subset (seg 0 (by decide)) (seg 1 (by decide))) (seg 2 (by decide)))
  rintro _ ⟨i, hit, hih, rfl⟩
  show segment ℝ (strand.pieceTail (strand.pieceAt 0 i)) (strand.pieceHead (strand.pieceAt 0 i)) ⊆ _
  change strand.pieceTail (strand.pieceAt 0 i) ∈ disc at hit
  change strand.pieceHead (strand.pieceAt 0 i) ∈ disc at hih
  generalize strand.pieceAt 0 i = x at hit hih ⊢
  rcases x with e | ⟨d, -⟩
  · have h := (inDisc_strand e).1 ⟨hit, hih⟩
    change Fin 5 at e
    fin_cases e
    exacts [Set.subset_union_left.trans Set.subset_union_left,
      Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right,
      (h.1 rfl).elim, (h.2 rfl).elim]
  · exact d.elim0

/-- The segments inside of the smoothed standard curl are those of the strand and of the loop. -/
theorem innerSupport_curl (pos : Bool) :
    innerSupport disc ((curl pos).resolution 0) = strandLine ∪ rim := by
  rw [strandLine_eq, rim_eq]
  let c : Fin (curl pos).numCrossings := (0 : Fin 1)
  have hn := node_curl pos c
  have hmem : ∀ k : Fin 8, intPoint (nodePoints k) ∈ disc := fun k => by
    fin_cases k <;> simp [disc, roundDisc, intPoint, nodePoints] <;> norm_num
  have hth : ∀ k : Fin 8, (curl pos).pieceThickness 0 (.inr (c, k)) = ladderLabel 1 1 0 k :=
    fun k => pieceThickness_ladder (fun _ => rfl) 0 c k
  have cross : ∀ k : Fin 8, ladderLabel 1 1 0 k ≠ 0 →
      segment ℝ (intPoint (nodePoints (ladderSource k))) (intPoint (nodePoints (ladderTarget k))) ⊆
        innerSupport disc ((curl pos).resolution 0) := fun k hk => by
    obtain ⟨i, hit, hih, -⟩ :=
      ResolutionPieces.exists_segment (curl pos) 0 (.inr (c, k)) (by rwa [hth])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit, DrawnDiagram.pieceTail, Sum.elim_inr, hn]; exact hmem _
    · rw [hih, DrawnDiagram.pieceHead, Sum.elim_inr, hn]; exact hmem _
    · simp only [hit, hih, DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inr, hn]
      exact hx
  have plain : ∀ e : Fin 6, e = 1 ∨ e = 2 →
      segment ℝ (intPoint (curlPoints e)) (intPoint (curlPoints (e + 1))) ⊆
        innerSupport disc ((curl pos).resolution 0) := fun e he => by
    have hp : (curl pos).IsPlain e := fun d => by
      cases pos <;> rcases he with rfl | rfl <;> simp
    obtain ⟨i, hit, hih, -⟩ := ResolutionPieces.exists_segment (curl pos) 0 (.inl e)
      (by simp [DrawnDiagram.pieceThickness, hp])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit]; exact ((inDisc_curl pos e).2 (by rcases he with rfl | rfl <;> decide)).1
    · rw [hih]; exact ((inDisc_curl pos e).2 (by rcases he with rfl | rfl <;> decide)).2
    · simp only [hit, hih]; exact hx
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset (Set.union_subset
    (Set.union_subset (cross 1 (by decide)) (cross 3 (by decide))) (cross 6 (by decide)))
    (Set.iUnion_subset fun k => ?_))
  · rintro _ ⟨i, hit, hih, rfl⟩
    show segment ℝ ((curl pos).pieceTail ((curl pos).pieceAt 0 i))
      ((curl pos).pieceHead ((curl pos).pieceAt 0 i)) ⊆ _
    change (curl pos).pieceTail ((curl pos).pieceAt 0 i) ∈ disc at hit
    change (curl pos).pieceHead ((curl pos).pieceAt 0 i) ∈ disc at hih
    have hy := (curl pos).pieceThickness_pieceAt 0 i
    generalize (curl pos).pieceAt 0 i = x at hit hih hy ⊢
    have side : ∀ k : Fin 5, segment ℝ (corners k) (corners (k + 1)) ⊆
        segment ℝ (intPoint (4, 0)) (intPoint (3, 1)) ∪
          segment ℝ (intPoint (3, 1)) (intPoint (3, 3)) ∪
            segment ℝ (intPoint (3, 3)) (intPoint (4, 4)) ∪
          ⋃ j, segment ℝ (corners j) (corners (j + 1)) := fun k =>
      (Set.subset_iUnion (fun j => segment ℝ (corners j) (corners (j + 1))) k).trans
        Set.subset_union_right
    rcases x with e | ⟨d, k⟩
    · have h := (inDisc_curl pos e).1 ⟨hit, hih⟩
      have hp := (curl pos).isPlain_of_present 0 hy
      change Fin 6 at e
      fin_cases e
      · exact absurd (hp c) (by cases pos <;> simp)
      · exact side 1
      · exact side 2
      · exact absurd (hp c) (by cases pos <;> simp)
      · simp at h
      · simp at h
    · obtain rfl : d = c := Subsingleton.elim (α := Fin 1) d c
      rw [hth] at hy
      simp only [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inr, hn]
      fin_cases k
      exacts [side 3, Set.subset_union_left.trans' (Set.subset_union_left.trans
          Set.subset_union_left), side 4,
        Set.subset_union_left.trans' (Set.subset_union_right.trans Set.subset_union_left),
        absurd rfl hy, absurd rfl hy, Set.subset_union_left.trans' Set.subset_union_right, side 0]
  · fin_cases k
    exacts [cross 7 (by decide), plain 1 (.inl rfl), plain 2 (.inr rfl), cross 0 (by decide),
      cross 2 (by decide)]

/-- The pentagon read backwards is covered by the same fan. -/
theorem plate_eq_rev : plate = ⋃ k : Fin 5,
    convexHull ℝ {(corners ∘ Fin.rev) k, (corners ∘ Fin.rev) (k + 1), centre} := by
  have hk : ∀ k : Fin 5, (k + 1).rev + 1 = k.rev := by decide
  rw [plate_eq]
  refine (Set.iUnion_congr_of_surjective (fun k => (k + 1).rev) (by decide) fun k => ?_).symm
  rw [hk, Function.comp_apply, Function.comp_apply, Set.insert_comm]

/-- The bowl of the loop, unrolled about the centre, upwards or downwards as `σ` is one or minus
one. -/
noncomputable def bowlMap (σ : ℝ) (y : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (centre + (max 1 (loopGauge y))⁻¹ • y, 1 / 2 + σ * ((max 1 (loopGauge y) - 1) / 2))

/-- The wall round the rim on the side `σ` and the membrane. -/
def bowl (σ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  rim ×ˢ {z | σ * (z - 1 / 2) ∈ Set.Icc (0 : ℝ) (1 / 2)} ∪ plate ×ˢ {(1 / 2 : ℝ)}

/-- The bowl is the image of twice the pentagon. -/
theorem image_bowlMap {σ : ℝ} (hσ : σ * σ = 1) :
    bowlMap σ '' {y | loopGauge y ≤ 2} = bowl σ := by
  refine subset_antisymm (Set.image_subset_iff.2 fun y hy => ?_) ?_
  · have hy' : loopGauge y ≤ 2 := hy
    show bowlMap σ y ∈ bowl σ
    have hpos : 0 < max 1 (loopGauge y) := lt_max_of_lt_left one_pos
    have hg : loopGauge (centre + (max 1 (loopGauge y))⁻¹ • y - centre) =
        (max 1 (loopGauge y))⁻¹ * loopGauge y := by
      rw [add_sub_cancel_left, loopGauge_smul (inv_nonneg.2 hpos.le)]
    by_cases hle : loopGauge y ≤ 1
    · refine .inr ⟨?_, ?_⟩
      · show loopGauge _ ≤ 1
        simp only [bowlMap]
        rw [hg, max_eq_left hle, inv_one, one_mul]
        exact hle
      · show _ = _
        simp [bowlMap, max_eq_left hle]
    · have hlt := not_le.1 hle
      refine .inl ⟨?_, ?_⟩
      · show loopGauge _ = 1
        simp only [bowlMap]
        rw [hg, max_eq_right hlt.le, inv_mul_cancel₀ (by linarith : loopGauge y ≠ 0)]
      · show σ * _ ∈ Set.Icc (0 : ℝ) (1 / 2)
        simp only [bowlMap, max_eq_right hlt.le]
        rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
        exact ⟨by linarith, by linarith⟩
  · rintro ⟨x, z⟩ (⟨hx, hz⟩ | ⟨hx, hz⟩)
    · obtain ⟨hz₀, hz₁⟩ : σ * (z - 1 / 2) ∈ Set.Icc (0 : ℝ) (1 / 2) := hz
      set t := 1 + 2 * (σ * (z - 1 / 2)) with ht
      have hg : loopGauge (t • (x - centre)) = t := by
        rw [loopGauge_smul (by linarith), show loopGauge (x - centre) = 1 from hx, mul_one]
      refine ⟨t • (x - centre), show loopGauge _ ≤ 2 by rw [hg]; linarith, ?_⟩
      rw [bowlMap, hg, max_eq_right (by linarith), smul_smul, inv_mul_cancel₀ (by linarith),
        one_smul, add_sub_cancel]
      refine Prod.ext rfl ?_
      show 1 / 2 + σ * ((t - 1) / 2) = z
      rw [ht]
      linear_combination (z - 1 / 2) * hσ
    · obtain rfl : z = 1 / 2 := hz
      refine ⟨x - centre, ?_, ?_⟩
      · have : loopGauge (x - centre) ≤ 1 := hx
        show loopGauge _ ≤ 2
        linarith
      · rw [bowlMap, max_eq_left hx, inv_one, one_smul, add_sub_cancel]
        simp

/-- **The bowl is a disc.** -/
theorem isDisc_bowl {σ : ℝ} (hσ : σ * σ = 1) :
    IsPreconnected (bowl σ) ∧ Nonempty (bowl σ ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) ∧
      bowl σ ⊆ {p | p.1.1 < 2} := by
  have hg : Continuous loopGauge := by unfold loopGauge; fun_prop
  have hf : Continuous (bowlMap σ) :=
    (continuous_const.add (((continuous_const.max hg).inv₀ fun y =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id)).prodMk (by fun_prop)
  have hK : Convex ℝ {y : ℝ × ℝ | loopGauge y ≤ 2} := convex_loopGauge_le 2
  have hc : IsCompact {y : ℝ × ℝ | loopGauge y ≤ 2} := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 8).of_isClosed_subset
      (isClosed_le hg continuous_const) fun y hy => ?_
    have hy' : loopGauge y ≤ 2 := hy
    simp only [loopGauge, max_le_iff] at hy'
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le]
    obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hy'
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hne : (interior {y : ℝ × ℝ | loopGauge y ≤ 2}).Nonempty :=
    ⟨0, interior_maximal (t := {y | loopGauge y < 2}) (fun _ h => le_of_lt (a := loopGauge _) h)
      (isOpen_lt hg continuous_const) (by simp [loopGauge])⟩
  have hinj : Set.InjOn (bowlMap σ) {y | loopGauge y ≤ 2} := fun y _ y' _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hm : max 1 (loopGauge y) = max 1 (loopGauge y') := by
      have := congrArg (σ * ·) (add_left_cancel e₂)
      simp only [← mul_assoc, hσ, one_mul] at this
      linarith
    rw [hm] at e₁
    exact smul_right_injective (ℝ × ℝ) (inv_ne_zero (lt_max_of_lt_left one_pos).ne')
      (add_left_cancel e₁)
  rw [← image_bowlMap hσ]
  refine ⟨hK.isPreconnected.image _ hf.continuousOn, nonempty_homeomorph_ball hK hc hne hf hinj,
    ?_⟩
  rw [image_bowlMap hσ]
  rintro ⟨x, z⟩ (⟨hx, -⟩ | ⟨hx, -⟩)
  all_goals
    have h1 : loopGauge (x - centre) ≤ 1 := by first | exact le_of_eq hx | exact hx
    simp only [loopGauge, max_le_iff] at h1
    have := h1.1
    simp [centre, intPoint] at this
    show x.1 < 2
    linarith

/-- **The strip over the strand is a disc.** -/
theorem isDisc_strip :
    IsPreconnected (strandLine ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Nonempty ((strandLine ×ˢ Set.Icc (0 : ℝ) 1 : Set ((ℝ × ℝ) × ℝ)) ≃ₜ
        Metric.closedBall (0 : ℝ × ℝ) 1) ∧
      (strandLine ×ˢ Set.Icc (0 : ℝ) 1 : Set ((ℝ × ℝ) × ℝ)) ⊆ {p | 2 < p.1.1} := by
  let f : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => ((strandGraph p.1, p.1), p.2)
  have hf : Continuous f := by unfold f strandGraph; fun_prop
  have hK : Convex ℝ (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have e : f '' (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 1) = strandLine ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, z⟩
    simp only [f, strandLine, Set.mem_image, Set.mem_prod, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨y, _, ⟨hy, hz⟩, e, rfl⟩ => ⟨⟨y, hy, e⟩, hz⟩,
      fun ⟨⟨y, hy, e⟩, hz⟩ => ⟨y, z, ⟨hy, hz⟩, e, rfl⟩⟩
  rw [← e]
  refine ⟨hK.isPreconnected.image _ hf.continuousOn,
    nonempty_homeomorph_ball hK (isCompact_Icc.prod isCompact_Icc) ?_ hf fun p _ q _ h => ?_, ?_⟩
  · rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(2, 1 / 2), ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2
  · rintro _ ⟨p, -, rfl⟩
    show 2 < strandGraph p.1
    exact lt_max_of_lt_left (by norm_num)

/-- The dot of the strand is on it. -/
theorem strandDot_mem_strandLine : strandDot ∈ strandLine :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [strandGraph, strandDot]⟩

/-- **A piece that is the strip and a bowl is a sheet beside a cup or cap**, if the height `h` is on
the other side of the bowl. -/
theorem isSheetBeside_of_support {T : LocalTerm N} (hcoeff : T.coeff = 1) (hdots : T.dots = [])
    {σ h : ℝ} (hσ : σ * σ = 1) (hh : σ * (h - 1 / 2) < 0)
    (hT : T.support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl σ) :
    IsSheetBeside T h (strandLine ×ˢ Set.Icc (0 : ℝ) 1) (bowl σ) := by
  obtain ⟨-, eA, sA⟩ := isDisc_strip
  obtain ⟨-, eB, sB⟩ := isDisc_bowl hσ
  have apart : Disjoint (strandLine ×ˢ Set.Icc (0 : ℝ) 1) (bowl σ) :=
    Set.disjoint_left.2 fun p hp hp' => lt_asymm (α := ℝ) (sA hp) (sB hp')
  refine ⟨hcoeff, hdots, hT, apart, eA, eB,
    ⟨(strandDot, 0), ⟨strandDot_mem_strandLine, by norm_num⟩, rfl⟩,
    ⟨(strandDot, 1), ⟨strandDot_mem_strandLine, by norm_num⟩, rfl⟩, ?_⟩
  rintro ⟨x, z⟩ (⟨-, hz⟩ | ⟨-, hz⟩) rfl
  · exact hh.not_ge hz.1
  · simp [show z = 1 / 2 from hz] at hh

/-- What the standard resolutions are in the disc. -/
theorem isClearOutside_standard (pos : Bool) :
    IsClearOutside disc (strand.resolution 0) ∧ IsClearOutside disc ((curl pos).resolution 0) := by
  have hU := strictConvex_roundDisc (4 / 3, 2) (10 / 3)
  exact ⟨isClearOutside_resolution hU.convex ⟨_, centre_mem⟩ fitsDisc_strand
      (hasClearSegments_of_strictConvex hU fitsDisc_strand) 0,
    isClearOutside_resolution hU.convex ⟨_, centre_mem⟩ (fitsDisc_curl pos)
      (hasClearSegments_of_strictConvex hU (fitsDisc_curl pos)) 0⟩

/-- The corners are in the disc. -/
theorem corners_mem (k : Fin 5) : corners k ∈ disc :=
  interior_subset (hull_corners_subset (subset_convexHull ℝ _ ⟨k, rfl⟩)).1

/-- The plain cup is the strip over the strand and a bowl. -/
theorem support_cupTerm (pos : Bool) :
    (cupTerm (N := N) pos 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl 1 := by
  obtain ⟨h₁, h₂⟩ := isClearOutside_standard pos
  refine (iUnion_hull_localPieces (U := disc)
    (isPolygonShaped_polygonStep (isPolygonStep_standard pos) 1)
    (strictConvex_roundDisc _ _).convex corners_mem (interior_subset centre_mem) h₁ h₂).trans ?_
  rw [← plate_eq, innerSupport_strand, innerSupport_curl]
  ext ⟨x, z⟩
  simp only [bowl, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ((⟨h, h₀, h₁⟩ | ⟨h | h, h₀, h₁⟩) | h)
    exacts [.inl ⟨h, h₀, by linarith⟩, .inl ⟨h, by linarith, h₁⟩,
      .inr (.inl ⟨h, by linarith, by linarith⟩), .inr (.inr h)]
  · rintro (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩ | h)
    · rcases le_total z (1 / 2) with hz | hz
      exacts [.inl (.inl ⟨h, h₀, hz⟩), .inl (.inr ⟨.inl h, hz, h₁⟩)]
    · exact .inl (.inr ⟨.inr h, by linarith, by linarith⟩)
    · exact .inr h

/-- The plain cap is the strip over the strand and a bowl. -/
theorem support_capTerm (pos : Bool) :
    (capTerm (N := N) pos 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl (-1) := by
  obtain ⟨h₁, h₂⟩ := isClearOutside_standard pos
  refine (iUnion_hull_localPieces (U := disc)
    (isPolygonShaped_polygonStep (isPolygonStep_standard pos).symm 1)
    (strictConvex_roundDisc _ _).convex (fun k => corners_mem _) (interior_subset centre_mem) h₂
    h₁).trans ?_
  rw [← plate_eq_rev, innerSupport_strand, innerSupport_curl]
  ext ⟨x, z⟩
  simp only [bowl, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨h | h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩) | h)
    exacts [.inl ⟨h, h₀, by linarith⟩, .inr (.inl ⟨h, by linarith, by linarith⟩),
      .inl ⟨h, by linarith, h₁⟩, .inr (.inr h)]
  · rintro (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩ | h)
    · rcases le_total z (1 / 2) with hz | hz
      exacts [.inl (.inl ⟨.inl h, h₀, hz⟩), .inl (.inr ⟨h, hz, h₁⟩)]
    · exact .inl (.inl ⟨.inr h, by linarith, by linarith⟩)
    · exact .inr h

end StandardCurl

end FoamCat
