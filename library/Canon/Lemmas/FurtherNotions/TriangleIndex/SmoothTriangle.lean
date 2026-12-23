/-
Every class of Whitney triangles contains a smooth triangle.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.CLS.DiskModification
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy

/-!
# Smooth triangles

Of three closed sets without a common point let any two have flat charts.  Then every point has a
chart in which all three are convex, so a Whitney triangle is deformed through Whitney triangles to
one that is smooth on the whole closed disk.

## Main results

* `FurtherNotions.TriangleIndex.exists_smooth_triangle`: a smooth triangle in every class.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X}

/-- In a smaller chart a set is convex if it was so, and a closed set off the point is empty. -/
theorem exists_convexChart_of_notMem (hfl : HasFlatCharts (d := d) Tα Tβ) (hγ : IsClosed Tγ) {z : X}
    (hz : z ∉ Tγ) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, z ∈ χ.source ∧
      ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∃ L : Set (Fin d → ℂ), Convex ℝ L ∧
        ∀ w ∈ χ.source, w ∈ T ↔ χ w ∈ L := by
  obtain ⟨χ, hχ, hzχ, h⟩ := hfl.exists_convex z
  refine ⟨χ.restr Tγᶜ, restr_mem_maximalAtlas _ hχ hγ.isOpen_compl, ?_, ?_⟩
  · rw [χ.restr_source' _ hγ.isOpen_compl]
    exact ⟨hzχ, hz⟩
  · rw [χ.restr_source' _ hγ.isOpen_compl]
    rintro T (rfl | rfl | rfl)
    · obtain ⟨L, hL, hT⟩ := h true
      exact ⟨L, hL, fun w hw => hT w hw.1⟩
    · obtain ⟨L, hL, hT⟩ := h false
      exact ⟨L, hL, fun w hw => hT w hw.1⟩
    · exact ⟨∅, convex_empty, fun w hw => iff_of_false hw.2 id⟩

/-- A chart in which all three sets are convex. -/
theorem exists_convexChart (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hγ : IsClosed Tγ)
    (hno : Tα ∩ Tβ ∩ Tγ = ∅) (hαβ : HasFlatCharts (d := d) Tα Tβ)
    (hβγ : HasFlatCharts (d := d) Tβ Tγ) (hαγ : HasFlatCharts (d := d) Tα Tγ) (z : X) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, z ∈ χ.source ∧
      ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∃ L : Set (Fin d → ℂ), Convex ℝ L ∧
        ∀ w ∈ χ.source, w ∈ T ↔ χ w ∈ L := by
  by_cases h₁ : z ∈ Tγ
  swap
  · exact exists_convexChart_of_notMem hαβ hγ h₁
  by_cases h₂ : z ∈ Tβ
  · have h₃ : z ∉ Tα := fun h => (hno ▸ ⟨⟨h, h₂⟩, h₁⟩ : z ∈ (∅ : Set X))
    obtain ⟨χ, hχ, hz, h⟩ := exists_convexChart_of_notMem hβγ hα h₃
    exact ⟨χ, hχ, hz, fun T hT => h T (by simp only [mem_insert_iff] at hT ⊢; tauto)⟩
  · obtain ⟨χ, hχ, hz, h⟩ := exists_convexChart_of_notMem hαγ hβ h₂
    exact ⟨χ, hχ, hz, fun T hT => h T (by simp only [mem_insert_iff] at hT ⊢; tauto)⟩

/-- The three edges of the triangle and its three vertices, as closed sets of the disk. -/
def triangleFace : Fin 6 → Set ℂ :=
  ![{z | ‖z‖ = 1 ∧ 0 ≤ z.re}, {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0},
    {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im}, {-Complex.I}, {-1}, {Complex.I}]

/-- The faces are closed. -/
theorem isClosed_triangleFace (i : Fin 6) : IsClosed (triangleFace i) := by
  have hn : IsClosed {z : ℂ | ‖z‖ = 1} := isClosed_eq continuous_norm continuous_const
  have hr : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have hr' : IsClosed {z : ℂ | z.re ≤ 0} := isClosed_le Complex.continuous_re continuous_const
  have hi : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hi' : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  fin_cases i
  exacts [hn.inter hr, hn.inter (hr'.inter hi'), hn.inter (hr'.inter hi), isClosed_singleton,
    isClosed_singleton, isClosed_singleton]

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A map of the disk is a Whitney triangle when each face goes to its set. -/
theorem isWhitneyTriangle_iff_mapsTo {f : ℂ → X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hf : ∀ z : closedBall (0 : ℂ) 1, f z = u z) :
    IsWhitneyTriangle Tα Tβ Tγ x y v u ↔ ∀ i, MapsTo f (triangleFace i ∩ closedBall 0 1)
      ((![Tα, Tβ, Tγ, {x}, {y}, {v}] : Fin 6 → Set X) i) := by
  have key : ∀ {E : Set ℂ} {T : Set X}, MapsTo f (E ∩ closedBall 0 1) T ↔
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ E → u z ∈ T := fun {E T} =>
    ⟨fun h z hz => hf z ▸ h ⟨hz, z.2⟩, fun h z hz => hf ⟨z, hz.2⟩ ▸ h ⟨z, hz.2⟩ hz.1⟩
  constructor
  · rintro ⟨hx, hy, hv, hα, hβ, hγ⟩ i
    rw [key]
    fin_cases i
    exacts [fun z hz => hα z hz.1 hz.2, fun z hz => hβ z hz.1 hz.2.1 hz.2.2,
      fun z hz => hγ z hz.1 hz.2.1 hz.2.2, hx, hy, hv]
  · intro h
    exact ⟨key.1 (h 3), key.1 (h 4), key.1 (h 5), fun z h₁ h₂ => key.1 (h 0) z ⟨h₁, h₂⟩,
      fun z h₁ h₂ h₃ => key.1 (h 1) z ⟨h₁, h₂, h₃⟩, fun z h₁ h₂ h₃ => key.1 (h 2) z ⟨h₁, h₂, h₃⟩⟩

/-- **A smooth triangle in every class.** -/
theorem exists_smooth_triangle [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hγ : IsClosed Tγ) (hno : Tα ∩ Tβ ∩ Tγ = ∅)
    (hαβ : HasFlatCharts (d := d) Tα Tβ) (hβγ : HasFlatCharts (d := d) Tβ Tγ)
    (hαγ : HasFlatCharts (d := d) Tα Tγ) (ψ : TriangleClass Tα Tβ Tγ x y v) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle Tα Tβ Tγ x y v u),
      Quot.mk _ ⟨u, h⟩ = ψ ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (closedBall 0 1) := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  have hu' := (isWhitneyTriangle_iff_mapsTo (CLS.diskExtension_apply u)).1 hu
  obtain ⟨H, hH, hH1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ) (A := ∅)
    isClosed_closedBall isClosed_triangleFace isClosed_empty (fun z => by
      obtain ⟨χ, hχ, hz, h⟩ := exists_convexChart hα hβ hγ hno hαβ hβγ hαγ z
      have hpt : ∀ q : X, ∃ L : Set (Fin d → ℂ), Convex ℝ L ∧
          ∀ w ∈ χ.source, w ∈ ({q} : Set X) ↔ χ w ∈ L := fun q => by
        by_cases hq : q ∈ χ.source
        · exact ⟨{χ q}, convex_singleton _, fun w hw =>
            ⟨fun h => congrArg χ h, fun h => χ.injOn hw hq h⟩⟩
        · exact ⟨∅, convex_empty, fun w hw => iff_of_false (fun h => hq (h ▸ hw)) id⟩
      refine ⟨χ, hχ, hz, fun i => ?_⟩
      fin_cases i
      exacts [h _ (by simp), h _ (by simp), h _ (by simp), hpt x, hpt y, hpt v])
    (CLS.continuousOn_extension u) hu' (fun p hp => absurd hp.1 (notMem_empty p))
    (isCompact_closedBall (0 : ℂ) 1) subset_union_right
  have hcont : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => H q.1 q.2 :=
    hH.continuousOn.comp_continuous (f := fun q : unitInterval × closedBall (0 : ℂ) 1 =>
      ((q.1 : ℝ), (q.2 : ℂ))) (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
  have hW : ∀ t : unitInterval, IsWhitneyTriangle Tα Tβ Tγ x y v
      ⟨fun z => H t z, hcont.comp (Continuous.prodMk_right t)⟩ := fun t =>
    (isWhitneyTriangle_iff_mapsTo fun z => rfl).2 (hH.mapsTo t t.2)
  exact ⟨_, hW 1, (Quot.sound ⟨⟨⟨⟨_, hcont⟩, fun z =>
    (hH.zero z.2).trans (CLS.diskExtension_apply u z), fun z => rfl⟩, hW⟩⟩).symm,
    hH1.congr fun z hz => CLS.diskExtension_apply _ ⟨z, hz⟩⟩

end FurtherNotions.TriangleIndex
