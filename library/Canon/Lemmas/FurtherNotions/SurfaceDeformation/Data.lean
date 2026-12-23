/-
Deformations of coloured ribbon diagrams over a surface through ribbon diagrams: the data of a
diagram, smooth families of data, and deformations with a real time.
-/
import Canon.RibbonGraph.Surface.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Deformations of ribbon diagrams over a surface

A deformation of a ribbon diagram over a surface lets everything move as long as it stays a
ribbon diagram on one coloured graph, as `RibbonGraphB.Diagram.IsDeformationStep` does over the
square: the ribbons may slide along the bases of the coupons and the coupons may be parametrised
anew on the way.

## Main definitions

* `FurtherNotions.RibbonGraphB.SurfaceDiagram.data`: a coloured graph with curves, framings and
  squares.
* `FurtherNotions.RibbonGraphB.SurfaceDiagram.ofData`: the diagram with given data.
* `FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep`: one smooth deformation through
  diagrams.

## Main results

* `FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep.exists_family`: a deformation can be
  given the real line as its time.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.RibbonGraphB.SurfaceDiagram

open FurtherNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- Curves `γ`, framings `ν` along them and squares `κ` in `M × ℝ` that depend smoothly on a time
in the set `T` of real numbers, jointly with the parameter. -/
structure IsSmoothFamily [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {m n : ℕ} (T : Set ℝ)
    (γ : Fin m → ℝ × ℝ → M × ℝ) (ν : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ)
    (κ : Fin n → ℝ × ℝ × ℝ → M × ℝ) : Prop where
  strand (r : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p => (γ r p).1) (T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (γ r p).2) (T ×ˢ univ)
  framing (r : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p =>
      (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) (T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (ν r p).2.2) (T ×ˢ univ)
  plaque (c : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p => (κ c p).1) (T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (κ c p).2) (T ×ˢ univ)

variable (C M) in
/-- A coloured ribbon graph with a curve and vectors along it for every ribbon and a square for
every coupon. -/
abbrev Data := Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → M × ℝ) ×
  (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → M × ℝ)

/-- The data at the time `t` of a family of curves, framings and squares on a coloured graph. -/
def dataAt {Γ : RibbonGraphB} (x : Γ.Colouring C) (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
    (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ) (t : ℝ) :
    Data C M :=
  ⟨Γ, x, fun r s => γ r (t, s), fun r s => ν r (t, s), fun c q => κ c (t, q)⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- What a ribbon diagram over a surface consists of, without the conditions: its coloured ribbon
graph, the curves and framings of its ribbons and the squares of its coupons. -/
def data (S : SurfaceDiagram U A B) : Data C M :=
  ⟨S.graph, S.colouring, S.strand, S.framing, S.plaque⟩

/-- The diagram with given data, if these are the data of a diagram. -/
def ofData (d : Data C M) (h : ∃ S : SurfaceDiagram U A B, S.data = d) :
    SurfaceDiagram U A B where
  graph := d.1
  colouring := d.2.1
  strand := d.2.2.1
  framing := d.2.2.2.1
  plaque := d.2.2.2.2
  boundary_covered := by obtain ⟨S, rfl⟩ := h; exact S.boundary_covered
  plaque_upward := by obtain ⟨S, rfl⟩ := h; exact S.plaque_upward
  strand_contMDiff := by obtain ⟨S, rfl⟩ := h; exact S.strand_contMDiff
  framing_contMDiff := by obtain ⟨S, rfl⟩ := h; exact S.framing_contMDiff
  plaque_contMDiff := by obtain ⟨S, rfl⟩ := h; exact S.plaque_contMDiff
  framing_independent := by obtain ⟨S, rfl⟩ := h; exact S.framing_independent
  plaque_immersion := by obtain ⟨S, rfl⟩ := h; exact S.plaque_immersion
  annular_periodic := by obtain ⟨S, rfl⟩ := h; exact S.annular_periodic
  strand_injective := by obtain ⟨S, rfl⟩ := h; exact S.strand_injective
  plaque_injective := by obtain ⟨S, rfl⟩ := h; exact S.plaque_injective
  strand_plaque := by obtain ⟨S, rfl⟩ := h; exact S.strand_plaque
  legs_attached := by obtain ⟨S, rfl⟩ := h; exact S.legs_attached
  strand_mem := by obtain ⟨S, rfl⟩ := h; exact S.strand_mem
  plaque_mem := by obtain ⟨S, rfl⟩ := h; exact S.plaque_mem
  free_end := by obtain ⟨S, rfl⟩ := h; exact S.free_end

/-- The diagram with given data has these data. -/
@[simp]
theorem data_ofData (d : Data C M) (h : ∃ S : SurfaceDiagram U A B, S.data = d) :
    (ofData d h).data = d :=
  rfl

/-- The diagram with the data of a diagram is this diagram. -/
theorem ofData_data (S : SurfaceDiagram U A B) : ofData S.data ⟨S, rfl⟩ = S :=
  rfl

/-- A ribbon diagram over a surface is determined by its data. -/
theorem data_injective : Function.Injective (data : SurfaceDiagram U A B → Data C M) := by
  intro S S' h
  have e : ofData S.data ⟨S, rfl⟩ = ofData S'.data ⟨S', rfl⟩ := by
    congr 1
  exact e

/-- The diagram `E'` over a surface is reached from the diagram `E` by one smooth deformation
through ribbon diagrams: there are curves `γ`, framings `ν` and squares `κ` on the coloured graph
of `E`, smooth jointly in a time `t ∈ [0, 1]` and the parameter, that form a ribbon diagram with
that coloured graph at every time, those of `E` at the time `0` and those of `E'` at the time
`1`. This is `RibbonGraphB.Diagram.IsDeformationStep` over a surface. -/
def IsDeformationStep (E E' : SurfaceDiagram U A B) : Prop :=
  ∃ (γ : Fin E.graph.ribbons → ℝ × ℝ → M × ℝ) (ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (κ : Fin E.graph.coupons → ℝ × ℝ × ℝ → M × ℝ),
    IsSmoothFamily (Icc 0 1) γ ν κ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ S : SurfaceDiagram U A B, S.data = dataAt E.colouring γ ν κ t) ∧
      E.data = dataAt E.colouring γ ν κ 0 ∧ E'.data = dataAt E.colouring γ ν κ 1

/-- A deformation through ribbon diagrams can be given the real line as its time. -/
theorem IsDeformationStep.exists_family {E E' : SurfaceDiagram U A B}
    (h : E.IsDeformationStep E') :
    ∃ (γ : Fin E.graph.ribbons → ℝ × ℝ → M × ℝ) (ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
      (κ : Fin E.graph.coupons → ℝ × ℝ × ℝ → M × ℝ),
      IsSmoothFamily univ γ ν κ ∧
        (∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt E.colouring γ ν κ t) ∧
        E.data = dataAt E.colouring γ ν κ 0 ∧ E'.data = dataAt E.colouring γ ν κ 1 := by
  obtain ⟨γ, ν, κ, hs, hS, h0, h1⟩ := h
  have hmem (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hclock : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hclock' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2)) (univ ×ˢ univ)
      (Icc 0 1 ×ˢ univ) := fun p _ => ⟨hmem p.1, mem_univ _⟩
  have hmaps' : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2)) (univ ×ˢ univ)
      (Icc 0 1 ×ˢ univ) := fun p _ => ⟨hmem p.1, mem_univ _⟩
  refine ⟨fun r p => γ r (Real.smoothTransition p.1, p.2),
    fun r p => ν r (Real.smoothTransition p.1, p.2),
    fun c p => κ c (Real.smoothTransition p.1, p.2),
    ⟨fun r => ⟨(hs.strand r).1.comp hclock.contMDiff.contMDiffOn hmaps,
      (hs.strand r).2.comp hclock.contDiffOn hmaps⟩,
    fun r => ⟨(hs.framing r).1.comp hclock.contMDiff.contMDiffOn hmaps,
      (hs.framing r).2.comp hclock.contDiffOn hmaps⟩,
    fun c => ⟨(hs.plaque c).1.comp hclock'.contMDiff.contMDiffOn hmaps',
      (hs.plaque c).2.comp hclock'.contDiffOn hmaps'⟩⟩,
    fun t => hS _ (hmem t), ?_, ?_⟩
  · simpa [dataAt, Real.smoothTransition.zero] using h0
  · simpa [dataAt, Real.smoothTransition.one] using h1

end FurtherNotions.RibbonGraphB.SurfaceDiagram

end
