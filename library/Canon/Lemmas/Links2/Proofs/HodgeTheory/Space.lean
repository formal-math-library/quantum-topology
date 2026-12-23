/-
The complex manifold of finitely many charts on `ℂ^d`.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The manifold of an atlas

`HodgeRiemann.ChartAtlas ι d` consists of transition maps between copies of `ℂ^d` and a partition of
unity.  Gluing the copies gives a compact complex manifold, whose charts are the copies.

## Main definitions

* `Published2.Links.HodgeTheory.Space`: the manifold.
* `Published2.Links.HodgeTheory.Space.mk`: the point with given coordinates in a chart.
* `Published2.Links.HodgeTheory.Space.index`: the index of the preferred chart of a point.
-/

open HodgeRiemann Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HodgeTheory

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- Two points of charts are identified when the transition map sends one to the other. -/
@[instance_reducible]
def glueSetoid : Setoid (ι × (Fin d → ℂ)) where
  r p q := p.2 ∈ X.dom p.1 q.1 ∧ X.trans p.1 q.1 p.2 = q.2
  iseqv :=
    { refl := fun p => ⟨by rw [X.dom_self]; trivial, X.trans_self _ _⟩
      symm := fun {p q} h => by
        rw [← h.2]
        exact ⟨X.mapsTo p.1 q.1 h.1, X.inverse p.1 q.1 p.2 h.1⟩
      trans := fun {p q r} h h' => by
        rw [← h'.2]
        rw [← h.2] at h' ⊢
        have := X.cocycle q.1 p.1 r.1 _ (X.mapsTo p.1 q.1 h.1) h'.1
        rwa [X.inverse p.1 q.1 p.2 h.1] at this }

/-- The complex manifold that the charts cover. -/
def Space : Type := Quotient (glueSetoid X)

namespace Space

variable {X}

/-- The point with the coordinates `z` in the chart `σ`. -/
def mk (σ : ι) (z : Fin d → ℂ) : Space X := Quotient.mk (glueSetoid X) (σ, z)

theorem mk_eq_mk_iff {σ τ : ι} {z w : Fin d → ℂ} :
    (mk σ z : Space X) = mk τ w ↔ z ∈ X.dom σ τ ∧ X.trans σ τ z = w :=
  Quotient.eq (r := glueSetoid X)

theorem mk_trans {σ τ : ι} {z : Fin d → ℂ} (h : z ∈ X.dom σ τ) :
    (mk τ (X.trans σ τ z) : Space X) = mk σ z :=
  (mk_eq_mk_iff.2 ⟨h, rfl⟩).symm

theorem mk_injective (σ : ι) : Function.Injective (mk σ : (Fin d → ℂ) → Space X) := fun z w h => by
  simpa [X.trans_self] using (mk_eq_mk_iff.1 h).2

theorem mk_mem_range_iff {σ τ : ι} {z : Fin d → ℂ} :
    (mk σ z : Space X) ∈ range (mk τ) ↔ z ∈ X.dom σ τ :=
  ⟨fun ⟨_, hw⟩ => (mk_eq_mk_iff.1 hw.symm).1, fun h => ⟨_, mk_trans h⟩⟩

/-- The index of the preferred chart of a point. -/
def index (p : Space X) : ι := (Quotient.out p).1

theorem mem_range_mk_index (p : Space X) : p ∈ range (mk (X := X) p.index) :=
  ⟨(Quotient.out p).2, Quotient.out_eq p⟩

variable (X) in
/-- The chart `σ`, as a partial bijection. -/
def chart (σ : ι) : PartialEquiv (Space X) (Fin d → ℂ) where
  toFun := Function.invFun (mk σ)
  invFun := mk σ
  source := range (mk σ)
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := ⟨_, rfl⟩
  left_inv' _ h := Function.invFun_eq h
  right_inv' z _ := Function.leftInverse_invFun (mk_injective σ) z

theorem chart_mk (σ : ι) (z : Fin d → ℂ) : chart X σ (mk σ z) = z :=
  Function.leftInverse_invFun (mk_injective σ) z

theorem chart_mk_of_mem {σ τ : ι} {z : Fin d → ℂ} (h : z ∈ X.dom σ τ) :
    chart X τ (mk σ z) = X.trans σ τ z := by
  rw [← mk_trans h, chart_mk]

theorem source_symm_trans (σ τ : ι) : ((chart X σ).symm.trans (chart X τ)).source = X.dom σ τ :=
  Set.ext fun _ => ⟨fun h => mk_mem_range_iff.1 h.2, fun h => ⟨trivial, mk_mem_range_iff.2 h⟩⟩

variable (X) in
/-- The charts without the topology. -/
def core : ChartedSpaceCore (Fin d → ℂ) (Space X) where
  atlas := range (chart X)
  chartAt p := chart X p.index
  mem_chart_source := mem_range_mk_index
  chart_mem_atlas p := ⟨p.index, rfl⟩
  open_source := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    rw [source_symm_trans]
    exact X.isOpen_dom σ τ
  continuousOn_toFun := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    rw [source_symm_trans]
    exact (X.holomorphic σ τ).continuousOn.congr fun _ hz => chart_mk_of_mem hz

instance : TopologicalSpace (Space X) := (core X).toTopologicalSpace

instance : ChartedSpace (Fin d → ℂ) (Space X) := (core X).toChartedSpace

/-- The transition maps of the manifold are those of the atlas, so it is smooth over any field over
which they are. -/
theorem isManifold {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 (Fin d → ℂ)]
    (h : ∀ σ τ, ContDiffOn 𝕜 ∞ (X.trans σ τ) (X.dom σ τ)) :
    IsManifold 𝓘(𝕜, Fin d → ℂ) ∞ (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨_, ⟨σ, rfl⟩, rfl⟩ :
      ∃ c, ∃ hc : c ∈ (core X).atlas, e = (core X).openPartialHomeomorph c hc := by
    simpa [atlas, ChartedSpace.atlas, ChartedSpaceCore.toChartedSpace] using he
  obtain ⟨_, ⟨τ, rfl⟩, rfl⟩ :
      ∃ c, ∃ hc : c ∈ (core X).atlas, e' = (core X).openPartialHomeomorph c hc := by
    simpa [atlas, ChartedSpace.atlas, ChartedSpaceCore.toChartedSpace] using he'
  have hs : ∀ z, z ∈ (𝓘(𝕜, Fin d → ℂ).symm ⁻¹' (((core X).openPartialHomeomorph (chart X σ)
      ⟨σ, rfl⟩).symm ≫ₕ (core X).openPartialHomeomorph (chart X τ) ⟨τ, rfl⟩).source ∩
        range 𝓘(𝕜, Fin d → ℂ)) → z ∈ X.dom σ τ := fun z hz => by
    rw [← source_symm_trans]
    exact hz.1
  exact ((h σ τ).mono hs).congr fun z hz => chart_mk_of_mem (hs z hz)

/-- The manifold is a smooth real manifold. -/
instance : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Space X) :=
  isManifold fun σ τ => (X.holomorphic σ τ).restrict_scalars ℝ

/-- The manifold is a complex manifold. -/
instance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (Space X) :=
  isManifold X.holomorphic

end Space

end Published2.Links.HodgeTheory
