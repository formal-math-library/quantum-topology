/-
Open collars attached to a manifold in the proofs and in the library.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Port.Manifold.Open.CollarExtension
import Canon.Published2.OpenCollar.Charts

/-!
# A manifold with an open collar attached

The proofs attach to a topological manifold `M` with boundary the collar `∂M × [0, ∞)`, the library
attaches `∂M × [0, 1)`. The second manifold is an open subset of the first, with the same charts,
and the two are homeomorphic by a map that is the identity on `M`.

## Main statements

* `Published2.Links.OpenCollar.homeomorph`: the homeomorphism.
* `Published2.Links.OpenCollar.isOpenEmbedding_inclusion`: the open subset.
* `Published2.Links.OpenCollar.chart_inclusion`, `Published2.Links.OpenCollar.chartAt_inclusion`:
  its charts.
-/

open Set Topology

noncomputable section

namespace Published2.Links.OpenCollar

open Published2.OpenCollar (withOpenCollar extendChart)
open Port (OpenCollarExtension)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- In a topological manifold the boundary of the proofs is the official one. -/
theorem manifoldBoundary_eq (h : TopManifold.IsTopologicalManifold n M) :
    Port.manifoldBoundary n M = TopManifold.boundary n M :=
  h.boundary_eq_other.symm

/-- The official manifold with a collar lies in that of the proofs. -/
def inclusion (h : TopManifold.IsTopologicalManifold n M) (p : withOpenCollar n M) :
    OpenCollarExtension n M :=
  ⟨p.1, p.2.imp id fun hp => ⟨(manifoldBoundary_eq h).symm ▸ hp.1, hp.2.1⟩⟩

/-- The official manifold with a collar is an open subset of that of the proofs. -/
theorem isOpenEmbedding_inclusion (h : TopManifold.IsTopologicalManifold n M) :
    IsOpenEmbedding (inclusion h) := by
  have hc : Continuous (inclusion h) := continuous_subtype_val.subtype_mk _
  refine ⟨.of_comp hc continuous_subtype_val .subtypeVal, ?_⟩
  have : range (inclusion h) = {p | p.1.2 < 1} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.elim (fun hq => hq.trans_lt one_pos) fun hq => hq.2.2
    · intro hp
      exact ⟨⟨p.1, p.2.imp id fun hq => ⟨manifoldBoundary_eq h ▸ hq.1, hq.2, hp⟩⟩, rfl⟩
  rw [this]
  exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

/-- A chart of the manifold extended over the collar of the proofs is, on the official collar, the
official extension of the same chart. -/
theorem chart_inclusion (h : TopManifold.IsTopologicalManifold n M)
    (h' : Port.IsTopologicalManifoldWithBoundary n M)
    (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (p₀ : OpenCollarExtension n M) :
    (∀ p, OpenCollarExtension.chart h' Φ p₀ (inclusion h p) = extendChart Φ p) ∧
      inclusion h ⁻¹' (OpenCollarExtension.chart h' Φ p₀).source = (extendChart Φ).source :=
  ⟨fun _ => rfl, rfl⟩

/-- The charts of a topological manifold from which the proofs make those of the manifold with a
collar: some chart in the half-space at each point. -/
@[implicit_reducible]
def chosenCharts (h : Port.IsTopologicalManifoldWithBoundary n M) :
    ChartedSpace (EuclideanHalfSpace n) M where
  atlas := range fun x => (h.exists_chart x).choose
  chartAt x := (h.exists_chart x).choose
  mem_chart_source x := (h.exists_chart x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

/-- The charts that the proofs give the manifold with a collar are, on the official collar, the
charts that the official construction gives. -/
theorem chartAt_inclusion (h : TopManifold.IsTopologicalManifold n M)
    (h' : Port.IsTopologicalManifoldWithBoundary n M) (p q : withOpenCollar n M) :
    let _ := chosenCharts h'
    let _ := OpenCollarExtension.chartedSpace h'
    let _ := Published2.OpenCollar.chartedSpace n M
    chartAt (EuclideanSpace ℝ (Fin n)) (inclusion h p) (inclusion h q) =
      chartAt (EuclideanSpace ℝ (Fin n)) p q :=
  rfl

omit [NeZero n] in
/-- The second coordinate of a point of the collar of the proofs is not negative. -/
theorem nonneg (p : OpenCollarExtension n M) : 0 ≤ p.1.2 :=
  p.2.elim (fun h => h.ge) fun h => h.2

/-- The second coordinate of a point of the official collar lies in `[0, 1)`. -/
theorem mem_Ico (p : withOpenCollar n M) : p.1.2 ∈ Ico (0 : ℝ) 1 :=
  p.2.elim (fun h => ⟨h.ge, h.trans_lt one_pos⟩) fun h => h.2

/-- A topological manifold with the collar of the proofs is homeomorphic to the same manifold with
the official collar; the homeomorphism keeps the first coordinate and shortens the half-line. -/
def homeomorph (h : TopManifold.IsTopologicalManifold n M) :
    OpenCollarExtension n M ≃ₜ withOpenCollar n M where
  toFun p := ⟨(p.1.1, p.1.2 / (1 + p.1.2)), p.2.imp (fun hp => by simp [hp]) fun hp =>
    ⟨manifoldBoundary_eq h ▸ hp.1, div_nonneg hp.2 (by linarith [hp.2]),
      (div_lt_one (by linarith [hp.2])).2 (by linarith)⟩⟩
  invFun p := ⟨(p.1.1, p.1.2 / (1 - p.1.2)), p.2.imp (fun hp => by
    rw [show p.1.2 = 0 from hp, zero_div]) fun hp =>
    ⟨(manifoldBoundary_eq h).symm ▸ hp.1, div_nonneg hp.2.1 (by linarith [hp.2.2])⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    have := nonneg p
    field_simp
    ring))
  right_inv p := Subtype.ext (Prod.ext rfl (by
    have := (mem_Ico p).2
    have h1 : 1 - p.1.2 ≠ 0 := by linarith
    field_simp
    ring))
  continuous_toFun := by
    refine Continuous.subtype_mk ((by fun_prop : Continuous _).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) _
    linarith [nonneg p]
  continuous_invFun := by
    refine Continuous.subtype_mk ((by fun_prop : Continuous _).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) _
    linarith [(mem_Ico p).2]

/-- The homeomorphism is the identity on the manifold. -/
theorem homeomorph_incl (h : TopManifold.IsTopologicalManifold n M) (x : M) :
    (homeomorph h (OpenCollarExtension.incl n M x)).1 = (x, 0) :=
  Prod.ext rfl (zero_div _)

end Published2.Links.OpenCollar
