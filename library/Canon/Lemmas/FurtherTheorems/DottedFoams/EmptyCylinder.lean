/-
The cylinder over the bifold with no points.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel

/-!
# The cylinder over no points

The cylinder over the bifold with no points has one instanton up to isomorphism.  It is regular and
of index zero.

## Main definitions

* `FurtherTheorems.DottedFoams.emptyCylinder`: the cylinder.

## Main results

* `FurtherTheorems.DottedFoams.emptyCylinder_isInstanton`,
  `FurtherTheorems.DottedFoams.emptyCylinder_isRegular`,
  `FurtherTheorems.DottedFoams.emptyCylinder_hasIndex_iff`: its instantons.
-/

open Set InstantonWeb InstantonWeb.EmptyModel

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The cylinder over the bifold with no points. -/
def emptyCylinder : CylinderCobordism baseData.metric baseData.perturbation baseData.metric
    baseData.perturbation (univ ×ˢ (∅ : Set NoPoints)) (univ ×ˢ univ) (univ ×ˢ ∅) :=
  GaugeAnalysis.WebProductCylinder.cobordism baseData.isOriented baseData.convex_domain _ _

/-- It has no chart. -/
theorem emptyCylinder_noIndex (i : emptyCylinder.atlas.Index) : False := i.2.elim

/-- There are no forms but zero. -/
theorem emptyCylinder_form_eq (u v : FrameOneForm emptyCylinder.atlas) : u = v :=
  funext fun i => (emptyCylinder_noIndex i).elim

variable (T : emptyCylinder.Triple)

/-- All triples are instantons. -/
theorem emptyCylinder_isInstanton : emptyCylinder.IsInstanton T := by
  have hA : ∀ {T₀ : Set ℝ} (e : ProductEnd emptyCylinder.metric baseMetric T₀)
      (α : MarkedConnection baseAtlas univ ∅) (T' : Set ℝ), e.IsAsymptotic T.1 α T' :=
    fun e α T' => ⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos,
      fun i => i.elim⟩
  exact ⟨⟨T.2.1.isConnection, fun i => i.elim⟩, ⟨T.2.2.isConnection, fun i => i.elim⟩,
    hA _ _ _, hA _ _ _, fun i => (emptyCylinder_noIndex i).elim, fun i => i.elim, fun i => i.elim⟩

/-- Every variation solves every linearised equation. -/
theorem emptyCylinder_solvesLinearized (u : FrameOneForm emptyCylinder.atlas)
    (v : FrameZeroForm emptyCylinder.atlas × FrameTwoForm emptyCylinder.atlas) :
    emptyCylinder.SolvesLinearized T u v :=
  ⟨fun i => (emptyCylinder_noIndex i).elim, fun i => (emptyCylinder_noIndex i).elim,
    fun i => i.elim, fun i => i.elim⟩

/-- Every form is a variation. -/
theorem emptyCylinder_mem_variations (u : FrameOneForm emptyCylinder.atlas) :
    u ∈ emptyCylinder.variations T := by
  have h := emptyCylinder_noIndex
  exact ⟨⟨fun i => (h i).elim, fun i => (h i).elim, fun i => (h i).elim, fun i => (h i).elim⟩,
    ⟨1, one_pos, fun i => i.elim⟩, ⟨1, one_pos, fun i => i.elim⟩⟩

/-- The instantons are regular. -/
theorem emptyCylinder_isRegular : emptyCylinder.IsRegular T := fun v _ =>
  ⟨0, emptyCylinder_mem_variations T 0, emptyCylinder_solvesLinearized T 0 v⟩

/-- Their index is zero. -/
theorem emptyCylinder_hasIndex_iff (d : ℤ) : emptyCylinder.HasIndex T d ↔ d = 0 := by
  constructor
  · rintro ⟨-, k, m, u, z, rfl, hl, -, -, hz, huniq⟩
    have hk : k = 0 := by
      by_contra h
      exact hl.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (emptyCylinder_form_eq _ _)
    have hm : m = 0 := by
      by_contra h
      obtain ⟨c, -, hc⟩ := huniq _ (hz ⟨0, Nat.pos_of_ne_zero h⟩)
      have any : ∀ c₁ : Fin m → ℝ, c₁ = c := fun c₁ =>
        hc c₁ ⟨0, emptyCylinder_mem_variations T 0, emptyCylinder_solvesLinearized T _ _⟩
      have := congrFun ((any 1).trans (any 0).symm) ⟨0, Nat.pos_of_ne_zero h⟩
      simp at this
    omega
  · rintro rfl
    have hi := emptyCylinder_isInstanton T
    exact ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩, 0, 0, Fin.elim0, Fin.elim0, by simp,
      linearIndependent_empty_type, fun j => j.elim0,
      fun r _ _ => by rw [emptyCylinder_form_eq r 0]; exact zero_mem _, fun j => j.elim0,
      fun y _ => ⟨Fin.elim0,
        ⟨0, emptyCylinder_mem_variations T 0, emptyCylinder_solvesLinearized T _ _⟩,
        fun c _ => funext fun j => j.elim0⟩⟩

/-- All marked connections are isomorphic. -/
theorem emptyCylinder_exists_isIso (c c' : MarkedConnection emptyCylinder.atlas
    (univ ×ˢ (univ : Set NoPoints)) (univ ×ˢ ∅)) : ∃ τ, c.IsIso c' τ := by
  have h := emptyCylinder_noIndex
  exact ⟨fun i => (h i).elim, ⟨fun i => (h i).elim, fun i => (h i).elim, fun i => (h i).elim⟩,
    fun i => (h i).elim, ⟨fun _ _ _ _ => 1, fun p => (h p.1).elim, fun p => (h p.1).elim,
      fun p => (h p.1).elim⟩⟩

end FurtherTheorems.DottedFoams

end
