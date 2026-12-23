/-
Models of insertions exist.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.ChartChange
import Canon.Lemmas.Lasagna.GlTwo.Insert.CoreModel
import Canon.Lemmas.Lasagna.GlTwo.Insert.MiddleModel
import Canon.Lemmas.Lasagna.GlTwo.Insert.WholeSetup

/-!
# Existence of models

There are a radius of the core and of the cap that serve for every insertion: a good plan for them
has a model of every small enough size, the model of the core put into the middle chart.

## Main result

* `InsertPlan.exists_model`: the models.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

namespace InsertPlan

/-- **Models exist**: radii of a core and a cap serve for all plans. -/
theorem exists_model : ∃ ρ ε : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ S : InsertPlan D₁ D₂ D, S.IsGood ρ ε → ∀ b : ℝ, 0 < b →
      16 * b ≤ S.outerRadius none → ∃ M : S.Model ρ ε, M.size = b := by
  obtain ⟨Ω, Ωi, ρ, ε, hΩ, hΩi, hl, hr, hdet, hfar, hρ, hρ1, hε, hcore, hcap, hconv⟩ :=
    exists_coreModel
  refine ⟨ρ, min ε (1 / 2), hρ, hρ1, lt_min hε (by norm_num),
    (min_le_right _ _).trans (by norm_num), fun S hS b hb hbR => ?_⟩
  obtain ⟨J, Ji, hJ, hJi, hJl, hJr, -, hfix, hout, hin⟩ :=
    exists_middleModel hΩ hΩi hl hr hdet hfar hρ hρ1 hb hbR hS.middle_radius hS.core_lt
  have hball : ∀ y ∈ closedBall (0 : E4) 1, ‖y‖ ≤ 1 + 2 * S.flow.width := fun y hy => by
    linarith [mem_closedBall_zero_iff.1 hy, S.flow.width_pos]
  obtain ⟨Mc, hMc, hMc'⟩ := exists_implantChange S.middleChart
    ((ballChart_spec (D₂.ball none)).2.2.1.comp
      (fun y hy => ((S.middle.contDiffAt_coord hy.1).comp y (f := fun y => ((0 : ℝ), y))
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt) fun _ hy => hy.2)
    ((ContDiffOn.comp (g := fun z => S.middle.coordInv (0, z))
      (t := (S.middle.slice 0).target)
      (fun y hy => ((S.middle.contDiffAt_coordInv hy).comp y (f := fun y => ((0 : ℝ), y))
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
      ((ballChart_spec (D₂.ball none)).2.2.2.1.mono inter_subset_left) fun _ hy => hy.2))
    (fun y hy => hS.mem_source_middleChart (hball y hy))
    (by rintro _ ⟨y, hy, rfl⟩
        exact mem_ball_zero_iff.2 (hS.norm_middleChart_lt (hball y hy)))
    hJ hJi hJl hJr hS.bound_lt hfix
  exact ⟨{
    size := b
    coreMap := Ω
    middleMap := J
    view := S.view.trans Mc
    isWholeView :=
      ⟨fun x v hv hx => by rw [BallChange.trans_coord, hx, hMc 0 v hv],
        fun x hx => by rw [BallChange.trans_coord, hMc' 0 _ hx]⟩
    size_pos := hb
    size_le := hbR
    rho_pos := hρ
    rho_lt_one := hρ1
    cap_pos := lt_min hε (by norm_num)
    injective := LeftInverse.injective hl
    norm_lt_four := fun u hu => not_le.1 fun h => by
      rw [hfar u h, norm_sphereWise] at hu
      linarith
    core := hcore
    cap := fun w hw x hx => hcap w hw x (hx.trans_le (min_le_left _ _))
    cap_converse := fun u hu x hx => hconv u hu x (hx.trans_le (min_le_left _ _))
    outer := hout
    inner := hin }, rfl⟩

end InsertPlan

end Lasagna.GlTwo

end
