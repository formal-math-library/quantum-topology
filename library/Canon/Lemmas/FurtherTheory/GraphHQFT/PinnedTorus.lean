/-
The torus with one marked point and a map to the circle.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedTorus
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedTrack
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# The torus with one marked point

The first angle is a map of the torus to the circle.  Off the marked point there are loops that it
carries to non-trivial loops.

## Main definitions

* `FurtherTheory.GraphHQFT.angle`: the first angle.
-/

open Set HQFT RibbonGraphB DefectTQFT.SurfaceModel
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Off any other point of the torus there is a loop that runs once around the first circle. -/
theorem exists_winding_loop {a b : UnitAddTorus (Fin 2)} (hab : b ≠ a) :
    ∃ β : Path b b, (∀ s, β s ≠ a) ∧ ∀ s, β s 0 = b 0 + ((s : ℝ) : UnitAddCircle) := by
  let β (k : ℤ) : Path b b :=
    { toFun := fun s => b + ![((s : ℝ) : UnitAddCircle), ((k * s : ℝ) : UnitAddCircle)]
      continuous_toFun := by
        refine continuous_const.add (continuous_pi fun j => ?_)
        fin_cases j
        · exact (AddCircle.continuous_mk' 1).comp continuous_subtype_val
        · exact (AddCircle.continuous_mk' 1).comp (by fun_prop)
      source' := by
        funext j
        fin_cases j <;> simp
      target' := by
        funext j
        fin_cases j <;> simp }
  by_cases h₀ : ∀ s, β 0 s ≠ a
  · exact ⟨β 0, h₀, fun _ => rfl⟩
  refine ⟨β 1, fun s h => ?_, fun _ => rfl⟩
  obtain ⟨s₀, h₀⟩ := not_forall_not.1 h₀
  have h₁ : b 1 + (((0 : ℤ) * s₀ : ℝ) : UnitAddCircle) = a 1 := congrFun h₀ 1
  have h₂ : b 1 + (((1 : ℤ) * s : ℝ) : UnitAddCircle) = a 1 := congrFun h 1
  have h₃ : b 0 + ((s : ℝ) : UnitAddCircle) = a 0 := congrFun h 0
  rw [Int.cast_zero, zero_mul, AddCircle.coe_zero, add_zero] at h₁
  rw [Int.cast_one, one_mul, h₁, add_eq_left] at h₂
  rw [h₂, add_zero] at h₃
  refine hab (funext fun j => ?_)
  fin_cases j
  exacts [h₃, h₁]

/-- The first angle of a point of the torus. -/
def angle : C(UnitAddTorus (Fin 2), Circle) :=
  ⟨fun m => (m 0).toCircle, by fun_prop⟩

/-- Off any point of the torus there are loops whose angle is not null-homotopic. -/
theorem exists_loop_angle {a : UnitAddTorus (Fin 2)} (b : ↥({a} : Set (UnitAddTorus (Fin 2)))ᶜ) :
    ∃ β : Path b b,
      ¬(β.map (angle.continuous.comp continuous_subtype_val)).Homotopic (.refl _) := by
  obtain ⟨β, hβ, h⟩ := exists_winding_loop (a := a) (b := b.1) b.2
  let β' : Path b b := ⟨⟨fun s => ⟨β s, hβ s⟩, β.continuous.subtype_mk _⟩, Subtype.ext β.source,
    Subtype.ext β.target⟩
  refine ⟨β', fun h₀ => ?_⟩
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (b.1 0 : UnitAddCircle)
  have h₁ := congrArg (Circle.fundamentalGroupEquiv (angle b) <| FundamentalGroup.fromPath ·)
    (Path.Homotopic.Quotient.eq.2 h₀)
  have h₂ := (Circle.fundamentalGroupEquiv_apply_eq_iff
    (β'.map (angle.continuous.comp continuous_subtype_val)) ⟨fun s => 2 * Real.pi * (θ + s),
      by fun_prop⟩ (fun s => ?_) 1).2 (by simp; ring)
  · have e := (map_one (Circle.fundamentalGroupEquiv (angle b))).symm.trans (h₁.symm.trans h₂)
    exact absurd (congrArg Multiplicative.toAdd e) (by decide)
  · have e : β s 0 = ((θ + s : ℝ) : UnitAddCircle) :=
      (h s).trans (hθ ▸ (AddCircle.coe_add 1 θ s).symm)
    change Circle.exp (2 * Real.pi * (θ + s)) = (β s 0).toCircle
    rw [e, AddCircle.toCircle_apply_mk, div_one]

/-- Points of the torus are joined off any other point. -/
theorem joined_off {a : UnitAddTorus (Fin 2)} (p b : ↥({a} : Set (UnitAddTorus (Fin 2)))ᶜ) :
    Joined p b := by
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    norm_num
  obtain ⟨δ, hδ⟩ : JoinedIn ({a} : Set (UnitAddTorus (Fin 2)))ᶜ p.1 b.1 :=
    Manifold.joinedIn_compl_finite (M := Manifold.FlatTorus 2) hE (finite_singleton a) p.2 b.2
      (PreconnectedSpace.connectedComponent_eq_univ p.1 ▸ mem_univ b.1)
  exact ⟨⟨⟨fun s => ⟨δ s, hδ s⟩, δ.continuous.subtype_mk _⟩, Subtype.ext δ.source,
    Subtype.ext δ.target⟩⟩

end FurtherTheory.GraphHQFT
