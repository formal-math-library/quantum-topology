/-
Loops that generate the first homology of a solid torus.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Proofs.WindsOnce

/-!
# Loops that generate the first homology of a solid torus

The first homology of a solid torus, the product of a contractible space and the circle, is infinite
cyclic. A loop generates it if and only if it is homotopic to the core, run in one of the two
directions. So the closed paths beside the surface of a solid torus that wind once are those whose
loop generates the first homology.

## Main results

* `FirstHomology.circleEquiv_clsMap`: the class of a self-map of the circle is its degree.
* `FirstHomology.span_clsMap_eq_top_iff`: the loops that generate the first homology of a solid
  torus.
* `FurtherNotions.BoundaryStrings.SurfacePath.windsOnce_iff_span_clsMap_eq_top`: the closed paths that
  wind once.
-/

open CombinatorialMapB LatticeConjectures

namespace FirstHomology

/-- The class of a self-map of the circle is its degree. -/
theorem circleEquiv_clsMap (f : C(Circle, Circle)) :
    circleEquiv ℤ (clsMap ℤ f) = Circle.degree f := by
  rw [clsMap_eq, circleEquiv_apply, circleDeg_cls]
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  refine Winding.wn_eq _ (ℓ := fun t => F (2 * Real.pi * t)) (by fun_prop) (fun t => hF _) ?_
  have h := Circle.lift_add_two_pi F.continuous hF 0
  simpa [sub_eq_iff_eq_add'] using h

variable {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y]

/-- **A loop in a solid torus generates the first homology** if and only if it is homotopic to the
core, run in one of the two directions. -/
theorem span_clsMap_eq_top_iff (y : Y) (γ : C(Circle, Y × Circle)) :
    Submodule.span ℤ {clsMap ℤ γ} = ⊤ ↔ γ.Homotopic ⟨fun z => (y, z), by fun_prop⟩ ∨
      γ.Homotopic ⟨fun z => (y, z⁻¹), by fun_prop⟩ := by
  obtain ⟨y', hy'⟩ := id_nullhomotopic Y
  let E : H1 ℤ (Y × Circle) ≃ₗ[ℤ] ℤ := (H1equivOfHomotopyEquiv ℤ
    ⟨.snd, .prodMk (.const _ y') (.id _), (hy'.symm.comp (.refl .fst)).prodMk (.refl .snd),
      .refl _⟩).trans (circleEquiv ℤ)
  have hE : E (clsMap ℤ γ) = Circle.degree (.comp .snd γ) := by
    change circleEquiv ℤ (H1map ℤ .snd (clsMap ℤ γ)) = _
    rw [H1map_clsMap, circleEquiv_clsMap]
  have hinv : Circle.degree ⟨fun z => z⁻¹, continuous_inv⟩ = -1 := by
    simpa only [zpow_neg_one] using Circle.degree_zpow (-1)
  rw [← Submodule.map_eq_top_iff (e := E), Submodule.map_span, Set.image_singleton,
    Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
  change IsUnit (E (clsMap ℤ γ)) ↔ _
  rw [hE, Int.isUnit_iff]
  constructor
  · rintro (h | h)
    · exact Circle.homotopic_core_or_of_degree_eq_one (.refl _) y h
    · refine Circle.homotopic_core_or_of_degree_eq_one (.refl _) y
        (u := .comp ⟨fun z => z⁻¹, continuous_inv⟩ .snd) ?_
      rw [ContinuousMap.comp_assoc, Circle.degree_comp, hinv, h]
      rfl
  · rintro (h | h)
    · exact .inl ((Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl .snd).comp h)).trans
        Circle.degree_id)
    · exact .inr ((Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl .snd).comp h)).trans
        hinv)

end FirstHomology

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P} {X : Type*}
  [TopologicalSpace X] {S : LatticeIn L X} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q}

/-- **Winding once in terms of homology.** In a lattice that fills a solid torus a path just above
the surface winds once exactly when it is closed and the loop `γ` that runs along its edges
generates the first homology of the solid torus. -/
theorem SurfacePath.windsOnce_iff_span_clsMap_eq_top (C : SurfacePath S K i q) {l : List D}
    (hl : l = ((C.start :: C.inner).filter fun x => x.2.1 = false).map (·.1))
    (φ : X ≃ₜ region L S.outside) (e : X ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) :
    C.WindsOnce ↔ C.stop = C.start ∧ ∃ γ : C(Circle, X), RunsAlong L l (fun z => φ (γ z)) ∧
      Submodule.span ℤ {FirstHomology.clsMap ℤ ⟨fun z => e (γ z), by fun_prop⟩} = ⊤ := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  rw [C.windsOnce_iff_homotopic hl φ e]
  refine and_congr_right fun _ => exists_congr fun γ => and_congr_right fun _ => ?_
  have he : ∀ δ : C(Circle, Metric.closedBall (0 : ℂ) 1 × Circle),
      ContinuousMap.Homotopic ⟨fun z => e (γ z), by fun_prop⟩ δ ↔
        γ.Homotopic ⟨fun z => e.symm (δ z), by fun_prop⟩ := fun δ => by
    constructor <;> intro h
    · have h := (ContinuousMap.Homotopic.refl (⟨e.symm, e.symm.continuous⟩ : C(_, X))).comp h
      simp only [ContinuousMap.comp, ContinuousMap.coe_mk, Function.comp_def,
        e.symm_apply_apply] at h
      exact h
    · have h := (ContinuousMap.Homotopic.refl (⟨e, e.continuous⟩ : C(X, _))).comp h
      simp only [ContinuousMap.comp, ContinuousMap.coe_mk, Function.comp_def,
        e.apply_symm_apply] at h
      exact h
  rw [FirstHomology.span_clsMap_eq_top_iff 0, he, he]
  rfl

end FurtherNotions.BoundaryStrings
