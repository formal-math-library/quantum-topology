/-
Convergence of the branch points of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.FibrePowerSum
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters

/-!
# Convergence of the branch points

Let the domains of stable maps, marked by the fibres over three points of the sphere, converge to
the domain of a stable map.  Then the power sums of the branch points converge, in the coordinate
that takes the values `∞`, `0` and `1` at the three points.

## Main results

* `GromovWitten.FixedMaps.StableMap.tendsto_powerSum_branchPoints`
-/

open Filter Function OnePoint Polynomial Set StableMappingClass.Moduli Topology
open StableMappingClass.Moduli.CoverDiscs Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

namespace FixedMaps.StableMap

universe u

variable {g d : ℕ} {q : Fin 3 → OnePoint ℂ}

section Model

variable {C : StableNodalCurve g (0 + 3 * d)} {F : CoverDiscs C} {α : Type*} {l : Filter α}
  {w : α → Param F.crit C.nodes (0 + 3 * d)} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes (0 + 3 * d)} {hw₀ : ‖w₀‖ < 1 / 8} {hN : ∃ f P r, F.Normalises f P r}

/-- **The branch points converge** when model curves do that are marked by the fibres of maps over
`∞`, `0` and `1`. -/
theorem tendsto_powerSum_branchPoints_curve (hd : 0 < d) (hlim : Tendsto w l (𝓝 w₀))
    {φ : ∀ a, F.Carrier (w a) (hw a) → OnePoint ℂ}
    (hφ : ∀ᶠ a in l, IsFibreMap (F.curve (w a) hN (hw a)) standardTriple (φ a))
    {φ₀ : F.Carrier w₀ hw₀ → OnePoint ℂ} (h₀ : IsFibreMap (F.curve w₀ hN hw₀) standardTriple φ₀)
    (m : ℕ) :
    Tendsto (fun a => powerSum m
      ((branchPoints (unmarked (F.curve (w a) hN (hw a))) (φ a)).map coordinate)) l
        (𝓝 (powerSum m ((branchPoints (unmarked (F.curve w₀ hN hw₀)) φ₀).map coordinate))) := by
  classical
  obtain ⟨s, s₀, Φ, Φ₀, hΦ, hΦ₀, hs', hcore⟩ :=
    h₀.exists_tendsto hlim hd injective_standardTriple rfl hφ
  have hpolar : ∀ {w : Param F.crit C.nodes (0 + 3 * d)} {hw : ‖w‖ < 1 / 8}
      {s : Fin (0 + 3 * d) → ℂ} {Φ : F.Carrier w hw → ℂ}, IsPolarFunction (F.curve w hN hw)
        (fun i P => s i / (markCoord F w hw i P - w.2.2 i)) Φ →
      IsPolarFunction (F.curve w hN hw) (fun i P => polarPart X (s i) (taylorCoord 1 1 (w.2.2 i))
        (markCoord F w hw i P)) Φ := fun h => by simpa [polarPart, taylorCoord] using h
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto (F := F) hlim (N := 1) one_pos (m := 1)
    (Q := fun _ _ => X) (Q₀ := fun _ => X) (fun _ _ => natDegree_X.le) (fun _ => natDegree_X.le)
    (fun _ _ => tendsto_const_nhds) hs' (c := fun _ _ => 1) (c₀ := fun _ => 1)
    (fun _ _ => tendsto_const_nhds) fun _ => one_ne_zero
  set y := F.collarPoint (.inl ⟨0, F.crit_pos⟩)
  have hy : ∀ i, markCore F w₀ hw₀ i ≠ y := fun i => markCore_ne_collarPoint
  have key := h.tendsto_powerSum_branchDivisor (μ := fun _ => 1) (fun _ => one_pos)
    (Eventually.of_forall fun _ _ => ⟨monic_X, natDegree_X, eval_X⟩)
    (fun _ => ⟨monic_X, natDegree_X, eval_X⟩) (fun _ _ => tendsto_const_nhds) hs'
    (k := fun _ _ _ => 1) (k₀ := fun _ _ => 1) one_pos
    (Eventually.of_forall fun a i ζ => by simp [taylorCoord]) (fun i ζ => by simp [taylorCoord])
    (Eventually.of_forall fun _ _ => differentiableOn_const 1)
    (fun _ => ⟨differentiableOn_const 1, one_ne_zero⟩)
    (fun _ V hV _ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV⟩)
    (hΦ.mono fun a ha => hpolar ha.isPolarFunction) (hpolar hΦ₀.isPolarFunction) hy (hcore y hy) m
  rw [h₀.powerSum_branchPoints (i := 0) rfl hΦ₀.eq_zero_iff
    (hasMarkPoles_of_simple_polarPart (hpolar hΦ₀.isPolarFunction)) hΦ₀.apply_eq]
  refine (key.sub_const _).congr' ?_
  filter_upwards [hφ, hΦ] with a h₁ h₂ using (h₁.powerSum_branchPoints (i := 0) rfl h₂.eq_zero_iff
    (hasMarkPoles_of_simple_polarPart (hpolar h₂.isPolarFunction)) h₂.apply_eq m).symm

end Model

/-- A curve isomorphic to the domain with marked fibres carries the map, with the same branch
points. -/
theorem IsFibreCurve.exists_isFibreMap_of_isomorphic {f : StableMap g 0 d}
    {C D : StableNodalCurve g (0 + 3 * d)} (h : IsFibreCurve f q C) (hD : Isomorphic D C) :
    ∃ φ : D.carrier → OnePoint ℂ, IsFibreMap D q φ ∧
      branchPoints (unmarked D) φ = branchPoints f.curve f.toFun := by
  obtain ⟨e, he, -, hφ⟩ := h.exists_isFibreMap
  obtain ⟨e', he'⟩ := hD
  exact ⟨_, hφ.comp he', (branchPoints_comp_right (C := unmarked D) (D := unmarked C) he'.1 _).trans
    (branchPoints_comp_right (C := unmarked C) he _)⟩

/-- **The branch points of stable maps converge** when their domains do, marked by the fibres over
three points; in the coordinate that takes the values `∞`, `0` and `1` there. -/
theorem tendsto_powerSum_branchPoints {α : Type u} {l : Filter α} {f : α → StableMap g 0 d}
    {f₀ : StableMap g 0 d} {C : α → StableNodalCurve g (0 + 3 * d)}
    {C₀ : StableNodalCurve g (0 + 3 * d)} (hd : 0 < d) {A : GL (Fin 2) ℂ}
    (hA : A • q = standardTriple) (hf : ∀ᶠ a in l, IsFibreCurve (f a) q (C a))
    (hf₀ : IsFibreCurve f₀ q C₀)
    (hlim : Tendsto (fun a => StableNodalCurve.Moduli.mk (C a)) l
      (𝓝 (StableNodalCurve.Moduli.mk C₀))) (m : ℕ) :
    Tendsto (fun a => powerSum m
      ((branchPoints (f a).curve (f a).toFun).map fun b => coordinate (A • b))) l
        (𝓝 (powerSum m ((branchPoints f₀.curve f₀.toFun).map fun b => coordinate (A • b)))) := by
  obtain ⟨F, hN, h0, hex⟩ := exists_tendsto_param.{u} C₀
  obtain ⟨w, hw, hw0, hC⟩ := hex hlim
  have key : ∀ {f : StableMap g 0 d} {C D : StableNodalCurve g (0 + 3 * d)}, IsFibreCurve f q C →
      Isomorphic D C → ∃ φ : D.carrier → OnePoint ℂ, IsFibreMap D standardTriple φ ∧
        (branchPoints (unmarked D) φ).map coordinate =
          (branchPoints f.curve f.toFun).map fun b => coordinate (A • b) := fun h hD => by
    obtain ⟨φ, hφ, hb⟩ := h.exists_isFibreMap_of_isomorphic hD
    refine ⟨_, hA ▸ hφ.gl_smul A, ?_⟩
    have h1 := branchPoints_comp_left (C := unmarked _)
      ⟨MulAction.toPerm A, mdifferentiable_smul A, mdifferentiable_smul A⁻¹⟩ hφ.mdifferentiable
    rw [← hb]
    exact (congrArg (Multiset.map coordinate) h1).trans (Multiset.map_map _ _ _)
  obtain ⟨φ₀, hφ₀, hb₀⟩ := key hf₀ (isomorphic_equivalence.symm h0)
  have hex' : ∀ a, ∃ φ : F.Carrier (w a) (hw a) → OnePoint ℂ, IsFibreCurve (f a) q (C a) →
      Isomorphic (F.curve (w a) hN (hw a)) (C a) →
        IsFibreMap (F.curve (w a) hN (hw a)) standardTriple φ ∧
          (branchPoints (unmarked (F.curve (w a) hN (hw a))) φ).map coordinate =
            (branchPoints (f a).curve (f a).toFun).map fun b => coordinate (A • b) := fun a => by
    by_cases h : IsFibreCurve (f a) q (C a) ∧ Isomorphic (F.curve (w a) hN (hw a)) (C a)
    · obtain ⟨φ, hφ⟩ := key h.1 h.2
      exact ⟨φ, fun _ _ => hφ⟩
    · exact ⟨fun _ => ∞, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose φ hφ using hex'
  rw [← hb₀]
  refine (tendsto_powerSum_branchPoints_curve (φ := φ) hd hw0 ?_ hφ₀ m).congr' ?_
  · filter_upwards [hf, hC] with a h₁ h₂ using (hφ a h₁ h₂).1
  · filter_upwards [hf, hC] with a h₁ h₂ using congrArg _ (hφ a h₁ h₂).2

end FixedMaps.StableMap

end GromovWitten
