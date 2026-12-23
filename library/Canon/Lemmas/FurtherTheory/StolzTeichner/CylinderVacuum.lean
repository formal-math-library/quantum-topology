import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderPairing

/-!
# The vacuum of a cylinder

## Main results

* `FurtherTheory.Bordism.closedSpinors_eq_bot`: bordisms without closed components have no closed
  spinors except zero.
* `FurtherTheory.SuperCylinder.closedSpinors_cylinder`: cylinders have no closed spinors except
  zero.
* `FurtherTheory.SuperCylinder.isPullback_incoming`,
  `FurtherTheory.SuperCylinder.isPullback_outgoing`: the boundary values of the harmonic spinors
  `exp (2πik z̄) θ`.
* `FurtherTheory.SuperCylinder.isVacuum_mode`: the vacuum of a cylinder commutes with the Fourier
  modes up to numbers.
-/

open TopologicalSpace Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold

/-- If no component of the surface lies in the core, then there are no closed spinors except
zero. -/
theorem Bordism.closedSpinors_eq_bot {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁)
    (hS : S.IsPoint) (h : ∀ y ∈ B.core, ¬ connectedComponent y ⊆ B.core) :
    B.closedSpinors = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  have h₁ : ∀ y ∉ B.core, IsZeroNear a y := fun y hy =>
    ⟨⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩, le_top, hy, ha.2 _ disjoint_compl_left⟩
  have h₂ : ∀ y, IsZeroNear a y := fun y => by
    by_cases hy : y ∈ B.core
    · obtain ⟨y', hy', hyB⟩ := not_subset.1 (h y hy)
      exact EuclideanFamily.isZeroNear_of_isPreconnected hS ha.1 isPreconnected_connectedComponent
        (fun _ _ => trivial) hy' mem_connectedComponent (h₁ y' hyB)
    · exact h₁ y hy
  refine eq_of_locally_eq fun y _ => ?_
  obtain ⟨W, hW, hyW, h0⟩ := h₂ y
  exact ⟨W, hW, hyW, h0.trans (map_zero _).symm⟩

namespace SuperCylinder

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  (hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  (h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im)

/-- Cylinders have no closed spinors except zero. -/
theorem closedSpinors_cylinder : (cylinder 0 hτ h0).closedSpinors = ⊥ := by
  refine Bordism.closedSpinors_eq_bot _ isPoint_superDomain fun y _ h => ?_
  obtain ⟨z, hz⟩ := exists_cover (y : joinOpens (cylinderOpens (p := 0) ⊤))
  have hc := (isPreconnected_range (continuous_cover.comp (Continuous.prodMk_right
    (param (V := ⊤) y)))).subset_connectedComponent ⟨z, hz⟩
  have h1 := ((mem_core_cylinder 0 hτ h0).1 (h (hc ⟨-Complex.I, rfl⟩))).1
  rw [Function.comp_apply, cylinderHeight_cover] at h1
  norm_num at h1

/-- A translation multiplies the spinor `exp (2πik z̄) θ` by a number. -/
theorem translate_harmonicMode (k : ℤ) : (translate 0 hτ).onGlobal (harmonicMode ⊤ 0 k) =
    wind (k * conj (τ 0)) • harmonicMode ⊤ 0 k := by
  have h : (translate 0 hτ).onGlobal (conjMode ⊤ 0 k) =
      wind (k * conj (τ 0)) • conjMode ⊤ 0 k := by
    refine Subtype.ext (funext fun x => ?_)
    let y : joinOpens (cylinderOpens (p := 0) ⊤) := ⟨x.1, (mem_openImage x).1⟩
    have e : conj (splitPlane 0 (translate 0 hτ y).1).2 ^ (-k) =
        wind (k * conj (τ 0)) * conj (splitPlane 0 y.1).2 ^ (-k) := by
      rw [splitPlane_translate, map_mul, mul_zpow, wind_int_mul_conj,
        Subsingleton.elim (splitPlane 0 y.1).1 0]
    change ExteriorAlgebra.map .id (algebraMap ℂ _ (conj (splitPlane 0 (translate 0 hτ y).1).2 ^
      (-k))) = wind (k * conj (τ 0)) • algebraMap ℂ _ (conj (splitPlane 0 y.1).2 ^ (-k))
    rw [e, AlgHom.commutes, map_mul, Algebra.smul_def]
  refine (map_mul _ _ _).trans ?_
  rw [h, translate_theta, smul_mul_assoc]
  rfl

theorem isPullback_outgoing (k : ℤ) : ((cylinder 0 hτ h0).outgoing.comp
    (circle ⊤ 0).inclGerm).IsPullback (U := ⊤) (harmonicMode ⊤ 0 k) (mode ⊤ 0 k).1 :=
  Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, rfl⟩

theorem isPullback_incoming (k : ℤ) : ((cylinder 0 hτ h0).incoming.comp
    (circle ⊤ 0).inclGerm).IsPullback (U := ⊤) (harmonicMode ⊤ 0 k)
      (wind (k * conj (τ 0)) • mode (p := 0) ⊤ 0 k).1 := by
  refine Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, ?_⟩
  exact ((translate 0 hτ).onGlobal_comp (circle ⊤ 0).incl _).trans
    ((congrArg (circle ⊤ 0).incl.onGlobal (translate_harmonicMode hτ k)).trans (map_smul _ _ _))

/-- The vacuum of a cylinder commutes with the Fourier modes up to numbers. -/
theorem isVacuum_mode {A₀ A₁ V : ModuleSheaf (superDomain 0 0 ⊤)}
    {j₀ : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤}
    {j₁ : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤} {l : ModuleSheaf.Bilinear A₁ V V}
    {r : ModuleSheaf.Bilinear V A₀ V} {x : V.sections ⊤}
    (h : (cylinder 0 hτ h0).IsVacuum j₀ j₁ l r 0 x) (k : ℤ) :
    l.app ⊤ (j₁ (mode ⊤ 0 k)) x = wind (k * conj (τ 0)) • r.app ⊤ x (j₀ (mode ⊤ 0 k)) := by
  have e : ∀ y : V.sections ⊤, (-1 : ℤ) ^ 0 • y = y := fun y => by rw [pow_zero, one_smul]
  refine (h.2 (mode ⊤ 0 k) (wind (k * conj (τ 0)) • mode (p := 0) ⊤ 0 k) ⟨⊤, subset_univ _,
    harmonicMode ⊤ 0 k, harmonicMode_mem ⊤ 0 k, isPullback_outgoing hτ h0 k,
      isPullback_incoming hτ h0 k⟩).trans ((e _).trans ?_)
  exact (congrArg (r.app ⊤ x) (map_smul j₀ _ _)).trans (map_smul (r.app ⊤ x) _ _)

end SuperCylinder

end FurtherTheory

end
