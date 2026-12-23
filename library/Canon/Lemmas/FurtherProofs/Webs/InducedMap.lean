/-
The map on homology of a cobordism.
-/
import Mathlib.Algebra.Module.ZMod
import Canon.InstantonFloer.Webs.Cobordism

/-!
# The map on homology

The laws of the maps of chains of cobordisms hold up to homotopy.  So they are laws of the maps on
homology.

## Main results

* `InstantonWeb.CylinderCobordism.inducedMap_congr`, `InstantonWeb.CylinderCobordism.inducedMap_eq`:
  equal and homotopic maps of chains.
* `InstantonWeb.CylinderCobordism.inducedMap_eq_id`: the identity.
* `InstantonWeb.CylinderCobordism.inducedMap_comp`: composites.
-/

open Set

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {c : FloerData I S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {X' : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₂ U₂ w₂}
  {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₃ U₃ w₃}
  {P : CylinderCobordism a.metric a.perturbation a.metric a.perturbation S₁ U₁ w₁}

/-- Equal maps of chains have the same map on homology. -/
theorem inducedMap_congr (h : X.chainMap = X'.chainMap) : X.inducedMap = X'.inducedMap := by
  by_cases h1 : a.cycles ≤ b.cycles.comap X.chainMap ∧
      LinearMap.range a.differential ≤ (LinearMap.range b.differential).comap X.chainMap
  · refine (dif_pos h1).trans (Eq.trans ?_ (dif_pos (h ▸ h1)).symm)
    refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective a.boundaries z
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h z))
  · have h2 : X'.inducedMap = 0 := dif_neg (h ▸ h1)
    exact h2 ▸ dif_neg h1

variable (hX : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
include hX

/-- The image of the class of a cycle. -/
private theorem inducedMap_mk (z : a.cycles) : ∃ z' : b.cycles, (z' : b.Chain) = X.chainMap z ∧
    X.inducedMap (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  have h1 : a.cycles ≤ b.cycles.comap X.chainMap ∧
      LinearMap.range a.differential ≤ (LinearMap.range b.differential).comap X.chainMap := by
    refine ⟨fun z hz => ?_, ?_⟩
    · have h1 := LinearMap.congr_fun hX z
      rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero] at h1
      exact h1.symm
    · rintro _ ⟨z, rfl⟩
      exact ⟨X.chainMap z, (LinearMap.congr_fun hX z).symm⟩
  have h2 : X.inducedMap = Submodule.mapQ a.boundaries b.boundaries (X.chainMap.restrict h1.1)
      fun _ hz => h1.2 hz := dif_pos h1
  exact ⟨X.chainMap.restrict h1.1 z, rfl, LinearMap.congr_fun h2 (Submodule.Quotient.mk z)⟩

/-- Maps on homology which are given by homotopic maps of chains. -/
private theorem inducedMap_eq_of_forall {f : a.homology →ₗ[ZMod 2] b.homology}
    {φ : a.Chain →ₗ[ZMod 2] b.Chain} (hf : ∀ z : a.cycles, ∃ z' : b.cycles, (z' : b.Chain) = φ z ∧
      f (Submodule.Quotient.mk z) = Submodule.Quotient.mk z')
    (h : ∃ H, X.chainMap + φ = H ∘ₗ a.differential + b.differential ∘ₗ H) : X.inducedMap = f := by
  obtain ⟨H, h⟩ := h
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective a.boundaries z
  obtain ⟨x, hx, h1⟩ := inducedMap_mk hX z
  obtain ⟨y, hy, h2⟩ := hf z
  have h3 := LinearMap.congr_fun h z
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.1 z.2, map_zero, zero_add, ← hx, ← hy] at h3
  have h4 : (Submodule.Quotient.mk x : b.cycles ⧸ b.boundaries) = Submodule.Quotient.mk y :=
    (Submodule.Quotient.eq _).2 ⟨H z, by
      rw [← h3, Submodule.subtype_apply, Submodule.coe_sub, ZModModule.sub_eq_add]⟩
  exact h1.trans (h4.trans h2.symm)

/-- **Homotopic maps of chains** have the same map on homology. -/
theorem inducedMap_eq (hX' : X'.chainMap ∘ₗ a.differential = b.differential ∘ₗ X'.chainMap)
    (h : ∃ H, X.chainMap + X'.chainMap = H ∘ₗ a.differential + b.differential ∘ₗ H) :
    X.inducedMap = X'.inducedMap :=
  inducedMap_eq_of_forall hX (inducedMap_mk hX') h

/-- **The composite** of two cobordisms. -/
theorem inducedMap_comp (hY : Y.chainMap ∘ₗ b.differential = c.differential ∘ₗ Y.chainMap)
    (hZ : Z.chainMap ∘ₗ a.differential = c.differential ∘ₗ Z.chainMap)
    (h : ∃ H, Z.chainMap + Y.chainMap ∘ₗ X.chainMap = H ∘ₗ a.differential + c.differential ∘ₗ H) :
    Z.inducedMap = Y.inducedMap ∘ₗ X.inducedMap :=
  inducedMap_eq_of_forall hZ (fun z => by
    obtain ⟨x, hx, h1⟩ := inducedMap_mk hX z
    obtain ⟨y, hy, h2⟩ := inducedMap_mk hY x
    exact ⟨y, hy.trans (congrArg Y.chainMap hx), (congrArg Y.inducedMap h1).trans h2⟩) h

omit hX

/-- **The identity.** -/
theorem inducedMap_eq_id (hP : P.chainMap ∘ₗ a.differential = a.differential ∘ₗ P.chainMap)
    (h : ∃ H, P.chainMap + LinearMap.id = H ∘ₗ a.differential + a.differential ∘ₗ H) :
    P.inducedMap = LinearMap.id :=
  inducedMap_eq_of_forall hP (fun z => ⟨z, rfl, rfl⟩) h

end InstantonWeb.CylinderCobordism
