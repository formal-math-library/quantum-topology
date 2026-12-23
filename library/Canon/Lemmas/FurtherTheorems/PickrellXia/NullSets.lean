/-
Null sets and connected components of the representations of a surface group in a compact connected
Lie group.
-/
import Canon.Lemmas.FurtherTheorems.PickrellXia.OpenSets
import Canon.Lemmas.StatementNotions.PairingForm.GroupIsomorphism
import Canon.FurtherTheorems.PickrellXia

/-!
# Null sets and components of representations

## Main results

* `FurtherTheorems.PickrellXia.isLebesgueNull_image_comp_iff`: automorphisms keep null sets.
* `FurtherTheorems.PickrellXia.not_isLebesgueNull_of_isOpen`: open sets of representations of a surface
  group are not null.
* `FurtherTheorems.PickrellXia.preimage_connectedComponent_mk`: components are unions of classes.
-/

open Set MeasureTheory Goldman
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.PickrellXia

/-- **Automorphisms keep null sets.** -/
theorem isLebesgueNull_image_comp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {π : Type*} [Group π] (α : MulAut π)
    (A : Set (π →* G)) :
    IsLebesgueNull I ((fun φ : π →* G => φ.comp α.toMonoidHom) '' A) ↔ IsLebesgueNull I A := by
  have hcomp : ∀ (β : MulAut π) (φ : π →* G),
      (φ.comp β.toMonoidHom).comp (β⁻¹ : MulAut π).toMonoidHom = φ := fun β φ =>
    MonoidHom.ext fun γ => congrArg φ (β.apply_symm_apply γ)
  have key : ∀ (β : MulAut π) (A : Set (π →* G)), IsLebesgueNull I A →
      IsLebesgueNull I ((fun φ : π →* G => φ.comp β.toMonoidHom) '' A) := by
    intro β A h n V ψ hψ hs
    refine measure_mono_null ?_ (h n V (fun y => (ψ y).comp (β⁻¹ : MulAut π).toMonoidHom)
      (StatementNotions.isLocalParametrization_comp_mulEquiv β⁻¹ hψ)
      fun y => StatementNotions.isSmoothPoint_comp_mulEquiv β⁻¹ (hs y))
    refine image_mono ?_
    rintro y ⟨φ, hφ, hy⟩
    show (ψ y).comp (β⁻¹ : MulAut π).toMonoidHom ∈ A
    rwa [← hy, hcomp]
  refine ⟨fun h => ?_, key α A⟩
  have h1 := key α⁻¹ _ h
  rw [image_image] at h1
  simpa only [hcomp, image_id'] using h1

/-- **Components are unions of classes**: the component of a representation in a connected group
consists of the representations with classes in the component of its class. -/
theorem preimage_connectedComponent_mk {G : Type u} {π : Type} [Group π] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G] (φ : π →* G) :
    letI := homTopology π G
    letI := homConjTopology π G
    HomConj.mk ⁻¹' connectedComponent (HomConj.mk φ) = connectedComponent φ := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  have hq : Topology.IsQuotientMap (HomConj.mk : (π →* G) → HomConj π G) :=
    ⟨⟨rfl⟩, Quot.mk_surjective⟩
  refine hq.preimage_connectedComponent (fun y => ?_) φ
  obtain ⟨ρ, rfl⟩ := Quot.mk_surjective y
  have h : range (fun k : G => conjHom k ρ) = HomConj.mk ⁻¹' {HomConj.mk ρ} :=
    Set.ext fun χ => homConj_mk_eq_iff.symm.trans eq_comm
  exact h ▸ isConnected_range (continuous_conjHom_prod.comp (Continuous.prodMk_left ρ))

/-- **Open sets of representations are not null.** -/
theorem not_isLebesgueNull_of_isOpen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]
    {g : ℕ} (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g) {O : Set (π →* G)}
    (hO : IsOpen[homTopology π G] O) (hne : O.Nonempty) : ¬ IsLebesgueNull 𝓘(ℝ, E) O := by
  obtain ⟨n, V, ψ, ⟨y⟩, hψ, hs⟩ := exists_isLocalParametrization_mem (E := E) hg e hO hne
  intro h
  have h1 := h n V ψ hψ fun z => (hs z).1
  rw [eq_univ_of_forall (s := ψ ⁻¹' O) fun z => (hs z).2, image_univ, Subtype.range_coe] at h1
  exact V.isOpen.measure_ne_zero volume ⟨y, y.2⟩ h1

end FurtherTheorems.PickrellXia
