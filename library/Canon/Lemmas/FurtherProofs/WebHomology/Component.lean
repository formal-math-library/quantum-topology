/-
Components of closed orbifolds with instanton homology modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Components with instanton homology

A closed orbifold consists of slices with instanton homology modulo two.  Then each component has
such homology.

## Main result

* `FurtherProofs.WebHomology.exists_hasHomology`
-/

open Set
open scoped Manifold Quaternion

namespace FurtherProofs.WebHomology

open Orbifold

/-- The image of a compact connected space under an open embedding is a component. -/
private theorem isClopen_target {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] {c : OpenPartialHomeomorph X Y}
    (hc : c.source = univ) : IsClopen c.target ∧ IsPreconnected c.target := by
  have h1 : c '' univ = c.target := hc ▸ c.image_source_eq_target
  have h2 : ContinuousOn c univ := hc ▸ c.continuousOn
  exact ⟨⟨h1 ▸ (isCompact_univ.image_of_continuousOn h2).isClosed, c.open_target⟩,
    h1 ▸ isPreconnected_univ.image c h2⟩

variable {N Y : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
  [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T} [TopologicalSpace Y]
  [T2Space Y] [OrbifoldSpace (𝓡 3) Y] {T' : MetricFrame (𝓡 3) Y 3} {F' : QuaternionBundle T'}

/-- **A component has instanton homology**, for an isomorphic bundle, if the whole orbifold consists
of slices with instanton homology. -/
theorem exists_hasHomology {κ : Type} {K : κ → ModTwoSlice} {y : ∀ k, (K k).datum.Slice → Y}
    {m : ∀ k, (K k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsDivision K F' y m)
    (hK : ∀ k, ¬ (K k).IsExact) {c : OpenPartialHomeomorph N Y} (hc : c.source = univ)
    (hF : F.AgreesAlong F'.toMetricBundle c) :
    ∃ (F₁ : QuaternionBundle T) (R : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ x p q, R x (p * q) = R x p * R x q) ∧
      F₁.IsCovered F.toMetricBundle (.refl N) R ∧ HasHomology F₁ := by
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  obtain ⟨⟨k, x⟩, hx : y k x = c x₀⟩ := h.bijective.2 (c x₀)
  have : Nonempty (K k).datum.Slice := ⟨x⟩
  obtain ⟨e, he, hey, hp, hm⟩ := MetricBundle.exists_isCovered_of_isCoveredAt isOpen_univ
    (h.bijective.1.comp (sigma_mk_injective (i := k))).injOn fun x _ => h.isCoveredAt k x
  obtain ⟨h1, h2⟩ := isClopen_target hc
  obtain ⟨h3, h4⟩ := isClopen_target (X := (K k).datum.Slice) he
  have h5 : c x₀ ∈ e.target ∩ c.target := ⟨(hey x).trans hx ▸ e.map_source (he ▸ mem_univ x),
    c.map_source (hc ▸ mem_univ x₀)⟩
  have h6 : e.target = c.target := (h4.subset_isClopen h1 ⟨_, h5⟩).antisymm
    (h2.subset_isClopen h3 ⟨_, h5.symm⟩)
  obtain ⟨F₁, R, hR, hF₁, h7⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => (K k).datum.Slice)
    (fun _ => (K k).datum.bundle) (c := fun _ => e.trans c.symm) (m := fun _ => m k)
    (fun _ => hp.trans hF.isPositive.symm) (fun _ => h.map_mul k)
    (fun _ => (hm.trans hF.symm.isCovered).congr fun _ _ => rfl)
    fun i j hij => (hij rfl).elim
  refine ⟨F₁, R, hR, hF₁, K k, e.trans c.symm, ?_, ?_, (h7 ()).1, hK k⟩
  · rw [e.trans_source, he, univ_inter]
    exact eq_univ_of_forall fun z => h6.le (e.map_source (he ▸ mem_univ z))
  · rw [e.trans_target, c.symm_target, hc, univ_inter]
    exact eq_univ_of_forall fun z => h6.ge (c.map_source (hc ▸ mem_univ z))

end FurtherProofs.WebHomology
