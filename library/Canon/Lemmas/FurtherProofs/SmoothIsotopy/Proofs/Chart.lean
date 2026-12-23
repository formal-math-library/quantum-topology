/-
Diffeomorphisms of a 3-manifold with support in a chart which are isotopic to the identity.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Space

/-!
# Topological and smooth isotopies in a chart

Let a diffeomorphism of a 3-manifold be isotopic to the identity through homeomorphisms with support
in a compact part of a copy of space.  Then it is isotopic to the identity through diffeomorphisms
with support in a compact part of any neighbourhood of that part.  This applies to the 3-sphere
without a point, so to all diffeomorphisms of the sphere with support off a nonempty set.

## Main results

* `FurtherProofs.SmoothIsotopy.isIsotopicToIdIn_of_chart`
* `FurtherProofs.SmoothIsotopy.isIsotopicToIdIn_sphere`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.SmoothIsotopy

open Canon (IsIsotopicToIdRel IsIsotopicToIdIn)

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The 3-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An isotopy with support in a part of an open copy of a space comes from an isotopy of the
space. -/
theorem isIsotopicToIdRel_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {C : Set X} {f : Y ≃ₜ Y}
    (hf : IsIsotopicToIdRel (e '' C)ᶜ f) {g : X ≃ₜ X} (hg : ∀ x, f (e x) = e (g x)) :
    IsIsotopicToIdRel Cᶜ g := by
  obtain ⟨G, hG, hG0, hG1, hGC⟩ := hf
  have hj : IsEmbedding (Prod.map id e : I × X → I × Y) := IsEmbedding.id.prodMap he.isEmbedding
  have hfix : ∀ p : I × Y, p ∉ range (Prod.map id e : I × X → I × Y) → G p = p := fun p hp =>
    hGC p.1 p.2 fun ⟨x, _, hx⟩ => hp ⟨(p.1, x), Prod.ext rfl hx⟩
  let G' : I × X ≃ₜ I × X := hj.toHomeomorph.trans ((G.subtype fun p => by
    refine not_iff_not.1 ⟨fun h => (hfix p h).symm ▸ h, fun h => ?_⟩
    rwa [G.injective (hfix _ h)] at h).trans hj.toHomeomorph.symm)
  have hG' : ∀ q, Prod.map id e (G' q) = G (Prod.map id e q) := fun q =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  refine ⟨G', fun p => ?_, fun x => hj.injective ?_, fun x => hj.injective ?_,
    fun s x hx => hj.injective ?_⟩
  · exact (congrArg Prod.fst (hG' p)).trans (hG _)
  · exact (hG' _).trans (hG0 _)
  · exact (hG' _).trans ((hG1 _).trans (Prod.ext rfl (hg x)))
  · exact (hG' _).trans (hGC _ _ fun ⟨y, hy, hyx⟩ => hx (he.injective hyx ▸ hy))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace E3 F] [T2Space F]

/-- **Topological isotopies in a chart are smooth.** -/
theorem isIsotopicToIdIn_of_chart {e : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hinj : Injective e) {C : Set E3} (hC : IsCompact C) {U : Set F} (hU : IsOpen U)
    (hCU : e '' C ⊆ U) (f : F ≃ₘ⟮𝓡 3, 𝓡 3⟯ F)
    (hf : IsIsotopicToIdRel (e '' C)ᶜ f.toHomeomorph) : IsIsotopicToIdIn (𝓡 3) U f := by
  have hec := he.contMDiff.continuous
  have hoff : ∀ y ∉ e '' C, f y = y := fun y hy => by
    obtain ⟨G, -, -, hG1, hGC⟩ := hf
    exact congrArg Prod.snd ((hG1 y).symm.trans (hGC 1 y hy))
  obtain ⟨ψ, K, -, -, -, -, hψ⟩ := HandleCalculus.exists_transplant_symm isOpen_univ hinj.injOn
    (fun x _ => he x) (hC.image hec) (image_mono (subset_univ _)) f hoff
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦ1, D, hD, hDU, hΦD⟩ := isIsotopicToIdIn_of_isIsotopicToIdRel hC
    (hU.preimage hec) (image_subset_iff.1 hCU) ψ
    (isIsotopicToIdRel_of_isOpenEmbedding (.of_continuous_injective_isOpenMap hec hinj
      he.isOpenMap) hf fun x => hψ x (mem_univ x))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ hΦs
  have h := Canon.isIsotopicToIdIn_extendById (φ := fun t => Φ t) (ψ := fun t => (Φ t).symm) he
    (hD.image hec) hΦ.contDiff hΦs.contDiff (fun t => (Φ t).symm_apply_apply)
    (fun t => (Φ t).apply_symm_apply) hΦ0 (fun t a b h => by rw [hinj h])
    (fun t a b h => by rw [hinj h]) hΦD (image_subset_iff.2 hDU)
  convert h using 1
  funext y
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [Canon.extendById_apply hinj, hψ x (mem_univ x), hΦ1]
  · rw [Canon.extendById_of_notMem_range (φ := fun t => Φ t) hy]
    exact hoff y fun h => hy (image_subset_range e C h)

/-- **Topological isotopies of the 3-sphere are smooth** if they fix a neighbourhood of a nonempty
set. -/
theorem isIsotopicToIdIn_sphere {A N : Set S3} (hA : A.Nonempty) (hAc : IsClosed A)
    (hN : N ∈ 𝓝ˢ A) (f : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hf : IsIsotopicToIdRel N f.toHomeomorph) :
    IsIsotopicToIdIn (𝓡 3) Aᶜ f := by
  obtain ⟨O, hO, hAO, hON⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨p, hp⟩ := hA
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let u := stereographic' (E := EuclideanSpace ℝ (Fin 4)) 3 p
  have hus : u.source = {p}ᶜ := stereographic'_source p
  have hut : u.target = univ := stereographic'_target p
  have hOs : Oᶜ ⊆ u.source := hus ▸ fun x hx h => hx (h ▸ hAO hp)
  have huO : u.symm '' (u '' Oᶜ) = Oᶜ := u.symm_image_image_of_subset_source hOs
  refine isIsotopicToIdIn_of_chart (e := u.symm) (fun x =>
    Manifold.isLocalDiffeomorphAt_chart_symm (Manifold.stereographic'_mem_maximalAtlas p)
      (hut ▸ mem_univ x)) (injOn_univ.1 (hut ▸ u.symm.injOn))
    (hO.isClosed_compl.isCompact.image_of_continuousOn (u.continuousOn.mono hOs))
    hAc.isOpen_compl (huO.symm ▸ compl_subset_compl.2 hAO) f (hf.mono ?_)
  rwa [huO, compl_compl]

end FurtherProofs.SmoothIsotopy

end
