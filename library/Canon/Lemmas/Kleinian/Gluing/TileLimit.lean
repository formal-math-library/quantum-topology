/-
The rest of the sphere of a piece whose discs come from a tile.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileRadial
import Canon.Lemmas.Kleinian.Gluing.SymmetricSolution
import Canon.Lemmas.Kleinian.Gluing.TileValid

/-!
# The points outside the discs of a tile

If every point at infinity is radial or a bounded parabolic point for the group of all planes of a
family, then every point outside the translates of the discs of a tile of the family is radial or
a bounded parabolic point for the group of the tile, relative to the set of these points.

## Main results

* `Kleinian.Gluing.GluingData.IsTiledBy.radial_or_boundedParabolic`.
-/

open Set Hyperbolic
open scoped OnePoint MatrixGroups

noncomputable section

namespace Kleinian.Gluing.GluingData.IsTiledBy

variable {I J ι : Type*} {𝒢 : GluingData I J} {i : I} {P : RightAngledWalls ι}
  {π : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
  {K : Set ι} {A : {j // 𝒢.piece j = i} → Set ι}
  {πA : {j // 𝒢.piece j = i} →
    Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
  (h : 𝒢.IsTiledBy i P π K A πA)
include h

/-- A point outside the translates of the discs is in no translate of a forgotten cap. -/
theorem sphereMap_notMem_cap {w : OnePoint ℂ} (hw : w ∈ (𝒢.domain i)ᶜ)
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group) {a : ι} (ha : a ∉ K) :
    sphereMap g w ∉ (P.wall a).cap := fun hcap => by
  have hout : w ∈ P.tileComplement π K := h.classes.mem_tileComplement fun j g' hg' hmem =>
    hw (mem_iUnion₂.2 ⟨j, j.2, mem_iUnion₂.2 ⟨g', h.G_eq ▸ hg', h.U_eq j ▸ hmem⟩⟩)
  exact P.notMem_tileComplement_iff.2
    ⟨g⁻¹, inv_mem hg, a, ha, _, hcap, sphereMap_inv_apply g w⟩ hout

/-- **The points outside the discs** are radial or bounded parabolic points, if all points are so
for the group of all planes. -/
theorem radial_or_boundedParabolic (hv : 𝒢.IsValid)
    [DiscreteTopology ((π ⊔ P.group).comap moebius)]
    (hall : ∀ z, IsRadialPoint ((π ⊔ P.group).comap moebius) z ∨
      IsBoundedParabolicPoint ((π ⊔ P.group).comap moebius) univ z)
    {a : OnePoint ℂ} (ha : a ∈ (𝒢.domain i)ᶜ) :
    IsRadialPoint ((𝒢.G i).comap moebius) a ∨
      IsBoundedParabolicPoint ((𝒢.G i).comap moebius) (𝒢.domain i)ᶜ a := by
  obtain ⟨b, c, _, hb, hc, -, hbc, -⟩ := hv.exists_three_mem_compl_domain i
  have hnt : ((𝒢.domain i)ᶜ).Nontrivial := ⟨b, hb, c, hc, hbc⟩
  obtain ⟨y, hy, hne⟩ := hnt.exists_ne a
  have hacc : AccPt a (Filter.principal (𝒢.domain i)ᶜ) := accPt_iff_nhds.2 fun U hU => by
    obtain ⟨V, hVU, hV, haV⟩ := mem_nhds_iff.1 hU
    obtain ⟨z, hz, hzV, hza⟩ := (hv.connected i).isPreconnected V {a}ᶜ hV
      isOpen_compl_singleton
      (fun z _ => (eq_or_ne z a).imp (fun e : z = a => e.symm ▸ haV) id) ⟨a, ha, haV⟩
      ⟨y, hy, hne⟩
    exact ⟨z, ⟨hVU hzV, hz⟩, hza⟩
  rw [h.G_eq]
  exact h.permuted.isRadialPoint_or_isBoundedParabolicPoint_comap h.locallyFinite hnt
    (fun _ hw _ hg _ hb => h.sphereMap_notMem_cap hw hg hb) ha hacc (hall a)

end Kleinian.Gluing.GluingData.IsTiledBy
