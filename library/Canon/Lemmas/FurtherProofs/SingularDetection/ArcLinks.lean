/-
Links with an arc from meridian disks, under maps.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk

/-!
# The link with an arc of a meridian disk

A meridian disk of a link gives the link together with the meridian and an arc between them.  A map
which carries the link and the disk to another link and its disk carries these links and arcs.

## Main result

* `SingularInstanton.image_arcLink`
-/

open scoped Manifold ComplexConjugate
open Metric Set

namespace SingularInstanton

/-- A map of links and their disks carries the links with their arcs. -/
theorem image_arcLink {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ} {K : Knot.Link (𝓡 3) M n}
    {K' : Knot.Link (𝓡 3) M' n} {i i' : Fin n} {t t' : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    {v' : TangentSpace (𝓡 3) (K' i' t')} {D : MeridianDisk K i t v} {D' : MeridianDisk K' i' t' v'}
    {Φ : M → M'} (hK : ∀ j s, Φ (K j (t + s)) = K' j (t' + s))
    (hD : (∀ w : ℂ, ‖w‖ ≤ 1 → Φ (D w) = D' w) ∨ ∀ w : ℂ, ‖w‖ ≤ 1 → Φ (D w) = D' (conj w)) :
    Φ '' D.arcLink.link.carrier = D'.arcLink.link.carrier ∧
      Φ '' (D.arcLink.arc '' Icc 0 1) = D'.arcLink.arc '' Icc 0 1 := by
  have h1 : Φ '' K.carrier = K'.carrier := by
    rw [Knot.Link.carrier, image_iUnion]
    refine iUnion_congr fun j => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨t' + (s - t), by rw [← hK, add_sub_cancel]⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, ⟨t + (s - t'), rfl⟩, by rw [hK, add_sub_cancel]⟩
  have h2 : Φ '' (D '' sphere 0 1) = D' '' sphere 0 1 := by
    rw [image_image]
    rcases hD with hD | hD
    · exact image_congr fun w hw => hD w (mem_sphere_zero_iff_norm.1 hw).le
    · rw [image_congr fun w hw => hD w (mem_sphere_zero_iff_norm.1 hw).le, ← image_image D' conj]
      congr 1
      ext w
      exact ⟨fun ⟨z, hz, hzw⟩ => hzw ▸ by simpa using hz, fun hw => ⟨_, by simpa using hw,
        Complex.conj_conj w⟩⟩
  refine ⟨by rw [FurtherProofs.SingularCube.carrier_arcLink,
    FurtherProofs.SingularCube.carrier_arcLink, image_union, h1, h2], ?_⟩
  rw [image_image]
  refine image_congr fun s hs => ?_
  have h3 : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  rw [MeridianDisk.arcLink_arc, MeridianDisk.arcLink_arc]
  rcases hD with hD | hD
  · exact hD _ h3
  · rw [hD _ h3, Complex.conj_ofReal]

end SingularInstanton
