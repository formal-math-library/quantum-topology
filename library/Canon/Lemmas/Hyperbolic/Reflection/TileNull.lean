/-
The limit set of the group of some planes of a reflection group is null.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileConical
import Canon.Lemmas.Hyperbolic.Reflection.TileDomain

/-!
# The points at infinity outside the translates of forgotten caps

Let a group `π` of symmetries permute a locally finite right-angled family of planes and keep the
planes of a set `K` among themselves. The points at infinity whose orbit under `G = π ⊔ W_K`
avoids the caps of all forgotten planes form a closed invariant set. Since conical points of the
whole group in it are conical points of `G`, it is null as soon as almost every point at infinity
is conical for the whole group and some plane is forgotten.

## Main results

* `Hyperbolic.RightAngledWalls.notMem_tileComplement_iff`: its complement is the union of the
  translates of the forgotten caps.
* `Hyperbolic.RightAngledWalls.volume_tileComplement_eq_zero`: the set is null.
-/

open Set MeasureTheory
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The points at infinity whose orbit under the symmetries and the reflections in the kept
planes avoids the caps of the forgotten planes. -/
def tileComplement (π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (K : Set ι) :
    Set (OnePoint ℂ) :=
  {x | ∀ g ∈ π ⊔ (P.restrict K).group, ∀ i ∉ K, 0 ≤ (P.wall i).idealValue (sphereMap g x)}

variable {π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : Set ι}

/-- Outside this set are exactly the translates of the caps of the forgotten planes. -/
theorem notMem_tileComplement_iff {x : OnePoint ℂ} :
    x ∉ P.tileComplement π K ↔
      ∃ g ∈ π ⊔ (P.restrict K).group, ∃ i ∉ K, x ∈ sphereMap g '' (P.wall i).cap := by
  simp only [tileComplement, mem_ofPred_eq, not_forall, not_le, exists_prop]
  refine ⟨fun ⟨g, hg, i, hi, h⟩ => ⟨g⁻¹, inv_mem hg, i, hi, _, h, sphereMap_inv_apply g x⟩,
    fun ⟨g, hg, i, hi, y, hy, e⟩ => ⟨g⁻¹, inv_mem hg, i, hi, ?_⟩⟩
  rw [← e, sphereMap_inv_apply]
  exact hy

/-- The set is closed. -/
theorem isClosed_tileComplement : IsClosed (P.tileComplement π K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨g, hg, i, hi, hxi⟩ := P.notMem_tileComplement_iff.1 hx
  refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ hxi) fun y hy =>
    P.notMem_tileComplement_iff.2 ⟨g, hg, i, hi, hy⟩
  rw [sphereMap_image_eq_preimage]
  exact (P.wall i).isOpen_cap.preimage (continuous_sphereMap _)

/-- The set is invariant. -/
theorem sphereMap_mem_tileComplement {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group) {x : OnePoint ℂ} (hx : x ∈ P.tileComplement π K) :
    sphereMap g x ∈ P.tileComplement π K := fun h hh i hi => by
  rw [← sphereMap_mul]
  exact hx _ (mul_mem hh hg) i hi

variable {P}

/-- **The limit set of a tile is null**: if almost every point at infinity is conical for the
whole group and some plane is forgotten, the points outside the translates of the forgotten caps
form a null set. -/
theorem volume_tileComplement_eq_zero (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π)
    (hc : ∀ᵐ z : ℂ, Kleinian.IsConical ((π ⊔ P.group).comap moebius) z) {i : ι} (hi : i ∉ K) :
    volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' P.tileComplement π K) = 0 := by
  refine measure_mono_null (t := {z : ℂ | (z : OnePoint ℂ) ∈ P.tileComplement π K ∧
      Kleinian.IsConical ((π ⊔ (P.restrict K).group).comap moebius) z} ∪
    {z | ¬ Kleinian.IsConical ((π ⊔ P.group).comap moebius) z}) (fun z hz => ?_)
    (measure_union_null ?_ (ae_iff.1 hc))
  · exact (em _).elim (fun h => Or.inl ⟨hz,
        hπ.isConical_of_isConical hK hP (fun g hg i hi => not_lt.2 (hz g hg i hi)) h⟩)
      Or.inr
  refine Kleinian.volume_conical_eq_zero P.isClosed_tileComplement (fun γ hγ x hx => ?_) ?_
  · rw [show Matrix.SpecialLinearGroup.toGL γ • x = sphereMap (moebius γ) x from
      (sphereMap_moebius γ x).symm]
    exact P.sphereMap_mem_tileComplement hγ hx
  · obtain ⟨x, hx⟩ := (P.wall i).nonempty_cap P.base
    exact (ne_univ_iff_exists_notMem _).2
      ⟨x, P.notMem_tileComplement_iff.2 ⟨1, one_mem _, i, hi, x, hx, sphereMap_one x⟩⟩

end RightAngledWalls

end Hyperbolic
