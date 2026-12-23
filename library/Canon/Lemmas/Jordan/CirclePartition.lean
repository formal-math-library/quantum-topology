/-
The plane is not a disjoint union of Jordan curves.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Mathlib.Order.Zorn
import Mathlib.Data.Setoid.Partition

/-!
# The plane is not a disjoint union of circles

A family of pairwise disjoint Jordan curves in the plane cannot cover the inside of one of its
members: among the members lying in the closed cell of that curve there would be an innermost
one, by Zorn's lemma and compactness, and the points inside an innermost curve lie on no member.
Hence no partition of the plane, or of a space homeomorphic to the plane, has all its classes
homeomorphic to the circle.

## Main statements

* `Jordan.not_inside_subset_sUnion`: pairwise disjoint Jordan curves do not cover the inside of
  one of them.
* `Jordan.not_forall_classes_isJordanCurve`: the classes of an equivalence relation on the plane
  are not all Jordan curves.
* `Jordan.not_forall_classes_nonempty_homeomorph_circle`: the classes of an equivalence relation
  on a space homeomorphic to the plane are not all homeomorphic to the circle.
-/

open Set Metric

namespace Jordan

/-- A Jordan curve is connected. -/
theorem IsJordanCurve.isPreconnected {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsJordanCurve J) : IsPreconnected J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact isPreconnected_range hγ

/-- If a Jordan curve `K` does not meet the Jordan curve `J` and has a point in the closed cell
of `J`, then the closed cell of `K` lies inside `J`. -/
theorem IsJordanCurve.cell_subset_inside_of_mem {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (hd : Disjoint K J) {x : ℂ} (hxK : x ∈ K) (hx : x ∈ cell J) :
    cell K ⊆ inside J := by
  have hxin : x ∈ inside J := hx.resolve_right fun h => hd.le_bot ⟨hxK, h⟩
  have hKin : K ⊆ inside J := subset_inside_of_isPreconnected hK.isPreconnected hd hxK hxin
  have hcell : cell K ⊆ cell J := hJ.cell_subset_of_subset_inside hK hKin
  rintro y (hy | hy)
  · refine (hcell (Or.inl hy)).resolve_right fun hyJ => ?_
    -- otherwise `J` lies inside `K` as well, the two cells have the same interior, and `K`,
    -- which lies inside `J`, would lie inside itself
    have hJin : J ⊆ inside K := subset_inside_of_isPreconnected hJ.isPreconnected hd.symm hyJ hy
    have hsub : inside J ⊆ inside K := by
      rw [← hJ.interior_cell, ← hK.interior_cell]
      exact interior_mono (hK.cell_subset_of_subset_inside hJ hJin)
    obtain ⟨z, hz⟩ := hK.nonempty
    exact (disjoint_inside K).le_bot ⟨hsub (hKin hz), hz⟩
  · exact hKin hy

/-- Pairwise disjoint Jordan curves in the plane do not cover the inside of one of them. -/
theorem not_inside_subset_sUnion {𝒥 : Set (Set ℂ)} (hJ : ∀ J ∈ 𝒥, IsJordanCurve J)
    (hd : 𝒥.PairwiseDisjoint id) {J₀ : Set ℂ} (hJ₀ : J₀ ∈ 𝒥) : ¬ inside J₀ ⊆ ⋃₀ 𝒥 := by
  intro hcov
  have hcover : cell J₀ ⊆ ⋃₀ 𝒥 := by
    rintro x (hx | hx)
    · exact hcov hx
    · exact ⟨J₀, hJ₀, hx⟩
  -- a member through a point of the cell of a member `K` is `K` or has its cell inside `K`
  have key : ∀ K ∈ 𝒥, ∀ J ∈ 𝒥, ∀ x ∈ J, x ∈ cell K → J = K ∨ cell J ⊆ inside K := by
    intro K hK J hJ' x hxJ hxK
    by_cases h : J = K
    · exact Or.inl h
    · exact Or.inr ((hJ K hK).cell_subset_inside_of_mem (hJ J hJ') (hd hJ' hK h) hxJ hxK)
  -- the cells of the members that lie in the cell of `J₀` have a minimal element
  obtain ⟨m, hm⟩ : ∃ m, Minimal (· ∈ {C | ∃ J ∈ 𝒥, C = cell J ∧ C ⊆ cell J₀}) m := by
    refine zorn_superset _ fun c hcS hc => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨cell J₀, ⟨J₀, hJ₀, rfl, Subset.rfl⟩, by simp⟩
    · have hne' : (⋂₀ c).Nonempty := by
        have : Nonempty c := hne.to_subtype
        have hdir : DirectedOn (· ⊇ ·) c := by
          intro a ha b hb
          rcases hc.total ha hb with h | h
          · exact ⟨a, ha, Subset.rfl, h⟩
          · exact ⟨b, hb, h, Subset.rfl⟩
        refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir ?_ ?_ ?_
        · intro C hC
          obtain ⟨K, hK, rfl, -⟩ := hcS hC
          exact (hJ K hK).nonempty.mono (subset_cell K)
        · intro C hC
          obtain ⟨K, hK, rfl, -⟩ := hcS hC
          exact (hJ K hK).isCompact_cell
        · intro C hC
          obtain ⟨K, hK, rfl, -⟩ := hcS hC
          exact (hJ K hK).isCompact_cell.isClosed
      obtain ⟨x, hx⟩ := hne'
      obtain ⟨C₁, hC₁⟩ := hne
      obtain ⟨K₁, hK₁, rfl, hK₁sub⟩ := hcS hC₁
      obtain ⟨J, hJ', hxJ⟩ := hcover (hK₁sub (hx _ hC₁))
      have hlb : ∀ C ∈ c, cell J ⊆ C := by
        intro C hC
        obtain ⟨K, hK, rfl, -⟩ := hcS hC
        rcases key K hK J hJ' x hxJ (hx _ hC) with rfl | h
        · exact Subset.rfl
        · exact h.trans (inside_subset_cell K)
      exact ⟨cell J, ⟨J, hJ', rfl, (hlb _ hC₁).trans hK₁sub⟩, hlb⟩
  -- a point inside the innermost member lies on a member whose cell is smaller still
  obtain ⟨J, hJ', rfl, hJsub⟩ := hm.prop
  obtain ⟨y, hy⟩ := (hJ J hJ').isConnected_inside.nonempty
  obtain ⟨J', hJ'', hyJ'⟩ := hcover (hJsub (Or.inl hy))
  rcases key J hJ' J' hJ'' y hyJ' (Or.inl hy) with rfl | h
  · exact (disjoint_inside J').le_bot ⟨hy, hyJ'⟩
  · have hle : cell J' ⊆ cell J := h.trans (inside_subset_cell J)
    have hge : cell J ⊆ cell J' := hm.le_of_le ⟨J', hJ'', rfl, hle.trans hJsub⟩ hle
    obtain ⟨z, hz⟩ := (hJ J hJ').nonempty
    exact (disjoint_inside J).le_bot ⟨h (hge (subset_cell J hz)), hz⟩

/-- The classes of an equivalence relation on the plane are not all Jordan curves: the plane is
not a disjoint union of Jordan curves. -/
theorem not_forall_classes_isJordanCurve (r : Setoid ℂ) :
    ¬ ∀ c ∈ r.classes, IsJordanCurve c := by
  intro h
  have hpart := Setoid.isPartition_classes r
  refine not_inside_subset_sUnion h hpart.pairwiseDisjoint (r.mem_classes 0) ?_
  rw [hpart.sUnion_eq_univ]
  exact subset_univ _

/-- The classes of an equivalence relation on a space homeomorphic to the plane are not all
homeomorphic to the circle: such a space is not a disjoint union of circles. -/
theorem not_forall_classes_nonempty_homeomorph_circle {P : Type*} [TopologicalSpace P]
    (e : P ≃ₜ ℂ) (r : Setoid P) : ¬ ∀ c ∈ r.classes, Nonempty (↥c ≃ₜ Circle) := by
  intro h
  refine not_forall_classes_isJordanCurve (Setoid.comap e.symm r) ?_
  rintro c ⟨z, rfl⟩
  obtain ⟨f⟩ := h {x | r x (e.symm z)} (r.mem_classes (e.symm z))
  refine ⟨fun ζ => e (f.symm ζ).1, by fun_prop, fun ζ ζ' hζ => ?_, ?_⟩
  · exact f.symm.injective (Subtype.ext (e.injective hζ))
  · ext w
    constructor
    · rintro ⟨ζ, rfl⟩
      have := (f.symm ζ).2
      show r (e.symm (e (f.symm ζ).1)) (e.symm z)
      rwa [e.symm_apply_apply]
    · intro hw
      exact ⟨f ⟨e.symm w, hw⟩, by simp⟩

end Jordan
