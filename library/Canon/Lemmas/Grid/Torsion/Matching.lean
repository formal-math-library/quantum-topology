/-
Acyclicity by a matching, and a criterion for a subcomplex to inject on homology.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Matchings

A square-zero endomorphism of a free module has no homology if the basis is matched in pairs,
the coefficient from the first to the second of a pair is one and every other coefficient goes
strictly down in a rank that is constant on the pairs.

Let `π` project a complex to a subcomplex and `f` anticommute with the differential.  The
differential of the subcomplex, the component of `f` to the rest and the differential of the
rest form a complex; if it has no homology, the subcomplex injects on homology.

## Main definitions

* `LinearMap.blockCone`: the complex made of the three maps.

## Main results

* `LinearMap.mem_range_of_matching`: acyclicity by a matching.
* `LinearMap.exists_eq_apply_of_blockCone`: the injectivity.
-/

namespace LinearMap

section Matching

variable {R ι β : Type*} [CommRing R] [LinearOrder β] [Fintype ι]

/-- **A square-zero map with a triangular matching has no homology.** -/
theorem mem_range_of_matching (D : (ι →₀ R) →ₗ[R] ι →₀ R) (hDD : ∀ w, D (D w) = 0)
    (σ : ι → ι) (hσσ : ∀ x, σ (σ x) = x) (src : ι → Prop) (hsrc : ∀ x, src (σ x) ↔ ¬ src x)
    (rank : ι → β) (hrank : ∀ x, rank (σ x) = rank x)
    (hone : ∀ x, src x → D (Finsupp.single x 1) (σ x) = 1)
    (hlt : ∀ x y, D (Finsupp.single x 1) y ≠ 0 → (src x ∧ y = σ x) ∨ rank y < rank x)
    (z : ι →₀ R) (hz : D z = 0) : z ∈ range D := by
  classical
  have hcoef : ∀ (w : ι →₀ R) (y : ι),
      D w y = ∑ x ∈ w.support, w x * D (Finsupp.single x 1) y := by
    intro w y
    conv_lhs => rw [← w.sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  suffices key : ∀ s : Finset β, (∀ b ∈ s, ∀ x, rank x < b → rank x ∈ s) → ∀ z : ι →₀ R,
      D z = 0 → (∀ x ∈ z.support, rank x ∈ s) → z ∈ range D from
    key (Finset.univ.image rank) (fun _ _ x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) z hz
      fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ z _ hs
    have : z = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx =>
      absurd (hs x hx) (Finset.notMem_empty _))
    rw [this]
    exact zero_mem _
  | insert r s hr ih =>
    intro hdown z hz hs
    have hle : ∀ x ∈ z.support, rank x ≤ r := fun x hx =>
      (Finset.mem_insert.1 (hs x hx)).elim (·.le) fun h => (hr _ h).le
    -- the sources of the top rank do not occur
    have hS : ∀ x, src x → rank x = r → z x = 0 := by
      intro x hx hxr
      have h0 : D z (σ x) = 0 := by rw [hz, Finsupp.zero_apply]
      rw [hcoef, Finset.sum_eq_single x] at h0
      · rwa [hone x hx, mul_one] at h0
      · intro u hu hux
        by_contra h
        rcases hlt u (σ x) (right_ne_zero_of_mul h) with ⟨-, h1⟩ | h1
        · exact hux ((hσσ u).symm.trans ((congrArg σ h1.symm).trans (hσσ x)))
        · rw [hrank, hxr] at h1
          exact absurd (hle u hu) (not_le.2 h1)
      · intro hx'
        rw [Finsupp.notMem_support_iff.1 hx', zero_mul]
    set T := z.support.filter fun t => rank t = r
    set h : ι →₀ R := ∑ t ∈ T, Finsupp.single (σ t) (z t)
    have hT : ∀ t ∈ T, ¬ src t := fun t ht hts =>
      Finsupp.mem_support_iff.1 (Finset.mem_filter.1 ht).1 (hS t hts (Finset.mem_filter.1 ht).2)
    have hDh : ∀ y, D h y = ∑ t ∈ T, z t * D (Finsupp.single (σ t) 1) y := by
      intro y
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hz' : z - D h ∈ range D := by
      refine ih (fun b hb x hxb => ?_) _ (by rw [map_sub, hz, hDD, sub_zero]) fun y hy => ?_
      · exact (Finset.mem_insert.1 (hdown b (Finset.mem_insert_of_mem hb) x hxb)).resolve_left
          fun h => absurd (hr b hb) (not_lt.2 (h ▸ hxb.le))
      have hy0 : z y - D h y ≠ 0 := Finsupp.mem_support_iff.1 hy
      by_contra hys
      by_cases hyT : y ∈ T
      · refine hy0 (sub_eq_zero.2 ?_)
        rw [hDh, Finset.sum_eq_single y]
        · have := hone (σ y) ((hsrc y).2 (hT y hyT))
          rw [hσσ] at this
          rw [this, mul_one]
        · intro t ht hty
          by_contra h
          rcases hlt (σ t) y (right_ne_zero_of_mul h) with ⟨-, h1⟩ | h1
          · exact hty (by rw [h1, hσσ])
          · rw [hrank, (Finset.mem_filter.1 ht).2, (Finset.mem_filter.1 hyT).2] at h1
            exact absurd h1 (lt_irrefl _)
        · exact fun h => absurd hyT h
      · have hzy : z y = 0 := by
          by_contra h
          have hmem := Finsupp.mem_support_iff.2 h
          rcases Finset.mem_insert.1 (hs y hmem) with h1 | h1
          · exact hyT (Finset.mem_filter.2 ⟨hmem, h1⟩)
          · exact hys h1
        rw [hzy, zero_sub, neg_ne_zero, hDh] at hy0
        obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy0
        rcases hlt (σ t) y (right_ne_zero_of_mul hne) with ⟨-, h1⟩ | h1
        · exact hyT (by rw [h1, hσσ]; exact ht)
        · rw [hrank, (Finset.mem_filter.1 ht).2] at h1
          exact hys ((Finset.mem_insert.1 (hdown r (Finset.mem_insert_self _ _) y h1)).resolve_left
            h1.ne)
    rw [← sub_add_cancel z (D h)]
    exact add_mem hz' ⟨h, rfl⟩

end Matching

section BlockCone

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {d f π : V →ₗ[R] V}

/-- The differential of the image of the projection `π`, the component of `f` from it to the rest
and the differential of the rest. -/
def blockCone (d f π : V →ₗ[R] V) : V →ₗ[R] V :=
  d ∘ₗ π + (id - π) ∘ₗ f ∘ₗ π + (id - π) ∘ₗ d ∘ₗ (id - π)

theorem blockCone_apply (w : V) :
    blockCone d f π w = d (π w) + (f (π w) - π (f (π w))) + (d (w - π w) - π (d (w - π w))) :=
  rfl

/-- The three maps form a complex. -/
theorem blockCone_blockCone (hππ : ∀ w, π (π w) = π w) (hdd : ∀ w, d (d w) = 0)
    (hanti : ∀ w, d (f w) + f (d w) = 0) (hsub : ∀ w, π (d (π w)) = d (π w)) (w : V) :
    blockCone d f π (blockCone d f π w) = 0 := by
  have hπD : π (blockCone d f π w) = d (π w) := by
    simp only [blockCone_apply, map_add, map_sub, hππ, sub_self, add_zero, hsub]
  have h2 : f (d (π w)) = -d (f (π w)) := eq_neg_of_add_eq_zero_right (hanti _)
  rw [blockCone_apply (blockCone d f π w), hπD, blockCone_apply w]
  simp only [map_add, map_sub, map_neg, map_zero, hdd, hsub, h2]
  abel

/-- **A subcomplex injects on homology** if the cone of the component of an anticommuting map
from it to the rest has no homology. -/
theorem exists_eq_apply_of_blockCone (hππ : ∀ w, π (π w) = π w) (hdd : ∀ w, d (d w) = 0)
    (hanti : ∀ w, d (f w) + f (d w) = 0) (hsub : ∀ w, π (d (π w)) = d (π w))
    (hac : ∀ w, blockCone d f π w = 0 → w ∈ range (blockCone d f π)) (w : V)
    (hw : π (d w) = d w) : ∃ a, π a = a ∧ d a = d w := by
  have hn : blockCone d f π (w - π w) = 0 := by
    simp only [blockCone_apply, map_sub, hππ, sub_self, map_zero, hsub, hw]
  obtain ⟨u, hu⟩ := hac _ hn
  have hdu : d (π u) = 0 := by
    have h := congrArg π hu
    simpa only [blockCone_apply, map_add, map_sub, hππ, sub_self, add_zero, hsub] using h
  rw [blockCone_apply, hdu, zero_add] at hu
  refine ⟨π (w - f (π u) - d (u - π u)), hππ _, ?_⟩
  have hdf : d (f (π u)) = 0 := by
    have := hanti (π u)
    rwa [hdu, map_zero, add_zero] at this
  have h := congrArg d hu
  simp only [map_add, map_sub, hdf, hdd, zero_sub] at h
  simp only [map_sub]
  rw [eq_comm, ← sub_eq_zero] at h ⊢
  rw [← h]
  abel

end BlockCone

end LinearMap
