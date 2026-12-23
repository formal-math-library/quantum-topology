/-
A collar outside the boundary of a compact manifold is absorbed by it.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Absorbing an outer collar

A compact manifold lies in a space, and a product of its boundary with an interval is attached to
it from outside along the boundary.  The union is again a copy of the manifold, whose boundary is
the outer end of the product.

## Main results

* `FurtherProofs.NearSpheres.exists_absorb_collar`
-/

open Set Function Topology TopManifold

namespace FurtherProofs.NearSpheres

/-- A copy of a compact manifold together with a collar outside its boundary is the image of
another copy, whose boundary is the outer end of the collar. -/
theorem exists_absorb_collar {d : ℕ} [NeZero d] {L N S : Type*} [TopologicalSpace L]
    [TopologicalSpace N] [TopologicalSpace S] [CompactSpace L] (hL : IsTopologicalManifold d L)
    {i : S → L} (hi : IsEmbedding i) (hib : range i = boundary d L) (x : C(L, N))
    (hx : Injective x) (k : C(S × Icc (0 : ℝ) 1, N)) (hk : Injective k)
    (h1 : ∀ s, k (s, 1) = x (i s))
    (hkx : ∀ s t, k (s, t) ∈ range x → t = 1) :
    ∃ y : C(L, N), Injective y ∧ range y = range x ∪ range k ∧ ∀ s, y (i s) = k (s, 0) := by
  classical
  have := hL.t2Space
  let Y := underGraph (boundary d L) fun _ => -1
  obtain ⟨e, he⟩ : ∃ e : Y ≃ₜ L, ∀ z : Y, z.1.1 ∈ boundary d L → z.1.2 = -1 → e z = z.1.1 :=
    exists_homeomorph_underGraph hL continuous_const fun _ => by norm_num
  have hY : ∀ s (t : Icc (0 : ℝ) 1), (i s, (t : ℝ) - 1) ∈ Y := fun s t =>
    .inr ⟨hib ▸ mem_range_self s, by linarith [t.2.1], by linarith [t.2.2]⟩
  -- the map of the manifold with segments over its boundary
  let G : Y → N := fun z => if h : z.1.1 ∈ range i then
    k (hi.toHomeomorph.symm ⟨_, h⟩, projIcc 0 1 zero_le_one (z.1.2 + 1)) else x z.1.1
  have hG1 : ∀ s t, G ⟨_, hY s t⟩ = k (s, t) := fun s t => by
    have hs : hi.toHomeomorph.symm ⟨i s, mem_range_self s⟩ = s :=
      hi.toHomeomorph.symm_apply_apply s
    simp [G, hs]
  have hG0 : ∀ p, G ⟨(p, 0), .inl rfl⟩ = x p := fun p => by
    by_cases h : p ∈ range i
    · obtain ⟨s, rfl⟩ := h
      rw [← h1, ← hG1]
      congr 2
      simp
    · exact dif_neg h
  have hcase : ∀ z : Y, (∃ p, z = ⟨(p, 0), .inl rfl⟩) ∨ ∃ s, ∃ t ≠ 1, z = ⟨_, hY s t⟩ := by
    rintro ⟨⟨p, r⟩, hz⟩
    rcases eq_or_ne r 0 with rfl | hr
    · exact .inl ⟨p, rfl⟩
    · obtain ⟨hp, hr1, hr2⟩ := hz.resolve_left hr
      obtain ⟨s, rfl⟩ := hib ▸ hp
      refine .inr ⟨s, ⟨r + 1, by linarith, by linarith⟩, fun h => hr ?_, by simp⟩
      have : r + 1 = 1 := congrArg Subtype.val h
      linarith
  have hGc : Continuous G := by
    have hB : Continuous fun z : {z : Y | z.1.1 ∈ range i} =>
        k (hi.toHomeomorph.symm ⟨_, z.2⟩, projIcc 0 1 zero_le_one (z.1.1.2 + 1)) := by fun_prop
    have hB : ContinuousOn G {z | z.1.1 ∈ range i} :=
      continuousOn_iff_continuous_domRestrict.2 (hB.congr fun z => by
        have : G z = _ := dif_pos z.2
        exact this.symm)
    have hA : ContinuousOn G {z | z.1.2 = 0} :=
      (x.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
        fun z hz => by
          obtain ⟨⟨p, r⟩, hz'⟩ := z
          obtain rfl : r = 0 := hz
          exact hG0 p
    have hbc : IsClosed (range i) :=
      hib ▸ isClosed_boundary_of_forall_exists_chart hL.exists_halfSpace_chart
    refine continuousOn_univ.1 ((hA.union_of_isClosed hB
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
      (hbc.preimage (continuous_fst.comp continuous_subtype_val))).mono fun z _ => ?_)
    exact z.2.imp_right fun h => hib ▸ h.1
  have hGi : Injective G := by
    intro z z' h
    rcases hcase z with ⟨p, rfl⟩ | ⟨s, t, ht, rfl⟩ <;>
      rcases hcase z' with ⟨p', rfl⟩ | ⟨s', t', ht', rfl⟩
    · rw [hG0, hG0] at h
      rw [hx h]
    · rw [hG0, hG1] at h
      exact absurd (hkx s' t' (h ▸ mem_range_self p)) ht'
    · rw [hG0, hG1] at h
      exact absurd (hkx s t (h ▸ mem_range_self p')) ht
    · rw [hG1, hG1] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hk h)
      rfl
  refine ⟨⟨_, hGc.comp e.symm.continuous⟩, hGi.comp e.symm.injective, ?_, fun s => ?_⟩
  · refine (e.symm.surjective.range_comp G).trans (subset_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      rcases hcase z with ⟨p, rfl⟩ | ⟨s, t, -, rfl⟩
      exacts [.inl ⟨p, (hG0 p).symm⟩, .inr ⟨(s, t), (hG1 s t).symm⟩]
    · rintro _ (⟨p, rfl⟩ | ⟨⟨s, t⟩, rfl⟩)
      exacts [⟨_, hG0 p⟩, ⟨_, hG1 s t⟩]
  · rw [← hG1]
    exact congrArg G (e.symm_apply_eq.2 (he ⟨_, hY s 0⟩ (hib.subset (mem_range_self s))
      (by simp)).symm)

end FurtherProofs.NearSpheres
