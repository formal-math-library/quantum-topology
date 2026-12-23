/-
Convex orbits of word-hyperbolic subgroups of right-angled Artin groups.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.GroupTheory.WordHyperbolic
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.CayleyDistance
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Hull
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex

/-!
# Convex orbits in right-angled Artin groups

A group that acts through an injective homomorphism on a convex set of elements of a right-angled
Artin group with finitely many orbits is quasi-isometric to that set. So if it is word-hyperbolic,
each of its quasiconvex subgroups keeps the intervals between its elements nearby, and is a
virtual retract by the hull and completion construction.
-/

open SimpleGraph (Walk)

universe u w

namespace SimpleGraph.RightAngledArtinGroup

/-- If a word-hyperbolic group acts through an injective homomorphism on a convex set of vertices
of a right-angled Artin group with finitely many orbits, its quasiconvex subgroups are virtual
retracts. -/
theorem isVirtualRetract_of_convex {P : Type u} [Group P] {V : Type w} [Finite V] {Γ : SimpleGraph V}
    {f : P →* Γ.RightAngledArtinGroup} (hf : Function.Injective f)
    {C : Set Γ.RightAngledArtinGroup} (hfC : ∀ p, f p ∈ C)
    (hconv : ∀ a ∈ C, ∀ b ∈ C, ∀ m, Between a m b → m ∈ C)
    {F : Set Γ.RightAngledArtinGroup} (hF : F.Finite) (horb : ∀ g ∈ C, ∃ p, ∃ c ∈ F, g = f p * c)
    (hyp : Group.IsWordHyperbolic P) {S : Set P} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {H : Subgroup P} (hH : H.IsQuasiconvex S) : H.IsVirtualRetract := by
  let _ : MulAction P Γ.RightAngledArtinGroup := MulAction.compHom _ f
  have hsmul : ∀ (p : P) (g : Γ.RightAngledArtinGroup), p • g = f p * g := fun _ _ => rfl
  have hsmul1 : ∀ p : P, p • (1 : Γ.RightAngledArtinGroup) = f p := fun p => mul_one _
  obtain ⟨D, hD⟩ := (hF.image length).bddAbove
  obtain ⟨κ, hκ⟩ := hH.exists_near_orbit hyp hS hgen (connected_cayley Γ)
    (fun p a b h => by
      simp only [SimpleGraph.mulCayley_adj, hsmul] at h ⊢
      simpa [mul_assoc] using h) 1
    (D := D)
    (fun a b p hp v hv => by
      have hb := between_of_mem_support p hp hv
      rw [hsmul1, hsmul1] at hb
      obtain ⟨q, c, hc, rfl⟩ := horb v (hconv _ (hfC a) _ (hfC b) v hb)
      refine ⟨q, ?_⟩
      rw [hsmul1, dist_cayley, mul_inv_rev, inv_mul_cancel_right, length_inv]
      exact hD ⟨c, hc, rfl⟩)
    (fun n => by
      simp only [hsmul1, dist_cayley, inv_one, one_mul]
      exact (finite_setOf_length_le n).preimage hf.injOn)
  refine Subgroup.IsVirtualRetract.of_map hf (isVirtualRetract_of_near _ (κ := κ) ?_)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ m hm
  rw [← hsmul1 a, ← hsmul1 b] at hm
  obtain ⟨p, hp, hmp⟩ := hm.exists_mem_support
  obtain ⟨h, hh, hd⟩ := hκ a ha b hb p hp m hmp
  rw [hsmul1, dist_cayley] at hd
  exact ⟨f h, Subgroup.mem_map_of_mem f hh, by rwa [length_inv_mul_comm]⟩

end SimpleGraph.RightAngledArtinGroup
