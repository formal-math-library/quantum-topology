/-
The annulus that is glued from two annuli along a circle.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapDegree
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Lift
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.IncomingCircles

/-!
# Gluing two annuli along a circle

An annulus that turns an open boundary into a circle, followed by one that turns the circle into an
open boundary, is an annulus with one open boundary on each boundary circle.

## Main results

* `FurtherNotions.CircleCapping.mem_annuliPart`
-/

open Set Function Manifold StatementNotions.OpenModuli
open FurtherNotions.OpenClosedModuli (annuliPart OrientedFamily)

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β γ : OpenBoundary L}

/-- The annulus of a single circle is connected. -/
theorem IsCapping.preconnectedSpace {A : OpenClosedFamily α β.1 0}
    {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} (hA : IsCapping A e g)
    (hc : α.numClosed = 1) (ho : α.numOpen = 0) : PreconnectedSpace A.carrier := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  let k : Fin α.numClosed := ⟨0, hc.ge⟩
  have h : g k '' annulus 1 = univ := eq_univ_of_forall fun p => by
    obtain ⟨k', x, hx, rfl⟩ | ⟨k', z, rfl⟩ := hA.mem_range b p
    · obtain rfl : k' = k := Fin.ext (by omega)
      exact mem_image_of_mem _ hx
    · exact (Fin.cast ho k').elim0
  exact ⟨h ▸ (isPreconnected_annulus (by norm_num)).image (g k) fun x hx =>
    (hA.isLocalDiffeomorphAt k x hx).contMDiffAt.continuousAt.continuousWithinAt⟩

variable {w : OrientedFamily γ.1 α 0} {e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g₀ : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier} {a : OrientedFamily α β.1 0}
  {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → a.1.carrier} {z : OrientedFamily γ.1 β.1 0}

/-- **Gluing two annuli along a circle.** -/
theorem mem_annuliPart (hw : IsPrecapping w.1 e₀ g₀) (ha : IsCapping a.1 e g)
    (hc : α.numClosed = 1) (ho : α.numOpen = 0) (h : w.IsComposite a z) :
    (annuliPart γ.1 β.1).mem z.1.toOpen := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  have hα : γ.1.numOpen = 1 ∧ β.1.numOpen = 1 := by
    have h₁ := Fintype.card_congr e₀
    have h₂ := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h₁ h₂
    omega
  have hd := h.degree_eq
  rw [hw.degree_eq, ha.degree_eq, hc, add_zero] at hd
  obtain ⟨i, j, h, -⟩ := h
  refine ⟨?_, ?_, fun k _ => ?_⟩
  · obtain ⟨_, hw⟩ := hw
    have : PreconnectedSpace w.1.carrier := hw.preconnectedSpace hc ho
    have := ha.preconnectedSpace hc ho
    let k : Fin α.numClosed := ⟨0, hc.ge⟩
    let p : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen) := ⟨⟨!₂[11, 0], by simp⟩, by
      norm_num [collar, collarRadius, EuclideanSpace.norm_eq]⟩
    have h₁ : range (i b) ∪ range (j b) = univ := eq_univ_of_forall (h.mem_range b)
    have h₂ : PreconnectedSpace z.1.carrier := by
      refine ⟨h₁ ▸ IsPreconnected.union (i b (w.1.outgoing (.inl k) b p)) (mem_range_self _)
        ((h.eq_iff b _ _).2 ⟨.inl k, p, rfl, rfl⟩ ▸ mem_range_self _)
        (isPreconnected_range (h.left.1.1.isOpenEmbedding b).continuous)
        (isPreconnected_range (h.right.1.1.isOpenEmbedding b).continuous)⟩
    exact SurfaceFamily.isReached_of_preconnectedSpace (X := z.1.toOpen) ⟨0, hα.2.ge⟩
  · rw [hα.1]
    exact (OpenClosedFamily.degree_toOpen z.1).trans hd
  · obtain ⟨k' | k', rfl⟩ := e₀.surjective k
    · exact hw.next_eq id h.left.1.1 (fun k b z => (h.incoming k b z).trans
        (congrArg (fun b' => i b (w.1.incoming k b' z)) (Subsingleton.elim _ _))) k'
    · exact (Fin.cast ho k').elim0

end FurtherNotions.CircleCapping
