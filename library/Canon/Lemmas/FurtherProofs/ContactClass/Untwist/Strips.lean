/-
The strips of a page after a twist is removed from the open book.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# Strips after a twist is removed

The page of angle `π` does not change when the twist of an annulus is removed from an open book, so
its strips stay strips.

## Main results

* `FurtherProofs.ContactClass.IsUntwisted.isStripSystem`
* `FurtherProofs.ContactClass.IsUntwisted.isPageCut`
-/

open Set Function Filter Topology Manifold FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N} {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M}

namespace IsUntwisted

variable (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) (h : IsTurnedBook o T ρ H)
  (hA : IsTwistAnnulus o L ρ A)

include hU h hA

/-- The map is continuous at the points of the closed page. -/
theorem continuousAt {q : M} (hq : q ∈ L.carrier ∨ ρ q = -1) : ContinuousAt ι q :=
  (hU.isLocalDiffeomorphAt q (h.notMem_cutRing hA hq)).contMDiffAt.continuousAt

/-- **The strips stay strips.** -/
theorem isStripSystem (hF : IsStripSystem ρ T δ F) : IsStripSystem ρ' T' δ fun i => ι ∘ F i := by
  have hd : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (F i p) := fun i p hp =>
    hU.isLocalDiffeomorphAt _ (h.notMem_cutRing hA (Or.inr (hF.mem_page i p hp).1))
  have hs : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i) p := fun i p hp =>
    (hF.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have hbox : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 →
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hp => ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  exact
    { pos := hF.pos
      le_quarter := hF.le_quarter
      continuousOn := fun i p hp => (hU.continuousAt h hA
        (hF.mem_closedPage i hp)).comp_continuousWithinAt (hF.continuousOn i p hp)
      injOn := fun i => hU.bijective.1.comp_injOn (hF.injOn i)
      disjoint := fun i j hij => by
        show Disjoint (ι ∘ F i '' _) (ι ∘ F j '' _)
        rw [image_comp, image_comp]
        exact (disjoint_image_iff hU.bijective.1).2 (hF.disjoint hij)
      mem_page := fun i p hp => ⟨(hU.angle_apply _).trans (hF.mem_page i p hp).1, fun hc =>
        (hF.mem_page i p hp).2 (hU.mem_carrier_iff.1 hc)⟩
      contMDiffOn := fun i p hp => ((hd i p (hbox hp)).contMDiffAt.comp p
        (hs i p hp)).contMDiffWithinAt
      mfderiv_injective := fun i p hp v w hvw => by
        have hc := fun v => mfderiv_comp_apply p ((hd i p (hbox hp)).contMDiffAt.mdifferentiableAt
          (by simp)) ((hs i p hp).mdifferentiableAt (by simp)) v
        exact hF.mfderiv_injective i p hp (((hd i p (hbox hp)).mfderivToContinuousLinearEquiv
          (by simp)).injective ((hc v).symm.trans (hvw.trans (hc w))))
      exists_end_one := fun i => by
        obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := hF.exists_end_one i
        exact ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => by
          rw [hU.tube_apply, ← he s hs u hu, comp_apply]⟩
      exists_end_zero := fun i => by
        obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := hF.exists_end_zero i
        exact ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => by
          rw [hU.tube_apply, ← he s hs u hu, comp_apply]⟩ }

/-- **The page cuts stay page cuts.** -/
theorem isPageCut {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M}
    (hQ : IsPageCut L.carrier ρ Q a α) :
    IsPageCut L'.carrier ρ' (ι ∘ Q) a fun i => ι ∘ α i := by
  exact
    { continuousOn := fun x hx => (hU.continuousAt h hA (hQ.image_eq.le
        (mem_image_of_mem Q hx))).comp_continuousWithinAt (hQ.continuousOn x hx)
      image_eq := by
        rw [image_comp, hQ.image_eq]
        ext x
        obtain ⟨q, rfl⟩ := hU.bijective.2 x
        rw [hU.bijective.1.mem_set_image]
        exact or_congr hU.mem_carrier_iff.symm
          (Iff.of_eq (congrArg (· = -1) (hU.angle_apply q).symm))
      continuousOn_side := hQ.continuousOn_side
      injOn_side := hQ.injOn_side
      norm_side := hQ.norm_side
      disjoint_side := hQ.disjoint_side
      apply_side := fun i b s hs => congrArg ι (hQ.apply_side i b s hs)
      eq_or_of_apply_eq := fun hx hy he => hQ.eq_or_of_apply_eq hx hy (hU.bijective.1 he)
      mem_iff := fun hx => hU.mem_carrier_iff.trans (hQ.mem_iff hx) }

end IsUntwisted

end FurtherProofs.ContactClass
