/-
A complete system of circles that kills another one of the same size is killed by it.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Exchange
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ParallelReplace
import Canon.Bridge.Proofs.Sutured.Moves.Slides.SurgeryStep
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemChains
import Canon.Lemmas.Sutured.Slides.CappingExists
import Canon.Lemmas.Sutured.Slides.SeparatedTwin

/-!
# Systems that kill systems

Let a complete system of circles on an open surface kill the circles of a second one with at least
as many members. Surgeries remove the crossings, and then the circles of the second system are
exchanged for circles of the first one, which stays complete. When they are used up the systems
coincide, so the second system kills the first one, too.

## Main results

* `Sutured.Slides.isKilledBy_of_le`: systems on an open surface.
* `FurtherProofs.FloerNaturality.IsSystem.isKilledBy_of_le`: systems on a based surface.
-/

noncomputable section

open Set Function Canon FloerAnalysis TopologicalSpace
open scoped Manifold ContDiff

namespace Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [SecondCountableTopology X] {n m : ℕ}

/-- When a member of a system is replaced and killed by the new system, then the new system kills
what the old one does. -/
theorem isKilledBy_of_update {γ : Fin n → Circle → X} {i : Fin n} {c : Circle → X}
    (h : IsKilledBy (fun l => range (update γ i c l)) (range (γ i))) (l : Fin n) :
    IsKilledBy (fun l => range (update γ i c l)) (range (γ l)) := by
  rcases eq_or_ne l i with rfl | hl
  · exact h
  · have h' := isKilledBy_self (fun l => range (update γ i c l)) l
    rwa [update_of_ne hl] at h'

/-- Disjoint systems: circles of the second one are exchanged for circles of the first one. -/
theorem isKilledBy_of_disjoint (N : ℕ) {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ) (hnm : n ≤ m)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hd : ∀ l j, range (γ l) = range (δ j) ∨ Disjoint (range (γ l)) (range (δ j)))
    (hN : Nat.card {j // ∀ l, range (γ l) ≠ range (δ j)} = N) (i : Fin n) :
    IsKilledBy (fun j => range (δ j)) (range (γ i)) := by
  induction N using Nat.strong_induction_on generalizing γ i with
  | _ N ih =>
    by_cases hall : ∀ j, ∃ l, range (γ l) = range (δ j)
    · choose f hf using hall
      have hinj : Injective f := fun a b hab => by
        by_contra hne
        have h : range (δ a) = range (δ b) := by rw [← hf a, ← hf b, hab]
        exact disjoint_left.1 (hδ.disjoint hne) (mem_range_self 1) (h ▸ mem_range_self 1)
      obtain rfl : n = m := hnm.antisymm (by simpa using Fintype.card_le_of_injective f hinj)
      obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hinj i
      rw [hf]
      exact isKilledBy_self _ j
    · push Not at hall
      obtain ⟨k, hk₀⟩ := hall
      obtain ⟨C⟩ := hγ.nonempty_capping
      obtain ⟨C'⟩ := hδ.nonempty_capping
      have hkγ : range (δ k) ⊆ (⋃ l, range (γ l))ᶜ := fun x hx hx' => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
        exact disjoint_left.1 ((hd l k).resolve_left (hk₀ l)) hl hx
      obtain ⟨g, hg, hgr⟩ := C.exists_disc_of_isKilledBy (hδ.isSmoothEmbedding k).isEmbedding
        hkγ (hk k)
      obtain ⟨l, s, hl, hin, hout⟩ := Capping.exists_separated_twin C C' hδ hg.isCompact_image
        (hg.isOpen_image_ball C.hasPlaneCharts) ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩
        (image_mono Metric.ball_subset_closedBall) (fun y ⟨⟨w, hw, e⟩, hy⟩ => by
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
          · exact absurd ⟨w, mem_ball_zero_iff.2 h, e⟩ hy
          · obtain ⟨u, hu⟩ := hgr.subset ⟨w, mem_sphere_zero_iff_norm.2 h, e⟩
            exact ⟨_, ⟨hkγ (mem_range_self u), mem_iUnion.2 ⟨k, mem_range_self u⟩⟩, hu⟩)
      obtain ⟨hγ₁, -, -, hback⟩ := exists_exchange hγ C (hδ.isSmoothEmbedding k) hkγ hg hgr
        hin hout
      have hne : ∀ j, range (γ l) ≠ range (δ j) := fun j h =>
        hl fun x hx => mem_iUnion.2 ⟨j, h ▸ hx⟩
      have hγ₁γ := isKilledBy_of_update hback
      refine (hγ₁γ i).trans (ih _ ?_ hγ₁ (fun j => (hk j).trans hγ₁γ) (fun l' j => ?_) rfl)
      · rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro l'
          rcases eq_or_ne l' l with rfl | hl'
          · exact hne j
          · simpa [update_of_ne hl'] using hj l'
        · have h := hsub (show k ∈ Finset.univ.filter _ by simpa using hk₀)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h l (by rw [update_self])
      · rcases eq_or_ne l' l with rfl | hl'
        · rw [update_self]
          rcases eq_or_ne k j with rfl | hkj
          · exact .inl rfl
          · exact .inr (hδ.disjoint hkj)
        · rw [update_of_ne hl']
          exact hd l' j

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Transverse systems: surgeries remove the crossings. -/
theorem isKilledBy_of_transverse (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (o : Canon.ManifoldOrientation (𝓡 2) F)
    (N : ℕ) {γ : Fin n → Circle → X} {δ : Fin m → Circle → X} (C : Capping γ)
    (z : Fin m → SimpleClosedCurve (𝓡 2) F) (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ)
    (hnm : n ≤ m) (hz : ∀ j, (z j).range = d '' range (δ j))
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (ht : ∀ l j, (C.core d l).IsTransverse (z j))
    (hN : ∑ p : Fin n × Fin m, ((C.core d p.1).range ∩ (z p.2).range).ncard = N) (i : Fin n) :
    IsKilledBy (fun j => range (δ j)) (range (γ i)) := by
  classical
  induction N using Nat.strong_induction_on generalizing γ δ z i with
  | _ N ih =>
    by_cases hmeet : ∃ k t l, z k t ∈ (C.core d l).range
    · obtain ⟨k, hmeet⟩ := hmeet
      have hcurve : (range fun t => d.symm (z k t)) = range (δ k) := by
        rw [range_comp' (d.symm : F → X) (z k).toFun, show range (z k).toFun = d '' range (δ k) from
          hz k, image_image]
        simp
      obtain ⟨l₀, s, c, D, w, f, hf, ρ, hc, hcw, hcd, hD, hDr, hin, hout, hfz, hfg, hpar, hwt, hwn,
        hwg⟩ := C.exists_surgery_step d hγ o (fun j : {j // j ≠ k} => z j) (z k)
          (fun j => by rw [hz, hz]; exact (disjoint_image_iff d.injective).2 (hδ.disjoint j.2))
          (hcurve ▸ hk k) (fun l => ht l k) (fun l j => ht l j) hmeet
      obtain ⟨c', hc', hc'r⟩ := exists_circle_of_curve d (hf.parallel ρ)
      obtain ⟨hδ₁, -, hkc', -⟩ := parallel_replace d o hδ hf (hfz.symm ▸ hz k)
        (fun l hl => hz l ▸ hfg ⟨l, hl⟩) hc' hc'r
      obtain ⟨hγ₁, -, -, hback⟩ := exists_exchange hγ C hc hcd hD hDr hin hout
      obtain ⟨C₁⟩ := hγ₁.nonempty_capping
      have hz₁ : ∀ j, (update z k (hf.parallel ρ) j).range = d '' range (update δ k c' j) :=
        fun j => by
          rcases eq_or_ne j k with rfl | hj
          · rw [update_self, update_self, hc'r]
          · rw [update_of_ne hj, update_of_ne hj, hz]
      have hcore : ∀ l, (C₁.core d l).range = if l = l₀ then w.range else (C.core d l).range :=
        fun l => by
          rw [Capping.core, C₁.range_parallel_zero]
          split_ifs with hl
          · rw [hl, update_self, hcw]
          · rw [update_of_ne hl, Capping.core, C.range_parallel_zero]
      have hγ₁γ := isKilledBy_of_update hback
      have hδδ₁ : ∀ j, IsKilledBy (fun j => range (δ j)) (range (update δ k c' j)) := fun j => by
        rcases eq_or_ne j k with rfl | hj
        · rwa [update_self]
        · rw [update_of_ne hj]
          exact isKilledBy_self (fun j => range (δ j)) j
      have ht₁ : ∀ l j, (C₁.core d l).IsTransverse (update z k (hf.parallel ρ) j) ∧
          ((C₁.core d l).range ∩ (update z k (hf.parallel ρ) j).range).ncard ≤
            ((C.core d l).range ∩ (z j).range).ncard := fun l j => by
        rcases eq_or_ne l l₀ with rfl | hl <;> rcases eq_or_ne j k with rfl | hj
        · rw [update_self, hcore, if_pos rfl]
          exact ⟨hwt.of_range_eq (by rw [hcore, if_pos rfl]) rfl, hwn.le⟩
        · rw [update_of_ne hj, hcore, if_pos rfl]
          exact ⟨(hwg ⟨j, hj⟩).1.of_range_eq (by rw [hcore, if_pos rfl]) rfl, (hwg ⟨j, hj⟩).2⟩
        · rw [update_self, hcore, if_neg hl]
          exact ⟨(hpar l).1.of_range_eq (by rw [hcore, if_neg hl]) rfl, (hpar l).2.le⟩
        · rw [update_of_ne hj, hcore, if_neg hl]
          exact ⟨(ht l j).of_range_eq (by rw [hcore, if_neg hl]) rfl, le_rfl⟩
      refine (hγ₁γ i).trans fun l => IsKilledBy.trans (ih _ ?_ C₁ (update z k (hf.parallel ρ)) hγ₁
        hδ₁ hz₁ (fun j => (hδδ₁ j).trans fun j' => (hk j').trans hγ₁γ) (fun l j => (ht₁ l j).1) rfl
          l) hδδ₁
      rw [← hN]
      refine Finset.sum_lt_sum (fun p _ => (ht₁ p.1 p.2).2) ⟨(l₀, k), Finset.mem_univ _, ?_⟩
      simp only [hcore, if_true, update_self]
      exact hwn
    · push Not at hmeet
      refine isKilledBy_of_disjoint _ hγ hδ hnm hk (fun l j => .inr ?_) rfl i
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨t, hxt⟩ := (hz j).symm.subset (mem_image_of_mem d hx')
      exact hmeet j t l ((C.range_parallel_zero d l).symm.subset ⟨x, hx, hxt.symm⟩)

/-- **A complete system that kills another one** with at least as many circles is killed by it. -/
theorem isKilledBy_of_le {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ) (hnm : n ≤ m)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j))) (i : Fin n) :
    IsKilledBy (fun j => range (δ j)) (range (γ i)) := by
  obtain ⟨F, _, _, _, _, o, ⟨d⟩⟩ := exists_planeModel X
  obtain ⟨C⟩ := hγ.nonempty_capping
  obtain ⟨δ', hδ', -, hkd, -, ht⟩ := C.exists_transverse d o hδ
  choose z hz using fun j => exists_curve d (hδ'.isSmoothEmbedding j)
  exact (isKilledBy_of_transverse d o _ C z hγ hδ' hnm hz (fun j => (hkd j).trans hk)
    (fun l j => ht l j (z j) (hz j)) rfl i).trans hkd

end Sutured.Slides

namespace FurtherProofs.FloerNaturality

open Sutured.Slides

variable {F : BasedSurface} {n m : ℕ}

/-- **A system that kills another one** with at least as many circles, off the basepoint, is killed
by it. -/
theorem IsSystem.isKilledBy_of_le {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    {b : Fin m → SimpleClosedCurve (𝓡 2) F} (ha : IsSystem a) (hb : IsSystem b) (hnm : n ≤ m)
    (hab : ∀ j, IsKilledBy (fun i => (Subtype.val ⁻¹' (a i).range : Set ({F.point}ᶜ : Set F)))
      (Subtype.val ⁻¹' (b j).range)) (i : Fin n) :
    IsKilledBy (fun j => (Subtype.val ⁻¹' (b j).range : Set ({F.point}ᶜ : Set F)))
      (Subtype.val ⁻¹' (a i).range) := by
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let U : Opens S := ⟨{Φ.symm F.point}ᶜ, isOpen_compl_singleton⟩
  let e : U ≃ₜ ({F.point}ᶜ : Set F) := Φ.toHomeomorph.subtype fun x =>
    not_congr (Φ.toEquiv.eq_symm_apply (x := F.point) (y := x))
  have read : ∀ {k : ℕ} {c : Fin k → SimpleClosedCurve (𝓡 2) F}, IsSystem c →
      ∃ γ : Fin k → Circle → U, IsCompleteSystem γ ∧
        ∀ i, e ⁻¹' (Subtype.val ⁻¹' (c i).range) = range (γ i) := fun {k c} hc => by
    obtain ⟨V, hV⟩ := Body.exists_isOfSystem hc.disjoint hc.notMem hc.isConnected
    choose γ hγs hγ using fun i => exists_circle_of_curve Φ (c i)
    obtain ⟨δ, hδ, hδγ⟩ := exists_isCompleteSystem (U := U) (hV.isSystem Φ.symm hγs fun i => by
      rw [← hγ i, image_image]
      simp) rfl
    refine ⟨δ, hδ, fun i => ?_⟩
    rw [← hγ i, ← hδγ i, range_comp]
    show Subtype.val ⁻¹' (Φ ⁻¹' (Φ '' (Subtype.val '' range (δ i)))) = _
    rw [preimage_image_eq (f := Φ) _ Φ.injective, preimage_image_eq _ Subtype.val_injective]
  obtain ⟨γ, hγ, hγa⟩ := read ha
  obtain ⟨δ, hδ, hδb⟩ := read hb
  have h := (Sutured.Slides.isKilledBy_of_le hγ hδ hnm
    (fun j => by simpa only [hγa, hδb] using (hab j).preimage e) i).preimage e.symm
  have hA : ∀ A, e.symm ⁻¹' (e ⁻¹' A) = A := fun A => by simp [← preimage_comp]
  simpa only [← hγa, ← hδb, hA] using h

end FurtherProofs.FloerNaturality

end
