/-
Systems of a closed surface that kill each other have the same body below some point.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ClosedStep
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ExchangeBody

/-!
# The descent on a closed surface

Two systems of circles on a closed surface of which each kills the other need not kill each other
off a given point: a handleslide may have to pass over it.  But the crossings are removed by
surgeries and the circles exchanged one by one, and each exchange keeps the body below the points
outside its disc.  So after an isotopy of the surface the systems have the same body below some
point.

## Main results

* `FloerTheory.BorderedSides.preconnectedSpace_capped`.
* `FloerTheory.BorderedSides.hasBodyUpToIsotopy_of_killed`: the descent.
-/

open Set Function Filter Topology Metric Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n m : ℕ}

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The surface capped along a system is connected. -/
theorem preconnectedSpace_capped {γ : Fin n → Circle → X} (hγ : MOV.IsSystem ∅ γ)
    (C : Capping γ) : PreconnectedSpace C.Surface := by
  refine ⟨?_⟩
  rw [← (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_range C.centre)).closure_eq]
  refine IsPreconnected.closure ?_
  rw [show (range C.centre)ᶜ = C.incl '' (⋃ i, range (γ i))ᶜ from C.image_incl.symm]
  exact hγ.isPreconnected_compl.image _ C.contMDiffOn_incl.continuousOn

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The rim of the disc of a circle lies in the images of the circles it comes from. -/
private theorem rim_subset {γ : Fin n → Circle → X} {δ : Fin m → Circle → X} {C : Capping γ}
    {g : ℂ → C.Surface} {k : Fin m} (hkγ : range (δ k) ⊆ (⋃ l, range (γ l))ᶜ)
    (hgr : g '' sphere 0 1 = range (C.incl ∘ δ k)) :
    g '' sphere 0 1 ⊆ C.incl '' ((⋃ i, range (γ i))ᶜ ∩ ⋃ j, range (δ j)) := by
  rw [hgr]
  rintro _ ⟨u, rfl⟩
  exact ⟨δ k u, ⟨hkγ (mem_range_self u), mem_iUnion.2 ⟨k, mem_range_self u⟩⟩, rfl⟩

/-- Systems that kill each other and whose circles are equal or disjoint. -/
private theorem hasBody_of_disjoint (N : ℕ) {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : MOV.IsSystem ∅ γ) (hδ : MOV.IsSystem ∅ δ)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i)))
    (hd : ∀ l j, range (γ l) = range (δ j) ∨ Disjoint (range (γ l)) (range (δ j)))
    (hN : Nat.card {j // ∀ l, range (γ l) ≠ range (δ j)} = N) : HasBodyUpToIsotopy γ δ := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  induction N using Nat.strong_induction_on generalizing γ with
  | _ N ih =>
    obtain ⟨C⟩ := nonempty_capping hγ.isSmoothEmbedding hγ.disjoint
    obtain ⟨C'⟩ := nonempty_capping hδ.isSmoothEmbedding hδ.disjoint
    by_cases hall : ∀ j, ∃ l, range (γ l) = range (δ j)
    · choose f hf using hall
      have hsurj : ∀ l, ∃ j, range (δ j) = range (γ l) := fun l => by
        by_contra hl
        push Not at hl
        have hdl : range (γ l) ⊆ (⋃ j, range (δ j))ᶜ := fun x hx hx' => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
          rcases hd l j with h | h
          · exact hl j h.symm
          · exact disjoint_left.1 h hx hj
        obtain ⟨g, hg, hgr⟩ := C'.exists_disc_of_isKilledBy (hγ.isSmoothEmbedding l).isEmbedding
          hdl (hk' l)
        obtain ⟨j, s, hj, -⟩ := exists_separated_twin_closed hγ C' hg (rim_subset hdl hgr)
        exact hj fun x hx => mem_iUnion.2 ⟨f j, (hf j).symm ▸ hx⟩
      obtain ⟨x₀⟩ : Nonempty X := inferInstance
      obtain ⟨p, -, hp⟩ :=
        C.dense_compl_circles.inter_open_nonempty univ isOpen_univ ⟨x₀, trivial⟩
      refine ⟨.refl, p, HaveSameBody.of_forall_exists_eq (fun i hi => hp ?_) (fun i => ?_)
        fun j => ?_⟩
      · exact mem_iUnion.2 ⟨i, by simpa [Isotopy.AmbientIsotopy.refl] using hi⟩
      · obtain ⟨j, hj⟩ := hsurj i
        exact ⟨j, by simpa [Isotopy.AmbientIsotopy.refl] using hj⟩
      · exact ⟨f j, by simpa [Isotopy.AmbientIsotopy.refl] using hf j⟩
    · push Not at hall
      obtain ⟨k, hk₀⟩ := hall
      have hkγ : range (δ k) ⊆ (⋃ l, range (γ l))ᶜ := fun x hx hx' => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
        exact disjoint_left.1 ((hd l k).resolve_left (hk₀ l)) hl hx
      obtain ⟨g, hg, hgr⟩ := C.exists_disc_of_isKilledBy (hδ.isSmoothEmbedding k).isEmbedding
        hkγ (hk k)
      obtain ⟨i, s, hi, hin, hout⟩ := exists_separated_twin_closed hδ C hg (rim_subset hkγ hgr)
      obtain ⟨hγ₁, hkill⟩ :=
        exists_exchange_closed hγ C (hδ.isSmoothEmbedding k) hkγ hg hgr hin hout
      refine HasBodyUpToIsotopy.of_exchange hγ C (hδ.isSmoothEmbedding k) hkγ hg hgr hin hout ?_
      obtain ⟨w, hw, hwg⟩ := exists_notMem_disc C hg
      have hback := isKilledBy_of_compl_singleton (fun h => hw (mem_iUnion.2 ⟨i, h⟩))
        (hkill w hw hwg).2
      have hne : ∀ j, range (γ i) ≠ range (δ j) := fun j h =>
        hi fun x hx => mem_iUnion.2 ⟨j, h ▸ hx⟩
      have hγ₁γ : ∀ l, IsKilledBy (fun l => range (update γ i (δ k) l)) (range (γ l)) := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · exact hback
        · have h := isKilledBy_self (fun l => range (update γ i (δ k) l)) l
          rwa [update_of_ne hl] at h
      refine ih _ ?_ hγ₁ (fun j => (hk j).trans hγ₁γ) (fun l => ?_) (fun l j => ?_) rfl
      · rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro l
          rcases eq_or_ne l i with rfl | hl
          · exact hne j
          · simpa [update_of_ne hl] using hj l
        · have h := hsub (show k ∈ Finset.univ.filter _ by simpa using hk₀)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h i (by rw [update_self])
      · rcases eq_or_ne l i with rfl | hl
        · rw [update_self]
          exact isKilledBy_self _ k
        · rw [update_of_ne hl]
          exact hk' l
      · rcases eq_or_ne l i with rfl | hl
        · rw [update_self]
          rcases eq_or_ne k j with rfl | hkj
          · exact Or.inl rfl
          · exact Or.inr (hδ.disjoint hkj)
        · rw [update_of_ne hl]
          exact hd l j

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Transverse systems, by induction on the crossings. -/
private theorem hasBody_of_transverse (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (o : ManifoldOrientation (𝓡 2) F) (N : ℕ) {γ : Fin n → Circle → X}
    {δ : Fin m → Circle → X} (C : Capping γ) (z : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hγ : MOV.IsSystem ∅ γ) (hδ : MOV.IsSystem ∅ δ)
    (hz : ∀ j, (z j).range = d '' range (δ j))
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i)))
    (ht : ∀ l j, (C.core d l).IsTransverse (z j))
    (hN : ∑ p : Fin n × Fin m, ((C.core d p.1).range ∩ (z p.2).range).ncard = N) :
    HasBodyUpToIsotopy γ δ := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  induction N using Nat.strong_induction_on generalizing γ δ z with
  | _ N ih =>
    by_cases hmeet : ∃ k t l, z k t ∈ (C.core d l).range
    · obtain ⟨k, hmeet⟩ := hmeet
      have hcurve : (range fun t => d.symm (z k t)) = range (δ k) := by
        rw [range_comp' (d.symm : F → X) (z k).toFun, show range (z k).toFun = d '' range (δ k) from
          hz k, image_image]
        simp
      have := preconnectedSpace_capped hγ C
      obtain ⟨i, s, c, D, w, f, hf, ρ, hc, hcw, hcd, hD, hDr, hin, hout, hfz, hfg, hpar, hwt, hwn,
        hwg⟩ := C.exists_surgery_step_connected d o (fun j : {j // j ≠ k} => z j) (z k)
          (fun j => by rw [hz, hz]; exact (disjoint_image_iff d.injective).2 (hδ.disjoint j.2))
          (hcurve ▸ hk k) (fun l => ht l k) (fun l j => ht l j) hmeet
      obtain ⟨c', hc', hc'r⟩ := exists_circle_of_curve d (hf.parallel ρ)
      obtain ⟨Ψ, hΨ⟩ := exists_isotopy_parallel d o hf (hfz.symm ▸ hz k)
        (fun l hl => hz l ▸ hfg ⟨l, hl⟩) hc'r
      obtain ⟨hδ₁, hδ₁δ, hδδ₁⟩ := isSystem_of_isotopy hδ Ψ (fun l => by
        rcases eq_or_ne l k with rfl | hl
        · rwa [update_self]
        · rw [update_of_ne hl]; exact hδ.isSmoothEmbedding l) hΨ
      obtain ⟨hγ₁, hkill⟩ := exists_exchange_closed hγ C hc hcd hD hDr hin hout
      obtain ⟨v, hv, hvD⟩ := exists_notMem_disc C hD
      obtain ⟨hkv, hkv'⟩ := hkill v hv hvD
      have hkc := isKilledBy_of_compl_singleton (S := range c) (fun ⟨u, hu⟩ =>
        hvD (image_mono sphere_subset_closedBall (hDr ▸ ⟨u, congrArg C.incl hu⟩))) hkv
      have hback := isKilledBy_of_compl_singleton (fun h => hv (mem_iUnion.2 ⟨i, h⟩)) hkv'
      obtain ⟨C₁⟩ := nonempty_capping hγ₁.isSmoothEmbedding hγ₁.disjoint
      have hz₁ : ∀ j, (update z k (hf.parallel ρ) j).range = d '' range (update δ k c' j) :=
        fun j => by
          rcases eq_or_ne j k with rfl | hj
          · rw [update_self, update_self, hc'r]
          · rw [update_of_ne hj, update_of_ne hj, hz]
      have hcore : ∀ l, (C₁.core d l).range = if l = i then w.range else (C.core d l).range :=
        fun l => by
          rw [Capping.core, C₁.range_parallel_zero]
          split_ifs with hl
          · rw [hl, update_self, hcw]
          · rw [update_of_ne hl, Capping.core, C.range_parallel_zero]
      have hγ₁γ : ∀ l, IsKilledBy (fun l => range (update γ i c l)) (range (γ l)) := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · exact hback
        · have h := isKilledBy_self (fun l => range (update γ i c l)) l
          rwa [update_of_ne hl] at h
      have ht₁ : ∀ l j, (C₁.core d l).IsTransverse (update z k (hf.parallel ρ) j) ∧
          ((C₁.core d l).range ∩ (update z k (hf.parallel ρ) j).range).ncard ≤
            ((C.core d l).range ∩ (z j).range).ncard := fun l j => by
        rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne j k with rfl | hj
        · rw [update_self, hcore, if_pos rfl]
          exact ⟨hwt.of_range_eq (by rw [hcore, if_pos rfl]) rfl, hwn.le⟩
        · rw [update_of_ne hj, hcore, if_pos rfl]
          exact ⟨(hwg ⟨j, hj⟩).1.of_range_eq (by rw [hcore, if_pos rfl]) rfl, (hwg ⟨j, hj⟩).2⟩
        · rw [update_self, hcore, if_neg hl]
          exact ⟨(hpar l).1.of_range_eq (by rw [hcore, if_neg hl]) rfl, (hpar l).2.le⟩
        · rw [update_of_ne hj, hcore, if_neg hl]
          exact ⟨(ht l j).of_range_eq (by rw [hcore, if_neg hl]) rfl, le_rfl⟩
      refine HasBodyUpToIsotopy.of_exchange hγ C hc hcd hD hDr hin hout
        (HasBodyUpToIsotopy.of_isotopy ?_ Ψ hΨ)
      refine ih _ ?_ C₁ (update z k (hf.parallel ρ)) hγ₁ hδ₁ hz₁ (fun j => ?_) (fun l => ?_)
        (fun l j => (ht₁ l j).1) rfl
      · rw [← hN]
        refine Finset.sum_lt_sum (fun p _ => (ht₁ p.1 p.2).2) ⟨(i, k), Finset.mem_univ _, ?_⟩
        simp only [hcore, if_true, update_self]
        exact hwn
      · exact (hδ₁δ j).trans fun j' => (hk j').trans hγ₁γ
      · refine IsKilledBy.trans ?_ fun l' => (hk' l').trans hδδ₁
        rcases eq_or_ne l i with rfl | hl
        · rwa [update_self]
        · rw [update_of_ne hl]
          exact isKilledBy_self (fun l => range (γ l)) l
    · push Not at hmeet
      refine hasBody_of_disjoint _ hγ hδ hk hk' (fun l j => Or.inr ?_) rfl
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨t, hxt⟩ := (hz j).symm.subset (mem_image_of_mem d hx')
      exact hmeet j t l ((C.range_parallel_zero d l).symm.subset ⟨x, hx, hxt.symm⟩)

/-- **Descent on a closed surface.** Systems that kill each other's circles have, after an
isotopy, the same body below some point. -/
theorem hasBodyUpToIsotopy_of_killed {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : MOV.IsSystem ∅ γ) (hδ : MOV.IsSystem ∅ δ)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i))) : HasBodyUpToIsotopy γ δ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  obtain ⟨F, _, _, _, _, o, ⟨d⟩⟩ := exists_planeModel X
  obtain ⟨C⟩ := nonempty_capping hγ.isSmoothEmbedding hγ.disjoint
  obtain ⟨δ', Ψ, hs, he, ht⟩ := exists_isotopy_transverse d o C hδ
  obtain ⟨hδ', hkd, hkd'⟩ := isSystem_of_isotopy hδ Ψ hs he
  choose z hz using fun j => exists_curve d (hs j)
  exact HasBodyUpToIsotopy.of_isotopy (hasBody_of_transverse d o _ C z hγ hδ' hz
    (fun j => (hkd j).trans hk) (fun i => (hk' i).trans hkd') (fun l j => ht l j (z j) (hz j)) rfl)
    Ψ he

end FloerTheory.BorderedSides

end
