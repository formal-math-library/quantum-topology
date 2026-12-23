/-
An isotopy near the rims of discs which gives them the germs of other discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ImplantedIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.RimShear

/-!
# Discs with the same rims get the same germs

Two systems of discs on one side of a surface which have the same rims need not have the same germs
along them. An isotopy of the manifold which does not move the points of the surface gives the discs
of the first system the germs of the second.

## Main results

* `exists_isotopy_flat`: the isotopy.
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {k : M → ℝ}

/-- **Discs with the same rims** get the same germs by an isotopy near the rims which does not move
the points of the surface. -/
theorem exists_isotopy_flat [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι]
    {e e' : ι → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (he' : ∀ j, IsMeridianChart k (e' j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = e' j '' (sphere 0 1 ×ˢ {0}))
    (hd' : Pairwise fun i j => Disjoint (meridianDisc (e' i)) (meridianDisc (e' j)))
    {A : Set M} (hA : IsClosed A) (hAd' : ∀ j, Disjoint A (meridianDisc (e' j))) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t x, k x = 0 → Φ t x = x) ∧ (∀ t x, 0 < k (Φ t x) ↔ 0 < k x) ∧
      (∀ᶠ x in 𝓝ˢ A, ∀ t, Φ t x = x) ∧
      ∀ j, ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), ((e' j).symm (Φ 1 (e j (w, 0)))).2 = 0 := by
  have hψ : ∀ j, IsRimGerm ((e j).trans (e' j).symm) := fun j =>
    isRimGerm_trans_symm (he j) (he' j) (hrim j)
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j =>
    𝓝ˢ (meridianDisc (e' j))) fun i j hij => disjoint_nhdsSet_nhdsSet
      (isCompact_meridianDisc (he' i)).isClosed (isCompact_meridianDisc (he' j)).isClosed (hd' hij)
  have hW : ∀ j, IsOpen ((e' j).source ∩ e' j ⁻¹' (interior (V j) ∩ Aᶜ)) := fun j =>
    (e' j).isOpen_inter_preimage (isOpen_interior.inter hA.isOpen_compl)
  have hDW : ∀ j, sphere 0 1 ×ˢ {0} ⊆ (e' j).source ∩ e' j ⁻¹' (interior (V j) ∩ Aᶜ) :=
    fun j p hp => by
      have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨sphere_subset_closedBall hp.1, hp.2⟩
      exact ⟨(he' j).disc_subset hp', subset_interior_iff_mem_nhdsSet.2 (hV j)
        (mem_image_of_mem _ hp'), fun h => disjoint_left.1 (hAd' j) h (mem_image_of_mem _ hp')⟩
  choose Z a hZ hSZ ha ha0 hψa using fun j => (hψ j).exists_graph
  choose σ K hK hKW hσ hσK hσ0 hσc hσ1 hσi hσa using fun j =>
    exists_rimShear (hW j) (hDW j) (hZ j) (hSZ j) (ha j) (ha0 j)
  choose Φ hΦ hΦ0 hΦK hΦe using fun j => exists_implanted_isotopy (he' j).contMDiffOn
    (he' j).contMDiffOn_symm (hK j) (fun p hp => (hKW j hp).1) (hσ j) (hσK j) (hσ0 j) (hσi j)
  have hLV : ∀ j, ∀ x ∈ e' j '' K j, x ∈ V j ∧ x ∉ A := by
    rintro j _ ⟨p, hp, rfl⟩
    exact ⟨interior_subset (hKW j hp).2.1, (hKW j hp).2.2⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨn, hΨL⟩ := exists_isotopy_of_pairwise_disjoint (L := fun j => e' j '' K j)
    (fun i j hij => disjoint_left.2 fun x hi hj =>
      disjoint_left.1 (hVd hij) (hLV i x hi).1 (hLV j x hj).1) hΦ hΦ0 hΦK
  have hσs : ∀ j t, ∀ p ∈ K j, σ j (t, p) ∈ (e' j).source := fun j t p hp => by
    obtain ⟨l, -, hl, -⟩ := hσi j t
    by_contra h
    have h1 : σ j (t, σ j (t, p)) = σ j (t, p) := hσK j t _ fun h2 => h (hKW j h2).1
    have h2 : σ j (t, p) = p := hl.injective h1
    exact h (by rw [h2]; exact (hKW j hp).1)
  have hcase : ∀ t x, Ψ t x = x ∨ ∃ j, ∃ p ∈ K j, e' j p = x ∧ Ψ t x = e' j (σ j (t, p)) :=
    fun t x => by
      by_cases hx : ∃ j, x ∈ e' j '' K j
      · obtain ⟨j, p, hp, rfl⟩ := hx
        exact .inr ⟨j, p, hp, rfl, (hΨL j t _ (mem_image_of_mem _ hp)).trans
          (hΦe j t p (hKW j hp).1)⟩
      · exact .inl (hΨn t x fun j hj => hx ⟨j, hj⟩)
  refine ⟨Ψ, hΨ, hΨ0, fun t x hx => ?_, fun t x => ?_, ?_, fun j => ?_⟩
  · rcases hcase t x with h | ⟨j, p, hp, rfl, h⟩
    · exact h
    · rw [h, hσ1 j t p (((he' j).eq_zero_iff p (hKW j hp).1).1 hx)]
  · rcases hcase t x with h | ⟨j, p, hp, rfl, h⟩
    · rw [h]
    · rw [h, (he' j).pos_iff _ (hσs j t p hp), (he' j).pos_iff p (hKW j hp).1, hσc]
  · have hc : IsClosed (⋃ j, e' j '' K j) := isClosed_iUnion_of_finite fun j =>
      ((hK j).image_of_continuousOn ((e' j).continuousOn.mono fun p hp => (hKW j hp).1)).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhdsSet.2 fun x hx h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (hLV j x hj).2 hx] with x hx t
    exact hΨn t x fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)
  · have hτc : ∀ w ∈ sphere (0 : ℂ) 1, ContinuousAt
        (fun w : ℂ => ((e j).trans (e' j).symm) (w, 0)) w := fun w hw =>
      ContinuousAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) (((e j).trans (e' j).symm).continuousAt
        ((hψ j).mem_source (mem_sphere_zero_iff_norm.1 hw))) (by fun_prop)
    refine mem_nhdsSet_iff_forall.2 fun w hw => ?_
    have hw1 := mem_sphere_zero_iff_norm.1 hw
    have hzw := (hψ j).apply_mem hw1
    have hs := (hψ j).mem_source hw1
    have hs' : (w, (0 : ℝ)) ∈ (e j).source ∧ e j (w, 0) ∈ (e' j).target := by simpa using hs
    have hVw : V j ∈ 𝓝 (e j (w, 0)) := by
      refine mem_nhdsSet_iff_forall.1 (hV j) _ ?_
      obtain ⟨p, hp, hpw⟩ := (hrim j).subset (mem_image_of_mem (e j)
        (show (w, (0 : ℝ)) ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) from ⟨hw, rfl⟩))
      exact ⟨p, ⟨sphere_subset_closedBall hp.1, hp.2⟩, hpw⟩
    have hw0 : ContinuousAt (fun u : ℂ => (u, (0 : ℝ))) w := by fun_prop
    filter_upwards [mem_nhdsSet_iff_forall.1 (hψa j) w hw,
      (hτc w hw).fst.eventually (mem_nhdsSet_iff_forall.1 ((hσa j).and ((hW j).preimage
        (f := fun z : ℂ => (z, (0 : ℝ))) (by fun_prop) |>.mem_nhdsSet.2 fun z hz =>
          hDW j ⟨hz, rfl⟩)) _ (mem_sphere_zero_iff_norm.2 hzw.1)),
      hw0.eventually_mem (((e j).trans (e' j).symm).open_source.mem_nhds hs),
      (ContinuousAt.comp (f := fun u : ℂ => (u, (0 : ℝ))) ((e j).continuousAt hs'.1)
        hw0).eventually_mem hVw] with u hu hu1 hu2 hu3
    have hu2' : (u, (0 : ℝ)) ∈ (e j).source ∧ e j (u, 0) ∈ (e' j).target := by simpa using hu2
    set q : ℂ × ℝ := (e' j).symm (e j (u, 0))
    have hq : e' j q = e j (u, 0) := (e' j).right_inv hu2'.2
    have hqs : q ∈ (e' j).source := (e' j).map_target hu2'.2
    have hΨq : Ψ 1 (e j (u, 0)) = e' j (σ j (1, q)) := by
      by_cases hqK : q ∈ K j
      · rw [← hq, hΨL j 1 _ (mem_image_of_mem _ hqK), hΦe j 1 _ hqs]
      · rw [hσK j 1 _ hqK, hq]
        refine hΨn 1 _ fun i hi => ?_
        by_cases hij : i = j
        · subst hij
          obtain ⟨p, hp, hpq⟩ := hi
          exact hqK ((e' i).injOn (hKW i hp).1 hqs (hpq.trans hq.symm) ▸ hp)
        · exact disjoint_left.1 (hVd hij) (hLV i _ hi).1 hu3
    have hq1 : q = (q.1, a j q.1) := Prod.ext rfl hu
    have hq2 : σ j (1, q.1, a j q.1) = (q.1, 0) := hu1.1
    have hq3 : (q.1, (0 : ℝ)) ∈ (e' j).source := hu1.2.1
    rw [hΨq, hq1, hq2, (e' j).left_inv hq3]

end FurtherProofs.KuperbergFramed
