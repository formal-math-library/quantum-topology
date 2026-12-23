/-
Nodal curves near another one, with and without marked points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AddMarks
import Canon.Lemmas.GromovWitten.VirtualClass.NodalLimit

/-!
# Marked points on nearby nodal curves

A nodal curve without its marked points is nearly within nodal data without marks.  With its marked
points it is nearly within the data with marks when these points lie in the discs of the marks.

## Main results

* `StableMappingClass.Moduli.NodalCurve.IsNearlyWithinBy.of_unmarked`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.NodalCurve

variable {n : ℕ} {C : NodalCurve n}

theorem specialSet_unmarked : C.unmarked.specialSet = C.branchSet := by
  rw [specialSet, show range C.unmarked.mark = ∅ from range_eq_empty _, union_empty]
  rfl

/-- A disc of the curve without marks is a marked disc when it contains no marks. -/
theorem IsMarkedDisc.of_unmarked {A N : Set C.carrier} {p : C.carrier}
    (h : C.unmarked.IsMarkedDisc A p N) (hN : ∀ i, C.mark i ∉ N) : C.IsMarkedDisc A p N := by
  obtain ⟨a, ha, haN, haA, hap, hsp⟩ := h
  rw [specialSet_unmarked] at hsp
  refine ⟨a, ha, haN, haA, hap, ?_⟩
  rw [specialSet, inter_union_distrib_left, hsp]
  refine union_eq_left.2 ?_
  rintro _ ⟨hx, i, rfl⟩
  exact absurd hx (hN i)

/-- A neck of the curve without marks is one when it contains no marks. -/
theorem IsNeck.of_unmarked {A B N : Set C.carrier} (h : C.unmarked.IsNeck A B N)
    (hN : ∀ i, C.mark i ∉ N) : C.IsNeck A B N := by
  obtain ⟨a, ha, haN, haA, haB, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := h
  · refine .inl ⟨a, ha, haN, haA, haB, ?_⟩
    rw [specialSet_unmarked] at hd
    refine disjoint_union_right.2 ⟨hd, Set.disjoint_right.2 ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hN i
  · exact .inr ⟨p, q, P, Q, hpq, hPQ, rfl, hP.of_unmarked fun i h => hN i (.inl h),
      hQ.of_unmarked fun i h => hN i (.inr h)⟩

variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Marked points on a nearby curve.**  A nodal curve that without its marks is nearly within
nodal data is so with its marks when these lie in discs of the data. -/
theorem IsNearlyWithinBy.of_unmarked {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}
    (hr : 0 < r) (ht : ∀ s, closedBall 0 r ⊆ (z s).target)
    (hd : Pairwise (Disjoint on fun s => (z s).symm '' closedBall 0 r)) {h : X → C.carrier}
    (hC : C.unmarked.IsNearlyWithinBy (Sum.elim (fun k => z (.inl k)) Fin.elim0) r ε h)
    (hm : ∀ i, C.mark i ∈ h '' ((z (.inr i)).symm '' ball 0 r)) : C.IsNearlyWithinBy z r ε h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, -, hdisj, hcov⟩ := hC
  set z₀ : (ι × Bool) ⊕ Fin 0 → OpenPartialHomeomorph X ℂ :=
    Sum.elim (fun k => z (.inl k)) Fin.elim0
  rw [specialSet_unmarked] at hfree
  have hKK : core z r ⊆ core z₀ r := fun x hx s => s.rec (fun k => hx (.inl k)) fun i => i.elim0
  -- a point of a closed disc lies in the core when it is on the circle
  have hcore : ∀ s, ∀ v ∈ closedBall (0 : ℂ) r, (z s).symm v ∈ core z r ↔ v ∈ sphere (0 : ℂ) r := by
    intro s v hv
    refine ⟨fun hx => ?_, fun hvs t ⟨w, hw, he⟩ => ?_⟩
    · refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hv).antisymm ?_)
      exact not_lt.1 fun hlt => hx s ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩
    · have hst : t = s := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨w, ball_subset_closedBall hw, rfl⟩ ⟨v, hv, he.symm⟩
      subst hst
      obtain rfl := (z t).symm.injOn (ht t (ball_subset_closedBall hw)) (ht t hv) he
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hvs)
  have hrimc : ∀ s, rim (z s) r ⊆ core z r := by
    rintro s _ ⟨v, hv, rfl⟩
    exact (hcore s v (sphere_subset_closedBall hv)).2 hv
  -- the discs of the marks
  set disc : Fin n → Set X := fun i => (z (.inr i)).symm '' closedBall 0 r
  have hoff : ∀ i k, Disjoint (disc i) ((z (.inl k)).symm '' closedBall 0 r) := fun i k =>
    hd (by simp)
  have hdK : ∀ i, disc i ⊆ core z₀ r := fun i x hx s => s.rec (fun k hxs =>
    Set.disjoint_left.1 (hoff i k) hx (image_mono ball_subset_closedBall hxs)) fun i => i.elim0
  have himg : ∀ {S T : Set X}, S ⊆ core z₀ r → T ⊆ core z₀ r → Disjoint S T →
      Disjoint (h '' S) (h '' T) := fun {S T} hS hT hST => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact Set.disjoint_left.1 hST hx (hinj (hKU (hT hx')) (hKU (hS hx)) he ▸ hx')
  have hrim : ∀ i k, Disjoint (h '' disc i) (h '' rim (z (.inl k)) r) := fun i k =>
    himg (hdK i) ((hrimc _).trans hKK)
      ((hoff i k).mono_right (image_mono sphere_subset_closedBall))
  have hnd : ∀ i k, Disjoint (h '' disc i) (neck k) := fun i k => by
    refine Set.disjoint_left.2 fun x hx hxk => ?_
    obtain h1 | h1 := (hneck k).2.subset ⟨hxk, image_mono (hdK i) hx⟩
    exacts [Set.disjoint_left.1 (hrim i _) hx h1, Set.disjoint_left.1 (hrim i _) hx h1]
  have hdd : ∀ {i i'}, i ≠ i' → Disjoint (h '' disc i) (h '' disc i') := fun {i i'} hi =>
    himg (hdK i) (hdK i') (hd fun h => hi (Sum.inr_injective h))
  have hyd : ∀ i, C.mark i ∈ h '' disc i := fun i =>
    image_mono (image_mono ball_subset_closedBall) (hm i)
  -- their images are marked discs
  have hnew : ∀ i, C.IsMarkedDisc (h '' rim (z (.inr i)) r) (C.mark i) (h '' disc i) := fun i => by
    refine isMarkedDisc_image_symm hr (ht _) (hh.continuousOn.mono ((hdK i).trans hKU))
      (hinj.mono ((hdK i).trans hKU)) (hm i) (Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨hyd i, .inr ⟨i, rfl⟩⟩))
    rintro x ⟨hx, hx' | ⟨i', rfl⟩⟩
    · exact absurd hx' (Set.disjoint_left.1 hfree (image_mono (hdK i) hx))
    · by_contra hne'
      exact Set.disjoint_left.1 (hdd fun h => hne' (by rw [h]; rfl)) hx (hyd i')
  refine ⟨U, neck, fun i => h '' disc i, hU, hKK.trans hKU, hh, hinj, hdil.mono hKK le_rfl, ?_,
    fun k => ⟨(hneck k).1.of_unmarked fun i hi => Set.disjoint_left.1 (hnd i k) (hyd i) hi, ?_⟩,
    fun i => ⟨hnew i, Subset.antisymm ?_ fun x hx => ⟨image_mono (image_mono
      sphere_subset_closedBall) hx, image_mono (hrimc _) hx⟩⟩, ?_, ?_⟩
  · refine disjoint_union_right.2 ⟨hfree.mono_left (image_mono hKK), Set.disjoint_right.2 ?_⟩
    rintro _ ⟨i, rfl⟩ ⟨x, hx, hxy⟩
    obtain ⟨x', hx', he⟩ := hm i
    obtain rfl := hinj (hKU (hKK hx)) (hKU (hdK i (image_mono ball_subset_closedBall hx')))
      (hxy.trans he.symm)
    exact hx _ hx'
  · refine Subset.antisymm ((inter_subset_inter_right _ (image_mono hKK)).trans
      (hneck k).2.subset) fun x hx => ⟨((hneck k).2.superset hx).1, ?_⟩
    obtain h1 | h1 := hx
    exacts [image_mono (hrimc _) h1, image_mono (hrimc _) h1]
  · rintro _ ⟨⟨x, hx, rfl⟩, x', hx', he⟩
    obtain rfl := hinj (hKU (hKK hx')) (hKU (hdK i hx)) he
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨_, ⟨v, (hcore _ v hv).1 hx', rfl⟩, rfl⟩
  · rintro (k | i) (k' | i') hss
    · exact hdisj (i := .inl k) (j := .inl k') fun h => hss (congrArg _ (Sum.inl_injective h))
    · exact (hnd i' k).symm
    · exact hnd i k'
    · exact hdd fun h => hss (congrArg _ h)
  · refine univ_subset_iff.1 (hcov.symm.subset.trans ?_)
    rintro x ((⟨x, hx, rfl⟩ | hx) | hx)
    · by_cases hxz : x ∈ core z r
      · exact .inl (.inl ⟨x, hxz, rfl⟩)
      obtain ⟨s, hxs⟩ := not_forall_not.1 hxz
      obtain k | i := s
      · exact absurd hxs (hx (.inl k))
      · exact .inr (mem_iUnion.2 ⟨i, x, image_mono ball_subset_closedBall hxs, rfl⟩)
    · exact .inl (.inr hx)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0

end StableMappingClass.Moduli.NodalCurve
