/-
Corners of regions under embeddings that carry curves to curves.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Transition

/-!
# Regions and their corners under embeddings

An embedding of surfaces that keeps two families of curves carries a region whose closure lies in
its source to a region, and keeps the number of its corners.

## Main results

* `connectedComponentIn_image`: such a region goes to a region.
* `hasCorners_image`: it keeps its corners.
-/

open Set Metric Filter Topology HeegaardFloer Manifold3 BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

/-- A component is closed in its set. -/
theorem mem_component_of_mem_closure {X : Type*} [TopologicalSpace X] {F : Set X} {x v : X}
    (hv : v ∈ F) (h : v ∈ closure (connectedComponentIn F x)) : v ∈ connectedComponentIn F x := by
  rcases (connectedComponentIn F x).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · simp [he] at h
  rw [connectedComponentIn_eq hz] at h ⊢
  refine (IsPreconnected.subset_closure
    (t := insert v (connectedComponentIn F z)) isPreconnected_connectedComponentIn
    (subset_insert _ _) (insert_subset h subset_closure)).subset_connectedComponentIn
    (mem_insert_of_mem _ (mem_connectedComponentIn (connectedComponentIn_subset _ _ hz)))
    (insert_subset hv (connectedComponentIn_subset _ _)) (mem_insert _ _)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [T2Space M'] [CompactSpace M]
  {f : OpenPartialHomeomorph M M'} {A B : Set M} {A' B' : Set M'}
  (hA : ∀ x ∈ f.source, f x ∈ A' ↔ x ∈ A) (hB : ∀ x ∈ f.source, f x ∈ B' ↔ x ∈ B)
  {x : M} (hx : x ∉ A ∪ B) (hopen : IsOpen (connectedComponentIn (A ∪ B)ᶜ x))
  (hcl : closure (connectedComponentIn (A ∪ B)ᶜ x) ⊆ f.source)

include hA hB hx hopen hcl

/-- **Such a region goes to a region.** -/
theorem connectedComponentIn_image :
    connectedComponentIn (A' ∪ B')ᶜ (f x) = f '' connectedComponentIn (A ∪ B)ᶜ x := by
  set R := connectedComponentIn (A ∪ B)ᶜ x
  have hRs : R ⊆ f.source := subset_closure.trans hcl
  have hsub : f '' R ⊆ (A' ∪ B')ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hy
    exact connectedComponentIn_subset _ _ hv (hy.imp (hA v (hRs hv)).1 (hB v (hRs hv)).1)
  have hxR : f x ∈ f '' R := mem_image_of_mem f (mem_connectedComponentIn hx)
  have hclosed : IsClosed (f '' closure R) :=
    (isClosed_closure.isCompact.image_of_continuousOn (f.continuousOn.mono hcl)).isClosed
  refine subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    (f.continuousOn.mono hRs)).subset_connectedComponentIn hxR hsub)
  refine (isPreconnected_connectedComponentIn (F := (A' ∪ B')ᶜ)
    (x := f x)).subset_left_of_subset_union
    (f.isOpen_image_of_subset_source hopen hRs) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
    ⟨f x, mem_connectedComponentIn (hsub hxR), hxR⟩
  by_cases h : y ∈ closure (f '' R)
  · obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono subset_closure) hclosed h
    have hoff : v ∈ (A ∪ B)ᶜ := fun hc =>
      connectedComponentIn_subset _ _ hy (hc.imp (hA v (hcl hv)).2 (hB v (hcl hv)).2)
    exact .inl (mem_image_of_mem f (mem_component_of_mem_closure hoff hv))
  · exact .inr h

omit hx hopen hcl hA hB [T2Space M'] [CompactSpace M] in
/-- A crossing chart at the image of a crossing gives one at the crossing, in the same corners. -/
theorem exists_crossingChart_pullback (hA : ∀ x ∈ f.source, f x ∈ A' ↔ x ∈ A)
    (hB : ∀ x ∈ f.source, f x ∈ B' ↔ x ∈ B) {p : M} (hp : p ∈ f.source)
    {c' : OpenPartialHomeomorph (univ : Set M') ℂ}
    (hc' : IsCrossingChart univ A' B' (f p) c') :
    ∃ c, IsCrossingChart univ A B p c ∧
      ∀ j, ∃ v ∈ cornerSet c j, v ∈ f.source ∧ f v ∈ cornerSet c' j := by
  set D' := flatChart c'
  have hD' : D'.target = ball 0 1 := (flatChart_target _).trans hc'.1
  have h0 : D'.symm 0 = f p := hc'.2.1
  have h0t : (0 : ℂ) ∈ D'.target := hD' ▸ mem_ball_self one_pos
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 ((D'.continuousAt_symm h0t).preimage_mem_nhds
    (f.open_target.mem_nhds (h0.symm ▸ f.map_source hp)))
  set t := min ε 1
  have ht : 0 < t := lt_min hε one_pos
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hmul : ∀ z ∈ ball (0 : ℂ) 1,
      (t : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ D'.symm ((t : ℂ) * z) ∈ f.target := fun z hz => by
    have hlt : ‖(t : ℂ) * z‖ < t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_lt_of_lt_one_right ht (mem_ball_zero_iff.1 hz)
    exact ⟨mem_ball_zero_iff.2 (hlt.trans_le (min_le_right _ _)),
      hεs (mem_ball_zero_iff.2 (hlt.trans_le (min_le_left _ _)))⟩
  set χ : OpenPartialHomeomorph ℂ M :=
    ((Homeomorph.mulLeft₀ (t : ℂ) ht').toOpenPartialHomeomorph.trans
      (D'.symm.trans f.symm)).restrOpen (ball 0 1) isOpen_ball
  have hχs : χ.source = ball 0 1 := by
    ext z
    refine ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, ?_, (hmul z h).2⟩, h⟩⟩
    exact hD'.symm ▸ (hmul z h).1
  have hχv : ∀ z, χ z = f.symm (D'.symm ((t : ℂ) * z)) := fun z => rfl
  set c := FloerAnalysis.CornerChart.onUniv χ.symm
  have hcs : ∀ z, ((c.symm z : (univ : Set M)) : M) = χ z := fun z => rfl
  refine ⟨c, ⟨by simp [c, FloerAnalysis.CornerChart.onUniv, hχs], ?_, fun z hz => ?_⟩, fun j => ?_⟩
  · rw [hcs, hχv, mul_zero, h0, f.left_inv hp]
  · obtain ⟨hzt, hzf⟩ := hmul z hz
    have hax := hc'.2.2 ((t : ℂ) * z) hzt
    rw [hcs, hχv, ← hA _ (f.map_target hzf), ← hB _ (f.map_target hzf), f.right_inv hzf]
    exact ⟨hax.1.trans (by simp [ht.ne']), hax.2.trans (by simp [ht.ne'])⟩
  · obtain ⟨w, hw⟩ := sector_nonempty j
    obtain ⟨-, hwf⟩ := hmul w (sector_subset_ball j hw)
    refine ⟨χ w, ⟨w, hw, hcs w⟩, f.map_target hwf,
      (t : ℂ) * w, smul_mem_sector hw ht (min_le_right _ _), ?_⟩
    rw [hχv, f.right_inv hwf]
    rfl

/-- **A region keeps its corners.** -/
theorem hasCorners_image (hAB : A ∩ B ⊆ f.source) {n : ℕ}
    (h : HasCorners A B n (connectedComponentIn (A ∪ B)ᶜ x)) :
    HasCorners A' B' n (connectedComponentIn (A' ∪ B')ᶜ (f x)) := by
  intro c' hc'
  have hmem : ∀ p : (A ∩ B : Set M), f p ∈ A' ∩ B' := fun p =>
    ⟨(hA _ (hAB p.2)).2 p.2.1, (hB _ (hAB p.2)).2 p.2.2⟩
  choose c hc hpoint using fun p : (A ∩ B : Set M) =>
    exists_crossingChart_pullback hA hB (hAB p.2) (hc' ⟨f p, hmem p⟩)
  set ψ : (A ∩ B : Set M) × ZMod 4 → (A' ∩ B' : Set M') × ZMod 4 :=
    fun d => (⟨f d.1, hmem d.1⟩, d.2)
  have hψ : Function.Injective ψ := fun d e hde =>
    Prod.ext (Subtype.ext (f.injOn (hAB d.1.2) (hAB e.1.2)
      (congrArg (fun u : (A' ∩ B' : Set M') × ZMod 4 => (u.1 : M')) hde)))
      (congrArg (fun u : (A' ∩ B' : Set M') × ZMod 4 => u.2) hde)
  have himage := connectedComponentIn_image hA hB hx hopen hcl
  have hiff : ∀ d : (A ∩ B : Set M) × ZMod 4,
      cornerSet (c' (ψ d).1) (ψ d).2 ⊆ connectedComponentIn (A' ∪ B')ᶜ (f x) ↔
        cornerSet (c d.1) d.2 ⊆ connectedComponentIn (A ∪ B)ᶜ x := by
    intro d
    obtain ⟨v, hv, hvs, hv'⟩ := hpoint d.1 d.2
    constructor <;> intro hs
    · obtain ⟨u, hu, hue⟩ := himage.subset (hs hv')
      rw [f.injOn (hcl (subset_closure hu)) hvs hue] at hu
      rw [connectedComponentIn_eq hu]
      exact ((hc d.1).isPreconnected_cornerSet _).subset_connectedComponentIn hv
        (((hc d.1).cornerSet_subset _).trans_eq (compl_eq_univ_sdiff _).symm)
    · rw [connectedComponentIn_eq (himage.symm.subset (mem_image_of_mem f (hs hv)))]
      exact ((hc' _).isPreconnected_cornerSet _).subset_connectedComponentIn hv'
        (((hc' _).cornerSet_subset _).trans_eq (compl_eq_univ_sdiff _).symm)
  have hset : ψ '' {d : (A ∩ B : Set M) × ZMod 4 |
      cornerSet (c d.1) d.2 ⊆ connectedComponentIn (A ∪ B)ᶜ x} =
      {d | cornerSet (c' d.1) d.2 ⊆ connectedComponentIn (A' ∪ B')ᶜ (f x)} := by
    ext d'
    refine ⟨?_, fun hd => ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact (hiff d).2 hd
    · obtain ⟨q, j⟩ := d'
      have hq : (q : M') ∈ f '' closure (connectedComponentIn (A ∪ B)ᶜ x) := by
        refine closure_minimal (himage.subset.trans (image_mono subset_closure))
          (isClosed_closure.isCompact.image_of_continuousOn (f.continuousOn.mono hcl)).isClosed
          (closure_mono hd ?_)
        set D := flatChart (c' q)
        have h0 : (0 : ℂ) ∈ D.target :=
          (flatChart_target (c' q)).symm ▸ (hc' q).1.symm ▸ mem_ball_self one_pos
        rw [← (hc' q).2.1]
        refine (D.continuousAt_symm h0).continuousWithinAt.mem_closure_image
          (s := sector j) ?_
        obtain ⟨z, hz⟩ := sector_nonempty j
        refine mem_closure_of_tendsto (f := fun t : ℝ => (t : ℂ) * z) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
        · have : Continuous fun t : ℝ => (t : ℂ) * z := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
          exact smul_mem_sector hz ht.1 ht.2.le
      obtain ⟨v, hv, hve⟩ := hq
      have hmemv : v ∈ A ∩ B :=
        ⟨(hA v (hcl hv)).1 (hve ▸ q.2.1), (hB v (hcl hv)).1 (hve ▸ q.2.2)⟩
      have e : ψ (⟨v, hmemv⟩, j) = (q, j) := Prod.ext (Subtype.ext hve) rfl
      exact ⟨_, (hiff _).1 (by rw [e]; exact hd), e⟩
  rw [← hset, hψ.injOn.encard_image]
  exact h c hc

end FloerTheory.BorderedUniqueness.Stabilised

end
