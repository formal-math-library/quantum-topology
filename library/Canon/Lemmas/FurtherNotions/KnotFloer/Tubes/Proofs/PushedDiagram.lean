/-
Lemmas only: the diagram with the pushed circles.
-/
import Canon.Lemmas.FloerAnalysis.Unblocked.Basic
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CarriedCircles
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.AgreeingCircles
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.PushMeridian
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Regions

/-!
# The diagram with the pushed circles

On the surface with tubes, the pushed lower circles agree with the old ones near the upper circles.
The map off the tubes carries the diagram without tubes to the one with the pushed circles, and all
tubes lie in regions of basepoints.

## Main results

* `FurtherNotions.KnotFloer.agreeNear_pushed`: the pushed circles near the upper circles.
-/

open Set Function Filter FloerAnalysis Manifold3
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

variable {l : ℕ} {P : Link.LinkPointed l} {ε : ℝ} {G : Fin l → ℝ × ℝ → P.D.Surface}
  {E : PointedDiagram} {f : OpenPartialHomeomorph P.D.Surface E.Surface}
  {φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface}

/-- The push does not move the points near the common points of the circles. -/
theorem eventually_eq_of_mem_circles (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hφ : ∀ x, φ x ≠ x → ∃ c, x ∈ G c '' pushBox ε) {x : P.D.Surface}
    (hx : x ∈ circleSet P.D.lower) (hx' : x ∈ circleSet P.D.upper) : ∀ᶠ y in 𝓝 x, φ y = y := by
  have hπ := Real.pi_gt_three
  set B : Set (ℝ × ℝ) := Icc (-(ε / 2)) ε ×ˢ Icc (-(ε / 2)) (ε / 2)
  have hB : B ⊆ cross ε := fun p hp =>
    mem_cross_of_snd hε hε' (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have hcl : IsClosed (⋃ c, G c '' B) := isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hG c).contMDiffOn.continuousOn.mono hB)).isClosed
  refine eventually_of_mem (hcl.isOpen_compl.mem_nhds fun h => ?_)
    fun y hy => by_contra fun h => hy ?_
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
    obtain ⟨k, hk, hk'⟩ := (hG c).exists_lower
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain rfl : j = k := by_contra fun hne => disjoint_left.1 (hk' j hne) hj ⟨p, hB hp, rfl⟩
    obtain ⟨t, ht⟩ := hk ▸ hj
    have h0 : p.1 = 0 := eq_of_circleExp_eq (((hG c).eq_iff _ (hB hp) (0, t)
      (mem_cross_of_fst hε hε' (by simpa using hε))).1 ht.symm).1
      (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    obtain ⟨j', hj'⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 ((hG c).disjoint_upper j') hj' ⟨p, ⟨⟨by linarith, by linarith⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩
  · obtain ⟨c, p, hp, rfl⟩ := hφ y h
    exact mem_iUnion.2 ⟨c, p, ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩

/-- The map between the surfaces, after the push. -/
def pushMap {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    (f : OpenPartialHomeomorph S S') (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : OpenPartialHomeomorph S S' :=
  φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans f

/-- The points where the map with the push is defined. -/
theorem mem_source_pushMap {x : P.D.Surface} : x ∈ (pushMap f φ).source ↔ φ.symm x ∈ f.source := by
  simp [pushMap]

section Pushed

variable (hε : 0 < ε) (hε' : ε < 1) (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
  (hs : circleSet P.D.lower ∪ circleSet P.D.upper ⊆ f.source)
  (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)))
  (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)))
  (hφ : ∀ x, φ x ≠ x → ∃ c, x ∈ G c '' pushBox ε)
  (hfeet : ∀ x ∉ f.source, φ x ∉ circleSet P.D.lower ∪ circleSet P.D.upper)

include hε hG hφ in
/-- The push does not move the upper circles. -/
theorem apply_eq_of_mem_upper {x : P.D.Surface} (hx : x ∈ circleSet P.D.upper) : φ x = x := by
  by_contra h
  obtain ⟨c, p, hp, rfl⟩ := hφ x h
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  exact disjoint_left.1 ((hG c).disjoint_upper j) hj
    ⟨p, ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩

include hε hε' hG hs hlo hup hφ hfeet in
/-- **The pushed circles agree with the old ones** near the upper circles. -/
theorem agreeNear_pushed : AgreeNear (circleSet E.upper) E.lower (pushed f φ E.lower) := by
  have hlo' : circleSet E.lower = f '' circleSet P.D.lower := iUnion_range_of_range_eq hlo
  have hup' : circleSet E.upper = f '' circleSet P.D.upper := iUnion_range_of_range_eq hup
  have hupper : ∀ {y}, y ∈ f.source → f y ∈ circleSet E.upper → y ∈ circleSet P.D.upper := by
    intro y hy h
    obtain ⟨x, hx, e⟩ := hup' ▸ h
    exact f.injOn (hs (Or.inr hx)) hy e ▸ hx
  intro i t ht
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ circleSet P.D.lower, f x = E.lower i t :=
    hlo'.subset (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hxs := hs (Or.inl hx)
  have hxt' : f.symm (E.lower i t) = x := hxt ▸ f.left_inv hxs
  have hxu : x ∈ circleSet P.D.upper := by
    rcases ht with ht | ht
    · exact hupper hxs (hxt ▸ ht)
    · have hy : φ.symm x ∈ f.source := by_contra fun h =>
        hfeet _ h (Or.inl (by rwa [φ.apply_symm_apply]))
      have hyu := hupper hy (by rw [← hxt']; exact ht)
      have := apply_eq_of_mem_upper hε hG hφ hyu
      rw [φ.apply_symm_apply] at this
      exact this ▸ hyu
  have hc : ContinuousAt (fun s => f.symm (E.lower i s)) t :=
    (f.symm.continuousAt (hxt ▸ f.map_source hxs)).comp
      (E.lower_isSmoothEmbedding i).isEmbedding.continuous.continuousAt
  have h1 := hc.eventually (hxt'.symm ▸ eventually_eq_of_mem_circles hε hε' hG hφ hx hxu)
  have h2 := (E.lower_isSmoothEmbedding i).isEmbedding.continuous.continuousAt.eventually
    (f.open_target.mem_nhds (hxt ▸ f.map_source hxs : E.lower i t ∈ f.target))
  filter_upwards [h1, h2] with s hs1 hs2
  show f (φ.symm (f.symm (E.lower i s))) = E.lower i s
  rw [← hs1, φ.symm_apply_apply, f.right_inv hs2]

include hfeet in
/-- The circles lie in the source of the map with the push. -/
theorem symm_apply_mem_source {x : P.D.Surface}
    (hx : x ∈ circleSet P.D.lower ∪ circleSet P.D.upper) : φ.symm x ∈ f.source :=
  by_contra fun h => hfeet _ h (by rwa [φ.apply_symm_apply])

include hs hlo hfeet in
/-- The pushed circles are the images of the lower circles. -/
theorem isCarriedFamily_pushed :
    IsCarriedFamily (pushMap f φ) P.D.lower (pushed f φ E.lower) where
  mem_source i u := mem_source_pushMap.2
    (symm_apply_mem_source hfeet (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩)))
  range_eq := by
    have h : (range fun i => range (pushed f φ E.lower i)) =
        image (f ∘ φ.symm ∘ f.symm) '' range fun i => range (E.lower i) :=
      range_range_comp (f ∘ φ.symm ∘ f.symm) E.lower
    rw [h, hlo, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    rw [comp_apply, range_comp f, ← image_comp, range_comp (pushMap f φ)]
    exact image_congr fun x hx => congrArg (f ∘ φ.symm)
      (f.left_inv (hs (Or.inl (mem_iUnion.2 ⟨i, hx⟩))))

include hε hG hup hφ hfeet in
/-- The upper circles are their own images. -/
theorem isCarriedFamily_upper : IsCarriedFamily (pushMap f φ) P.D.upper E.upper where
  mem_source i u := mem_source_pushMap.2
    (symm_apply_mem_source hfeet (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)))
  range_eq := by
    refine hup.trans (congrArg range (funext fun i => congrArg range (funext fun t => ?_)))
    have h := apply_eq_of_mem_upper hε hG hφ (x := P.D.upper i t) (mem_iUnion.2 ⟨i, t, rfl⟩)
    exact congrArg f ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm h))

end Pushed

section Matched

variable {R : Set (P.D.Surface × P.D.Surface)}

/-- The map with the push is smooth. -/
theorem contMDiffOn_pushMap (hf : IsPlumbing f R) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pushMap f φ) (pushMap f φ).source :=
  hf.contMDiffOn.comp φ.symm.contMDiff.contMDiffOn fun _ hx => mem_source_pushMap.1 hx

/-- Its inverse is smooth. -/
theorem contMDiffOn_symm_pushMap (hf : IsPlumbing f R) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pushMap f φ).symm (pushMap f φ).target :=
  φ.contMDiff.comp_contMDiffOn (hf.contMDiffOn_symm.mono inter_subset_left)

/-- The map with the push preserves the orientation. -/
theorem isOrientationPreservingOn_pushMap (hf : IsPlumbing f R)
    (hφ : IsOrientationPreservingOn φ univ) :
    IsOrientationPreservingOn (pushMap f φ) (pushMap f φ).source := fun x hx => by
  have hx' := mem_source_pushMap.1 hx
  have h1 := det_mfderiv_pos_of_leftInverse (g := φ.symm) (f := φ) (x := φ.symm x)
    (φ.symm.contMDiff.mdifferentiable (by simp) _) (φ.contMDiff.mdifferentiable (by simp) _)
    (Eventually.of_forall φ.symm_apply_apply) (hφ _ trivial)
  rw [φ.apply_symm_apply] at h1
  have h2 := det_mfderiv_comp (f := φ.symm) (g := f) (x := x)
    ((hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx')).mdifferentiableAt (by simp))
    (φ.symm.contMDiff.mdifferentiable (by simp) _)
  exact h2 ▸ mul_pos (hf.isOrientationPreservingOn _ hx') h1

/-- A surface with tubes is more than the surface without them. -/
theorem IsPlumbing.exists_notMem_target {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] [PreconnectedSpace S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [CompactSpace S']
    [Nonempty S'] {f : OpenPartialHomeomorph S S'} {R : Set (S × S)} (hf : IsPlumbing f R)
    (hR : R.Nonempty) : ∃ y, y ∉ f.target := by
  by_contra! h
  have hu : f.target = univ := eq_univ_of_forall h
  have hc : IsClosed f.source := by
    rw [← f.symm_image_target_eq_source, hu]
    exact (isCompact_univ.image_of_continuousOn (hu ▸ f.continuousOn_symm)).isClosed
  obtain ⟨y⟩ := ‹Nonempty S'›
  have hs := IsClopen.eq_univ ⟨hc, f.open_source⟩ ⟨_, f.map_target (h y)⟩
  obtain ⟨r, hr⟩ := hR
  have hr' : r.1 ∈ f.source := hs ▸ mem_univ r.1
  rw [hf.source_eq] at hr'
  exact hr' (Or.inl ⟨r, hr, rfl⟩)

/-- **The diagrams match away from the regions of the basepoints.** -/
theorem matchesUnblocked_pushed (hf : IsPlumbing f R) (hR : R.Nonempty)
    (hlow : IsCarriedFamily (pushMap f φ) P.D.lower (pushed f φ E.lower))
    (hupp : IsCarriedFamily (pushMap f φ) P.D.upper E.upper)
    (h₁ : ∀ x ∉ f.source, ∃ c, φ x ∈ connectedComponentIn
      ((⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j))ᶜ (P.w c))
    (h₂ : ∀ c, ∃ x ∉ f.source, φ x ∈ connectedComponentIn
      ((⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j))ᶜ (P.w c))
    (h₃ : ∀ y ∉ f.target, ∀ m, y ∈ connectedComponentIn
      ((⋃ i, range (pushed f φ E.lower i)) ∪ ⋃ j, range (E.upper j))ᶜ (E.w m)) :
    MatchesUnblocked (pushMap f φ) P.D.lower P.D.upper P.D.w (pushed f φ E.lower) E.upper E.w := by
  have ht : ∀ {y}, y ∈ (pushMap f φ).target ↔ y ∈ f.target := by simp [pushMap]
  have hw : ∀ c, ∃ i, P.D.w i = P.w c := fun c => P.range_w.subset (mem_range_self c)
  simp only [← iUnion_union_distrib] at h₁ h₂ h₃
  refine ⟨fun i => range_subset_iff.2 (hlow.mem_source i), fun i => range_subset_iff.2
    (hupp.mem_source i), hlow.range_eq.symm, hupp.range_eq.symm, fun p hp => ?_, fun y hy => ?_,
    fun i => ?_, fun m => ?_⟩
  · rw [mem_source_pushMap] at hp
    obtain ⟨c, hc⟩ := h₁ _ hp
    obtain ⟨i, hi⟩ := hw c
    exact ⟨i, by rwa [φ.apply_symm_apply, ← hi] at hc⟩
  · exact ⟨⟨0, DomainDetermines.one_le_k E⟩, h₃ y (fun h => hy (ht.2 h)) _⟩
  · obtain ⟨c, hc⟩ := P.range_w.symm ▸ mem_range_self i
    obtain ⟨x, hx, h⟩ := h₂ c
    exact ⟨φ x, by rwa [mem_source_pushMap, φ.symm_apply_apply], hc ▸ h⟩
  · have : CompactSpace E.Surface := E.isOfType.compactSpace
    have : ConnectedSpace P.D.Surface := P.D.isOfType.connectedSpace
    obtain ⟨y, hy⟩ := hf.exists_notMem_target hR
    exact ⟨y, fun h => hy (ht.1 h), h₃ y hy m⟩

end Matched

end FurtherNotions.KnotFloer
