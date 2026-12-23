/-
Maps of closed four-manifolds pushed along cones in a tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThinSet

/-!
# Maps pushed along cones

Let a compact set be mapped into the tube of a cell.  In the coordinates of the tube the map is
contracted on this set to a point, along segments, and less and less so away from it.  If the
segments miss a closed set `Γ`, nothing changes over `Γ`.  The segments from a generic point to the
image of a thin set miss a given thin set.

## Main results

* `HandleCalculus.Gompf.IsCellTube.exists_homotopy`: homotopies given in the coordinates of a tube.
* `HandleCalculus.Gompf.IsCellTube.exists_forall_segment_notMem`: generic cones.
* `HandleCalculus.Gompf.IsCellTube.exists_push`: the push.
-/

open Set Function Filter Module Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ} {φ : CellModel k l → N.carrier}

namespace IsCellTube

/-- **A homotopy given in the coordinates of a tube**, which moves only points of a closed set that
is mapped into the tube. -/
theorem exists_homotopy (hφ : IsCellTube N φ) (f : C(M.carrier, N.carrier)) {A : Set M.carrier}
    (hA : IsClosed A) (hAφ : ∀ y ∈ A, f y ∈ range φ) {Q : unitInterval × M.carrier → CellModel k l}
    (hQ : ContinuousOn Q {p | f p.2 ∈ range φ}) (hQ0 : ∀ y, f y ∈ range φ → φ (Q (0, y)) = f y)
    (hQA : ∀ t, ∀ y ∉ A, f y ∈ range φ → φ (Q (t, y)) = f y) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t y, f y ∈ range φ → F (t, y) = φ (Q (t, y))) ∧ ∀ t, ∀ y ∉ A, F (t, y) = f y := by
  classical
  let F : unitInterval × M.carrier → N.carrier := fun p =>
    if f p.2 ∈ range φ then φ (Q p) else f p.2
  have hFA : ∀ p : unitInterval × M.carrier, p.2 ∉ A → F p = f p.2 := fun p hp => by
    by_cases h : f p.2 ∈ range φ
    · exact (if_pos h).trans (hQA p.1 p.2 hp h)
    · exact if_neg h
  have hV : IsOpen {p : unitInterval × M.carrier | f p.2 ∈ range φ} :=
    hφ.isOpen_range.preimage (f.continuous.comp continuous_snd)
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases h : f p.2 ∈ range φ
    · refine (hφ.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
        (hQ.continuousAt (hV.mem_nhds h))).congr ?_
      filter_upwards [hV.mem_nhds h] with q hq using (if_pos hq).symm
    · refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(hA.isOpen_compl.preimage continuous_snd).mem_nhds
        (show p.2 ∉ A from fun h' => h (hAφ _ h'))] with q hq using (hFA q hq).symm
  refine ⟨⟨fun y => F (1, y), hF.comp (by fun_prop)⟩, ⟨⟨F, hF⟩, fun y => ?_, fun _ => rfl⟩,
    fun t y hy => if_pos hy, fun t y hy => hFA (t, y) hy⟩
  by_cases h : f y ∈ range φ
  · exact (if_pos h).trans (hQ0 y h)
  · exact if_neg h

/-- In the coordinates of a tube a map is smooth where it is smooth. -/
theorem contMDiffAt_invFun_comp (hφ : IsCellTube N φ) {f : M.carrier → N.carrier} {y : M.carrier}
    (hf : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) (hy : f y ∈ range φ) :
    ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ (fun y => invFun φ (f y)) y := by
  obtain ⟨p, hp⟩ := hy
  have h := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
  rw [hp] at h
  exact h.comp y hf

/-- A smooth curve is smooth in the coordinates of a tube. -/
theorem contDiffOn_invFun_comp (hφ : IsCellTube N φ) {c : ℝ → N.carrier}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ c) :
    ContDiffOn ℝ 1 (fun t => invFun φ (c t)) (c ⁻¹' range φ) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 k).prod (𝓡 l)) ∞ (fun t => invFun φ (c t)) (c ⁻¹' range φ) := by
    rintro t ⟨p, hp⟩
    have h1 := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
    rw [hp] at h1
    exact (h1.comp t (hc t)).contMDiffWithinAt
  exact ((contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn h)).prodMk
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h))).of_le (by simp)

/-- **Generic cones.**  The segments of a tube that join the points of a thin set to a generic point
miss a given thin set, apart from their beginnings. -/
theorem exists_forall_segment_notMem (hφ : IsCellTube N φ) {X Γ : Set N.carrier}
    (hX : IsThin (𝓡∂ 4) X) (hΓ : IsThin (𝓡∂ 4) Γ) {T : Set (CellModel k l)} (hT : IsOpen T)
    (hne : T.Nonempty) :
    ∃ z ∈ T, ∀ x, φ x ∈ X → φ x ∉ Γ → ∀ w ∈ segment ℝ x z, φ w ∉ Γ := by
  obtain ⟨C, hC, hCs, hXC⟩ := hX
  obtain ⟨D, hD, hDs, hΓD⟩ := hΓ
  have : Countable C := hC
  have : Countable D := hD
  have hinv := leftInverse_invFun hφ.injective
  let W : C × D → Set (ℝ × ℝ × ℝ) := fun i =>
    univ ×ˢ ((i.1.1 ⁻¹' range φ) ×ˢ (i.2.1 ⁻¹' range φ))
  have hW : ∀ i, IsOpen (W i) := fun i => isOpen_univ.prod
    ((hφ.isOpen_range.preimage (hCs _ i.1.2).continuous).prod
      (hφ.isOpen_range.preimage (hDs _ i.2.2).continuous))
  have hf : ∀ i : C × D, ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ => invFun φ (i.1.1 u.2.1) +
      u.1 • (invFun φ (i.2.1 u.2.2) - invFun φ (i.1.1 u.2.1))) (W i) := fun i => by
    have h1 := (hφ.contDiffOn_invFun_comp (hCs _ i.1.2)).comp (s := W i)
      (f := fun u : ℝ × ℝ × ℝ => u.2.1) (by fun_prop) fun u hu => hu.2.1
    have h2 := (hφ.contDiffOn_invFun_comp (hDs _ i.2.2)).comp (s := W i)
      (f := fun u : ℝ × ℝ × ℝ => u.2.2) (by fun_prop) fun u hu => hu.2.2
    exact h1.add (contDiff_fst.contDiffOn.smul (h2.sub h1))
  obtain ⟨z, hzT, hz⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hW hf (by
    have := hφ.add_eq
    simp
    omega)).inter_open_nonempty T hT hne
  refine ⟨z, hzT, fun x hx hxΓ w hw hwΓ => ?_⟩
  obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 (hXC hx)
  obtain ⟨d, hd, s, hs⟩ := mem_iUnion₂.1 (hΓD hwΓ)
  rw [segment_eq_image'] at hw
  obtain ⟨a, -, rfl⟩ := hw
  rcases eq_or_ne a 0 with rfl | ha
  · exact hxΓ (by simpa using hwΓ)
  · refine hz (mem_iUnion.2 ⟨(⟨c, hc⟩, ⟨d, hd⟩), (a⁻¹, t, s),
      ⟨mem_univ _, ⟨x, ht.symm⟩, ⟨_, hs.symm⟩⟩, ?_⟩)
    simp only [ht, hs, hinv _, add_sub_cancel_left, inv_smul_smul₀ ha, add_sub_cancel]

/-- The points which are joined to a given point by a segment off a closed set form an open set. -/
theorem isOpen_setOf_segment (hφ : IsCellTube N φ) {Γ : Set N.carrier} (hΓ : IsClosed Γ)
    (z : CellModel k l) : IsOpen {x | ∀ w ∈ segment ℝ x z, φ w ∉ Γ} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  simp only [segment_eq_image', mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hx ⊢
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hc : Continuous fun p : CellModel k l × ℝ => φ (p.1 + p.2 • (z - p.1)) :=
    hφ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  exact hc.continuousAt.eventually_mem (x := (x, s)) (hΓ.isOpen_compl.mem_nhds (hx s hs))

/-- **Pushing a map along a cone.**  Let a compact set `X` be mapped into a tube, let `T` be a
convex open part of the tube and `z` a point of it.  If the segments to `z` from the image of `X`,
apart from those that begin in `T`, miss the closed set `Γ`, then the map is changed near `X` so
that it sends `X` into `T`, and nothing happens over `Γ`. -/
theorem exists_push (hφ : IsCellTube N φ) (f : C(M.carrier, N.carrier)) {Γ : Set N.carrier}
    (hΓ : IsClosed Γ) {X U : Set M.carrier} (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
    {T : Set (CellModel k l)} (hT : IsOpen T) (hTc : Convex ℝ T) {z : CellModel k l} (hz : z ∈ T)
    (h : ∀ y ∈ X, ∃ x, φ x = f y ∧ (x ∉ T → ∀ w ∈ segment ℝ x z, φ w ∉ Γ)) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t y, F (t, y) = f y ∨ y ∈ U ∧ f y ∈ range φ ∧ F (t, y) ∈ range φ) ∧
      (∀ y, f y ∈ Γ ∨ g y ∈ Γ → g =ᶠ[𝓝 y] f) ∧ (∀ y ∈ X, g y ∈ φ '' T) ∧
      ∀ y, f y ∈ φ '' T → g y ∈ φ '' T := by
  have hinv := leftInverse_invFun hφ.injective
  have hTo : IsOpen (φ '' T) := hφ.isLocalDiffeomorph.isOpenMap _ hT
  set S : Set (CellModel k l) := {x | ∀ w ∈ segment ℝ x z, φ w ∉ Γ} with hS
  have hQ : IsOpen (U ∩ f ⁻¹' (φ '' S)) := hU.inter
    ((hφ.isLocalDiffeomorph.isOpenMap _ (hφ.isOpen_setOf_segment hΓ z)).preimage f.continuous)
  have hX' : IsCompact (X \ f ⁻¹' (φ '' T)) := hX.diff (hTo.preimage f.continuous)
  obtain ⟨A, hA, hXA, hAQ⟩ := exists_compact_between hX' hQ fun y hy => by
    obtain ⟨x, hx, hxT⟩ := h y hy.1
    exact ⟨hXU hy.1, x, hxT fun hx' => hy.2 ⟨x, hx', hx⟩, hx⟩
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hX'.isClosed (disjoint_compl_left_iff_subset.2 hXA)
  have hmul : ∀ (t : unitInterval) y, (t : ℝ) * lam y ∈ Icc (0 : ℝ) 1 := fun t y =>
    ⟨mul_nonneg t.2.1 (hlam y).1, mul_le_one₀ t.2.2 (hlam y).1 (hlam y).2⟩
  have hfφ : ∀ y, f y ∈ range φ → φ (invFun φ (f y)) = f y := fun y hy => invFun_eq hy
  have hlamA : ∀ y ∉ A, lam y = 0 := fun y hy => hlam0 fun h' => hy (interior_subset h')
  have hAφ : ∀ y ∈ A, f y ∈ range φ := fun y hy =>
    let ⟨x, _, hx⟩ := (hAQ hy).2
    ⟨x, hx⟩
  let Q : unitInterval × M.carrier → CellModel k l := fun p =>
    invFun φ (f p.2) + ((p.1 : ℝ) * lam p.2) • (z - invFun φ (f p.2))
  have hQc : ContinuousOn Q {p | f p.2 ∈ range φ} := by
    have h1 : ContinuousOn (fun p : unitInterval × M.carrier => invFun φ (f p.2))
        {p | f p.2 ∈ range φ} :=
      hφ.continuousOn_invFun.comp (by fun_prop) fun p hp => hp
    exact h1.add (((continuous_subtype_val.comp continuous_fst).mul
      (lam.continuous.comp continuous_snd)).continuousOn.smul (continuousOn_const.sub h1))
  obtain ⟨g, F, hF, hFA⟩ := hφ.exists_homotopy f hA.isClosed hAφ hQc
    (fun y hy => by simp [Q, hfφ y hy]) fun t y hy hy' => by simp [Q, hlamA y hy, hfφ y hy']
  have hg : ∀ y, g y = F (1, y) := fun y => (F.apply_one y).symm
  have hT' : ∀ y, f y ∈ φ '' T → g y ∈ φ '' T := by
    rintro y ⟨x, hx, hxy⟩
    refine ⟨Q (1, y), ?_, by rw [hg, hF 1 y ⟨x, hxy⟩]⟩
    refine hTc.segment_subset hx hz ?_
    rw [segment_eq_image']
    exact ⟨_, hmul 1 y, by simp only [Q, ← hxy, hinv x]⟩
  refine ⟨g, F, fun t y => ?_, fun y hy => ?_, fun y hy => ?_, hT'⟩
  · by_cases hy : y ∈ A
    · exact .inr ⟨(hAQ hy).1, hAφ y hy, hF t y (hAφ y hy) ▸ mem_range_self _⟩
    · exact .inl (hFA t y hy)
  · have hyA : y ∉ A := fun hyA => by
      obtain ⟨x, hx, hxy⟩ := (hAQ hyA).2
      rcases hy with hy | hy
      · exact hx x (left_mem_segment ℝ x z) (hxy ▸ hy)
      · refine hx (Q (1, y)) ?_ (by rwa [← hF 1 y (hAφ y hyA), ← hg])
        rw [segment_eq_image']
        exact ⟨_, hmul 1 y, by simp only [Q, ← hxy, hinv x]⟩
    filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hyA] with u hu
    rw [hg, hFA 1 u hu]
  · by_cases hyT : f y ∈ φ '' T
    · exact hT' y hyT
    · obtain ⟨x, hx, -⟩ := h y hy
      refine ⟨z, hz, ?_⟩
      rw [hg, hF 1 y ⟨x, hx⟩]
      simp [Q, hlam1 ⟨hy, hyT⟩]

end IsCellTube

end HandleCalculus.Gompf
