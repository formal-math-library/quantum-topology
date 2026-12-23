/-
Spin structures extend over the cocores of the handles of a 2-handlebody.
-/
import Canon.Lemmas.Checks.Proofs.SurgeryBoundary
import Canon.Lemmas.FurtherNotions.SpinSurface.HandleParts
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenSpin
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.ContractibleSpin
import Canon.Lemmas.Surface.Circle
import Canon.Manifold.OrientedBoundary

/-!
# Spin structures over the handles of a 2-handlebody

Let `F` be a closed subset of a 2-handlebody `W` that meets each handle in its core or not at all.
A spin structure of the complement of `F` and of the cocores extends over the cocores when it is
trivial on the loops of frames of the boundary of `W` that bound there: the circle about a cocore
bounds a disc of the boundary.

## Main results

* `FurtherNotions.SpinSurface.exists_isRestriction_handle`: one handle.
* `FurtherNotions.SpinSurface.exists_isRestriction_handles`: all handles.
* `FurtherNotions.SpinSurface.exists_isRestriction_of_isBoundary`,
  `FurtherNotions.SpinSurface.exists_isRestriction_of_apply_eq`: the condition read in the boundary.
-/

open Metric Set Function TopologicalSpace Topology FundamentalGroup Manifold
open Circle (toClosedBall nullhomotopic_of_extends_closedBall)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **One handle.**  A spin structure of an open set `P` that meets the part `Q` of a handle off the
cocore extends over `Q` when it is trivial on a loop of frames about the cocore that bounds. -/
theorem exists_isRestriction_handle (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {O : Set ℂ}
    (hZ : IsPathConnected (closedBall 0 1 ∩ O)) {P U N Q : Opens W}
    [ConnectedSpace P] [ConnectedSpace U]
    (hN : ∀ x, x ∈ N ↔ x ∈ η i '' ((ball 0 1 \ {0}) ×ˢ (closedBall 0 1 ∩ O)))
    (hQ : ∀ x, x ∈ Q ↔ x ∈ η i '' (ball 0 1 ×ˢ (closedBall 0 1 ∩ O)))
    (hNP : N ≤ P) (hPU : P ≤ U) (hQU : Q ≤ U) (hPQ : P ⊓ Q ≤ N) (hU : U ≤ P ⊔ Q) {y : ℂ}
    (hy : y ∈ closedBall 0 1 ∩ O) {p : OrientedFrameBundle (oW.restrictOpens P)}
    (s : SpinStructureB (oW.restrictOpens P) p)
    (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW))
    (hΔ : ∀ w, (Δ w).1.1 = η i ((1 / 2 : ℂ) * w, y))
    (hs : ∀ γ : C(Circle, OrientedFrameBundle (oW.restrictOpens P)),
      (∀ u, openFrames oW P (γ u) = Δ (toClosedBall u)) → ∀ a, RepresentsLoop a γ → s.1 a = 1)
    (w : OrientedFrameBundle (oW.restrictOpens U)) :
    ∃ v : SpinStructureB (oW.restrictOpens U) w, IsRestriction hPU s v := by
  have hNQ : N ≤ Q := fun x hx => (hQ x).2 (image_mono (prod_mono sdiff_subset subset_rfl)
    ((hN x).1 hx))
  have hsub : (ball (0 : ℂ) 1 \ {0}) ×ˢ (closedBall 0 1 ∩ O) ⊆
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono (sdiff_subset.trans ball_subset_closedBall) inter_subset_left
  have hsub' : ball (0 : ℂ) 1 ×ˢ (closedBall 0 1 ∩ O) ⊆
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ball_subset_closedBall inter_subset_left
  -- the parts of the handle are connected
  have hball : IsPathConnected (ball (0 : ℂ) 1 \ {0}) := by
    convert isPathConnected_norm_preimage (R := Ioo 0 1)
      ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩) (fun r hr => hr.1) using 1
    ext w
    simp [and_comm]
  have hNc : PathConnectedSpace N := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [show (N : Set W) = _ from Set.ext hN]
    exact isPathConnected_image_handle h i hsub (hball.prod hZ))
  have hQc : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [show (Q : Set W) = _ from Set.ext hQ]
    exact isPathConnected_image_handle h i hsub'
      (((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩).prod hZ))
  -- the frames over the disc
  have hΔQ : ∀ w, (Δ w).1.1 ∈ Q := fun w => by
    rw [hΔ, hQ]
    refine ⟨_, ⟨mem_ball_zero_iff.2 ?_, hy⟩, rfl⟩
    have := mem_closedBall_zero_iff.1 w.2
    rw [norm_mul]
    norm_num
    linarith
  obtain ⟨ΔQ, hΔQ'⟩ := exists_openFrames_eq (V := Q) Δ hΔQ
  obtain ⟨γ, hγ⟩ := exists_openFrames_eq (V := N) (Δ.comp toClosedBall) fun u => by
    rw [ContinuousMap.comp_apply, hΔ, hN]
    refine ⟨_, ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, hy⟩, rfl⟩
    · show ‖(1 / 2 : ℂ) * u‖ < 1
      rw [norm_mul, Circle.norm_coe]
      norm_num
    · show (1 / 2 : ℂ) * u ≠ 0
      simp
  -- a spin structure of the handle
  let B : Opens W := ⟨η i '' (ball 0 1 ×ˢ (closedBall 0 1 ∩ univ)),
    isOpen_image_prod h i isOpen_ball subset_rfl isOpen_univ⟩
  have hB : ∀ x, x ∈ B ↔ x ∈ η i '' (ball 0 1 ×ˢ closedBall 0 1) := fun x => by
    rw [← inter_univ (closedBall (0 : ℂ) 1)]
    rfl
  have hQB : Q ≤ B := fun x hx => (hB x).2 (image_mono (prod_mono subset_rfl inter_subset_left)
    ((hQ x).1 hx))
  have : ContractibleSpace B := contractibleSpace_handle h i hB
  obtain ⟨τ⟩ := nonempty_spinStructureB_of_contractibleSpace (inclFrames hQB (ΔQ (toClosedBall 1)))
  obtain ⟨t, -⟩ := exists_isRestriction hQB (ΔQ (toClosedBall 1)) τ
  refine exists_isRestriction_filling hNP hNQ hPU hQU hPQ hU (c := OrientedFrameBundle.proj.comp γ)
    (fun x f hf y₀ => exists_isLoopPullback_handle h i inter_subset_left hZ hN hQ hNQ hy
      (fun u => ?_) f hf y₀) s t rfl (fun a b ha hb => ?_) w
  · exact (congrArg (fun f : OrientedFrameBundle oW => f.1.1) (hγ u)).trans (hΔ (toClosedBall u))
  · rw [hs _ (fun u => (openFrames_inclFrames hNP (γ u)).trans (hγ u)) a ha]
    have he : (inclFrames hNQ).comp γ = ΔQ.comp toClosedBall := ContinuousMap.ext fun u =>
      (OrientedFrameBundle.isEmbedding_push (oW.restrictOpens_preserves Q) contMDiff_subtype_val
        IsEmbedding.subtypeVal).injective
        ((openFrames_inclFrames hNQ (γ u)).trans ((hγ u).trans (hΔQ' (toClosedBall u)).symm))
    rw [he] at hb
    rw [hb.eq_one_iff_nullhomotopic.2 (nullhomotopic_of_extends_closedBall ΔQ), map_one]

/-- Every disc of a connected oriented manifold carries frames. -/
theorem exists_disc_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (p : OrientedFrameBundle o) (f : C(closedBall (0 : ℂ) 1, M)) :
    ∃ Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle o), ∀ w, (Δ w).1.1 = f w := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  let δ : Path p.1.1 (f 0) := PathConnectedSpace.somePath _ _
  obtain ⟨ℓ, -, hℓ⟩ := OrientedFrameBundle.exists_lift o δ.toContinuousMap p δ.source.symm
  have hmem : ∀ z : closedBall (0 : ℂ) 1 × unitInterval, (z.2 : ℝ) • (z.1 : ℂ) ∈
      closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg z.2.2.1]
    exact mul_le_one₀ z.2.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.1.2)
  obtain ⟨K, -, hK⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (OrientedFrameBundle.exists_isOpen_transport o)
    ⟨fun z : closedBall (0 : ℂ) 1 × unitInterval => f ⟨_, hmem z⟩, by fun_prop⟩
    (ContinuousMap.const _ (ℓ 1)) fun w => (hℓ 1).trans (δ.target.trans (congrArg f
      (Subtype.ext (by simp))))
  exact ⟨⟨fun w => K (w, 1), by fun_prop⟩, fun w => (hK (w, 1)).trans (congrArg f
    (Subtype.ext (by simp)))⟩

/-- The discs `D² × z` of a handle with `‖z‖ = 1` lie in the boundary of the 2-handlebody. -/
theorem mem_boundary_handle {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m) {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1)
    (h2 : ‖q.2‖ = 1) : η i q ∈ (𝓡∂ 4).boundary W := by
  let q' : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    (⟨q.1, mem_closedBall_zero_iff.2 h1⟩, ⟨q.2, mem_closedBall_zero_iff.2 h2.le⟩)
  have h3 : Kirby.Trace.handle (Kirby.attachingMap T) i q' ∈
      TopManifold.boundary 4 (Kirby.Trace (Kirby.attachingMap T)) := by
    rw [Checks.SurgeryBoundary.boundary_trace]
    exact Or.inr (mem_iUnion.2 ⟨i, q', h2, rfl⟩)
  rw [← TopManifold.boundary_eq_modelBoundary]
  rw [← TopManifold.preimage_boundary φ] at h3
  exact (hW.2.1 i q').symm ▸ h3

/-- **All handles.**  The closed set `F` meets each handle in its core or not at all, off the
attaching region.  A spin structure `s` of the complement `A` of `F` and of the cocores that is
trivial on the given loops of frames about the cocores extends to the complement of `F`, which is
connected. -/
theorem exists_isRestriction_handles (h : Lasagna.IsHandleMaps oW T b η) {F : Set W}
    {C : Finset (Fin m)} (hF : ∀ i, ∀ q ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      η i q ∈ F ↔ i ∈ C ∧ q.2 = 0) {A U : Opens W} [ConnectedSpace A]
    (hA : (A : Set W) = (F ∪ ⋃ i, η i '' ({0} ×ˢ closedBall 0 1))ᶜ) (hU : (U : Set W) = Fᶜ)
    {q : OrientedFrameBundle (oW.restrictOpens A)} (s : SpinStructureB (oW.restrictOpens A) q)
    (Δ : Fin m → C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW))
    (hΔ : ∀ i w, (Δ i w).1.1 = η i ((1 / 2 : ℂ) * w, 1))
    (hs : ∀ i (γ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ u, openFrames oW A (γ u) = Δ i (toClosedBall u)) → ∀ a, RepresentsLoop a γ → s.1 a = 1) :
    ∃ (_ : ConnectedSpace U) (hAU : A ≤ U), ∀ r : OrientedFrameBundle (oW.restrictOpens U),
      ∃ t : SpinStructureB (oW.restrictOpens U) r, IsRestriction hAU s t := by
  classical
  let O : Fin m → Set ℂ := fun i => {z | i ∈ C → z ≠ 0}
  have hO : ∀ i, IsOpen (O i) := fun i => by
    by_cases hi : i ∈ C
    · simpa [O, hi] using (isOpen_ne : IsOpen {z : ℂ | z ≠ 0})
    · simp [O, hi]
  have hZ : ∀ i, IsPathConnected (closedBall 0 1 ∩ O i) := fun i => by
    by_cases hi : i ∈ C
    · convert isPathConnected_norm_preimage (R := Ioc 0 1)
        ((convex_Ioc 0 1).isPathConnected ⟨1, by norm_num⟩) (fun r hr => hr.1) using 1
      ext w
      simp [O, hi, and_comm]
    · simpa [O, hi] using (convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩
  let Q : Fin m → Opens W := fun i => ⟨η i '' (ball 0 1 ×ˢ (closedBall 0 1 ∩ O i)),
    isOpen_image_prod h i isOpen_ball subset_rfl (hO i)⟩
  have h0 : IsClosed ({0} : Set ℂ) := isClosed_singleton
  let N : Fin m → Opens W := fun i => ⟨η i '' ((ball 0 1 \ {0}) ×ˢ (closedBall 0 1 ∩ O i)),
    isOpen_image_prod h i (isOpen_ball.sdiff h0) sdiff_subset (hO i)⟩
  have hmem : ∀ x, x ∈ A ↔ x ∉ F ∧ ∀ k, x ∉ η k '' ({0} ×ˢ closedBall 0 1) := fun x => by
    rw [← SetLike.mem_coe, hA]
    simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  have hbi : ∀ {w z : ℂ}, w ∈ ball (0 : ℂ) 1 → z ∈ closedBall (0 : ℂ) 1 →
      (w, z) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun hw hz => ⟨ball_subset_closedBall hw, hz⟩
  have hQF : ∀ i, ∀ x ∈ Q i, x ∉ F := by
    rintro i _ ⟨⟨w, z⟩, ⟨hw, hz, hz'⟩, rfl⟩ hx
    exact hz' ((hF i _ ⟨hw, hz⟩).1 hx).1 ((hF i _ ⟨hw, hz⟩).1 hx).2
  have hNQ : ∀ i, N i ≤ Q i := fun i => image_mono (prod_mono sdiff_subset subset_rfl)
  have hNA : ∀ i, N i ≤ A := by
    rintro i x hx
    refine (hmem x).2 ⟨hQF i x (hNQ i hx), ?_⟩
    obtain ⟨⟨w, z⟩, ⟨⟨hw, hw0⟩, hz, -⟩, rfl⟩ := hx
    rintro k ⟨⟨w', z'⟩, ⟨rfl : w' = 0, hz'⟩, he⟩
    have he' := ((h.handle_eq_handle_iff (hbi (by simp) hz') (hbi hw hz)).1 he).2
    exact hw0 (congrArg Prod.fst he').symm
  have hAQ : ∀ i, A ⊓ Q i ≤ N i := by
    rintro i _ ⟨hx, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    refine ⟨(w, z), ⟨⟨hw, fun h0 => ((hmem _).1 hx).2 i ⟨(w, z), ⟨h0, hz.1⟩, rfl⟩⟩, hz⟩, rfl⟩
  have hQQ : ∀ i k x, x ∈ Q i → x ∈ Q k → i = k := by
    rintro i k _ ⟨⟨w, z⟩, ⟨hw, hz, -⟩, rfl⟩ ⟨⟨w', z'⟩, ⟨hw', hz', -⟩, he⟩
    exact ((h.handle_eq_handle_iff (hbi hw' hz') (hbi hw hz)).1 he).1.symm
  -- one handle after the other
  let V : Finset (Fin m) → Opens W := fun J => A ⊔ ⨆ k ∈ J, Q k
  have hV : ∀ J x, x ∈ V J ↔ x ∈ A ∨ ∃ k ∈ J, x ∈ Q k := fun J x => by
    simp only [V, Opens.mem_sup, Opens.mem_iSup, exists_prop]
  have hAV : ∀ J, A ≤ V J := fun J => le_sup_left
  have hQc : ∀ i, IsConnected (Q i : Set W) := fun i =>
    (isPathConnected_image_handle h i (prod_mono ball_subset_closedBall inter_subset_left)
      (((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩).prod (hZ i))).isConnected
  have hrim : ∀ i u, (Δ i (toClosedBall u)).1.1 ∈ N i := fun i u => by
    rw [hΔ]
    refine ⟨_, ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, by simp, fun _ => one_ne_zero⟩, rfl⟩
    · show ‖(1 / 2 : ℂ) * u‖ < 1
      rw [norm_mul, Circle.norm_coe]
      norm_num
    · show (1 / 2 : ℂ) * u ≠ 0
      simp
  have key : ∀ J, ∃ _ : ConnectedSpace (V J), ∀ w : OrientedFrameBundle (oW.restrictOpens (V J)),
      ∃ t : SpinStructureB (oW.restrictOpens (V J)) w, IsRestriction (hAV J) s t := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have hVA : V ∅ ≤ A := fun x hx => by simpa using (hV ∅ x).1 hx
      have : ConnectedSpace (V ∅) := by
        rw [le_antisymm hVA (hAV ∅)]
        infer_instance
      refine ⟨this, fun w => ?_⟩
      obtain ⟨t, ht⟩ := exists_isRestriction hVA w s
      exact ⟨t, IsRestriction.of_trans (h' := hVA) (isRestriction_refl s) ht⟩
    | insert i J hi ih =>
      obtain ⟨hJ, ih⟩ := ih
      have h1 : V J ≤ V (insert i J) := fun x hx => (hV _ x).2 (((hV J x).1 hx).imp_right
        fun ⟨k, hk, hx⟩ => ⟨k, Finset.mem_insert_of_mem hk, hx⟩)
      have h2 : Q i ≤ V (insert i J) := fun x hx =>
        (hV _ x).2 (Or.inr ⟨i, Finset.mem_insert_self i J, hx⟩)
      have h3 : V (insert i J) ≤ V J ⊔ Q i := fun x hx => by
        rcases (hV _ x).1 hx with hx' | ⟨k, hk, hx'⟩
        · exact Or.inl (hAV J hx')
        · rcases Finset.mem_insert.1 hk with rfl | hk
          · exact Or.inr hx'
          · exact Or.inl ((hV J x).2 (Or.inr ⟨k, hk, hx'⟩))
      have h4 : V J ⊓ Q i ≤ N i := fun x hx => by
        rcases (hV J x).1 hx.1 with hx' | ⟨k, hk, hx'⟩
        · exact hAQ i ⟨hx', hx.2⟩
        · exact absurd (hQQ k i x hx' hx.2 ▸ hk) hi
      have h5 : N i ≤ V J := (hNA i).trans (hAV J)
      have hc : IsConnected (V (insert i J) : Set W) := by
        rw [show (V (insert i J) : Set W) = (V J : Set W) ∪ (Q i : Set W) from
          Subset.antisymm h3 (union_subset h1 h2)]
        exact IsConnected.union ⟨_, h5 (hrim i 1), hNQ i (hrim i 1)⟩
          (isConnected_iff_connectedSpace.2 hJ) (hQc i)
      have := isConnected_iff_connectedSpace.1 hc
      refine ⟨this, fun w => ?_⟩
      obtain ⟨t, ht⟩ := ih (inclFrames (hAV J) q)
      obtain ⟨v, hv⟩ := exists_isRestriction_handle h i (hZ i) (N := N i) (Q := Q i)
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) h5 h1 h2 h4 h3 (y := 1)
        ⟨by simp, fun _ => one_ne_zero⟩ t (Δ i) (hΔ i) (fun γ hγ a ha => by
          obtain ⟨γ', hγ'⟩ := exists_openFrames_eq (V := A) ((Δ i).comp toClosedBall)
            fun u => hNA i (hrim i u)
          obtain ⟨c, hc⟩ := have := pathConnectedSpace_frames q; exists_representsLoop q γ'
          have he : (inclFrames (hAV J)).comp γ' = γ := ContinuousMap.ext fun u =>
            (OrientedFrameBundle.isEmbedding_push (oW.restrictOpens_preserves (V J))
              contMDiff_subtype_val IsEmbedding.subtypeVal).injective
              ((openFrames_inclFrames (hAV J) (γ' u)).trans ((hγ' u).trans (hγ u).symm))
          exact (isRestriction_iff.1 ht γ' c a hc (he ▸ ha)).symm.trans (hs i γ' hγ' c hc)) w
      exact ⟨v, ht.trans hv⟩
  -- the union is the complement of the surface
  obtain ⟨hc, hall⟩ := key Finset.univ
  have hUV : U = V Finset.univ := by
    ext x
    rw [hU]
    refine Iff.trans ?_ (hV _ x).symm
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · have h1 : ∃ k, x ∈ η k '' ({0} ×ˢ closedBall 0 1) := by
          by_contra hk
          exact hxA ((hmem x).2 ⟨hx, not_exists.1 hk⟩)
        obtain ⟨k, ⟨w, z⟩, ⟨rfl : w = 0, hz⟩, rfl⟩ := h1
        exact Or.inr ⟨k, Finset.mem_univ k, (0, z), ⟨by simp, hz, fun hk h0 =>
          hx ((hF k _ ⟨by simp, hz⟩).2 ⟨hk, h0⟩)⟩, rfl⟩
    · rintro (hx | ⟨k, -, hx⟩)
      · exact ((hmem x).1 hx).1
      · exact hQF k x hx
  subst hUV
  exact ⟨hc, hAV _, hall⟩

/-- **The cocores are filled from the boundary.**  A spin structure `s` of the complement of `F` and
of the cocores extends to the complement of `F` when it is trivial on the frames, carried to `W` by
`Φ`, of every loop of frames of the boundary `M` that bounds in the frames of `M`. -/
theorem exists_isRestriction_of_isBoundary {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (p : OrientedFrameBundle o) {j : M → W}
    (hj : o.IsBoundary j oW) {F : Set W} {C : Finset (Fin m)}
    (hF : ∀ i, ∀ q ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q ∈ F ↔ i ∈ C ∧ q.2 = 0)
    {A U : Opens W} [ConnectedSpace A]
    (hA : (A : Set W) = (F ∪ ⋃ i, η i '' ({0} ×ˢ closedBall 0 1))ᶜ) (hU : (U : Set W) = Fᶜ)
    (Φ : C(OrientedFrameBundle o, OrientedFrameBundle oW)) (hΦ : ∀ p, (Φ p).1.1 = j p.1.1)
    {q : OrientedFrameBundle (oW.restrictOpens A)} (s : SpinStructureB (oW.restrictOpens A) q)
    (hs : ∀ (γ : C(Circle, OrientedFrameBundle o))
      (γ' : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ z, openFrames oW A (γ' z) = Φ (γ z)) → γ.Nullhomotopic →
        ∀ a, RepresentsLoop a γ' → s.1 a = 1) :
    ∃ (_ : ConnectedSpace U) (hAU : A ≤ U), ∀ r : OrientedFrameBundle (oW.restrictOpens U),
      ∃ t : SpinStructureB (oW.restrictOpens U) r, IsRestriction hAU s t := by
  have h : Lasagna.IsHandleMaps oW T b η := ⟨φ, hW⟩
  have hdisc : ∀ i, ∃ f : C(closedBall (0 : ℂ) 1, M), ∀ w, j (f w) = η i ((1 / 2 : ℂ) * w, 1) := by
    intro i
    have hw : ∀ w : closedBall (0 : ℂ) 1, ‖(1 / 2 : ℂ) * w‖ ≤ 1 := fun w => by
      have := mem_closedBall_zero_iff.1 w.2
      rw [norm_mul]
      norm_num
      linarith
    have hr : ∀ w : closedBall (0 : ℂ) 1, η i ((1 / 2 : ℂ) * w, 1) ∈ range j := fun w => by
      rw [hj.2.2.1]
      exact mem_boundary_handle hW i (hw w) (by simp)
    choose f hf using hr
    refine ⟨⟨f, hj.2.1.isInducing.continuous_iff.2 (Continuous.congr ?_ fun w => (hf w).symm)⟩, hf⟩
    exact (h.continuousOn_handle i).comp_continuous (by fun_prop)
      fun w => ⟨mem_closedBall_zero_iff.2 (hw w), by simp⟩
  choose f hf using hdisc
  choose Δ hΔ using fun i => exists_disc_frames p (f i)
  refine exists_isRestriction_handles h hF hA hU s (fun i => Φ.comp (Δ i)) (fun i w => ?_)
    fun i γ hγ a ha => hs ((Δ i).comp toClosedBall) γ hγ
      (nullhomotopic_of_extends_closedBall (Δ i)) a ha
  rw [ContinuousMap.comp_apply, hΦ, hΔ, hf]

/-- **Extension over the cocores.**  A spin structure `s` of the complement `A` of `F` and of the
cocores extends to the complement `U` of `F` when it has on the frames of the boundary `M`, carried
to `U` by `G`, the values of a spin structure of `M`. -/
theorem exists_isRestriction_of_apply_eq {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : OrientedFrameBundle o} {j : M → W}
    (hj : o.IsBoundary j oW) {F : Set W} {C : Finset (Fin m)}
    (hF : ∀ i, ∀ q ∈ ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q ∈ F ↔ i ∈ C ∧ q.2 = 0)
    {A U : Opens W} [ConnectedSpace A] [ConnectedSpace U] (hAU : A ≤ U)
    (hA : (A : Set W) = (F ∪ ⋃ i, η i '' ({0} ×ˢ closedBall 0 1))ᶜ) (hU : (U : Set W) = Fᶜ)
    (G : C(OrientedFrameBundle o, OrientedFrameBundle (oW.restrictOpens U)))
    (hG : ∀ p, ((G p).1.1 : W) = j p.1.1) (σ : SpinStructureB o p)
    {q : OrientedFrameBundle (oW.restrictOpens A)} (s : SpinStructureB (oW.restrictOpens A) q)
    (hs : ∀ (γ : C(Circle, OrientedFrameBundle o))
      (γ' : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ z, inclFrames hAU (γ' z) = G (γ z)) →
        ∀ u v, RepresentsLoop u γ → RepresentsLoop v γ' → s.1 v = σ.1 u)
    (r : OrientedFrameBundle (oW.restrictOpens U)) :
    ∃ t : SpinStructureB (oW.restrictOpens U) r, IsRestriction hAU s t := by
  obtain ⟨_, _, h⟩ := exists_isRestriction_of_isBoundary hW p hj hF hA hU ((openFrames oW U).comp G)
    hG s fun γ γ' hγ hn a ha => by
      have := pathConnectedSpace_frames p
      obtain ⟨u, hu⟩ := exists_representsLoop p γ
      rw [hs γ γ' (fun z => ?_) u a hu ha, hu.eq_one_iff_nullhomotopic.2 hn, map_one]
      exact (OrientedFrameBundle.isEmbedding_push (oW.restrictOpens_preserves U)
        contMDiff_subtype_val IsEmbedding.subtypeVal).injective
        ((openFrames_inclFrames hAU (γ' z)).trans (hγ z))
  exact h r

end FurtherNotions.SpinSurface

end
