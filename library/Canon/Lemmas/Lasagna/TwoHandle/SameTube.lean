/-
Two 2-handlebodies of one tube.
-/
import Canon.Lemmas.Kirby.ZeroTrace.LeftInverse
import Canon.Lemmas.Lasagna.TwoHandle.SmoothSeam
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Two 2-handlebodies of one tube

In a 2-handlebody the corners of the handles are rounded continuously.  Two 2-handlebodies that
arise from one tube are homeomorphic by a map which respects the 0-handles and is an orientation
preserving local diffeomorphism at every point off the tori where the corners are.

## Main results

* `Lasagna.IsHandleMaps.exists_homeomorph`: the homeomorphism.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}
  {g' : EuclideanSpace ℝ (Fin 4) → W'} {η' : Fin m → ℂ × ℂ → W'}

/-- Every point comes from the 0-handle or from a 2-handle. -/
theorem exists_ball_or_handle (h : IsHandleMaps o T g η) (x : W) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g p = x) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x := by
  obtain ⟨φ, hg, hη, -⟩ := h
  rcases Kirby.Trace.exists_ball_or_handle (Kirby.attachingMap T) (φ.symm x) with
    ⟨p, hp⟩ | ⟨i, q, hq⟩
  · exact Or.inl ⟨p, p.2, by rw [hg, hp, Homeomorph.apply_symm_apply]⟩
  · exact Or.inr ⟨i, (q.1, q.2), ⟨q.1.2, q.2.2⟩, by rw [hη, hq, Homeomorph.apply_symm_apply]⟩

/-- The image of a handle is closed. -/
theorem isClosed_image_handle (h : IsHandleMaps o T g η) (i : Fin m) :
    IsClosed (η i '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
  have := h.t2Space
  (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image_of_continuousOn
    (h.continuousOn_handle i)).isClosed

/-- The image of the 0-handle is closed. -/
theorem isClosed_image_ball (h : IsHandleMaps o T g η) : IsClosed (g '' closedBall 0 1) :=
  have := h.t2Space
  ((isCompact_closedBall 0 1).image_of_continuousOn h.continuousOn_ball).isClosed

/-- The map of the 0-handle is a local diffeomorphism up to and on the sphere, off the tori. -/
theorem ball_diffeo (h : IsHandleMaps o T g η) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hpt : p ∉ (⋃ j, Subtype.val '' T.boundaryTorus j : Set (EuclideanSpace ℝ (Fin 4)))) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) p :=
  let ⟨_, _, _, hg, _⟩ := h
  hg p ⟨hp, hpt⟩

/-- The map of a 2-handle is a local diffeomorphism up to and on the free side, off the corner. -/
theorem handle_diffeo (h : IsHandleMaps o T g η) (i : Fin m) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (h1 : ‖q.1‖ < 1) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) (η i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
      q :=
  let ⟨_, _, _, _, hη, _⟩ := h
  hη i q ⟨hq, fun hs => h1.ne (mem_sphere_zero_iff_norm.1 hs.1)⟩

/-- A map from one 2-handlebody to another that carries the maps of the handles to each other is
smooth off the corners if the maps of the 2-handles continue smoothly over the seams. -/
theorem contMDiffAt_of_eq (h : IsHandleMaps o T g η) (h' : IsHandleMaps o' T g' η')
    (hη : ∀ i, ∀ q ∈ handleDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η i) q)
    (hη' : ∀ i, ∀ q ∈ handleDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η' i) q)
    {Ψ : W → W'} (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = g' p)
    (hh : ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, Ψ (η i q) = η' i q)
    (hd : ∀ i, ∀ q ∈ handleDomain, Ψ (η i q) = η' i q) {x : W}
    (hx : x ∉ g '' ⋃ j, Subtype.val '' T.boundaryTorus j) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x := by
  have := h.t2Space
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 with hD
  have hDc : IsCompact D := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  by_cases hxh : ∃ i, x ∈ η i '' D
  · obtain ⟨i, q, hq, rfl⟩ := hxh
    have hq1 := mem_closedBall_zero_iff.1 hq.1
    rcases (mem_closedBall_zero_iff.1 hq.2).lt_or_eq with hlt | heq
    · -- in the handle and on the open attaching region
      have hqd : q ∈ handleDomain := ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hlt⟩
      refine (hη i q hqd).contMDiffAt_of_comp ((hη' i q hqd).contMDiffAt.congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hqd] with y hy using hd i y hy
    · -- on the free side of the handle
      have hlt1 : ‖q.1‖ < 1 := hq1.lt_of_ne fun e => hx ⟨T i (Complex.arg q.1, q.2),
        mem_iUnion.2 ⟨i, _, ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 heq⟩, rfl⟩, rfl⟩,
        (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T i _).2).le hq).2 ⟨e, rfl⟩⟩
      have hn : η i '' D ∈ 𝓝 (η i q) := by
        have hC : IsClosed (g '' closedBall 0 1 ∪ ⋃ j ∈ {j | j ≠ i}, η j '' D) :=
          h.isClosed_image_ball.union
            ((toFinite _).isClosed_biUnion fun j _ => h.isClosed_image_handle j)
        filter_upwards [hC.isOpen_compl.mem_nhds (show η i q ∈ _ by
          rintro (⟨p, hp, e⟩ | hj)
          · exact h.ball_ne_handle (mem_closedBall_zero_iff.1 hp) hq hlt1 e
          · obtain ⟨j, hj, y, hy, e⟩ := mem_iUnion₂.1 hj
            exact hj ((h.handle_eq_handle_iff hy hq).1 e).1)] with y hy
        rcases h.exists_ball_or_handle y with ⟨p, hp, rfl⟩ | ⟨j, z, hz, rfl⟩
        · exact (hy (Or.inl ⟨p, hp, rfl⟩)).elim
        · by_cases hj : j = i
          · exact hj ▸ ⟨z, hz, rfl⟩
          · exact (hy (Or.inr (mem_iUnion₂.2 ⟨j, hj, z, hz, rfl⟩))).elim
      have hev : ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.1‖ < 1 :=
        continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hlt1
      have hcut : ∀ᶠ y : ℂ × ℂ in 𝓝 q, y ∈ D ↔ 0 ≤ 1 - ‖y.2‖ ^ 2 := by
        filter_upwards [hev] with y hy
        simp [hD, hy.le, sq_le_one_iff₀ (norm_nonneg y.2)]
      have hfd : fderiv ℝ (fun y : ℂ × ℂ => 1 - ‖y.2‖ ^ 2) q (0, q.2) ≠ 0 := by
        have hd2 : HasFDerivAt (fun y : ℂ × ℂ => 1 - ‖y.2‖ ^ 2)
            (-((2 • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) q :=
          ((hasStrictFDerivAt_norm_sq q.2).hasFDerivAt.comp q
            (hasFDerivAt_snd (𝕜 := ℝ))).const_sub 1
        rw [hd2.fderiv]
        simp [heq]
      refine Kirby.contMDiffAt_of_piece hDc (h.continuousOn_handle i) (h.injOn_handle i)
        (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)) hfd hcut hq
        (uniqueDiffOn_bidisc q hq) ?_ hn ((h'.handle_diffeo i hq hlt1).1.congr (hh i) (hh i q hq))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hyD
        using h.handle_diffeo i hyD hy
  · -- in the 0-handle off the closed attaching regions
    rcases h.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩
    swap
    · exact absurd ⟨i, q, hq, rfl⟩ hxh
    have hn : g '' closedBall 0 1 ∈ 𝓝 (g p) := by
      filter_upwards [(isClosed_iUnion_of_finite fun i =>
        h.isClosed_image_handle i).isOpen_compl.mem_nhds fun hp => hxh (mem_iUnion.1 hp)] with y hy
      rcases h.exists_ball_or_handle y with ⟨z, hz, rfl⟩ | ⟨j, z, hz, rfl⟩
      · exact ⟨z, hz, rfl⟩
      · exact (hy (mem_iUnion.2 ⟨j, z, hz, rfl⟩)).elim
    have hpt : p ∉ ⋃ j, Subtype.val '' T.boundaryTorus j := fun hp => hx ⟨p, hp, rfl⟩
    obtain ⟨ρ, v, hρ, hv, hcut⟩ := exists_ball_cutOut (mem_closedBall_zero_iff.1 hp)
    have hud := uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (by simp [interior_closedBall])
    refine Kirby.contMDiffAt_of_piece (isCompact_closedBall 0 1) h.continuousOn_ball h.injOn_ball
      hρ hv hcut hp (hud p hp) ?_ hn ((h'.ball_diffeo hp hpt).1.congr hb (hb p hp))
    filter_upwards [nhdsWithin_le_nhds ((isClosed_tori T).isOpen_compl.mem_nhds hpt),
      self_mem_nhdsWithin] with y hy hyB using h.ball_diffeo hyB hy

/-- Off the corners a 2-handlebody is connected. -/
theorem isPreconnected_compl_tori (h : IsHandleMaps o T g η) :
    IsPreconnected (g '' ⋃ j, Subtype.val '' T.boundaryTorus j)ᶜ := by
  set C : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ j, Subtype.val '' T.boundaryTorus j with hC
  have h0 : ∀ p ∈ C, ‖p‖ = 1 := fun p hp => norm_of_mem_tori hp
  have hCB : C ⊆ closedBall 0 1 := fun p hp => mem_closedBall_zero_iff.2 (h0 p hp).le
  -- the 0-handle
  have hA : IsPreconnected (g '' (closedBall 0 1 \ C)) := by
    refine IsPreconnected.image ?_ g (h.continuousOn_ball.mono sdiff_subset)
    refine (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) 1).isPreconnected.subset_closure
      (fun p hp => ⟨ball_subset_closedBall hp, fun hpC => ?_⟩) ?_
    · exact (mem_ball_zero_iff.1 hp).ne (h0 p hpC)
    · rw [closure_ball _ one_ne_zero]
      exact sdiff_subset
  have hAC : g '' (closedBall 0 1 \ C) ⊆ (g '' C)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact hp.2 (h.injOn_ball (hCB hp') hp.1 e ▸ hp')
  have hA0 : g 0 ∈ g '' (closedBall 0 1 \ C) :=
    ⟨0, ⟨mem_closedBall_self zero_le_one, fun hp => by simpa using h0 0 hp⟩, rfl⟩
  -- the 2-handles
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 with hD
  set S : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 with hS
  have hB : ∀ i, IsPreconnected (η i '' (D \ S)) := fun i => by
    refine IsPreconnected.image ?_ (η i) ((h.continuousOn_handle i).mono sdiff_subset)
    refine ((convex_ball (0 : ℂ) 1).isPreconnected.prod
      (convex_ball (0 : ℂ) 1).isPreconnected).subset_closure
      (fun q hq => ⟨⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩, fun hqS => ?_⟩) ?_
    · exact (mem_ball_zero_iff.1 hq.1).ne (mem_sphere_zero_iff_norm.1 hqS.1)
    · rw [closure_prod_eq, closure_ball _ one_ne_zero]
      exact sdiff_subset
  have hBC : ∀ i, η i '' (D \ S) ⊆ (g '' C)ᶜ := by
    rintro i _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    obtain ⟨h1, rfl⟩ := (h.ball_eq_handle_iff (h0 p hp).le hq.1).1 e
    have h2 : ‖q.2‖ < 1 := (mem_closedBall_zero_iff.1 hq.1.2).lt_of_ne fun h2 =>
      hq.2 ⟨mem_sphere_zero_iff_norm.2 h1, mem_sphere_zero_iff_norm.2 h2⟩
    exact tube_notMem_tori i (Complex.arg q.1) h2 hp
  refine isPreconnected_of_forall (g 0) fun x hx => ?_
  rcases h.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩
  · exact ⟨_, hAC, hA0, ⟨p, ⟨hp, fun hpC => hx ⟨p, hpC, rfl⟩⟩, rfl⟩, hA⟩
  · have hqS : q ∉ S := fun hqS => hx ⟨T i (Complex.arg q.1, q.2),
      mem_iUnion.2 ⟨i, _, ⟨_, ⟨mem_univ _, hqS.2⟩, rfl⟩, rfl⟩,
      (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T i _).2).le hq).2
        ⟨mem_sphere_zero_iff_norm.1 hqS.1, rfl⟩⟩
    refine ⟨_, union_subset hAC (hBC i), Or.inl hA0, Or.inr ⟨q, ⟨hq, hqS⟩, rfl⟩,
      hA.union (g (T i (0, 0))) ⟨_, ⟨?_, ?_⟩, rfl⟩ ⟨((1 : ℂ), 0), ⟨?_, ?_⟩, ?_⟩ (hB i)⟩
    · exact mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 (T i _).2).le
    · exact tube_notMem_tori i 0 (by simp)
    · simp [hD]
    · simp [hS]
    · have := h.ball_tube i 0 (b := 0) (by simp)
      simpa using this.symm

/-- **Two 2-handlebodies of one tube** are homeomorphic by a map that respects the maps of the
0-handles and is an orientation preserving local diffeomorphism at every point off the tori where
the corners are rounded. -/
theorem exists_homeomorph (h : IsHandleMaps o T g η) (h' : IsHandleMaps o' T g' η') :
    ∃ Ψ : W ≃ₜ W', (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = g' p) ∧
      ∀ x ∉ g '' ⋃ j, Subtype.val '' T.boundaryTorus j,
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x ∧ o.PreservesAt o' Ψ x := by
  obtain ⟨θ, hθ, hd, hr⟩ := h.exists_smoothSeam
  obtain ⟨θ', hθ', hd', hr'⟩ := h'.exists_smoothSeam
  obtain ⟨φ, hg, hη, -, -, ho⟩ := id hθ
  obtain ⟨φ', hg', hη', -, -, ho'⟩ := id hθ'
  set Ψ : W ≃ₜ W' := φ.symm.trans φ' with hΨ
  have hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = g' p := fun p hp => by
    rw [hg ⟨p, hp⟩, hg' ⟨p, hp⟩, hΨ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  have hh : ∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, Ψ (θ i q) = θ' i q :=
    fun i q hq => by
      have e1 := hη i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
      have e2 := hη' i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
      rw [show θ i q = _ from e1, show θ' i q = _ from e2, hΨ, Homeomorph.trans_apply,
        Homeomorph.symm_apply_apply]
  have hdd : ∀ i, ∀ q ∈ handleDomain, Ψ (θ i q) = θ' i q := fun i q hq => by
    have h1 := mem_ball_zero_iff.1 hq.1
    have h2 := mem_ball_zero_iff.1 hq.2
    by_cases hq1 : ‖q.1‖ ≤ 1
    · exact hh i q ⟨mem_closedBall_zero_iff.2 hq1, mem_closedBall_zero_iff.2 h2.le⟩
    · rw [hr i q (not_le.1 hq1).le h1 h2, hr' i q (not_le.1 hq1).le h1 h2]
      refine hb _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_radialTube T i h1.le]
      linarith [not_le.1 hq1]
  set C : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ j, Subtype.val '' T.boundaryTorus j
  have hCB : C ⊆ closedBall 0 1 := fun p hp => mem_closedBall_zero_iff.2 (norm_of_mem_tori hp).le
  have hsm : ∀ x ∉ g '' C, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x := fun x hx =>
    hθ.contMDiffAt_of_eq hθ' hd hd' hb hh hdd hx
  have hsm' : ∀ x ∉ g' '' C, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ.symm x := fun x hx =>
    hθ'.contMDiffAt_of_eq hθ hd' hd (fun p hp => Ψ.symm_apply_eq.2 (hb p hp).symm)
      (fun i q hq => Ψ.symm_apply_eq.2 (hh i q hq).symm)
      (fun i q hq => Ψ.symm_apply_eq.2 (hdd i q hq).symm) hx
  have := h.t2Space
  have hopen : IsOpen (g '' C)ᶜ := (((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tori T)
    hCB).image_of_continuousOn (h.continuousOn_ball.mono hCB)).isClosed.isOpen_compl
  have hloc : ∀ x ∈ (g '' C)ᶜ, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn
      (Ψ.toOpenPartialHomeomorph.restrOpen (g '' C)ᶜ hopen) (fun y hy => ?_) (fun y hy => ?_)
      ⟨mem_univ x, hx⟩
    · exact (hsm y hy.2).contMDiffWithinAt
    · refine (hsm' y ?_).contMDiffWithinAt
      rintro ⟨p, hp, rfl⟩
      exact hy.2 ⟨p, hp, (Ψ.symm_apply_eq.2 (hb p (hCB hp)).symm).symm⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  have hn : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
  have h0C : (0 : EuclideanSpace ℝ (Fin 4)) ∉ C := fun hp => by simpa using norm_of_mem_tori hp
  have hg0 : g 0 ∈ (g '' C)ᶜ := by
    rintro ⟨p, hp, e⟩
    exact h0C (h.injOn_ball (hCB hp) (ball_subset_closedBall h0) e ▸ hp)
  have hor : o.PreservesAt o' Ψ (g 0) := by
    refine (ho 0 h0).of_comp_right ((ho' 0 h0).congr_of_eventuallyEq ?_)
      ((hsm _ hg0).mdifferentiableAt (by simp))
      (((h.ball_diffeo (ball_subset_closedBall h0) h0C).1.contMDiffAt hn).mdifferentiableAt
        (by simp))
    filter_upwards [hn] with p hp using (hb p hp).symm
  exact ⟨Ψ, hb, fun x hx => ⟨hloc x hx, hor.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
    h.isPreconnected_compl_tori hloc hg0 hx⟩⟩

end Lasagna.IsHandleMaps

end
