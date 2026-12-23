/-
Spheres of a handle step pulled back to the smaller manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Orbit
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Pulled back spheres

A sphere which does not separate the complement of the sphere of a handle step is pulled back,
after a move which extends, to a non-separating sphere of the smaller manifold.  If the pull-back
of a non-separating sphere separates, it separates the two balls.

## Main results

* `HandleCalculus.HandleStep.exists_nonseparating_pullback`
* `HandleCalculus.HandleStep.false_of_balls_subset`
* `HandleCalculus.HandleStep.exists_ball_pair`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  {j : M → W} {j' : M' → W'}

namespace HandleStep

variable (D : HandleStep j j')

omit [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] in
/-- After a move which extends, a sphere is pulled back. -/
theorem exists_pushed_pullback [T2Space W] [CompactSpace W] [T2Space M] [CompactSpace M]
    [T2Space M'] [Nonempty M'] (hj : IsBoundaryMap j) {cX : S2 × ℝ → M} (hX : IsSphereChart cX)
    (hd : Disjoint (core cX) (core D.c)) :
    ∃ (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (c' : S2 × ℝ → M'), Extends j h ∧ IsSphereChart c' ∧
      range c' ⊆ stepDomain D.e ∧ D.a '' core c' = h '' core cX := by
  obtain ⟨h, hh, -, hhL⟩ := D.exists_push hj hX.isCompact_core.isClosed hd
  obtain ⟨c₃, hc₃, hcore, hr, -⟩ := (hX.comp_diffeomorph h).exists_squeeze_into D.isOpen_image
    (by rw [core_comp]; exact hhL)
  obtain ⟨c', hc', hr', ha'⟩ := D.exists_pullback hc₃ (hr.trans inter_subset_left)
  refine ⟨h, c', hh, hc', hr', ?_⟩
  rw [← core_comp, ← hcore, core, core, ← range_comp]
  exact congrArg range (funext fun v => ha' (v, 0))

omit [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] in
/-- A sphere which does not separate the complement of the sphere is pulled back, after a move
which extends, to a non-separating sphere. -/
theorem exists_nonseparating_pullback [T2Space W] [CompactSpace W] [T2Space M] [CompactSpace M]
    [T2Space M'] [PreconnectedSpace M'] [Nonempty M'] (hj : IsBoundaryMap j)
    {cX : S2 × ℝ → M} (hX : IsSphereChart cX) (hd : Disjoint (core cX) (core D.c))
    (hjoint : IsPreconnected (core D.c ∪ core cX)ᶜ) :
    ∃ (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (c' : S2 × ℝ → M'), Extends j h ∧ IsSphereChart c' ∧
      range c' ⊆ stepDomain D.e ∧ D.a '' core c' = h '' core cX ∧ IsPreconnected (core c')ᶜ := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨c₁, hc₁, hcore₁, hr₁, -⟩ := hX.exists_squeeze_into
    D.isSphereChart.isCompact_core.isClosed.isOpen_compl fun x hx => disjoint_left.1 hd hx
  set O : Set M := (core D.c ∪ core cX)ᶜ
  have hO : IsOpen O :=
    (D.isSphereChart.isCompact_core.union hX.isCompact_core).isClosed.isOpen_compl
  have hend : ∀ s : ℝ, s ≠ 0 → c₁ (v, s) ∈ O := fun s hs h => by
    rcases h with h | h
    · exact (hr₁ (mem_range_self _)).1 h
    · exact notMem_core hc₁.injective hs (hcore₁.symm ▸ h)
  have hOc : IsPathConnected O :=
    hO.isConnected_iff_isPathConnected.1 ⟨⟨_, hend 1 one_ne_zero⟩, hjoint⟩
  obtain ⟨γ, hγ⟩ := hOc.joinedIn _ (hend 1 one_ne_zero) _ (hend (-1) (neg_ne_zero.2 one_ne_zero))
  set L : Set M := c₁ '' univ ×ˢ Icc (-1) 1 ∪ range γ
  have hL : IsClosed L :=
    ((hc₁.isCompact_band (-1) 1).union (isCompact_range γ.continuous)).isClosed
  have hLd : Disjoint L (core D.c) := disjoint_left.2 fun x hx h => by
    rcases hx with ⟨p, -, rfl⟩ | ⟨r, rfl⟩
    · exact (hr₁ (mem_range_self p)).1 h
    · exact hγ r (.inl h)
  obtain ⟨h, hh, -, hhL⟩ := D.exists_push hj hL hLd
  have hband : IsOpen (h '' (c₁ '' univ ×ˢ Ioo (-1) 1)) :=
    h.toHomeomorph.isOpenMap _ (hc₁.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  obtain ⟨c₃, hc₃, hcore₃, hr₃, hs₃⟩ := (hc₁.comp_diffeomorph h).exists_squeeze_into
    (D.isOpen_image.inter hband) (by
      rw [core_comp]
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨hhL (mem_image_of_mem h (.inl ⟨(w, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩)),
        mem_image_of_mem h ⟨(w, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩)
  obtain ⟨c', hc', hr', ha'⟩ := D.exists_pullback hc₃ fun x hx => (hr₃ hx).1.1
  refine ⟨h, c', hh, hc', hr', ?_, ?_⟩
  · rw [← hcore₁, ← core_comp, ← hcore₃, core, core, ← range_comp]
    exact congrArg range (funext fun w => ha' (w, 0))
  obtain ⟨sp, hsp, hsp0, -⟩ := hs₃ v 1
  obtain ⟨sm, hsm, -, hsm0⟩ := hs₃ v (-1)
  have hbound : ∀ {t s : ℝ}, c₃ (v, t) = h (c₁ (v, s)) → |s| < 1 := fun {t s} he => by
    obtain ⟨_, ⟨⟨w, r⟩, hw, rfl⟩, hwe⟩ := (hr₃ (mem_range_self (v, t))).1.2
    rw [he] at hwe
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hc₁.injective (h.injective hwe))
    exact abs_lt.2 hw.2
  have hsp1 := abs_lt.1 (hbound hsp)
  have hsm1 := abs_lt.1 (hbound hsm)
  have hsp0 := hsp0 one_pos
  have hsm0 := hsm0 (by norm_num)
  -- the connected set which joins the two sides
  let A : Set M := (fun s : ℝ => c₁ (v, s)) '' Icc sp 1
  let B : Set M := (fun s : ℝ => c₁ (v, s)) '' Icc (-1) sm
  have hcont : Continuous fun s : ℝ => c₁ (v, s) :=
    hc₁.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
  set C : Set M := A ∪ range γ ∪ B
  have hC : IsPreconnected C :=
    ((isPreconnected_Icc.image _ hcont.continuousOn).union' (show (A ∩ range γ).Nonempty from
      ⟨c₁ (v, 1), ⟨1, ⟨hsp1.2.le, le_rfl⟩, rfl⟩, 0, γ.source⟩)
      (isPreconnected_range γ.continuous)).union'
      (show ((A ∪ range γ) ∩ B).Nonempty from
      ⟨c₁ (v, -1), .inr ⟨1, γ.target⟩, -1, ⟨le_rfl, hsm1.1.le⟩, rfl⟩)
      (isPreconnected_Icc.image _ hcont.continuousOn)
  have hCL : C ⊆ L := by
    rintro x ((⟨s, hs, rfl⟩ | hx) | ⟨s, hs, rfl⟩)
    · exact .inl ⟨(v, s), ⟨mem_univ _, by linarith [hs.1], hs.2⟩, rfl⟩
    · exact .inr hx
    · exact .inl ⟨(v, s), ⟨mem_univ _, hs.1, by linarith [hs.2]⟩, rfl⟩
  have hCX : ∀ x ∈ C, x ∉ core c₁ := by
    rintro x ((⟨s, hs, rfl⟩ | ⟨r, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact notMem_core hc₁.injective (by linarith [hs.1] : s ≠ 0)
    · exact fun hx => hγ r (.inr (hcore₁ ▸ hx))
    · exact notMem_core hc₁.injective (by linarith [hs.2] : s ≠ 0)
  have hCa : h '' C ⊆ D.a '' stepDomain D.e := (image_mono hCL).trans hhL
  set C' : Set M' := invFunOn D.a (stepDomain D.e) '' (h '' C)
  have hC' : IsPreconnected C' :=
    (hC.image _ h.continuous.continuousOn).image _ fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hCa hy
      exact (isLocalDiffeomorphAt_invFunOn D.isOpen_stepDomain D.injOn_a hx
        (D.isLocalDiffeomorphAt_a x hx)).contMDiffAt.continuousAt.continuousWithinAt
  have hback : ∀ w t, c' (w, t) = invFunOn D.a (stepDomain D.e) (c₃ (w, t)) := fun w t => by
    rw [← ha', D.injOn_a.leftInvOn_invFunOn (hr' (mem_range_self _))]
  refine hc'.isPreconnected_compl_core hC' (disjoint_left.2 ?_) (v := v) (w := v)
    (s := 1) (t := -1) one_pos (by norm_num) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ ⟨w, hw⟩
    have h1 : y = c₃ (w, 0) := by
      rw [← ha' (w, 0), show c' (w, 0) = invFunOn D.a (stepDomain D.e) y from hw,
        invFunOn_eq (hCa hy)]
    obtain ⟨x, hx, rfl⟩ := hy
    have h2 : h x ∈ h '' core c₁ := by
      rw [← core_comp, ← hcore₃, h1]
      exact mem_core c₃ w
    obtain ⟨x', hx', he⟩ := h2
    exact hCX x hx (h.injective he ▸ hx')
  · rw [hback, hsp]
    exact mem_image_of_mem _ (mem_image_of_mem h (.inl (.inl ⟨sp, ⟨le_rfl, hsp1.2.le⟩, rfl⟩)))
  · rw [hback, hsm]
    exact mem_image_of_mem _ (mem_image_of_mem h (.inr ⟨sm, ⟨hsm1.1.le, le_rfl⟩, rfl⟩))

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- The pull-back of a non-separating sphere does not have both balls on one side. -/
theorem false_of_balls_subset [T2Space M] [CompactSpace M'] {X' : Set M'}
    (hX' : X' ⊆ stepDomain D.e) (hns : IsPreconnected (D.a '' X')ᶜ) {P Q : Set M'} (hP : IsOpen P)
    (hQ : IsOpen Q) (hd : Disjoint P Q) (hu : P ∪ Q = X'ᶜ) (hne : Q.Nonempty)
    (hballs : ∀ i, D.e i '' closedBall 0 (1 / 2) ⊆ P) : False := by
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hPU : Pᶜ ⊆ stepDomain D.e := fun y hy hb => hy (by
    rcases hb with hb | hb
    exacts [hballs 0 hb, hballs 1 hb])
  have hQP : Q ⊆ Pᶜ := fun y hy hy' => disjoint_left.1 hd hy' hy
  set T := D.a '' Pᶜ
  have hT : IsClosed T := (hP.isClosed_compl.isCompact.image_of_continuousOn fun y hy =>
    (D.isLocalDiffeomorphAt_a y (hPU hy)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  obtain ⟨x, hx, hxu, hxv⟩ := hns (D.a '' Q) Tᶜ
    (isOpen_image_of_isLocalDiffeomorphAt hQ fun y hy => D.isLocalDiffeomorphAt_a y (hPU (hQP hy)))
    hT.isOpen_compl
    (fun x hx => by
      by_cases hxT : x ∈ T
      · obtain ⟨y, hy, rfl⟩ := hxT
        exact .inl ⟨y, ((hu.symm.subset fun hy' => hx (mem_image_of_mem _ hy')).resolve_left hy),
          rfl⟩
      · exact .inr hxT)
    (by
      obtain ⟨y, hy⟩ := hne
      refine ⟨D.a y, fun ⟨z, hz, he⟩ => ?_, mem_image_of_mem _ hy⟩
      obtain rfl := D.injOn_a (hX' hz) (hPU (hQP hy)) he
      exact (hu.subset (.inr hy)) hz)
    ⟨D.c (v, 0), fun ⟨z, hz, he⟩ =>
      disjoint_left.1 D.disjoint_core ⟨z, hX' hz, he⟩ (mem_core D.c v),
      fun ⟨z, hz, he⟩ => disjoint_left.1 D.disjoint_core ⟨z, hPU hz, he⟩ (mem_core D.c v)⟩
  exact hxv (image_mono hQP hxu)

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- The balls have room off a closed subset of the domain. -/
theorem exists_radius_balls {L : Set M'} (hL : IsClosed L) (hLU : L ⊆ stepDomain D.e) :
    ∃ R : ℝ, 1 / 2 < R ∧ ∀ i, Disjoint (D.e i '' closedBall 0 R) L := by
  have key : ∀ i, ∃ R : ℝ, 1 / 2 < R ∧ R ≤ 1 ∧ Disjoint (D.e i '' closedBall 0 R) L := fun i =>
    exists_radius (D.isLocalDiffeomorph_ball i).contMDiff.continuous hL
      (disjoint_left.2 fun y hy hyL => D.notMem_ball_of_mem (hLU hyL) i hy)
  obtain ⟨R₀, h₀, -, hd₀⟩ := key 0
  obtain ⟨R₁, h₁, -, hd₁⟩ := key 1
  refine ⟨min R₀ R₁, lt_min h₀ h₁, fun i => ?_⟩
  fin_cases i
  · exact hd₀.mono_left (image_mono (closedBall_subset_closedBall (min_le_left _ _)))
  · exact hd₁.mono_left (image_mono (closedBall_subset_closedBall (min_le_right _ _)))

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W'] in
/-- Inside a ball of the step there is a copy of space which, with its image under a map which
preserves an orientation, has one orientation. -/
theorem exists_ball_pair (oM' : Canon.ManifoldOrientation (𝓡 3) M')
    (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) {R : ℝ} (hR : 1 / 2 < R)
    (f : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hf : Canon.IsOrientationPreserving oM' oM' f) (i : Fin 2) :
    ∃ (e' : E3 → M') (R₀ : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e' ∧ Injective e' ∧
      range e' ⊆ D.e i '' closedBall 0 R ∧
      D.e i '' closedBall 0 ((R + 1 / 2) / 2) ⊆ e' '' closedBall 0 R₀ ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ e') ∧ Injective (f ∘ e') ∧
      ∃ o : Canon.ManifoldOrientation (𝓡 3) M',
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (f ∘ e') 0 ∧
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e' 0 := by
  obtain ⟨e', R₀, he, hei, hr, hsub, -⟩ := exists_shrunk_ball (D.isLocalDiffeomorph_ball i)
    (D.injective_ball i) (r := (R + 1 / 2) / 2) (show 0 < R by linarith) (by linarith)
  obtain ⟨o, ho, ho'⟩ := exists_orientation_ball oM' p (he 0)
    (f.contMDiff.mdifferentiableAt (by simp)) (hf (e' 0))
  exact ⟨e', R₀, he, hei, hr, hsub,
    fun u => IsLocalDiffeomorphAt.comp _ _ (he u) (f.isLocalDiffeomorph _), f.injective.comp hei,
    o, ho', ho⟩

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- What fixes two balls a little larger than the removed ones is supported in a compact part of
the domain. -/
theorem exists_support [CompactSpace M'] {R : ℝ} (hR : 1 / 2 < R)
    {f : M' → M'} (hf : ∀ i, ∀ y ∈ D.e i '' closedBall 0 R, f y = y) :
    ∃ K : Set M', IsCompact K ∧ K ⊆ stepDomain D.e ∧ ∀ y, y ∉ K → f y = y := by
  refine ⟨(⋃ i, D.e i '' ball 0 R)ᶜ, (isOpen_iUnion fun i =>
    (D.isOpenEmbedding_ball i).isOpenMap _ isOpen_ball).isClosed_compl.isCompact,
    fun y hy hb => hy ?_, fun y hy => ?_⟩
  · rcases hb with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact mem_iUnion.2 ⟨0, mem_image_of_mem _ (closedBall_subset_ball hR hu)⟩
    · exact mem_iUnion.2 ⟨1, mem_image_of_mem _ (closedBall_subset_ball hR hu)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hy)
    exact hf i y (image_mono ball_subset_closedBall hi)

end HandleStep

end HandleCalculus
