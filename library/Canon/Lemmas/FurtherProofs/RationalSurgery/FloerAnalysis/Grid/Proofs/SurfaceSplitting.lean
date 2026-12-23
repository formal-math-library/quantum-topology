/-
Heegaard splittings with a smoothly embedded surface, and bends of them off a closed set.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeCoordinates
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.BendCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.FlatCover.Parity.Side
import Canon.Lemmas.Surface.ComplementConnected

/-!
# Splittings with a smooth surface and their bends

A Heegaard splitting whose surface is smoothly embedded is a smooth Heegaard splitting, and its
first open side is flat.  About any point of the surface off a closed set there is a bend of
that side in a chart which misses the set, and the surface without the point is connected.

## Main results

* `FloerAnalysis.Grid.isSmoothHeegaardSplitting_of_isEmbedding`;
* `FloerAnalysis.Grid.exists_isBendIn`: the bend;
* `FloerAnalysis.Grid.exists_notMem_union_of_injOn`: two arcs do not cover an open set of the
  surface.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.BirthModel Bridge.Stable
open Bridge.HeegaardStable
  (modelCoord modelCoord_apply contDiff_modelCoord contDiff_modelCoord_symm scale_pos)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open MOV

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ : Set M} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The closure of the first open side is the first piece. -/
theorem closure_compl_snd (h : Manifold3.IsHeegaardSplitting g H₁ H₂) : closure H₂ᶜ = H₁ := by
  refine Subset.antisymm (closure_minimal (fun x hx => (h.union_eq_univ.ge (mem_univ x)
    ).resolve_right hx) h.isClosed_fst) fun x hx => ?_
  by_cases hx2 : x ∈ H₂
  · exact closure_mono (fun y hy => hy.2) (mem_closure_diff_of_mem_inter h ⟨hx, hx2⟩)
  · exact subset_closure hx2

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The frontier of the first open side is the Heegaard surface. -/
theorem frontier_compl_snd (h : Manifold3.IsHeegaardSplitting g H₁ H₂) : frontier H₂ᶜ =
    H₁ ∩ H₂ := by
  rw [h.isClosed_snd.isOpen_compl.frontier_eq, closure_compl_snd h, sdiff_compl]

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The frontier of a piece is the Heegaard surface. -/
theorem frontier_fst (h : Manifold3.IsHeegaardSplitting g H₁ H₂) : frontier H₁ = H₁ ∩ H₂ := by
  rw [h.isClosed_fst.frontier_eq, interior_fst_eq h, sdiff_compl]

/-- A Heegaard splitting with a smoothly embedded surface is a smooth splitting. -/
theorem isSmoothHeegaardSplitting_of_isEmbedding (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) :
    Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ := by
  obtain ⟨S', _, _, _, ⟨Φ⟩⟩ :=
    Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ) (n := 2) (by simp) (∞ : WithTop ℕ∞) S
  have hι' : ContMDiff (𝓡 2) (𝓡 3) ∞ (ι ∘ Φ.symm) := hι.comp Φ.symm.contMDiff
  have hemb' : Topology.IsEmbedding (ι ∘ Φ.symm) := hemb.comp Φ.symm.toHomeomorph.isEmbedding
  have hr' : range (ι ∘ Φ.symm) = H₁ ∩ H₂ := by
    rw [range_comp, show range ⇑Φ.symm = univ from Φ.symm.surjective.range_eq, image_univ, hrange]
  have hd' : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) (ι ∘ Φ.symm) p) := fun p => by
    rw [mfderiv_comp p (hι.mdifferentiable (by simp) _)
      (Φ.symm.contMDiff.mdifferentiable (by simp) p)]
    refine (hd _).comp ?_
    rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) p).injective
  have : T2Space S' := hemb'.t2Space
  have : CompactSpace S' := by
    have : CompactSpace M := h.compactSpace
    rw [← isCompact_univ_iff, hemb'.isCompact_iff, image_univ, hr']
    exact (h.isClosed_fst.inter h.isClosed_snd).isCompact
  obtain ⟨u, hu, hui, hu0, hu₁, hu₂⟩ := exists_surfaceCollar h hι' hemb' hd' hr'
  have hlev : range (fun p => u (p, 0)) = H₁ ∩ H₂ := by simp only [hu0]; exact hr'
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  have hn : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (u ∘ Prod.map id (fun t : ℝ => -t)) :=
    ((Diffeomorph.refl (𝓡 2) S' ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph).isLocalDiffeomorph_comp_diffeomorph_iff.2 hu
  have hfr₂ : frontier H₂ = H₁ ∩ H₂ := (frontier_fst h.symm).trans (inter_comm _ _)
  refine ⟨Bridge.isSmoothHandlebody_of_isSideBicollar
    ⟨h.isClosed_fst, hu, hui, hu₁, (frontier_fst h).trans hlev.symm⟩ e₁ fun x => ?_,
    Bridge.isSmoothHandlebody_of_isSideBicollar (u' := u ∘ Prod.map id (fun t : ℝ => -t))
      ⟨h.isClosed_snd, hn, hui.comp (injective_id.prodMap neg_injective),
        fun p t => by simp [hu₂], by rw [hfr₂, ← hlev]; simp⟩ e₂ fun x => ?_,
    h.union_eq_univ, (frontier_fst h).symm, hfr₂.symm⟩
  · rw [frontier_fst h, ← he₁]
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  · rw [hfr₂, ← he₂]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩

/-- About every point of the surface there is a small parametrised ball with the first piece
below the horizontal plane. -/
theorem exists_ball (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) (p : S)
    {N : Set M} (hN : N ∈ 𝓝 (ι p)) :
    ∃ φ : E3 → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧ φ 0 = ι p ∧
      range φ ⊆ N ∧ ∀ v, (φ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (φ v ∈ H₂ ↔ 0 ≤ v 2) := by
  obtain ⟨φ, hφ, hinj, h0, hN', hiff⟩ := exists_ball_inter_range hemb hι hd p hN
  rcases sides_of_ball_inter_range h hφ (fun v => hrange ▸ hiff v) with hs | hs
  · exact ⟨φ, hφ, hinj, h0, hN', hs⟩
  · refine ⟨φ ∘ mirrorLast, mirrorLast.toDiffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff.2 hφ,
      hinj.comp mirrorLast.injective, by simpa using h0,
      (range_comp_subset_range _ _).trans hN', fun v => ?_⟩
    have := hs (mirrorLast v)
    rw [mirrorLast_two, neg_nonneg, neg_nonpos] at this
    exact this

omit [T2Space M] in
/-- A parametrised ball with `H₂` above the horizontal plane is the inverse of a chart. -/
theorem exists_chart_of_ball {φ : E3 → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, e.source = range φ ∧ e.target = univ ∧
      ∀ v, e (φ v) = v := by
  obtain ⟨e, he, hes, hev⟩ := Bridge.exists_chart_of_isLocalDiffeomorph (θ := id) hφ isOpen_univ
    hinj.injOn contDiffOn_id (injOn_id _) fun y _ => by rw [fderiv_id]; exact bijective_id
  refine ⟨e, he, hes.trans image_univ, eq_univ_of_forall fun v => ?_,
    fun v => (hev v (mem_univ v)).1⟩
  rw [← show e (φ v) = v from (hev v (mem_univ v)).1]
  exact e.map_source (hes ▸ mem_image_of_mem φ (mem_univ v))

/-- The first open side of a splitting with a smooth surface is flat. -/
theorem isFlatSide_compl_snd (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) :
    IsFlatSide H₂ᶜ := by
  rw [IsFlatSide, IsLocallyFlat, frontier_compl_snd h]
  refine ⟨h.isConnected_inter.isPreconnected, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := hrange.ge hx
  obtain ⟨φ, hφ, hinj, h0, -, hside⟩ := exists_ball h hι hemb hd hrange p univ_mem
  obtain ⟨e, he, hes, -, hev⟩ := exists_chart_of_ball hφ hinj
  set T : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)
  have hT : ∀ v : E3, T v 0 = v 2 := fun v => by
    simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  refine ⟨e.transHomeomorph T.toHomeomorph,
    transHomeomorph_mem_maximalAtlas_of_contDiff he _ T.contDiff T.symm.contDiff, ?_, ?_,
    fun y hy => ?_⟩
  · simpa [hes] using ⟨0, h0⟩
  · simp [← h0, hev]
  · obtain ⟨v, rfl⟩ : y ∈ range φ := by simpa [hes] using hy
    simp [hev, hT, (hside v).2, not_le]

/-- About a point of the surface off a closed set there is a bend of the first open side in a
chart off the set. -/
theorem exists_isBendIn (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂)
    {F : Set M} (hF : IsClosed F) {p : S} (hp : ι p ∉ F) :
    ∃ (V : Set M) (ψ : OpenPartialHomeomorph M Space),
      IsBendIn H₂ᶜ V ψ ∧ Disjoint ψ.source F ∧ ψ.symm 0 ∈ H₁ ∩ H₂ := by
  obtain ⟨φ, hφ, hinj, -, hN, hside⟩ :=
    exists_ball h hι hemb hd hrange p (hF.isOpen_compl.mem_nhds hp)
  obtain ⟨e, he, hes, het, hev⟩ := exists_chart_of_ball hφ hinj
  set ψ := e.transHomeomorph modelCoord.symm
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he _ contDiff_modelCoord_symm contDiff_modelCoord
  have hψt : ψ.target = univ := by simp [ψ, het]
  have hψs : ψ.source = range φ := by simp [ψ, hes]
  have hin : ∀ x ∈ ψ.source, (x ∈ H₂ᶜ ↔ flat 1 (-1) (ψ x) < 0) := fun x hx => by
    obtain ⟨v, rfl⟩ : x ∈ range φ := hψs ▸ hx
    have h2 := (modelCoord_apply (modelCoord.symm v)).2.2
    rw [Homeomorph.apply_symm_apply] at h2
    rw [mem_compl_iff, (hside v).2, not_le, show ψ (φ v) = modelCoord.symm v by simp [ψ, hev], h2]
    exact ⟨fun h' => neg_of_mul_neg_right h' scale_pos.le,
      fun h' => mul_neg_of_pos_of_neg scale_pos h'⟩
  set V : Set M := {x | (x ∈ ψ.source ∧ height 1 (-1) 0 (ψ x) < 0) ∨ (x ∉ ψ.source ∧ x ∈ H₂ᶜ)}
  have hB : IsBendIn H₂ᶜ V ψ :=
    ⟨isFlatSide_compl_snd h hι hemb hd hrange, hψ, hψt,
      fun x hx => ⟨hin x hx, by simp [V, hx]⟩, fun x hx => by simp [V, hx]⟩
  refine ⟨V, ψ, hB, disjoint_left.2 fun x hx hxF => hN (hψs ▸ hx) hxF, ?_⟩
  rw [← frontier_compl_snd h, hB.mem_frontier_iff (ψ.map_target (hB.mem_target 0)),
    ψ.right_inv (hB.mem_target 0)]
  show flat 1 (-1) 0 = 0
  simp [flat]

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The surface without one of its points is connected. -/
theorem isPreconnected_range_sdiff_singleton [T2Space S] [ConnectedSpace S]
    (hemb : Topology.IsEmbedding ι) (p : S) : IsPreconnected (range ι \ {ι p}) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (chartAt ℂ p).open_target _
    (mem_chart_target ℂ p)
  set c := chartAt ℂ p
  have hcl : IsPreconnected (c.symm '' (ball (c p) r \ {c p})) :=
    (Surface.FlatCover.isPreconnected_ball_sdiff_singleton _ _).image _
      (c.continuousOn_symm.mono fun z hz =>
      hsub hz.1)
  have himg : c.symm '' (ball (c p) r \ {c p}) = c.symm '' ball (c p) r \ {p} := by
    ext q
    constructor
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun e => hne (by
        rw [mem_singleton_iff, ← c.right_inv (hsub hz)]; exact congrArg c e)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      exact ⟨z, ⟨hz, fun e => hne (by
        rw [mem_singleton_iff, show z = c p from e, c.left_inv (mem_chart_source ℂ p)])⟩, rfl⟩
  have := Surface.isPreconnected_diff_singleton_of_isOpen (q := p) isPreconnected_univ
    (c.isOpen_image_symm_of_subset_target isOpen_ball hsub)
    ⟨c p, mem_ball_self hr, c.left_inv (mem_chart_source ℂ p)⟩ (subset_univ _) (himg ▸ hcl)
  have h' := this.image ι hemb.continuous.continuousOn
  rwa [image_sdiff hemb.injective, image_univ, image_singleton] at h'

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Two sets, the first closed, with injective continuous real functions on them do not cover the
surface. -/
theorem exists_notMem_union_of_injOn [Nonempty S] (hemb : Topology.IsEmbedding ι) {A B : Set M}
    (hA : IsClosed A) {a b : M → ℝ} (ha : ContinuousOn a A) (hai : InjOn a A)
    (hb : ContinuousOn b B) (hbi : InjOn b B) : ∃ p : S, ι p ∉ A ∪ B := by
  -- a closed set with such a function contains no open set of the surface
  have key : ∀ (A : Set M) (a : M → ℝ), ContinuousOn a A → InjOn a A → ∀ O : Set S, IsOpen O →
      O.Nonempty → ¬ ι '' O ⊆ A := by
    rintro A a ha hai O hO ⟨q, hq⟩ hsub
    set c := chartAt ℂ q
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hO) (c q)
      ⟨mem_chart_target ℂ q, by simpa [c, c.left_inv (mem_chart_source ℂ q)] using hq⟩
    set γ : ℝ → ℂ := fun θ => c q + (r / 2 : ℝ) * Complex.exp (θ * Complex.I)
    have hγ : ∀ θ, γ θ ∈ ball (c q) r := fun θ => by
      rw [mem_ball, dist_eq_norm]
      simp [γ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
      linarith
    set h : ℝ → ℝ := fun θ => a (ι (c.symm (γ θ)))
    have hmem : ∀ θ, ι (c.symm (γ θ)) ∈ A := fun θ =>
      hsub (mem_image_of_mem ι (hball (hγ θ)).2)
    have hh : Continuous h := ha.comp_continuous
      (hemb.continuous.comp (c.continuousOn_symm.comp_continuous (by fun_prop)
        fun θ => (hball (hγ θ)).1)) hmem
    -- the difference of opposite values changes sign
    set d : ℝ → ℝ := fun θ => h θ - h (θ + Real.pi)
    have hper : h (Real.pi + Real.pi) = h 0 := by
      simp only [h, γ]
      congr 4
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      simp
    obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ uIcc 0 Real.pi, d θ = 0 := by
      refine intermediate_value_uIcc (f := d) (by fun_prop) ?_
      have : d Real.pi = -d 0 := by simp [d, hper]
      rw [mem_uIcc, this]
      rcases le_total (d 0) 0 with h0 | h0
      · exact Or.inl ⟨h0, by linarith⟩
      · exact Or.inr ⟨by linarith, h0⟩
    have heq : γ θ = γ (θ + Real.pi) := by
      have := hai (hmem θ) (hmem _) (sub_eq_zero.1 hθ)
      exact c.symm.injOn (hball (hγ θ)).1 (hball (hγ _)).1 (hemb.injective this)
    simp only [γ, add_right_inj] at heq
    push_cast at heq
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg,
      eq_neg_iff_add_eq_zero,
      ← two_mul] at heq
    simp [hr.ne'] at heq
  by_contra! hall
  by_cases hne : (ι ⁻¹' Aᶜ).Nonempty
  · exact key B b hb hbi _ (hA.isOpen_compl.preimage hemb.continuous) hne
      (image_subset_iff.2 fun p hp => (hall p).resolve_left hp)
  · refine key A a ha hai univ isOpen_univ univ_nonempty (image_subset_iff.2 fun p _ => ?_)
    by_contra hp
    exact hne ⟨p, hp⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
