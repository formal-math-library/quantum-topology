/-
A handle step over a manifold with transitive spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Pullback
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Separated
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# A handle step over a manifold with transitive spheres

Let a handle step lead from `W'`, over which every diffeomorphism of the boundary extends and in
whose boundary the non-separating spheres are carried to one another preserving the orientation,
and suppose that some diffeomorphism which extends takes the sphere of the step off itself so that
the two do not separate.  Then every non-separating sphere is an image of that sphere under what
extends.

## Main results

* `HandleCalculus.HandleStep.mem_orbit_of_transitive`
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
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] [CompactSpace W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  [CompactSpace M'] [PreconnectedSpace M']
  {j : M → W} {j' : M' → W'}

namespace HandleStep

variable (D : HandleStep j j')

omit [CompactSpace W] [CompactSpace M] [PreconnectedSpace M] [PreconnectedSpace M'] in
/-- Two non-separating spheres of the domain have images in the orbit together. -/
private theorem image_mem_orbit_of_pullbacks (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM' : Canon.ManifoldOrientation (𝓡 3) M') (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ)
    (htrans : IsSphereTransitive oM') {cY cZ : S2 × ℝ → M'} (hY : IsSphereChart cY)
    (hZ : IsSphereChart cZ) (hYU : range cY ⊆ stepDomain D.e) (hZU : range cZ ⊆ stepDomain D.e)
    (hYc : IsPreconnected (core cY)ᶜ) (hZc : IsPreconnected (core cZ)ᶜ)
    (hY𝒪 : D.a '' core cY ∈ D.orbit) : D.a '' core cZ ∈ D.orbit := by
  have : T2Space M' := hj'.t2Space
  have : Fact (finrank ℝ E3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨f, hfo, hfY⟩ := htrans cY cZ hY hZ hYc hZc
  have hsub : ∀ {c : S2 × ℝ → M'}, range c ⊆ stepDomain D.e → core c ⊆ stepDomain D.e := by
    rintro c hc _ ⟨v, rfl⟩
    exact hc (mem_range_self _)
  obtain ⟨R, hR, hRd⟩ := D.exists_radius_balls
    (hY.isCompact_core.union hZ.isCompact_core).isClosed (union_subset (hsub hYU) (hsub hZU))
  obtain ⟨p⟩ : Nonempty (Orientation ℝ E3 (Fin (finrank ℝ E3))) :=
    ⟨(finBasis ℝ E3).orientation⟩
  choose e' R₀ he hei her hecov hfe hfei ho using D.exists_ball_pair oM' p hR f hfo
  have heZ : ∀ i, range (e' i) ⊆ (core cZ)ᶜ := fun i x hx hxZ =>
    disjoint_left.1 (hRd i) (her i hx) (.inr hxZ)
  have hfeZ : ∀ i, range (f ∘ e' i) ⊆ (core cZ)ᶜ := by
    rintro i _ ⟨u, rfl⟩ hxZ
    rw [← hfY] at hxZ
    obtain ⟨x, hx, hxe⟩ := hxZ
    exact disjoint_left.1 (hRd i) (her i (mem_range_self u)) (.inl (f.injective hxe ▸ hx))
  have hdis : Disjoint (range (e' 0)) (range (e' 1)) :=
    D.disjoint_ball.mono ((her 0).trans (image_subset_range _ _))
      ((her 1).trans (image_subset_range _ _))
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_two_balls hZ.isCompact_core.isClosed.isOpen_compl
    hZc (e := fun i => f ∘ e' i) (e' := e') hfe hfei hfeZ
    (by rw [range_comp, range_comp]; exact disjoint_image_of_injective f.injective hdis)
    he hei heZ hdis ho (max (R₀ 0) (R₀ 1))
  obtain ⟨G, rfl⟩ := hg.exists_diffeomorph
  have hfix : ∀ i, ∀ y ∈ D.e i '' closedBall 0 ((R + 1 / 2) / 2), G (f y) = y := fun i y hy => by
    obtain ⟨u, hu, rfl⟩ := hecov i hy
    refine hge i u (closedBall_subset_closedBall ?_ hu)
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
  obtain ⟨K, hK, hKU, hfK⟩ := D.exists_support (R := (R + 1 / 2) / 2) (by linarith)
    (f := G ∘ f) hfix
  obtain ⟨φ, hφ, hφa, -⟩ :=
    D.exists_extends_of_support hj hj' hK hKU (f := f.trans G) hfK (hext _)
  have himg : D.a '' core cZ = φ '' (D.a '' core cY) := by
    rw [← hfY, image_image, image_image]
    refine image_congr fun y hy => ?_
    rw [hφa y (hsub hYU hy)]
    show D.a (f y) = D.a (G (f y))
    rw [hg.apply_of_notMem fun h => h (hfY ▸ mem_image_of_mem f hy)]
  rw [himg]
  exact D.image_mem_orbit hφ hY𝒪

omit [PreconnectedSpace M] in
/-- A sphere off the sphere of the step which does not separate its complement is in the orbit. -/
private theorem mem_orbit_of_joint [Nonempty M'] (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM' : Canon.ManifoldOrientation (𝓡 3) M') (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ)
    (htrans : IsSphereTransitive oM') {Q : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hQ : Extends j Q)
    (hQd : Disjoint (Q '' core D.c) (core D.c))
    (hQc : IsPreconnected (core D.c ∪ Q '' core D.c)ᶜ) {cZ : S2 × ℝ → M} (hZ : IsSphereChart cZ)
    (hZd : Disjoint (core cZ) (core D.c)) (hZc : IsPreconnected (core D.c ∪ core cZ)ᶜ) :
    core cZ ∈ D.orbit := by
  have : T2Space M' := hj'.t2Space
  obtain ⟨h, cY', hh, hY', hYU, hYimg, hYns⟩ := D.exists_nonseparating_pullback hj
    (D.isSphereChart.comp_diffeomorph Q) (by rwa [core_comp]) (by rwa [core_comp])
  obtain ⟨h', cZ', hh', hZ', hZU, hZimg, hZns⟩ := D.exists_nonseparating_pullback hj hZ hZd hZc
  have hY𝒪 : D.a '' core cY' ∈ D.orbit := by
    rw [hYimg, core_comp]
    exact D.image_mem_orbit hh (D.image_mem_orbit hQ D.core_mem_orbit)
  refine D.mem_orbit_of_image_mem hh' ?_
  rw [← hZimg]
  exact image_mem_orbit_of_pullbacks D hj hj' oM' hext htrans hY' hZ' hYU hZU hYns hZns hY𝒪

/-- **The spheres of a handle step over a manifold with transitive spheres.** -/
theorem mem_orbit_of_transitive [Nonempty M'] (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM : Canon.ManifoldOrientation (𝓡 3) M) (oM' : Canon.ManifoldOrientation (𝓡 3) M')
    (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ) (htrans : IsSphereTransitive oM')
    {Q : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hQ : Extends j Q) (hQd : Disjoint (Q '' core D.c) (core D.c))
    (hQc : IsPreconnected (core D.c ∪ Q '' core D.c)ᶜ) {cX : S2 × ℝ → M} (hX : IsSphereChart cX)
    (hXc : IsPreconnected (core cX)ᶜ) : core cX ∈ D.orbit := by
  refine D.mem_orbit hj oM ?_ hX hXc
  clear hX hXc cX
  intro cX₀ hX₀ hd hX₀c
  have joint := fun {c : S2 × ℝ → M} (hc : IsSphereChart c) =>
    mem_orbit_of_joint D hj hj' oM' hext htrans hQ hQd hQc (cZ := c) hc
  -- work in the complement of the sphere
  let N : TopologicalSpace.Opens M :=
    ⟨(core D.c)ᶜ, D.isSphereChart.isCompact_core.isClosed.isOpen_compl⟩
  obtain ⟨cX, hX, hcoreX, hrX, -⟩ := hX₀.exists_squeeze_into N.isOpen
    fun x hx => disjoint_left.1 hd hx
  rw [← hcoreX] at hX₀c ⊢
  have hrXN : range cX ⊆ (core D.c)ᶜ := hrX.trans inter_subset_left
  clear hcoreX hrX hd hX₀ cX₀
  have : PreconnectedSpace N := Subtype.preconnectedSpace D.isPreconnected_compl
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  have : SecondCountableTopology N := inferInstanceAs (SecondCountableTopology (N : Set M))
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  have : SigmaCompactSpace N := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : N → M) := N.isLocalDiffeomorph_val
  have hb : ∀ x : N, Bijective (Canon.differential (𝓡 3) (𝓡 3) (Subtype.val : N → M) x) :=
    fun x => Canon.bijective_differential (hval x) (by simp)
  have hup : ∀ {c : S2 × ℝ → N}, IsSphereChart c →
      IsSphereChart (Subtype.val ∘ c) ∧ core (Subtype.val ∘ c) = Subtype.val '' core c ∧
        Disjoint (core (Subtype.val ∘ c)) (core D.c) ∧
        (IsPreconnected (core c)ᶜ → IsPreconnected (core D.c ∪ core (Subtype.val ∘ c))ᶜ) := by
    intro c hc
    have hcore : core (Subtype.val ∘ c) = Subtype.val '' core c := by
      rw [core, core, ← range_comp]
      rfl
    refine ⟨hc.comp Subtype.val_injective.injOn (subset_univ _) fun x _ => hval x, hcore,
      disjoint_left.2 ?_, fun h => ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (c (v, 0)).2
    · have heq : (core D.c ∪ core (Subtype.val ∘ c))ᶜ = Subtype.val '' (core c)ᶜ := by
        rw [hcore]
        ext x
        constructor
        · intro hx
          exact ⟨⟨x, fun h => hx (.inl h)⟩, fun h => hx (.inr ⟨_, h, rfl⟩), rfl⟩
        · rintro ⟨y, hy, rfl⟩ (hS | ⟨z, hz, hzy⟩)
          · exact y.2 hS
          · exact hy (Subtype.ext hzy ▸ hz)
      rw [heq]
      exact h.image _ continuous_subtype_val.continuousOn
  let cXN : S2 × ℝ → N := fun q => ⟨cX q, hrXN (mem_range_self q)⟩
  have hXN : IsSphereChart cXN :=
    ⟨fun q => (hval _).of_comp (hX.isOpenEmbedding.continuous.subtype_mk _).continuousAt
      (hX.isLocalDiffeomorph q),
      fun q q' h => hX.injective (congrArg Subtype.val h)⟩
  obtain ⟨cY, hY, hcoreY, hrY, -⟩ := (D.isSphereChart.comp_diffeomorph Q).exists_squeeze_into
    N.isOpen fun x hx => disjoint_left.1 hQd ((core_comp Q D.c) ▸ hx)
  let cYN : S2 × ℝ → N := fun q => ⟨cY q, (hrY (mem_range_self q)).1⟩
  have hYN : IsSphereChart cYN :=
    ⟨fun q => (hval _).of_comp (hY.isOpenEmbedding.continuous.subtype_mk _).continuousAt
      (hY.isLocalDiffeomorph q),
      fun q q' h => hY.injective (congrArg Subtype.val h)⟩
  have hYNc : IsPreconnected (core cYN)ᶜ := by
    rw [← N.isOpenEmbedding'.isInducing.isPreconnected_image]
    suffices h : Subtype.val '' (core cYN)ᶜ = (core D.c ∪ Q '' core D.c)ᶜ by
      rw [h]
      exact hQc
    rw [← core_comp, ← hcoreY]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ (hS | ⟨v, hv⟩)
      · exact y.2 hS
      · exact hy ⟨v, Subtype.ext hv⟩
    · intro hx
      exact ⟨⟨x, fun h => hx (.inl h)⟩, fun ⟨v, hv⟩ => hx (.inr ⟨v, congrArg Subtype.val hv⟩),
        rfl⟩
  obtain ⟨t, cZN, -, hZN, hZNc, hmiss⟩ := exists_replacement
    (oM.comap (Subtype.val : N → M) (hval.contMDiff.of_le (by simp)) hb)
    (𝒪 := {Z : Set N | IsPreconnected Zᶜ}) (fun _ _ _ _ _ _ h => h) (fun _ _ h => h) hYN hYNc hXN
  obtain ⟨hZ, hZcore, hZd, hZjoint⟩ := hup hZN
  have hZ𝒪 : core (Subtype.val ∘ cZN) ∈ D.orbit := joint hZ hZd (hZjoint hZNc)
  -- the parallel level
  obtain ⟨cN, hcN, h0, -, hsgn⟩ := hXN.exists_squeeze t one_pos
  obtain ⟨hc, hccore, hcd, hcjoint⟩ := hup hcN
  obtain ⟨h, hh, hhe⟩ := hX.exists_isIsotopicToIdIn_level t
  obtain ⟨Φ, rfl⟩ := hh.exists_diffeomorph
  have himg : core (Subtype.val ∘ cN) = Φ '' core cX := by
    rw [core, core, ← range_comp]
    exact congrArg range (funext fun v => by simp [h0 v, hhe v, cXN])
  refine D.mem_orbit_of_image_mem (hj.extends_of_isotopic hh) ?_
  rw [← himg]
  by_cases hsep : IsPreconnected (core cN)ᶜ
  · exact joint hc hcd (hcjoint hsep)
  obtain ⟨P, Q', hP, hQ', hPQ, hPQu, hPc, hQc', hp, hq⟩ := hcN.exists_sides hsep
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  have hZoff : core cZN ⊆ P ∪ Q' := hPQu.symm ▸ fun y hy hy' => by
    obtain ⟨v, hv⟩ := hy'
    refine hmiss v ?_
    rw [← h0 v]
    rw [show cN (v, 0) = y from hv]
    exact hy
  obtain ⟨g, hg, hgS⟩ := hZ𝒪
  suffices hpair : IsPreconnected (core (Subtype.val ∘ cZN) ∪ core (Subtype.val ∘ cN))ᶜ by
    refine D.mem_orbit_of_image_mem hg.symm ?_
    rw [← core_comp]
    refine joint (hc.comp_diffeomorph g.symm) ?_ ?_
    · rw [core_comp, ← symm_image_image_diffeomorph g (core D.c), hgS, hZcore, hccore]
      refine disjoint_image_of_injective g.symm.injective
        (disjoint_image_of_injective Subtype.val_injective (disjoint_left.2 fun y hy hy' => ?_))
      exact (hPQu.subset (hZoff hy')) hy
    · rw [core_comp, ← symm_image_image_diffeomorph g (core D.c), hgS, ← image_union]
      exact isPreconnected_compl_image g.symm hpair
  have hoffX : core cN ⊆ (P ∪ Q')ᶜ := by rw [hPQu, compl_compl]
  have hZP : Disjoint (core (Subtype.val ∘ cZN)) (core (Subtype.val ∘ cN)) := by
    rw [hZcore, hccore]
    exact disjoint_image_of_injective Subtype.val_injective
      (disjoint_left.2 fun y hy hy' => hoffX hy' (hZoff hy))
  have hXS : Disjoint (range (Subtype.val ∘ cN)) (core D.c) := disjoint_left.2 fun x ⟨q, hq⟩ =>
    hq ▸ (cN q).2
  have hXns : IsPreconnected (core (Subtype.val ∘ cN))ᶜ :=
    himg ▸ isPreconnected_compl_image Φ hX₀c
  have hsides : ∀ A B : Set N, A ∪ B = (core cN)ᶜ →
      Subtype.val '' A ∪ Subtype.val '' B = (core D.c ∪ core (Subtype.val ∘ cN))ᶜ := by
    intro A B hAB
    rw [← image_union, hAB, hccore]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ (hS | ⟨z, hz, hzy⟩)
      · exact y.2 hS
      · exact hy (Subtype.ext hzy ▸ hz)
    · intro hx
      exact ⟨⟨x, fun h => hx (.inl h)⟩, fun h => hx (.inr ⟨_, h, rfl⟩), rfl⟩
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hopen := N.isOpen.isOpenMap_subtype_val
  have hdisj : ∀ {A B : Set N}, Disjoint A B → Disjoint (Subtype.val '' A) (Subtype.val '' B) :=
    fun h => disjoint_image_of_injective Subtype.val_injective h
  have hZc : IsPreconnected (core cZN) :=
    isPreconnected_range (hZN.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))
  rcases hZc.subset_or_subset hP hQ' hPQ hZoff with hZside | hZside
  · exact isPreconnected_compl_union D.isSphereChart hc hZ hXS hZd hZP hXns (hopen _ hP)
      (hopen _ hQ') (hdisj hPQ) (hsides P Q' hPQu)
        (hQc'.image _ continuous_subtype_val.continuousOn)
      ⟨_, mem_image_of_mem _ (hp v 1 one_pos)⟩ ⟨_, mem_image_of_mem _ (hq v (-1) (by norm_num))⟩
      (fun w s hs => mem_image_of_mem _ (hp w s hs)) (fun w s hs => mem_image_of_mem _ (hq w s hs))
      (hZcore ▸ image_mono hZside) (hZjoint hZNc)
  · let L := lineReparam (-1) 0 (neg_ne_zero.2 one_ne_zero)
    have hcoreL : core ((Subtype.val ∘ cN) ∘ L) = core (Subtype.val ∘ cN) :=
      congrArg range (funext fun w => by simp [L])
    rw [← hcoreL]
    exact isPreconnected_compl_union D.isSphereChart (hc.comp_reparam L) hZ
      (hXS.mono_left (range_comp_subset_range L (Subtype.val ∘ cN))) hZd (hcoreL ▸ hZP)
      (hcoreL ▸ hXns) (hopen _ hQ') (hopen _ hP) (hdisj hPQ.symm)
      (hcoreL ▸ hsides Q' P (union_comm P Q' ▸ hPQu))
      (hPc.image _ continuous_subtype_val.continuousOn)
      ⟨_, mem_image_of_mem _ (hq v (-1) (by norm_num))⟩ ⟨_, mem_image_of_mem _ (hp v 1 one_pos)⟩
      (fun w s hs => mem_image_of_mem _ (by simpa [L] using hq w (-s) (by linarith)))
      (fun w s hs => mem_image_of_mem _ (by simpa [L] using hp w (-s) (by linarith)))
      (hZcore ▸ image_mono hZside) (hZjoint hZNc)

end HandleStep

end HandleCalculus
