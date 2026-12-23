/-
Plain paths over moving surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedPlainPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver

/-!
# Plain paths over moving surfaces

Let paths be continuous along a curve of marked surfaces that carry the disc of a neck to discs, and
be standard on the tuples with a point in the disc.  The plain paths of the necks at these discs, of
moving sizes, are continuous along the curve of the surfaces with a torus.

## Main results

* `FurtherProofs.FloerNaturality.isContinuousCurve_movingPlainPath`: the continuity.
* `FurtherProofs.FloerNaturality.isContinuousCurve_stretchedPlainPath`: the surfaces are read on
  one surface by stretching the disc.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace HeegaardFloer.ModuliTransport FloerAnalysis.PairBlend
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {N : NeckPlace D}
  {Z : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (Z t).Carrier D.d)}
  {N' : ∀ t, NeckPlace (markedDiagram D (Z t))} {l : ℝ → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {c' : ∀ t, BoundaryCoordinates (Z t).Carrier 1}
  {σ : ∀ t, ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface (c' t)}
  {U : Set AngleTorus} {χ : AngleTorus → ℝ}
  {V : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **Plain paths over moving surfaces** are continuous. -/
theorem isContinuousCurve_movingPlainPath (hA : N.IsQuiet A)
    (hJ : IsContinuousCurve A.nearDiagonal Z J) (hJA : ∀ t, (markedData (Z t) A).IsPath (J t))
    (hN : ∀ t, IsMatched N.coord (N' t).coord (Z t).map) (hc : (c.coord 0).target = ball 0 4)
    (hc' : ∀ t, IsShrunkCoordinate (c' t) (N' t).coord (l t)) (hl : ∀ t, 16 * l t ≤ 1)
    {O : Set D.Surface} (hO : IsOpen O) (hON : (N.coord.coord 0).sourceᶜ ⊆ O)
    (hσ : ∀ t, IsSewn c (c' t) O (Z t).map (σ t)) (hσs : IsSurfaceFamily univ σ)
    (hσo : ∀ t, IsOrientationPreservingOn (σ t) univ) (hχ : IsCrossingCutoff U χ) (hV : IsOpen V)
    (hdiag : repeatedTuples (ModelSurface c) (D.d + 1) ⊆ V)
    (hVI : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ∀ v : Fin (D.d + 1) → ℂ,
      (N' t).plainPath χ (J t) (.refl (ModelSurface (c' t))) s
        (SymmetricProductSpace.map (σ t) y) v = Complex.I • v) :
    IsContinuousCurve V (fun t => ⟨ModelSurface (c' t), σ t, hσo t⟩)
      fun t => (N' t).plainPath χ (J t) (.refl (ModelSurface (c' t))) where
  isSurfaceFamily := hσs
  tendsto τ W' Φ g g' hτ hτid hWV' hF := by
    obtain ⟨W, M, K, hW, hWV, hM, hK, hMK⟩ := hJ.exists_carriesPaths hJA
    -- the times with the same surface
    have hcong : ∀ M K t t', t = t' →
        CarriesPaths W M K (J t) ((Z 0).map.symm.trans (Z t).map) →
          CarriesPaths W M K (J t') ((Z 0).map.symm.trans (Z t').map) := by
      rintro M K t _ rfl h
      exact h
    set B := {a : ℝ | CarriesPaths W (M a) (K a) (J (τ a)) ((Z 0).map.symm.trans (Z (τ a)).map)}
    have hB : B ∈ 𝓝 (0 : ℝ) := by
      filter_upwards [hτid, hMK] with a ha h
      exact hcong _ _ _ _ ha.symm h
    have hidx : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
        [NormedSpace ℝ F] {f : ℝ → E → F} {f₀ : E → F} {s : Set E}, IsSmoothLimit (𝓝 0) s f f₀ →
          IsSmoothLimit (comap ((↑) : B → ℝ) (𝓝 0)) s (fun a => f a) f₀ := fun h =>
      ⟨fun a => h.contDiffOn a, h.contDiffOn_limit, fun x hx j =>
        (h.tendsto_deriv x hx j).comp (tendsto_comap.prodMap tendsto_id)⟩
    -- the surfaces are compared with the one at the time `0`
    have hz := fun t => (hN 0).symm.trans (hN t)
    have hσ' := fun t => (hσ 0).symm_trans (hσ t) hc (hc' 0).target
    have hO' : IsOpen ((Z 0).map.symm ⁻¹' O) := hO.preimage (Z 0).map.symm.continuous
    have hON' : ((N' 0).coord.coord 0).sourceᶜ ⊆ (Z 0).map.symm ⁻¹' O := fun a ha =>
      hON fun h => ha (by simpa only [(Z 0).map.apply_symm_apply] using (hN 0).mem_source _ h)
    have hquiet : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace (Z t).Carrier D.d,
        (∃ a ∈ points x, a ∈ ((N' t).coord.coord 0).source) → ∀ v : Fin D.d → ℂ,
          J t s x v = Complex.I • v := fun t s hs x hx =>
      (hJA t).2.1 s hs x (hA.marked (hN t) x hx)
    have hnear : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (markedData (Z 0) A).nearDiagonal,
        ∀ v : Fin D.d → ℂ, J t s (SymmetricProductSpace.map ((Z 0).map.symm.trans (Z t).map) x) v =
          Complex.I • v := fun t s hs x hx => (hJA t).2.1 s hs _ (by
      rw [nearDiagonal_markedData, ← image_image_marking A.nearDiagonal (Z 0) (Z t),
        ← nearDiagonal_markedData (Z 0) A]
      exact mem_image_of_mem _ hx)
    have hmap : ∀ a, ∀ y ∈ W'ᶜ,
        Φ a y = SymmetricProductSpace.map ((σ 0).symm.trans (σ (τ a))) y := fun a y hy => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact (hF.apply_of_notMem a (mem_univ a) p hy).trans (SymmetricProductSpace.map_mk _ p).symm
    let Q : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface (c' t)) (D.d + 1)) := fun t =>
      (N' t).plainPath χ (J t) (.refl (ModelSurface (c' t)))
    -- the split tuples
    set f := neckOuter (N' 0).coord (.refl (ModelSurface (c' 0))) (1 / 2)
    have hI := isOpen_neckInner (c₀ := (N' 0).coord) (.refl (ModelSurface (c' 0))) (1 / 2)
    have hd := disjoint_neckOuter_neckInner (c₀ := (N' 0).coord) (.refl (ModelSurface (c' 0)))
      (le_refl (1 / 2 : ℝ))
    have hS := coe_splitChart_neckOuter (c₀ := (N' 0).coord) (d := D.d)
      (.refl (ModelSurface (c' 0))) (le_refl (1 / 2 : ℝ))
    have hcore : torusCore (c' 0) ⊆ (newMap (c' 0)).target := by
      rintro _ ⟨e, he, rfl⟩
      refine (newMap (c' 0)).map_source ?_
      rw [newMap_source (c' 0) (hc' 0).target]
      exact fun h => he (image_mono (closedBall_subset_ball (by norm_num)) h)
    have hK₁ : torusCore (c' 0) ⊆ neckInner (N' 0).coord (.refl (ModelSurface (c' 0))) (1 / 2) :=
      fun e he => ⟨e, Or.inl (hcore he), rfl⟩
    have hK₀ : ((N' 0).coord.coord 0).sourceᶜ ⊆ f.source := fun a ha =>
      (mem_neckOuter_source (hc' 0) (by linarith [hl 0]) (by norm_num) _).2 fun h => ha h.1
    have hsrc : ∀ x : SymmetricProductSpace (Z 0).Carrier D.d,
        (∀ a ∈ points x, a ∉ ((N' 0).coord.coord 0).source) → ∀ e ∈ torusCore (c' 0),
          (x, e) ∈ (splitChart f hI hd).source := fun x hx e he =>
      (mem_splitChart_source _ _ _).2 ⟨fun a ha => hK₀ (hx a ha), hK₁ he⟩
    set V₀ := SymFamily.symmetricHomeomorph (σ 0) '' V
    set V₁ := splitNearDiagonal f hI hd ((N' 0).coord.coord 0).sourceᶜ (torusCore (c' 0))
      (markedData (Z 0) A).nearDiagonal
    have hval : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V₀ ∪ V₁ ∩ W'ᶜ,
        pullbackPath (Φ a) (Q (τ a)) s y = referencePath Φ a s y := by
      intro a s hs y hy
      have hcong : ∀ y y' : SymmetricProductSpace (ModelSurface (c' (τ a))) (D.d + 1), y = y' →
          ∀ v : Fin (D.d + 1) → ℂ,
            (show Fin (D.d + 1) → ℂ from Q (τ a) s y v) = Q (τ a) s y' v := by
        rintro y _ rfl v
        rfl
      refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) y
        ((intertwines_pullbackPath (Φ a) _ s y v).trans (Eq.trans ?_
          (intertwines_pullbackPath (Φ a) _ s y v).symm))
      rcases hy with hy | ⟨hy, hyW⟩
      · obtain ⟨y₁, hy₁, h⟩ := (image_image_marking V ⟨ModelSurface (c' 0), σ 0, hσo 0⟩
          ⟨ModelSurface (c' (τ a)), σ (τ a), hσo (τ a)⟩).le
            ((hF.isInducedOff hWV' (mem_univ a)).image_eq.le (mem_image_of_mem _ hy))
        exact (hcong _ _ h.symm _).trans (hVI (τ a) s hs y₁ hy₁ _)
      · refine (hcong _ _ (hmap a y hyW) _).trans (plainPath_map_apply (hc' 0) (hc' (τ a)) (hl _)
          (hz _) (hσ' _) hON' (fun e he => (hχ.mem_of_ne_zero e he).2) (hquiet _ s hs)
          (fun x hx e he hxy => hnear _ s hs x ?_) _)
        have hxy' : splitChart f hI hd (x, e) = y := (congrFun hS (x, e)).trans hxy
        rcases hy with h | ⟨p, ⟨⟨hp, -⟩, hps⟩, hpy⟩
        · exact (h ⟨(x, e), ⟨hx, he⟩, hxy'⟩).elim
        · obtain rfl : p = (x, e) :=
            (splitChart f hI hd).injOn hps (hsrc x hx e he) (hpy.trans hxy'.symm)
          exact hp
    have h0 : pullbackPath (Φ 0) (Q (τ 0)) = Q 0 :=
      pullbackPath_of_eq_zero (c := fun t => ⟨ModelSurface (c' t), σ t, hσo t⟩) (J := Q)
        hτid.self_of_nhds (Φ 0) hF.apply_base
    suffices h : Tendsto (β := EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface (c' 0)) (D.d + 1)))
        (fun a : B => pullbackPath (Φ a) (Q (τ a))) (comap (↑) (𝓝 (0 : ℝ)))
          (𝓝 (pullbackPath (Φ 0) (Q (τ 0)))) from
      ((tendsto_comap'_iff (by rwa [Subtype.range_coe])).1 h).trans (congrArg 𝓝 h0).le
    set T := {x : SymmetricProductSpace (Z 0).Carrier D.d |
      ∀ a ∈ points x, a ∈ (Z 0).map.symm ⁻¹' O} ∩ (Wᶜ ∩ (repeatedTuples (Z 0).Carrier D.d)ᶜ)
    set u := splitChart f hI hd '' (T ×ˢ (newMap (c' 0)).target ∩ (splitChart f hI hd).source) ∩
      (W'ᶜ ∩ (repeatedTuples (ModelSurface (c' 0)) (D.d + 1))ᶜ)
    have hu : IsOpen u := ((splitChart f hI hd).isOpen_image_of_subset_source
      ((((isOpen_setOf_forall_mem hO').inter (hW.isOpen_compl.inter
        (isOpen_compl_repeatedTuples _ _))).prod (newMap (c' 0)).open_target).inter
          (splitChart f hI hd).open_source) inter_subset_right).inter
            (hF.isClosed_support.isOpen_compl.inter (isOpen_compl_repeatedTuples _ _))
    have hR : ∀ a : B, IsScaledProduct f hI hd (torusFunction (c' 0) χ) u (M a) (K a)
        (pullbackPath (Φ a) (Q (τ a))) := fun a => by
      refine isScaledProduct_pullbackPath (hc' 0) (hl 0) (hc' (τ a)) (hl _) (hz _) hO' (hσ' _)
        (hJA _) hχ.mem_Icc (fun s hs x hx => hquiet _ s hs x (hx.imp fun b hb => ⟨hb.1, hb.2.1⟩))
        a.2 (fun y hy => ⟨hy.2.2, eventually_of_mem
          (hF.isClosed_support.isOpen_compl.mem_nhds hy.2.1) (hmap a)⟩) fun p hp hpu => ?_
      obtain ⟨⟨p', ⟨⟨h1, h2⟩, hs'⟩, hp'⟩, -⟩ := hpu
      obtain rfl : p' = p := (splitChart f hI hd).injOn hs' hp (hp'.trans (congrFun hS p).symm)
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    obtain ⟨hf₁, hf₂⟩ := (isNeckMarking_refl (D := markedDiagram D (Z 0))
      (c' 0)).contMDiffOn_neckOuter (N' 0).coord (1 / 2)
    refine tendsto_of_isScaledProduct hf₁ hf₂ (fun x₁ => hidx (hM x₁)) (fun x₁ => hidx (hK x₁))
      (contMDiff_torusFunction (hc' 0).target hχ.contMDiff fun e he => ?_).1 hu hR
      (hR ⟨0, mem_of_mem_nhds hB⟩) (P := fun a => referencePath Φ a) (P₀ := referencePath Φ 0)
      (isSmoothLimit_path
        (fun a => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ a).2)
        (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ 0).2)
        (tendsto_referencePath hF tendsto_comap))
      (((SymFamily.symmetricHomeomorph (σ 0)).isOpenMap V hV).union
        ((isOpen_splitNearDiagonal f hI hd
          ((N' 0).coord.coord 0).open_source.isClosed_compl.isCompact hK₀
            (isCompact_torusCore (c' 0) (hc' 0).target) hK₁
            (markedData (Z 0) A).isOpen_nearDiagonal).inter hF.isClosed_support.isOpen_compl))
      (fun a => hval a) (hval 0) fun y hy => ?_
    · by_contra h0
      obtain ⟨w, hw, rfl⟩ := he
      exact (hχ.mem_of_ne_zero _ h0).2 ((torusCoordinates.coord 0).map_target
        (torusCoordinates_target ▸ ball_subset_ball (by norm_num) hw))
    · have hyW : y ∈ W'ᶜ := fun h => hy (Or.inl (hWV' h))
      have hy₁ : y ∉ V₁ := fun h => hy (Or.inr ⟨h, hyW⟩)
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := not_not.1 fun h => hy₁ (Or.inl h)
      have hxe := hsrc x hx e he
      have hxV : x ∉ (markedData (Z 0) A).nearDiagonal := fun h =>
        hy₁ (Or.inr ⟨(x, e), ⟨⟨h, mem_univ _⟩, hxe⟩, rfl⟩)
      exact ⟨⟨⟨(x, e), ⟨⟨⟨fun a ha => hON' (hx a ha), fun h => hxV (hWV h),
        fun h => hxV ((markedData (Z 0) A).diagonal_subset h)⟩, hcore he⟩, hxe⟩, rfl⟩, hyW,
          fun h => hy (Or.inl (image_mk_subset_image_marking
            ⟨ModelSurface (c' 0), σ 0, hσo 0⟩ hdiag h))⟩, (splitChart f hI hd).map_source hxe⟩

/-- The sewn surfaces of moving surfaces, with the discs stretched, are a smooth family. -/
theorem isSurfaceFamily_sewnMarking (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    (hN : ∀ t, IsMatched N.coord (N' t).coord (Z t).map) (hc : IsShrunkCoordinate c N.coord (1 / 2))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, 0 ≤ r t)
    (hc' : ∀ t, IsShrunkCoordinate (c' t) (N' t).coord (Real.exp (-r t) / 2)) :
    IsSurfaceFamily univ fun t => (sewnMarking (stretchedSurface N.coord N.target (Z t) (r t))
      ((hN t).stretched hc (hr0 t) (hc' t))).map := by
  have hs := (exists_stretchFlow N.coord N.target (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec
  have h := fun t => (hN t).stretched hc (hr0 t) (hc' t)
  refine isSurfaceFamily_of_parts (c := c) (e₁ := fun t => oldMap (c' t))
    (e₂ := fun t => newMap (c' t))
    (s := fun t => (discStretch N.coord N.target (r t)).trans (Z t).map)
    (ψ := Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) hc.target
    (fun t => (contMDiffOn_oldMap (c' t)).1.mdifferentiableOn (by simp))
    (fun t => (contMDiffOn_newMap (c' t)).1.mdifferentiableOn (by simp))
    (hZ.precomp (hs.2.1.comp ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
      fun t _ => hs.2.2.2.2.2.2 (r t)) (MarkedSurface.refl AngleTorus).isOrientationPreservingOn
    (fun t => (sewnMarking _ (h t)).isOrientationPreservingOn)
    (fun t x hx => ⟨(h t).mem_oldMap_source hx, sewnDiffeomorph_oldMap (h t) hx⟩) fun t y hy => ?_
  have hy' : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      (c : BoundaryCoordinates X 1), (c.coord 0).target = ball 0 4 → y ∈ (newMap c).source := by
    intro X _ _ _ c hc
    rw [newMap_source c hc, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le]
    linarith
  exact ⟨hy' _ (hc' t).target, sewnDiffeomorph_newMap (h t) (hy' _ hc.target)⟩

/-- **Plain paths over moving surfaces with stretched discs** are continuous. -/
theorem isContinuousCurve_stretchedPlainPath (hA : N.IsQuiet A)
    (hJ : IsContinuousCurve A.nearDiagonal Z J) (hJA : ∀ t, (markedData (Z t) A).IsPath (J t))
    (hN : ∀ t, IsMatched N.coord (N' t).coord (Z t).map) (hc : IsShrunkCoordinate c N.coord (1 / 2))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, 0 ≤ r t) (hr8 : ∀ t, 8 * Real.exp (-r t) ≤ 1)
    (hc' : ∀ t, IsShrunkCoordinate (c' t) (N' t).coord (Real.exp (-r t) / 2))
    (hχ : IsCrossingCutoff U χ) (hV : IsOpen V)
    (hdiag : repeatedTuples (ModelSurface c) (D.d + 1) ⊆ V)
    (hVI : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ∀ v : Fin (D.d + 1) → ℂ,
      (N' t).plainPath χ (J t) (.refl (ModelSurface (c' t))) s
        (SymmetricProductSpace.map (sewnDiffeomorph ((hN t).stretched hc (hr0 t) (hc' t))) y) v =
          Complex.I • v) :
    IsContinuousCurve V (fun t => sewnMarking (stretchedSurface N.coord N.target (Z t) (r t))
        ((hN t).stretched hc (hr0 t) (hc' t)))
      fun t => (N' t).plainPath χ (J t) (.refl (ModelSurface (c' t))) := by
  have h := fun t => (hN t).stretched hc (hr0 t) (hc' t)
  refine isContinuousCurve_movingPlainPath (σ := fun t => sewnDiffeomorph (h t))
    (O := ((N.coord.coord 0).symm '' closedBall 0 3)ᶜ) hA hJ hJA hN hc.target hc'
    (fun t => by linarith [hr8 t]) (isClosed_disc N.target (by norm_num)).isOpen_compl ?_
    (fun t => ⟨fun e he => sewnDiffeomorph_newMap (h t) he, fun a ha => ?_⟩)
    (isSurfaceFamily_sewnMarking hJ.isSurfaceFamily hN hc hr hr0 hc')
    (fun t => isOrientationPreservingOn_sewnDiffeomorph (h t)
      (stretchedSurface N.coord N.target (Z t) (r t)).isOrientationPreservingOn) hχ hV hdiag hVI
  · rintro a ha ⟨w, hw, rfl⟩
    exact ha ((N.coord.coord 0).map_target (N.target ▸ closedBall_subset_ball (by norm_num) hw))
  · have ha' : a ∉ (N.coord.coord 0).source ∨ 3 ≤ ‖N.coord.coord 0 a‖ := by
      by_contra h'
      push Not at h'
      exact ha ⟨_, mem_closedBall_zero_iff.2 h'.2.le, (N.coord.coord 0).left_inv h'.1⟩
    refine (sewnDiffeomorph_oldMap (h t) (hc.mem_oldMap_source fun h' => ?_)).trans
      (congrArg (oldMap (c' t)) (stretchedSurface_map (Z t) (r t) ha'))
    exact ha'.elim (fun h => h h'.1) fun h => by linarith [h'.2]

end FurtherProofs.FloerNaturality

end
