/-
Plain paths along smooth families of marked necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusStructures

/-!
# Plain paths along families

Along a smooth family of marked surfaces of one neck the plain paths are continuous: the derivatives
of the markings carry the plain path of the model, composed with the inverse of its complex
structure and the complex structure of the family, to them.

## Main results

* `FurtherProofs.FloerNaturality.mfderiv_map_glueDeriv`: gluing and the markings.
* `FurtherProofs.FloerNaturality.IsPlainBase.isContinuousCurve_plainPath`: the continuity.
* `FurtherProofs.FloerNaturality.IsPlainBase.isStep_cone`: the step along the cone.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l ρ : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {A : AnalyticData D} {J : D.target.Path D.d}
  {P P' : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {Y : MarkedSurface (ModelSurface c)}

/-- Gluing a point is differentiable. -/
theorem mdifferentiableAt_glueTuple (hc : IsShrunkCoordinate c N.coord l) (hY : IsNeckMarking c P Y)
    (hρ : 4 * l ≤ ρ) (hρ4 : ρ < 4) {p : SymmetricProductSpace D.Surface D.d × Y.Carrier}
    (hp : N.IsSplitTuple Y ρ p) :
    MDifferentiableAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (glueTuple Y) p := by
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord ρ
  have hp' := (N.isSplitTuple_iff hc hρ hρ4).1 hp
  have h := (contMDiffOn_splitChart _ (isOpen_neckInner Y.map.toHomeomorph ρ)
    (disjoint_neckOuter_neckInner Y.map.toHomeomorph le_rfl) hf hf').contMDiffAt
      ((splitChart _ _ _).open_source.mem_nhds hp')
  rw [coe_splitChart_neckOuter Y le_rfl] at h
  exact h.mdifferentiableAt (by simp)

/-- Split tuples and the markings. -/
theorem NeckPlace.isSplitTuple_map_iff {x : SymmetricProductSpace D.Surface D.d}
    {e : ModelSurface c} : N.IsSplitTuple Y ρ (x, Y.map e) ↔
      N.IsSplitTuple (.refl (ModelSurface c)) ρ (x, e) :=
  and_congr_right fun _ => Y.map.injective.mem_set_image.trans
    (injective_id.mem_set_image (a := e)).symm

/-- Gluing and the markings. -/
theorem map_glueTuple_refl (x : SymmetricProductSpace D.Surface D.d) (e : ModelSurface c) :
    SymmetricProductSpace.map Y.map (glueTuple (.refl (ModelSurface c)) (x, e)) =
      glueTuple Y (x, Y.map e) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_glueTuple]
  exact (points_map _ _).trans ((congrArg (Multiset.map Y.map)
    (points_glueTuple (.refl (ModelSurface c)) (x, e))).trans
      ((Multiset.map_cons _ _ _).trans (congrArg _ (Multiset.map_map _ _ _))))

/-- **The derivatives of gluing and the markings.** -/
theorem mfderiv_map_glueDeriv (hc : IsShrunkCoordinate c N.coord l) (hY : IsNeckMarking c P Y)
    (hI : IsNeckMarking c P' (.refl (ModelSurface c))) (hρ : 4 * l ≤ ρ) (hρ4 : ρ < 4)
    {x : SymmetricProductSpace D.Surface D.d} {e : ModelSurface c}
    (hp : N.IsSplitTuple (.refl (ModelSurface c)) ρ (x, e))
    (hr : glueTuple (.refl (ModelSurface c)) (x, e) ∉ repeatedTuples (ModelSurface c) (D.d + 1))
    (ξ : Fin D.d → ℂ) (τ : ℂ) :
    (show Fin (D.d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace.map Y.map) (glueTuple (.refl (ModelSurface c)) (x, e))
        (glueDeriv (.refl (ModelSurface c)) (x, e) (ξ, τ))) =
      glueDeriv Y (x, Y.map e) (ξ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map e τ) := by
  have hYe := Y.map.mdifferentiable (by simp) e
  have hid : MDifferentiableAt 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ)
      (id : SymmetricProductSpace D.Surface D.d → _) x := mdifferentiableAt_id
  have h1 := mfderiv_comp (I := (𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Fin (D.d + 1) → ℂ))
    (I'' := 𝓘(ℝ, Fin (D.d + 1) → ℂ)) (x, e)
    ((isLocalDiffeomorphAt_map Y.map hr).contMDiffAt.mdifferentiableAt (by simp))
    (mdifferentiableAt_glueTuple hc hI hρ hρ4 hp)
  have h2 := mfderiv_comp (I := (𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ))
    (I' := (𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, Fin (D.d + 1) → ℂ)) (x, e)
    (mdifferentiableAt_glueTuple hc hY hρ hρ4 (N.isSplitTuple_map_iff.2 hp)) (hid.prodMap hYe)
  rw [mfderiv_prodMap (p := (x, e)) hid hYe, mfderiv_id] at h2
  exact (DFunLike.congr_fun h1 (ξ, τ)).symm.trans ((DFunLike.congr_fun (congrArg
    (fun g : SymmetricProductSpace D.Surface D.d × ModelSurface c →
      SymmetricProductSpace Y.Carrier (D.d + 1) =>
        (show ((Fin D.d → ℂ) × ℂ) →L[ℝ] (Fin (D.d + 1) → ℂ) from
          mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) g (x, e)))
            (funext fun q => map_glueTuple_refl q.1 q.2)) (ξ, τ)).trans
              (DFunLike.congr_fun h2 (ξ, τ)))

variable {K : ℝ≥0} {A' : AnalyticData (N.model hc)} {U : Set AngleTorus} {χ : AngleTorus → ℝ}

/-- **Plain paths depend smoothly on the marked surface.** -/
theorem IsPlainBase.dependsSmoothly_plainPath {Y : ℝ → MarkedSurface (ModelSurface c)}
    {P : ℝ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hJ : IsPlainBase N hc A A' χ J)
    (hA' : IsNeckData N hc A K A') (hl : 16 * l ≤ 1) (hχ : IsCrossingCutoff U χ)
    (hI : IsNeckMarking c P' (.refl (ModelSurface c))) (hY : ∀ t, IsNeckMarking c (P t) (Y t))
    (hYs : IsSurfaceFamily univ fun t => (Y t).map) :
    DependsSmoothly (E := Fin (D.d + 1) → ℂ) (E' := fun _ => Fin (D.d + 1) → ℂ)
      (Y := fun p : ℝ × ℝ => SymmetricProductSpace (Y p.1).Carrier (D.d + 1))
      (fun p => SymmetricProductSpace.map (Y p.1).map) (fun p => N.plainPath χ J (Y p.1) p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (repeatedTuples (ModelSurface c) (D.d + 1))ᶜ := by
  obtain ⟨K₁, hK₁, hK₁s⟩ := hYs.dependsSmoothly_map (D.d + 1)
  have hR := (hJ.isPath_plainPath hI hA' hl hχ).1.2
  set R : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c)
    (D.d + 1)) := N.plainPath χ J (.refl (ModelSurface c)) with hRdef
  have hi := ComplexStructurePath.contMDiff_tangent_smul_I (E := Fin (D.d + 1) → ℂ)
    (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
  set i : (Fin (D.d + 1) → ℂ) →L[ℝ] Fin (D.d + 1) → ℂ :=
    (Complex.I • ContinuousLinearMap.id ℂ (Fin (D.d + 1) → ℂ)).restrictScalars ℝ
  have h1 := hi.comp_contMDiffOn (hi.comp_contMDiffOn (hi.comp_contMDiffOn hK₁s))
  refine ⟨fun p z => (show (Fin (D.d + 1) → ℂ) →L[ℝ] Fin (D.d + 1) → ℂ from R p.2 z).comp
    (i.comp (i.comp (i.comp (K₁ p.1 z)))), ?_, ?_⟩
  · rintro ⟨t, s⟩ ⟨-, hs⟩ z hz v
    have hi2 : ∀ u : Fin (D.d + 1) → ℂ, Complex.I • Complex.I • u = -u := fun u => by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    set m : SymmetricProductSpace (ModelSurface c) (D.d + 1) → (Fin (D.d + 1) → ℂ) →L[ℝ]
      Fin (D.d + 1) → ℂ := fun z => mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace.map (Y t).map) z with hm
    suffices H : ∀ w u : Fin (D.d + 1) → ℂ, m z (Complex.I • w) = Complex.I • u →
        m z (R s z w) = N.plainPath χ J (Y t) s (SymmetricProductSpace.map (Y t).map z) u from
      H (i (i (i (K₁ t z v)))) (m z v) ((congrArg (m z) (show Complex.I • i (i (i (K₁ t z v))) =
        K₁ t z v from (hi2 _).trans ((congrArg _ (hi2 _)).trans (neg_neg _)))).trans
          (hK₁ t (mem_univ t) z hz v))
    intro w u hwu
    have key : ∀ y y' : SymmetricProductSpace (Y t).Carrier (D.d + 1), y = y' →
        (show Fin (D.d + 1) → ℂ from N.plainPath χ J (Y t) s y u) =
          N.plainPath χ J (Y t) s y' u := by
      rintro y _ rfl
      rfl
    by_cases h : ∃ x e, N.IsSplitTuple (.refl (ModelSurface c)) (1 / 2) (x, e) ∧
      glueTuple (.refl (ModelSurface c)) (x, e) = z
    · obtain ⟨x, e, hsp, rfl⟩ := h
      obtain ⟨⟨a, τ⟩, rfl⟩ := (bijective_glueDeriv hc hI (by linarith) (by norm_num) hsp).2 w
      have hsp' := (N.isSplitTuple_map_iff (Y := Y t)).2 hsp
      have hρ : 4 * l ≤ 1 / 2 := by linarith
      have e1 := N.plainPath_apply (χ := χ) hc hI (hJ.eq_I s hs) hρ le_rfl hsp a τ
      have e2 := fun ξ => mfderiv_map_glueDeriv hc (hY t) hI hρ (by norm_num) hsp hz ξ
        (Complex.I * τ)
      set σ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y t).map e (Complex.I * τ)
      have hσ : Complex.I * -(Complex.I * σ) = σ := by
        rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
      have e3 := glueDeriv_smul_I hc (hY t) hρ (by norm_num) hsp' a (-(Complex.I * σ))
      rw [hσ] at e3
      obtain rfl : u = glueDeriv (Y t) (x, (Y t).map e) (a, -(Complex.I * σ)) :=
        smul_right_injective _ Complex.I_ne_zero (hwu.symm.trans ((congrArg (m _)
          (glueDeriv_smul_I hc hI hρ (by norm_num) hsp a τ).symm).trans ((e2 _).trans e3)))
      have e4 := N.plainPath_apply (χ := χ) hc (hY t) (hJ.eq_I s hs) hρ le_rfl hsp' a
        (-(Complex.I * σ))
      rw [hσ, show (Y t).map.symm (x, (Y t).map e).2 = e from (Y t).map.symm_apply_apply e] at e4
      exact (congrArg (m _) e1).trans ((e2 _).trans (e4.symm.trans
        (key _ _ (map_glueTuple_refl x e)).symm))
    · have e1 := N.plainPath_apply_of_forall (s := s) (χ := χ) (J := J) hc hI (by linarith) (y := z)
        (fun x e _ hsp hxy => (h ⟨x, newMap c e, hsp, hxy⟩).elim) w
      have e2 := N.plainPath_apply_of_forall (s := s) (χ := χ) (J := J) hc (hY t) (by linarith)
        (y := SymmetricProductSpace.map (Y t).map z) (fun x e _ hsp hxy =>
          (h ⟨x, newMap c e, N.isSplitTuple_map_iff.1 hsp,
            (SymFamily.symmetricHomeomorph (Y t).map).injective
              ((map_glueTuple_refl x _).trans hxy)⟩).elim) u
      exact (congrArg (m z) e1).trans (hwu.trans e2.symm)
  · have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (D.d + 1) → ℂ).tangent)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.d + 1) → ℂ).tangent) ∞ fun q : (ℝ × ℝ) × TangentBundle
          𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1)) =>
            (q.1.1, q.2) := (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hR.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
      (h1.comp hm.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩)) fun q hq => ⟨hq.1.2, mem_univ _⟩

/-- **Plain paths are continuous** along smooth families of marked necks. -/
theorem IsPlainBase.isContinuousCurve_plainPath {Y : ℝ → MarkedSurface (ModelSurface c)}
    {P : ℝ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hJ : IsPlainBase N hc A A' χ J)
    (hA' : IsNeckData N hc A K A') (hl : 16 * l ≤ 1) (hχ : IsCrossingCutoff U χ)
    (hI : IsNeckMarking c P' (.refl (ModelSurface c))) (hY : ∀ t, IsNeckMarking c (P t) (Y t))
    (hYs : IsSurfaceFamily univ fun t => (Y t).map)
    {V : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))} (hV : IsOpen V)
    (hdiag : repeatedTuples (ModelSurface c) (D.d + 1) ⊆ V) (hVA : V ⊆ A'.nearDiagonal) :
    IsContinuousCurve V Y fun t => N.plainPath χ J (Y t) :=
  isContinuousCurve_of_dependsSmoothly hV hdiag hYs
    (fun t s hs x hx => (hJ.isPath_plainPath (hY t) hA' hl hχ).2.1 s hs x
      ((nearDiagonal_markedData (D := N.model hc) (Y t) A').ge (image_mono hVA hx)))
    (hJ.dependsSmoothly_plainPath hA' hl hχ hI hY hYs)

/-- **Along the cone** of a marked neck the plain paths form one step. -/
theorem IsPlainBase.isStep_cone {Z : Set (N.model hc).Generator} (hJ : IsPlainBase N hc A A' χ J)
    (hA' : IsNeckData N hc A K A') (hl : 16 * l ≤ 1) (hχ : IsCrossingCutoff U χ)
    (hY : IsNeckMarking c P Y) (hP : IsTorusStructure P)
    (hpos : ∀ t, IsPositivePath (D := markedDiagram (N.model hc) (Y.cone t))
      (markedGenerator (N.model hc) (Y.cone t) '' Z) (N.plainPath χ J (Y.cone t)))
    (h₀ : (markedData (D := N.model hc) (.refl (ModelSurface c)) A').IsPath
      (N.plainPath χ J (.refl (ModelSurface c))))
    (hpos₀ : IsPositivePath (D := markedDiagram (N.model hc) (.refl (ModelSurface c)))
      (markedGenerator (N.model hc) (.refl (ModelSurface c)) '' Z)
      (N.plainPath χ J (.refl (ModelSurface c))))
    (h₁ : (markedData (D := N.model hc) Y A').IsPath (N.plainPath χ J Y))
    (hpos₁ : IsPositivePath (D := markedDiagram (N.model hc) Y)
      (markedGenerator (N.model hc) Y '' Z) (N.plainPath χ J Y)) :
    PositiveDatum.IsStep (S := Z) ⟨.refl (ModelSurface c), A', _, h₀, hpos₀⟩
      ⟨Y, A', N.plainPath χ J Y, h₁, hpos₁⟩ := by
  have hYt := hY.cone hP
  have hI : IsNeckMarking c (scaledStructure P 0) (.refl (ModelSurface c)) := Y.cone_zero ▸ hYt 0
  have key : ∀ Y' Y'' : MarkedSurface (ModelSurface c), Y' = Y'' → ∀ h hpos h' hpos',
      (⟨Y', A', N.plainPath χ J Y', h, hpos⟩ : PositiveDatum Z) =
        ⟨Y'', A', N.plainPath χ J Y'', h', hpos'⟩ := by
    rintro Y' _ rfl _ _ _ _
    rfl
  have h := PositiveDatum.IsStep.curve (S := Z) (fun t => Y.cone t) A'
    (fun t => N.plainPath χ J (Y.cone t)) (fun t₀ => hJ.isContinuousCurve_plainPath hA' hl hχ hI
      (fun t => hYt (t₀ + t)) ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Y)
        (Y.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t₀ + t))
          (contDiff_const.prodMk (contDiff_const.add contDiff_id)).contDiffOn
            fun _ _ => ⟨mem_univ _, mem_univ _⟩) A'.isOpen_nearDiagonal A'.diagonal_subset le_rfl)
    (fun t => hJ.isPath_plainPath (hYt t) hA' hl hχ) 0 1 fun t _ => hpos t
  rw [key _ _ Y.cone_zero _ _ h₀ hpos₀, key _ _ Y.cone_one _ _ h₁ hpos₁] at h
  exact h

end FurtherProofs.FloerNaturality

end
