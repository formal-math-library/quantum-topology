/-
Isotopies of bordered diagrams carried to a matched surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer

/-!
# Carried isotopies

The end of an isotopy of the surface that fixes a neighbourhood of the puncture is a match of
the diagram to itself, so an isotopy of the α-curves is one of the β-circles.  A diffeomorphism
carries isotopies, so the inverse of an isotopy of β-circles is one, and slides of β-circles after
isotopies can be undone in the same form.  A match of the α-curves makes the first diagram one
with the α-curves and chart of the second surface.

## Main results

* `FloerTheory.BorderedMoves.isBetaIsotopy_of_isAlphaIsotopy`: α-isotopies are β-isotopies.
* `FloerTheory.BorderedMoves.IsBetaIsotopy.symm`: β-isotopies can be undone.
* `FloerTheory.BorderedMoves.SurfaceMatch.exists_carriedBeta`: the carried β-circles.
* `FloerTheory.BorderedMoves.IsBetaSlide.symm`: slides after isotopies can be undone.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- A diffeomorphism carries an isotopy of the surface to one fixing the image. -/
def conjIsotopy {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {P : Set X} (φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P) : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (φ '' P) where
  map t := (φ.symm.trans (A.map t)).trans φ
  contMDiff_map := φ.contMDiff.comp (A.contMDiff_map.comp
    (f := fun p : ℝ × Y => (p.1, φ.symm p.2))
    (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  contMDiff_symm := φ.contMDiff.comp (A.contMDiff_symm.comp
    (f := fun p : ℝ × Y => (p.1, φ.symm p.2))
    (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  map_zero y := by
    show φ (A.map 0 (φ.symm y)) = y
    rw [A.map_zero, φ.apply_symm_apply]
  map_eq_self t := by
    rintro _ ⟨x, hx, rfl⟩
    show φ (A.map t (φ.symm (φ x))) = φ x
    rw [φ.symm_apply_apply, A.map_eq_self t x hx]

/-- The end of a carried isotopy on carried points. -/
theorem conjIsotopy_image {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {P : Set X} (φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P) (s : Set X) :
    (conjIsotopy φ A).map 1 '' (φ '' s) = φ '' (A.map 1 '' s) := by
  rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  show φ (A.map 1 (φ.symm (φ x))) = _
  rw [φ.symm_apply_apply]

/-- The end of an isotopy fixing a neighbourhood of the puncture matches the diagram to
itself. -/
def surfaceMatchOfIsotopy (H : AnalyticBorderedDiagram Z) {N : Set H.Surface}
    (hN : N ∈ 𝓝 H.puncture) (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) : SurfaceMatch H H where
  map := A.map 1
  positive :=
    FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map A.map_zero 1
  map_puncture := A.map_eq_self 1 _ (mem_of_mem_nhds hN)
  map_end q := by
    obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
    have hc : Tendsto (fun u : ℝ => H.endChart.symm
        ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 H.puncture) := by
      have h : ContinuousAt (fun u : ℝ => H.endChart.symm
          ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))) 0 :=
        ContinuousAt.comp (g := H.endChart.symm)
          (H.endChart.continuousAt_symm (by simp [ht])) (by fun_prop)
      have h0 := h.tendsto
      simp only [Complex.ofReal_zero, zero_mul] at h0
      rw [show H.endChart.symm 0 = H.puncture by rw [← hp0, H.endChart.left_inv hp]] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually_mem hN, Ioo_mem_nhdsGT one_pos] with u hu hu1
    exact ⟨u, hu1, A.map_eq_self 1 _ hu⟩

/-- **An isotopy of the α-curves is an isotopy of the β-circles**, through the end of it. -/
theorem isBetaIsotopy_of_isAlphaIsotopy (h : IsAlphaIsotopy H H') : IsBetaIsotopy H H' := by
  obtain ⟨e, ⟨τ, hτ⟩, N, hN, A, harc, σ, hσ⟩ := h
  refine ⟨e.trans (surfaceMatchOfIsotopy H' hN A), ⟨σ, fun i => ?_⟩, fun i => ?_,
    N, hN, A.inv, τ, fun j => ?_⟩
  · show (A.map 1 ∘ e.map) '' range (H.alpha i) = _
    rw [image_comp, hσ]
  · show (A.map 1 ∘ e.map) '' range (H.arc i) = _
    rw [image_comp, harc]
  · show A.inv.map 1 '' ((A.map 1 ∘ e.map) '' range (H.beta j)) = _
    rw [image_comp, hτ, image_image]
    simp [Isotopy.AmbientIsotopy.inv_map]

/-- **An isotopy of β-circles can be undone.** -/
theorem IsBetaIsotopy.symm (h : IsBetaIsotopy H H') : IsBetaIsotopy H' H := by
  obtain ⟨e, ha, hc, N, hN, A, σ, hσ⟩ := h
  refine ⟨e.symm, ha.symm, hc.symm, e.map.symm '' N, ?_, conjIsotopy e.map.symm A.inv, σ.symm,
    fun j => ?_⟩
  · exact e.symm.map_puncture ▸ e.map.symm.toHomeomorph.isOpenMap.image_mem_nhds hN
  · show (conjIsotopy e.map.symm A.inv).map 1 '' (e.map.symm '' range (H'.beta j)) = _
    rw [conjIsotopy_image, ← σ.apply_symm_apply j, ← hσ, σ.symm_apply_apply]
    simp [image_image, Isotopy.AmbientIsotopy.inv_map]

/-- **The carried β-circles.**  A match of the α-curves makes the first diagram one with the
α-curves and the chart of the second surface, matched to it in all curves. -/
theorem SurfaceMatch.exists_carriedBeta (e : SurfaceMatch H H') (ha : e.MatchesAlpha)
    (hc : e.MatchesArcs) :
    ∃ (hg : H.genus = H'.genus) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (B : BetaCurves H' r)
      (hx : ((AlphaCurves.self H').shrink hr.1 hr.2).Crosses B)
      (g : SurfaceMatch H (((AlphaCurves.self H').shrink hr.1 hr.2).diagram B hr hx)),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧
      ∀ j, range (B.beta j) = e.map '' range (H.beta (Fin.cast hg.symm j)) := by
  obtain ⟨π, hπ⟩ := ha
  have hn : H.alphaCount = H'.alphaCount := Fin.equiv_iff_eq.1 ⟨π⟩
  obtain ⟨r, hr, A', B, hx', -, -, -, -, hA, hA', hB⟩ := e.exists_carried hn
  have hBr : ∀ j, range (B.beta j) =
      e.map '' range (H.beta (Fin.cast (congrArg (k + ·) hn).symm j)) := fun j => by
    rw [hB, range_comp]
  have hx : ((AlphaCurves.self H').shrink hr.1 hr.2).Crosses B := by
    refine AlphaCurves.crosses_of_range_eq hr.1 hx' ?_ (fun i => ?_) rfl
    · have hAr : ∀ i, range (A'.alpha i) = range (H'.alpha (π (Fin.cast hn.symm i))) := fun i => by
        rw [hA, range_comp, hπ]
      refine Eq.trans ?_ (congrArg range (funext fun i => (hAr i).symm))
      exact (((Fin.castOrderIso hn.symm).toEquiv.trans π).surjective.range_comp
        (range ∘ H'.alpha)).symm
    · show range (H'.arc i) = range (A'.arc i)
      rw [hA', range_comp, hc]
  exact ⟨congrArg (k + ·) hn, r, hr, B, hx, e.trans (surfaceMatchOfSelf hr hx),
    ⟨π, fun i => hπ i⟩, ⟨finCongr (congrArg (k + ·) hn),
      fun j => (hBr (finCongr (congrArg (k + ·) hn) j)).symm⟩, fun i => hc i, hBr⟩

/-- A handleslide depends on the circles through their points and in no numbering. -/
theorem isSmoothHandleslide_reindex {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {avoid : Set X} {n m n' m' : ℕ} {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    {δ : Fin n' → Circle → X} {δ' : Fin m' → Circle → X} (h : IsSmoothHandleslide avoid γ γ')
    (π : Fin n' ≃ Fin n) (ρ : Fin m ≃ Fin m') (hγ : ∀ i, range (δ i) = range (γ (π i)))
    (hγ' : ∀ i, range (δ' (ρ i)) = range (γ' i)) : IsSmoothHandleslide avoid δ δ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  refine ⟨π.trans (σ.trans ρ), π.symm i, π.symm j, π.symm.injective.ne hij, fun l hlj => ?_,
    U, P, hU, hsub, hinj, hP, hdiff, havoid, fun l hli hlj => ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hγ', hγ, hl]
    exact fun hc => hlj (by rw [← hc, π.symm_apply_apply])
  · rw [hγ]
    exact hdis _ (fun hc => hli (by rw [← hc, π.symm_apply_apply]))
      (fun hc => hlj (by rw [← hc, π.symm_apply_apply]))
  · simp only [hγ, hγ', Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hbd

/-- **A slide of β-circles after an isotopy can be undone** in the same form. -/
theorem IsBetaSlide.symm (h : IsBetaSlide H H') : IsBetaSlide H' H := by
  obtain ⟨e, ha, hc, N, hN, A, hs⟩ := h
  obtain ⟨σ, -⟩ := id hs
  have hg : H.genus = H'.genus := Fin.equiv_iff_eq.1 ⟨σ⟩
  have h1 := isSmoothHandleslide_reindex (δ := fun j => A.map 1 ∘ e.map ∘ H.beta (Fin.cast hg.symm j))
    (δ' := H'.beta) hs (finCongr hg.symm) (Equiv.refl _) (fun _ => rfl) fun _ => rfl
  set ψ : H'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface := (A.map 1).symm.trans e.map.symm
  have hψ : ∀ x, ψ x = e.map.symm (A.inv.map 1 x) := fun x => rfl
  have h2 := MOV.isSmoothHandleslide_map (MOV.isSmoothHandleslide_symm h1) ψ
  have hp : ψ '' {H'.puncture} = {H.puncture} := by
    rw [image_singleton, hψ, A.inv.map_eq_self 1 _ (mem_of_mem_nhds hN)]
    exact congrArg _ e.symm.map_puncture
  rw [hp] at h2
  refine ⟨e.symm, ha.symm, hc.symm, e.map.symm '' N, ?_, conjIsotopy e.map.symm A.inv,
    isSmoothHandleslide_reindex h2 (Equiv.refl _) (finCongr hg.symm) (fun j => ?_) fun j => ?_⟩
  · exact e.symm.map_puncture ▸ e.map.symm.toHomeomorph.isOpenMap.image_mem_nhds hN
  · show range ((conjIsotopy e.map.symm A.inv).map 1 ∘ e.map.symm ∘ H'.beta j) =
      range (ψ ∘ H'.beta j)
    rw [range_comp, range_comp e.map.symm, conjIsotopy_image, range_comp ψ, image_image]
    rfl
  · refine congrArg range (funext fun u => ?_)
    show H.beta (Fin.cast hg.symm j) u = ψ (A.map 1 (e.map (H.beta (Fin.cast hg.symm j) u)))
    rw [hψ, A.inv_map, e.map.symm_apply_apply]

end FloerTheory.BorderedMoves

end
