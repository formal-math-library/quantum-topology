/-
The plus homology of a canonical system of orientations is the “to” homology.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenLower
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.OneDirection
import Canon.Lemmas.MonopoleFloer.CheckCongr

/-!
# Canonical systems of orientations and the “to” homology

On the surface of a suitable diagram the upper circles are wound until the signed twisted discs have
one line.  The signs of coordinate frames are then canonical (Ozsváth and Szabó, *Holomorphic disks
and three-manifold invariants: properties and applications*, Section 10).

## Main result

* `FloerTheory.TwistedInfinity.exists_isCanonicalOrientation_isCheckHomology`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.TorsionNonvanishing MonopoleFloer SeibergWitten.HeegaardPlug
open FarFloer.Signs (IsCoordinateOrientation IsCoordinateSystem restrictPaths)
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- **On some diagram the signs of coordinate frames are canonical, and the plus homology is the
“to” homology**, if this is so for even generic diagrams with these signs. -/
theorem exists_isCanonicalOrientation_isCheckHomology
    (hC : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [ConnectedSpace Y]
      {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}, IsGenericDiagram E →
        IsEvenPair E.lower E.upper → HasCheckHomology E)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [ConnectedSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (D : AnalyticDiagram o) (or : D.Orientations), 0 < D.genus ∧ IsCoordinateOrientation or ∧
      D.IsCanonicalOrientation or s ∧ D.HoldsForGenericPath fun J =>
        IsCheckHomology o s (D.integralHomology or J .plus (D.spinGenerators s)) := by
  obtain ⟨D, hD, hDi, hDe⟩ := exists_diagram_even_lower o
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨k, F, hFl, hF, h₁⟩ := exists_woundOverlay D hD hDi hDe hd s
  let e₀ : Fin k ↪ Fin k := .refl _
  have he₀ : Finset.univ.map e₀ = Finset.univ := Finset.map_refl
  obtain ⟨N₁, h₁⟩ := ((hasCoordinateLines F hd (hasCoordinateLines_one F hd hF hC) e₀).and
    (h₁ _ he₀)).mono fun N h hw hN H => And.intro hN H
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding (-(N₁ : ℤ))
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ N₁ le_rfl
  have hflat {r : ℝ} (hr : 0 < r) : IsFlatTranslate r (0 : Fin (D.genus + 1 - 1) → ℝ → ℝ) :=
    fun j => ⟨contDiff_const, fun _ => rfl, fun t => ⟨by simpa using hr.le, by simp [hr.le]⟩⟩
  have hw := hwind 0 (hflat hδ₀)
  obtain ⟨hN, hlines, w, ⟨E₀, e₁, hE₀⟩, H⟩ := h₁ 0 (hflat hδ₁) hw
  -- a generic diagram with the wound circles
  obtain ⟨E, e₂, hE, h₂⟩ := exists_isGenericDiagram_over E₀ (hE₀.genus_eq ▸ hD) (H _ _ hE₀).1
  have hov := hE₀.trans h₂
  obtain ⟨-, hadm, x, hx, r, hxr, y, hy, hyr⟩ := H E _ hov
  have hdE : 0 < E.genus + 1 - 1 := by have := hE.genus_pos; omega
  let P := windDiagram hd (Finset.univ.map e₀) hw
  let e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface := e₁.trans e₂
  have hel : range (fun i => range (e ∘ P.lower i)) = range (range ∘ E.lower) := by
    rw [← hov.range_lower, ← hFl]
    rfl
  have heu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ E.upper) := hov.range_upper
  obtain ⟨-, hEl, hEu, -⟩ := GradingAgreement.isAttachingFamily_diagram E
  have := F.isOfType.compactSpace
  have heven := (hw.isEvenPair hF (Finset.univ.map e₀)).of_homeomorph e.toHomeomorph
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily _) hEl hEu hel heu
  -- its coordinate system has a line on which the variables act trivially
  obtain ⟨os, hos⟩ : ∃ os : TamedSystem (pointed E hdE), IsCoordinateSystem os := by
    obtain ⟨-, os, hos, -⟩ := FarFloer.Signs.exists_isCoordinateOrientation E
    exact ⟨os, hos⟩
  have hp (i) := (hw.turn_notMem (show (-(N₁ : ℤ)) ≠ 0 by omega) (Finset.univ.map e₀) i).1
  have hq (i) := (hw.turn_notMem (show (-(N₁ : ℤ)) ≠ 0 by omega) (Finset.univ.map e₀) i).2
  have hoff (p : P.Surface) := mem_offCurves_iff e hel heu p
  obtain ⟨v, hv, hyv⟩ := exists_isTorsionAt_atPoint (P := P) rfl hdE e hov.isOrientationPreservingOn
    hel heu hxr hyr hx
  obtain ⟨Δ⟩ := Diag.nonempty_analyticData P
  obtain ⟨χ, hχ, h⟩ := exists_hasOneLine_of_isCoordinateSystem (P := P) (P' := pointed E hdE) rfl
    rfl (hw.isAdmissible hd (by omega) _) e hov.isOrientationPreservingOn hel heu
    (windPoints_notMem hw (by omega) _ e₀) _ (hlines Δ) hx
    (isImageSet_spinGenerators rfl hdE e hov.isOrientationPreservingOn hel heu hxr hyr hy)
    (data E hdE) hos
  have hT : {J | (data E hdE).IsPath J} ⊆ {J | FloerAnalysis.Orientation.IsTamedPath
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) J} :=
    fun _ h => FarFloer.Signs.isTamedPath_of_isPath h
  refine ⟨E, restrictPaths os hT, hdE, ⟨os, hos, rfl⟩, isCanonicalOrientation_of_hasOneLine hdE hadm
    hy hv hyv (p := e ∘ F.turnLeft) (q := e ∘ F.turnRight) (fun i => (hoff _).2 (hp i))
    (fun i => (hoff _).2 (hq i)) ?_ hT (χ := χ) (fun i => ?_) ?_, ?_⟩
  · exact Transport.circleSet_eq_image hel ▸ Transport.circleSet_eq_image heu ▸
      (arePeriodicCoordinates_turn F hw e₀).image e.toHomeomorph
  · have := hχ (Fin.natAdd k i)
    rwa [laurentTurns, Fin.append_right] at this
  · have happ : e ∘ windPoints F e₀ = Fin.append (e ∘ F.turnLeft) (e ∘ F.turnRight) :=
      funext <| Fin.addCases
        (fun i => (congrArg e (Fin.append_left F.turnLeft F.turnRight i)).trans
          (Fin.append_left (e ∘ F.turnLeft) (e ∘ F.turnRight) i).symm)
        fun i => (congrArg e (Fin.append_right F.turnLeft F.turnRight i)).trans
          (Fin.append_right (e ∘ F.turnLeft) (e ∘ F.turnRight) i).symm
    exact happ ▸ AnalyticBridge.holdsForGenericPath_of_data E hdE h
  · exact AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_integralHomology_equiv hdE
      (isAdmissibleFor_plus (AnalyticBridge.isAdmissible_pointed E hdE hE.isAdmissible) s) _
        hE.mem_genericPaths) fun J ⟨f⟩ => (hC hE heven ⟨os, hos, rfl⟩ s).congr f.symm

end FloerTheory.TwistedInfinity
