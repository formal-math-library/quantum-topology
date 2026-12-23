/-
Lemmas only: Seifert surfaces read off layered presentations, as sheets of link exteriors.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Layered
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.PlaneLink
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Exterior
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Presentation
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.SheetBound
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.SheetCover
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Transfer
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Surfaces from layered presentations

The first level at the end of a covering path, rounded off, is the sheet of the exterior of tubes
about its rim, which is in the class of the link.  If every component links another one, the sheet
has as Euler bound the inner sides less the squares, and this is the double grading of the layered
presentation less the number of components.

## Main results

* `FloerLinks.GrigsbyNi.exists_exterior_of_hasCoveringPath`
* `FloerLinks.GrigsbyNi.exists_exterior_of_starts`
-/

noncomputable section

open Set Metric Function Canon Canon.Sutured Knot Manifold3.DoubleSum Grid.Cubical
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection (HasCurveClass LayeredPresentation IsLinkExterior)

open Classical in
/-- **The exterior of the link of a covering path** with an Euler bound of its sheet. -/
theorem exists_exterior_of_hasCoveringPath {n : ℕ}
    {L₀ : Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 n} {c : ℚ} (h : Lattice.HasCoveringPath L₀ c)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hiso : L₀.toSphere.IsotopicB L)
    (hlink : ∀ i, ∃ j, j ≠ i ∧ L.sphereLinkingNumber j i ≠ 0) :
    ∃ (P : LayeredPresentation L) (T : Tube L) (E : Piece SphereThree) (φ : SphereThree → ℂ)
      (m : ℕ), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsLinkExterior L T.circleTube E φ ∧ EulerBound (sheet E.height φ) m ∧
        (m : ℤ) = P.doubleGrading - n := by
  obtain ⟨κ, _, C, P, -, hC, hP⟩ := exists_presentation_complex h
  obtain ⟨δ, hδ, hδ', L₁, hiso₁, hzero, ho⟩ := C.exists_planeMap_link hC
  obtain ⟨ρ, hρ, hρ', T, E, φ, hT, hX, hsheet, hedge⟩ :=
    exists_linkExterior_of_planeMap L₁ (C.contDiff_planeMap hδ hδ')
      (C.exists_isCompact_planeMap δ) hzero
      (fun x hx => C.surjective_fderiv_planeMap hδ hδ' hx)
      (fun x hi hr => C.fderiv_im_planeMap_ne_zero hδ hδ' hr hi le_rfl) ho
  obtain ⟨I, _, O, M, u, v, hOX, hcov, hOc, hMX, hdisj, hMc, huv, hsub, hmeet, hI, hpt⟩ :=
    C.exists_sheetCover hδ hδ' hρ (hρ'.trans (by norm_num))
  rw [show {x | (C.planeMap δ x).im = 0 ∧ ρ ≤ (C.planeMap δ x).re} = _ from
    Set.ext fun x => C.planeMap_real_iff hδ hδ' hρ] at hsheet
  have hiso₂ : L₁.toSphere.IsotopicB L := hiso₁.toSphere.trans hiso
  obtain ⟨hb, hle⟩ := eulerBound_sheet_of_pieces T hX (fun i => by
    obtain ⟨j, hj, hne⟩ := hlink i
    exact ⟨j, hj, by rwa [hiso₂.sphereLinkingNumber_eq]⟩) hsheet O M u v hOX hcov hOc hMX hdisj
      hMc huv hsub hmeet fun t => by
        obtain ⟨x, hx, hbox, hl⟩ := hpt t
        obtain ⟨W, -, hW⟩ := hOX t
        obtain ⟨hi', hr'⟩ := (C.planeMap_real_iff hδ hδ' hρ).2 (hW.subset hx).1
        rw [C.planeMap_eq hδ hδ' hbox] at hi' hr'
        refine ⟨x, hx, hedge x ?_⟩
        have h0 : C.height δ t x = 0 := (planePoint_im_zero.1 ⟨hi', hρ.le.trans hr'⟩).1
        rw [C.planeMap_eq hδ hδ' hbox, SquareComplex.localMap, h0, hl,
          planePoint_eq (by norm_num) (by linarith)]
        rfl
  obtain ⟨T', E', φ', hT', hX', hb'⟩ := exists_linkExterior_of_isotopicB hiso₂ hT hX hb
  refine ⟨{ P with presents := P.presents.of_isotopic hiso }, T', E', φ', _, hT', hX', hb', ?_⟩
  have h₁ := C.card_inner_add
  show _ = P.doubleGrading - _
  omega

open Detection in
open FloerLinks.Lattice in
/-- **Surfaces of links that are not split**, granted collars, placed and split sheets, sampled
starts and covering paths: a presentation whose double grading is at least the Euler bound of a
sheet plus the components. -/
theorem exists_exterior_of_starts (hcollar : CanBeCollared) (hplace : CanBePlaced)
    (hsplit : CanBeSplit) (hknot : HasKnotStarts) (hlinks : HasLinkStarts)
    (hcover : SampledChainsCover) {l : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 2 ≤ l) (hs : ¬IsSplit L)
    (hlink : ∀ i, ∃ j, j ≠ i ∧ L.sphereLinkingNumber j i ≠ 0) :
    ∃ (P : LayeredPresentation L) (T : Tube L) (E : Piece SphereThree) (φ : SphereThree → ℂ)
      (a : ℕ), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsLinkExterior L T.circleTube E φ ∧ EulerBound (sheet E.height φ) a ∧
        (a : ℤ) ≤ P.doubleGrading - l := by
  obtain ⟨L', hiso', C, lo, hi, S, next, hS, hchain, L₀, hiso, hclass⟩ :=
    exists_hasSampledChain hcollar hplace hsplit hknot hlinks L (.inr ⟨hl, hs⟩)
  obtain ⟨P, T, E, φ, a, hT, hX, hb, ha⟩ := exists_exterior_of_hasCoveringPath
    (hcover L₀ C.squares lo hi (fun t => (t : Square))
      ⟨S, next, fun t => C.orientation t, fun t => C.level t⟩ hchain hS hclass)
    (hiso.trans hiso') hlink
  exact ⟨P, T, E, φ, a, hT, hX, hb, ha.le⟩

end FloerLinks.GrigsbyNi

end
