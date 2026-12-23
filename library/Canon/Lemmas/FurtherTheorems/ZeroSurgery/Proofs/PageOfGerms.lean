/-
Page functions of a knot with fibred zero surgery from germs of thin knots.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceCut
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.GenusZeroFibre
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Bundle
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CappedFilling
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ThinSurface

/-!
# Page functions from fillings with onto germs

Let the zero surgery on a knot fibre over the circle. A surface of least genus is carried to a thin
knot; there the exterior cut along it has a filling with onto germs. If this makes the germs of the
cut exterior onto, the surface has a page function.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isPageFunction_of_isGermOnto`
-/

noncomputable section

open Set Filter Metric Topology Canon Canon.Sutured Canon.ThinPosition
open FarFloer.FibredDetection
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.ZeroSurgery

/-- **Page functions from germs.** If the zero surgery on a knot fibres over the circle, its
surfaces of least genus have page functions, if for thin knots of positive genus the first piece has
onto germs whenever it has a filling with onto germs. -/
theorem exists_isPageFunction_of_isGermOnto
    (hgerm : ∀ {k : Canon.Knot} {F : SeifertSurface k.1}
      {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ},
      IsSurfaceExterior F τ E φ → IsThin k → ¬ IsUnknotInSphere k.1.sphereImage →
      ∀ {h : ℕ}, k.1.HasSeifertGenus h → F.HasGenus h →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
        E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
        (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
          (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
        P₀.filled = P₀.sutures →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (_ : Canon.ManifoldOrientation (𝓡 3) M) (ι : SphereThree → M) (γ : ℝ → M) (Q : Piece M),
          Chartwise.SpheresBoundBalls (univ : Set M) → IsFilling ι γ P₀ Q → Q.HasClassOutside →
            IsGermOnto Q.height Q.sign → IsGermOnto P₀.height P₀.sign)
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : _root_.Knot.Tube K} (hT : T.IsZeroFramed) {W : Type u} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (hfib : Manifold3.IsFibredOverCircle W)
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hS : _root_.Knot.IsSeifertSurface K S)
    (hg : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0) : ∃ g, IsPageFunction K S g := by
  rcases (_root_.Knot.genus K).eq_zero_or_pos with h0 | hpos
  · exact exists_isPageFunction_of_isOfType_zero hS (h0 ▸ hg)
  obtain ⟨k, F, Θ, L, hthin, hiso, hgen, hF, hL, hK, hSF⟩ := exists_isThin_seifertSurface hS hg
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  -- the model of the surgery
  obtain ⟨N, _, ⟨e⟩, -, hN⟩ := hW.exists_homeomorph_isZeroSurgery hT
  have hN' : IsZeroSurgery k.1.sphereImage N := IsRationalSurgery.of_areAmbientIsotopic hN hiso
  obtain ⟨M, σ, ψ, G, ⟨e'⟩⟩ := hN'.exists_smoothModel_of_tube hX.isSeifertFramedTube
  obtain ⟨Φ, H, hC⟩ := hX.exists_isCappedExterior G
  have := hC.connectedSpace
  have hM : IsZeroSurgery k.1.sphereImage M.carrier := hN'.of_homeomorph e'
  have hfibM : Manifold3.IsFibredOverCircle M.carrier := by
    obtain ⟨f, F', _, _, hF', _, hf⟩ := hfib
    exact isFibredOverCircle_of_isFiberBundle
      (p := f.comp ((e.trans e').symm : C(M.carrier, W))) hF'
      (isFiberBundle_comp hf (e.trans e').symm)
  have hballs := Chartwise.spheresBoundBalls_univ_of_isIrreducible M.orientation
    (hM.isIrreducible_of_hasSeifertGenus hgen hpos)
  -- the germs of the first pieces
  obtain ⟨g, hg⟩ := exists_isPageFunction_toSphereThree_image hX hgen hF (by
    filter_upwards [hgerm hX hthin (Canon.Knot.not_isUnknotInSphere_of_hasSeifertGenus hgen hpos)
      hgen hF, eventually_exists_isFilling hC hgen hpos hF hM hfibM] with ε h₁ h₂ P hP hPh hPs _ _
    let P' : Piece SphereThree :=
      { P with
        filled := P.sutures
        filled_subset := subset_rfl
        filled_components := fun _ _ => connectedComponentIn_subset _ _ }
    obtain ⟨Q, hQ, hI, hg⟩ := h₂ P' hPh hPs rfl
    exact h₁ P' hP hPh hPs rfl M.carrier M.orientation ψ _ Q hballs hQ hI hg) hL
  rw [hSF]
  exact ⟨_, hg.comp_symm Θ le_rfl hK⟩

end FurtherTheorems.ZeroSurgery

end
