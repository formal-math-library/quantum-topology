/-
Surfaces of least genus are pages of a knot with fibred zero surgery.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BaseCase
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountPairExists
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layering
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PageOfGerms
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.StageGerms
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TightPair

/-!
# Pages of a knot with fibred zero surgery

Let the zero surgery on a knot fibre over the circle.  The exterior of the knot cut along a surface
of least genus has a filling with onto germs.  Back along the hierarchy of a thin knot the germs of
the piece itself are onto: two opposite sheets with as few crossings as possible cut a piece into
layers, and these are cut by discs and annuli.  So every surface of least genus has a page function.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isPageFunction_of_isFibredOverCircle`
-/

noncomputable section

open Set Filter Metric Topology Canon Canon.Sutured Canon.ThinPosition
open FarFloer.FibredDetection
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.ZeroSurgery

/-- A stage of a stage is a stage. -/
theorem isStage_of_isStage {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P₀ P P' : Piece N} (h : IsStage P₀ P)
    (h' : IsStage P P') : IsStage P₀ P' := by
  induction h' with
  | refl => exact h
  | child _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih => exact .child ih h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | demote _ hd ih => exact .demote ih hd

/-- **Germs of the first piece.** For a thin knotted knot the first piece, cut along a Seifert
surface of least genus, has onto germs when its filling in the zero surgery has. -/
theorem eventually_isGermOnto_firstPiece {K : Canon.Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) (hK : IsThin K) (hunk : ¬ IsUnknotInSphere K.1.sphereImage)
    {h : ℕ} (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
      E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (_ : Canon.ManifoldOrientation (𝓡 3) M) (ι : SphereThree → M) (γ : ℝ → M) (Q : Piece M),
        Chartwise.SpheresBoundBalls (univ : Set M) → IsFilling ι γ P₀ Q → Q.HasClassOutside →
          IsGermOnto Q.height Q.sign → IsGermOnto P₀.height P₀.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  filter_upwards [hX.eventually_isPreconnected_of_isPolar hK hunk hh hF,
    eventually_isGermOnto_of_not_hasClassOffFilled hX hK hunk hh hF,
    hX.eventually_exists_firstPiece]
    with ε h₁ h₂ h₃ P₀ hwid hH hsign hfilled M _ _ _ _ _ _ o ι γ Q hM hQ hI hG
  obtain ⟨ht, hE, hex⟩ := h₁ P₀ hwid hH hsign hfilled
  have hclaim : ∀ P, IsStage P₀ P → Claim γ P := fun P hP =>
    claim_of_isPreconnected_of_isPolar hM o (hP.isTaut ht) (hP.isConnected_edge hE) fun P' hP' =>
      hex P' (isStage_of_isStage hP hP')
  -- the suture of the first piece is a circle
  have hf₀ : IsConnected P₀.filled := by
    obtain ⟨P₁, -, hH₁, hsign₁, -, ⟨w, -, -, hw⟩, -⟩ := h₃
    have hedge : P₀.edge = P₁.edge := by simp only [Piece.edge, hH, hH₁]
    have hsut : P₀.sutures = P₁.sutures := Set.ext fun x =>
      ⟨fun hx => ⟨hedge.le hx.1, (hsign₁ x (hedge.le hx.1)).2.2 ((hsign x hx.1).2.1 hx.2)⟩,
        fun hx => ⟨hedge.ge hx.1, (hsign x (hedge.ge hx.1)).2.2 ((hsign₁ x hx.1).2.1 hx.2)⟩⟩
    rw [hfilled, hsut, hw]
    exact isConnected_range (hX.isSeifertFramedTube.1.isOpenEmbedding.continuous.comp
      (Continuous.prodMk_left w))
  refine isGermOnto_of_isStage o hM ht hE
    (fun P ι Q hP hf hc hQ hI hG => h₂ P₀ hwid hH hsign hfilled P hP hf hc M o ι γ Q hM hQ hI hG)
    hclaim (fun P ι Q hP hf hoff hQ hI hG r hr => ?_) .refl hf₀ hQ hI hG
  have hPt := hP.isTaut ht
  have hPE := hP.isConnected_edge hE
  obtain ⟨δ, hδ, o', e, k, l, φ₀, ψ₀, hc, hn⟩ := exists_isCountPair (.sphere 3) o hM
    hPt hPE hf hoff hQ hI hG (hclaim P hP)
    (fun φ P' h₁ h₂ h₃ h₄ h₅ h₆ h₇ => hclaim P' (.child hP h₁ h₂ h₃ h₄ h₅ h₆ h₇)) hr
  obtain ⟨ζ, η, φ', ψ', v, V, hT⟩ := hc.exists_isTightPair (.sphere 3) hPt hPE
    (hf.nonempty.mono P.filled_subset)
  obtain ⟨χ, ε', hL⟩ := hT.exists_isLayering (.sphere 3) hPt hPE hf
  exact ⟨δ, hδ, φ₀, χ, ε', hc.left.isSheet, hn, hL⟩

/-- **Pages of a knot with fibred zero surgery** (Gabai). If the zero surgery on a knot fibres over
the circle, every surface of least genus has a page function, so it is a fibre surface. -/
theorem exists_isPageFunction_of_isFibredOverCircle
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : _root_.Knot.Tube K} (hT : T.IsZeroFramed) {W : Type u} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (hfib : Manifold3.IsFibredOverCircle W)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : _root_.Knot.IsSeifertSurface K F)
    (hg : _root_.Surface.IsOfType F (_root_.Knot.genus K) 1 0) : ∃ g, IsPageFunction K F g :=
  exists_isPageFunction_of_isGermOnto (fun hX hK hunk _ hh hF =>
    eventually_isGermOnto_firstPiece hX hK hunk hh hF) hT hW hfib hF hg

end FurtherTheorems.ZeroSurgery

end
