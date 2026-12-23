/-
Khovanov homology tells the two discs of `J` apart between all diagrams.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer
import Canon.Knot.BallSurface.Proofs.Presentations
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.Existence
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandSurface
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DistinctDiscs

/-!
# Khovanov homology tells the two discs of `J` apart

The maps of any movies that present the two discs of `J`, between any chosen diagrams, are neither
equal nor opposite.

## Main result

* `FurtherProofs.HaydenSundberg.homologyMap_ne_of_bandMovie`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram khovanovTQFT GradedModuleCatB)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open ClarkMorrisonWalker
open Knot (Frame LinkCobordism)
open Knot.HaydenSundberg
open TopologicalFour.BallSurfaces
open scoped Manifold

attribute [local instance] Mat_.linear
-- the instance that the statements find, ahead of one that the lemmas import
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace FurtherProofs.HaydenSundberg

section
variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-- **A cycle that becomes lasting on one surface and zero on the other** tells their maps apart
between all chosen diagrams. -/
theorem homologyMap_ne_of_isLastingCycle {C C' : LinkCobordism F.link G.link}
    {ψ ψ' : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : C.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hψ' : C'.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ'))
    {v : Chains GaussianInt F.drawnDiagram.diagram} (hv : khovanovDifferential GaussianInt _ v = 0)
    (hlast : IsLastingCycle G.drawnDiagram.diagram (formalChains GaussianInt ψ v))
    (hzero : formalChains GaussianInt ψ' v = 0)
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {P : DiagramChoice F.link} {P₀ : DiagramChoice G.link}
    {m m' : BarNatan.Movie P.diagram P₀.diagram}
    (hm : IsPresentedBy P P₀ C m) (hm' : IsPresentedBy P P₀ C' m') :
    (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
    ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  obtain ⟨J', S', -, hS', hiso'⟩ := hm'
  obtain ⟨τ, hτ⟩ := exists_map_isFormalValue P.track
  obtain ⟨κ, hκ⟩ := exists_map_isFormalValue P₀.track
  obtain ⟨σ, hσ⟩ := exists_map_isFormalValue S
  obtain ⟨σ', hσ'⟩ := exists_map_isFormalValue S'
  have key : ∀ {C : LinkCobordism F.link G.link} {S : LinkCobordism P.frame.link P₀.frame.link}
      {ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
      {σ : drawnBracket P.frame.drawnDiagram ⟶ drawnBracket P₀.frame.drawnDiagram},
      C.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) →
      S.toSlab.IsFormalValue P.frame.toDrawing P₀.frame.toDrawing ((toKobUpToSign ℤ).map σ) →
      (P.track.stack S).IsotopicB (C.stack P₀.track) → ∃ s : ℤˣ,
        formalChains GaussianInt κ (formalChains GaussianInt ψ v) -
          (s : ℤ) • formalChains GaussianInt σ (formalChains GaussianInt τ v) ∈
            LinearMap.range (khovanovDifferential GaussianInt P₀.frame.drawnDiagram.diagram) :=
    fun hψ hσ h => by
      obtain ⟨s, hs⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq GaussianInt
        (Z := F.drawnDiagram) (Z' := P₀.frame.drawnDiagram)
        (Canon.LinkCobordism.IsFormalValue.eq (isFormalValue_stack_map hψ hκ)
          ((isFormalValue_stack_map hτ hσ).of_isotopic
            (LinkCobordism.isIsotopicRelBoundary_toSlab h.symm)))
      have h := hs v hv
      rw [formalChains_comp, formalChains_comp] at h
      exact ⟨s, h⟩
  obtain ⟨s, hs⟩ := key hψ hσ hiso
  obtain ⟨s', hs'⟩ := key hψ' hσ' hiso'
  have ht : P₀.track.IsTrack := ⟨_, P₀.isotopy, Knot.Link.Isotopy.isTrackOf_track _ _ _⟩
  refine exists_homologyMap_ne_of_cycle hS hS' hσ hσ' (v := formalChains GaussianInt τ v) ?_
    (fun h => (hlast.of_isTrack ht hκ).notMem_range ?_) ?_
  · exact (LinearMap.congr_fun (khovanovDifferential_comp_formalChains τ) v).trans
      ((congrArg (formalChains GaussianInt τ) hv).trans (map_zero _))
  · exact (Submodule.sub_mem_iff_left _ (zsmul_mem h _)).1 hs
  · rw [hzero, map_zero, zero_sub, neg_mem_iff] at hs'
    have h := zsmul_mem hs' (s' : ℤ)
    rwa [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h

end

variable {F : Frame knotCode} {Z : Frame emptyCode}
  {J J' : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}
  {m : Knot.Movie (bandCode 0) emptyCode} {m' : Knot.Movie (bandCode 1) emptyCode}
  {S S' : LinkCobordism F.link Z.link}

/-- **The maps of the two discs of `J`** are neither equal nor opposite, for all movies between all
chosen diagrams. -/
theorem homologyMap_ne_of_bandMovie (hm : IsCappingMovie m) (hm' : IsCappingMovie m')
    (h : (bandMovie 0 m).Represents F J Z S) (h' : (bandMovie 1 m').Represents F J' Z S')
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {P : DiagramChoice F.link} {P₀ : DiagramChoice Z.link}
    {μ μ' : BarNatan.Movie P.diagram P₀.diagram} (hμ : IsPresentedBy P P₀ S μ)
    (hμ' : IsPresentedBy P P₀ S' μ') :
    (∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
    ∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      -μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨ψ, hψ, hz⟩ := exists_value_of_bandMovie hm h
  obtain ⟨ψ', hψ', hz'⟩ := exists_value_of_bandMovie hm' h'
  exact homologyMap_ne_of_isLastingCycle hψ hψ' (khovanovDifferential_discCycle GaussianInt)
    ((hz _).1 isLastingCycle_saddleChains_discCycle) ((hz' _).2 saddleChains_discCycle_eq_zero) so
    hμ hμ'

/-- **The two discs of `J` as cobordisms** from a knot of space to the empty link, whose maps are
neither equal nor opposite for all movies between all chosen diagrams. -/
theorem exists_cobordisms_of_isDiscPair
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : Set (EuclideanSpace ℝ (Fin 4))} (h : IsDiscPair K D D') :
    ∃ (J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (E : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism J E),
      C.ballSurface = D ∧ C'.ballSurface = D' ∧
      Knot.IsProperBallSurface J.toSphere D 0 ∧ Knot.IsProperBallSurface J.toSphere D' 0 ∧
      (∃ (P : Diagram.PlaneDiagram 1) (comp : knotPD.Dart → Fin 1) (par : knotPD.Dart → ℝ),
        knotPD.IsMarking knotCode.2 P comp par ∧ P.IsDiagramOf J) ∧
      ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
        (P : DiagramChoice J) (P₀ : DiagramChoice E) (μ μ' : BarNatan.Movie P.diagram P₀.diagram),
        IsPresentedBy P P₀ C μ → IsPresentedBy P P₀ C' μ' →
        (∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
          μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
        ∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
          -μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨⟨n, J, P, hP, comp, par, hmark, l⟩, -, hD, hD'⟩ := h
  obtain rfl : n = 1 := DiscPair.n_eq_one ⟨n, J, P, hP, comp, par, hmark, l⟩
  have hp := isProperBallSurface_of_isBandDisc J.carrier_toSphere hD
  have hp' := isProperBallSurface_of_isBandDisc J.carrier_toSphere hD'
  obtain ⟨Z, j, m, S, E, C, hm, hS, hC, rfl⟩ := hD
  obtain ⟨Z', j', m', S', E', C', hm', hS', hC', rfl⟩ := hD'
  obtain rfl : E = E' := Knot.Link.ext fun i => i.elim0
  obtain rfl := frame_emptyCode_eq (frame_n_eq_zero hC) (frame_n_eq_zero hC')
  have h0 := frame_n_eq_zero hC
  obtain ⟨n, E₀, P₀, hP₀, comp₀, par₀, hmark₀, l₀⟩ := Z
  obtain rfl : n = 0 := h0
  obtain rfl : E = E₀ := Knot.Link.ext fun i => i.elim0
  refine ⟨J, E, C, C', rfl, rfl, hp, hp', ⟨P, comp, par, hmark, hP.isDiagramOf⟩,
    fun so Q Q₀ μ μ' hμ hμ' => homologyMap_ne_of_bandMovie hm hm' hS hS' so (hμ.congr ?_)
      (hμ'.congr ?_)⟩
  · exact (isotopicB_of_carrier_eq hC (exists_snd_eq_zero_of_bandMovie hm hS)).symm
  · exact (isotopicB_of_carrier_eq hC' (exists_snd_eq_zero_of_bandMovie hm' hS')).symm

end FurtherProofs.HaydenSundberg

end
