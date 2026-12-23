/-
Two short necks over one marked surface are joined.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.BlendedPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum

/-!
# Two short necks over one marked surface

The smooth curve between the paths of two short necks with the same marked surface and data consists
of short necks.

## Main results

* `FurtherProofs.FloerNaturality.IsShortNeck.blendPath`: its members are short necks.
* `FurtherProofs.FloerNaturality.PositiveDatum.isStep_of_blendPath`: the curve is a step.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A smooth curve of nearly symmetric paths over one marked surface is continuous. -/
theorem isContinuousCurve_of_contMDiffOn {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : repeatedTuples S d ⊆ V) (X : MarkedSurface S)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d)}
    (hJV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ SymFamily.symmetricHomeomorph X.map '' V,
      ∀ v : Fin d → ℂ, J t s x v = Complex.I • v)
    (hJ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d) =>
        (⟨a.2.1, J a.1.1 a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d)))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)) :
    IsContinuousCurve V (fun _ => X) J := by
  refine isContinuousCurve_of_dependsSmoothly hV hdiag (X.isSurfaceFamily_const univ) hJV ?_
  have h1 : DependsSmoothly (E := Fin d → ℂ) (E' := fun _ : ℝ × ℝ => Fin d → ℂ)
      (Y := fun _ => SymmetricProductSpace X.Carrier d) (fun _ => id) (fun p => J p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) univ :=
    ⟨fun p => J p.1 p.2, fun p _ z _ v => by rw [mfderiv_id]; rfl,
      hJ.mono fun q hq => ⟨hq.1, mem_univ _⟩⟩
  exact h1.comp (m := SymmetricProductSpace.map X.map) (mapsTo_univ _ _)
    (fun z hz => isLocalDiffeomorphAt_map X.map hz) fun _ _ z _ => mdifferentiableAt_id

/-- **The curve between two paths** of one data over one marked surface is a step, if its members
have discs of positive index. -/
theorem PositiveDatum.isStep_of_blendPath {D : PointedDiagram} {S : Set D.Generator}
    {X : MarkedSurface D.Surface} {A : AnalyticData D} {Q₀ Q₁ : (markedDiagram D X).target.Path D.d}
    (h₀ : (markedData X A).IsPath Q₀) (h₁ : (markedData X A).IsPath Q₁)
    (hpos : ∀ t, IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S)
      (blendPath Q₀ Q₁ t))
    (hp₀ : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) Q₀)
    (hp₁ : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) Q₁) :
    PositiveDatum.IsStep (S := S) ⟨X, A, Q₀, h₀, hp₀⟩ ⟨X, A, Q₁, h₁, hp₁⟩ := by
  have hV := (markedData X A).diagonal_subset
  have hg := (markedData X A).isInvariantI_metric
  have hpath := isNearlySymmetricPathFor_blendPath h₀ h₁ hV hg
  have h := PositiveDatum.IsStep.curve (S := S) (fun _ => X) A (fun t => blendPath Q₀ Q₁ t)
    (fun t₀ => ?_) hpath 0 1 fun t _ => hpos t
  · obtain ⟨e₀, e₁⟩ := And.intro ((blendPath_eq (t := 0) h₀ h₁ hV hg).1 le_rfl)
      ((blendPath_eq (t := 1) h₀ h₁ hV hg).2 le_rfl)
    simp only [e₀, e₁] at h
    exact h
  · have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) ∞
        fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d) =>
          ((t₀ + a.1.1, a.1.2), a.2) :=
      (((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd
    exact isContinuousCurve_of_contMDiffOn A.isOpen_nearDiagonal A.diagonal_subset X
      (fun t s hs x hx => (hpath (t₀ + t)).2.1 s hs x (nearDiagonal_markedData X A ▸ hx))
      ((contMDiffOn_blendPath h₀ h₁ hV hg).comp hm.contMDiffOn
        fun a ha => ⟨⟨mem_univ _, ha.1.2⟩, mem_univ _⟩)

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {A : AnalyticData D} {J : D.target.Path D.d}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c)} {K : ℝ≥0} {b : ℝ}
  {A' : AnalyticData (N.model hc)} {U : Set AngleTorus}
  {Q₀ Q₁ : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}

/-- **The curve between two short necks** over one marked surface consists of short necks. -/
theorem IsShortNeck.blendPath (h₀ : IsShortNeck N hc A J U K b P X A' Q₀)
    (h₁ : IsShortNeck N hc A J U K b P X A' Q₁) (hlb : l ≤ b) (hb : 64 * b ≤ 1) (t : ℝ) :
    IsShortNeck N hc A J U K b P X A' (blendPath Q₀ Q₁ t) := by
  have hl0 := hc.pos
  have hb0 : 0 < √b := Real.sqrt_pos.2 (hl0.trans_le hlb)
  have hbs := Real.sq_sqrt (hl0.trans_le hlb).le
  have hb8 : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hl4 : 4 * l ≤ 2 * √b := by nlinarith
  have hV := (markedData (D := N.model hc) X A').diagonal_subset
  have hg := (markedData (D := N.model hc) X A').isInvariantI_metric
  refine ⟨h₀.toIsNeckMarking, h₀.toIsNeckData,
    isNearlySymmetricPathFor_blendPath h₀.isPath h₁.isPath hV hg t, fun s hs y hy v => ?_, ?_⟩
  · have h2 : Q₀ s y = Q₁ s y := ContinuousLinearMap.ext fun v =>
      (h₀.eq_I s hs y hy v).trans (h₁.eq_I s hs y hy v).symm
    exact (DFunLike.congr_fun (blendPath_apply_of_eq h₀.isPath h₁.isPath hV hg hs h2) v).trans
      (h₀.eq_I s hs y hy v)
  · rintro s hs ⟨x, e⟩ hp
    obtain ⟨hp1, hp2⟩ := (mem_splitChart_source _ _ _).1 hp
    have hx := fun a ha => (mem_neckOuter_source hc hl4 (by linarith) _).1 (hp1 a ha)
    have hsplit : N.IsSplitTuple X (2 * √b) (x, e) :=
      ⟨hx, image_mono (innerSide_mono (by linarith)) hp2⟩
    obtain ⟨L₀, hL₀, hJ₀, hQ₀⟩ := h₀.exists_split hl4 (by linarith) hs hx hp2
    obtain ⟨L₁, hL₁, hJ₁, hQ₁⟩ := h₁.exists_split hl4 (by linarith) hs hx hp2
    refine ⟨_, isNearlySymmetricPathFor_blendPath hL₀ hL₁ A.diagonal_subset A.isInvariantI_metric t,
      fun he => ?_, fun ξ τ => ?_⟩
    · exact (blendPath_apply_of_eq hL₀ hL₁ A.diagonal_subset A.isInvariantI_metric hs
        ((hJ₀ he).trans (hJ₁ he).symm)).trans (hJ₀ he)
    · rw [splitDeriv_neckOuter X (by linarith)]
      exact blendPath_pair hL₀ hL₁ A.diagonal_subset A.isInvariantI_metric hs
        (bijective_glueDeriv hc h₀.toIsNeckMarking hl4 (by linarith) hsplit)
        (glueDeriv_smul_I hc h₀.toIsNeckMarking hl4 (by linarith) hsplit) hQ₀ hQ₁ ξ τ

end FurtherProofs.FloerNaturality

end
