/-
Short necks of one size are joined.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.BlendedNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainCurve
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveNecks

/-!
# Short necks of one size are joined

Two short necks of one size over a path of structures whose non-constant discs have positive index
are joined by curves of such paths, whatever their structures of the torus are: each of them is
joined to the plain path over the same surface, and the plain path is carried along the cone of this
surface to the model.

## Main results

* `FurtherProofs.FloerNaturality.exists_isJoined_of_isShortNeck`: the curves.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality FloerAnalysis.Scaling
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l b : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {A : AnalyticData D} {J : D.target.Path D.d}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c)} {K : ℝ≥0}
  {A' : AnalyticData (N.model hc)} {U : Set AngleTorus} {χ : AngleTorus → ℝ}
  {Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}

/-- Scaling by one gives back the structure. -/
theorem scaledStructure_one (hP : IsTorusStructure P) : scaledStructure P 1 = P :=
  funext fun y => by
    have h := hP.properties y ⟨zero_le_one, le_rfl⟩
    show scaleToI (Real.smoothTransition 1) (modelMap (P y)) = _
    rw [Real.smoothTransition.one]
    exact scaleToI_one h.1 h.2.1

/-- The scaled structures are those for the times between zero and one. -/
theorem scaledStructure_projIcc (t : ℝ) :
    scaledStructure P (projIcc (0 : ℝ) 1 zero_le_one t) = scaledStructure P t :=
  funext fun y => congrArg (scaleToI (E := ℂ) · (modelMap (P y))) Real.smoothTransition.projIcc

/-- **A short neck is joined to the plain path over the model** when the short necks for the scaled
structures of the torus have discs of positive index. -/
theorem IsShortNeck.exists_isJoined_plainPath {Z : Set (N.model hc).Generator}
    (h : IsShortNeck N hc A J U K b P X A' Q) (hP : IsTorusStructure P) (hU : AngleTorus.mk 1 1 ∈ U)
    (hlb : l ≤ b) (hb : 64 * b ≤ 1) (hχ : IsCrossingCutoff U χ) {J' : D.target.Path D.d}
    (hJ' : A.IsPath J')
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J' s x v = Complex.I • v)
    (hJJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2)) →
        J' s x = J s x)
    (hpos : ∀ t Y Q', IsShortNeck N hc A J {e | χ e = 1} K b (scaledStructure P t) Y A' Q' →
      IsPositivePath (D := markedDiagram (N.model hc) Y) (markedGenerator (N.model hc) Y '' Z) Q') :
    ∃ h₀ h₁ h₂, PositiveDatum.IsJoined (S := Z) ⟨X, A', Q, h.isPath, h₀⟩
      ⟨.refl (ModelSurface c), A', N.plainPath χ J' (.refl (ModelSurface c)), h₁, h₂⟩ := by
  have hχU : {e | χ e = 1} ⊆ U := fun e he =>
    (hχ.mem_of_ne_zero e (by rw [he]; exact one_ne_zero)).1
  obtain ⟨hb', hJb⟩ := h.isPlainBase hU hlb hb hχ hJ' hJI hJJ
  have hcone := fun t => hb'.isShortNeck_plainPath (h.toIsNeckMarking.cone hP t) h.toIsNeckData hlb
    hb hχ hJb
  have hone := hb'.isShortNeck_plainPath h.toIsNeckMarking h.toIsNeckData hlb hb hχ hJb
  have hpos' : ∀ Q', IsShortNeck N hc A J {e | χ e = 1} K b P X A' Q' →
      IsPositivePath (D := markedDiagram (N.model hc) X) (markedGenerator (N.model hc) X '' Z) Q' :=
    fun Q' hQ' => hpos 1 X Q' (by rwa [scaledStructure_one hP])
  have hzero := hcone 0
  have hzero' := hpos 0 _ _ hzero
  rw [MarkedSurface.cone_zero] at hzero hzero'
  refine ⟨hpos' _ (h.mono hχU), hzero.isPath, hzero', ?_⟩
  have hstep := PositiveDatum.isStep_of_blendPath (D := N.model hc) h.isPath hone.isPath
    (fun t => hpos' _ ((h.mono hχU).blendPath hone hlb hb t)) (hpos' _ (h.mono hχU)) (hpos' _ hone)
  exact (Relation.ReflTransGen.single hstep).tail (hb'.isStep_cone h.toIsNeckData (by linarith) hχ
    h.toIsNeckMarking hP (fun t => hpos t _ _ (hcone t)) _ _ _ _).symm

/-- **Short necks of one size are joined**, for any two structures of the torus. -/
theorem exists_isJoined_of_isShortNeck {S : Set D.Generator} (hJ : A.IsPath J)
    (hpos : IsPositivePath S J) (hk : D.k = 1) {B : ℕ} (hB : HasLowDomainBound D S B)
    {P P' : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : IsTorusStructure P)
    (hP' : IsTorusStructure P') (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) (K : ℝ≥0) :
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ b' ∈ Ioo 0 δ, ∀ l ≤ min b b',
      ∀ (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N.coord l)
        (p q : PositiveDatum (D := N.model hc) (N.generators hc S)),
        IsShortNeck N hc A J U K b P p.surface p.data p.path →
        IsShortNeck N hc A J U K b' P' q.surface q.data q.path → p.IsJoined q := by
  obtain ⟨χ, hχ⟩ := exists_isCrossingCutoff hU
  have key : ∀ {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}, IsTorusStructure P → ∃ δ > 0,
      ∀ b ∈ Ioo 0 δ, ∀ l ≤ b, ∀ (c : BoundaryCoordinates D.Surface 1)
        (hc : IsShrunkCoordinate c N.coord l) (A' : AnalyticData (N.model hc)) (t : ℝ)
        (Y : MarkedSurface (ModelSurface c)) Q',
        IsShortNeck N hc A J {e | χ e = 1} K b (scaledStructure P t) Y A' Q' →
          IsPositivePath (D := markedDiagram (N.model hc) Y)
            (markedGenerator (N.model hc) Y '' N.generators hc S) Q' := fun {P} hP => by
    obtain ⟨δ, hδ, H⟩ := exists_isPositivePath_of_isShortNeck N K
      (P := fun t : Icc (0 : ℝ) 1 => scaledStructure P t)
      ((continuous_scaledStructure hP).comp continuous_subtype_val)
      (fun t => isTorusStructure_scaledStructure hP t) hJ hpos hk hB hχ.eventually_eq_one
    exact ⟨δ, hδ, fun b hb l hl c hc A' t Y Q' h => H b hb l hl c hc (projIcc 0 1 zero_le_one t) Y
      A' Q' (by rwa [scaledStructure_projIcc])⟩
  obtain ⟨δ, hδ, H⟩ := key hP
  obtain ⟨δ', hδ', H'⟩ := key hP'
  refine ⟨min (min δ δ') (1 / 64), by positivity, fun b hb b' hb' l hl c hc => ?_⟩
  rintro ⟨X, A', Q, hQ, hQ'⟩ ⟨Y, A'', R, hR, hR'⟩ hp hq
  have hb₁ := lt_min_iff.1 (lt_min_iff.1 hb.2).1
  have hb₂ := lt_min_iff.1 (lt_min_iff.1 hb'.2).1
  have hb₃ : 64 * b ≤ 1 := by linarith [(lt_min_iff.1 hb.2).2]
  have hsq := Real.sq_sqrt hb.1.le
  have hb₄ : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hU0 := mem_of_mem_nhds hU
  obtain ⟨J', hJ', hJI, hJJ⟩ := N.exists_guardedPath hJ fun s hs x hx hx' v =>
    hp.eq_I_of_mem_discTuples hU0 (by nlinarith [(le_min_iff.1 hl).1, Real.sqrt_nonneg b])
      (by linarith) hs (fun a ha h => hx' a ha ⟨h.1, by linarith [h.2]⟩) hx v
  obtain ⟨h₀, h₁, h₂, h⟩ := hp.exists_isJoined_plainPath hP hU0 (le_min_iff.1 hl).1 hb₃ hχ hJ' hJI
    hJJ (H b ⟨hb.1, hb₁.1⟩ l (le_min_iff.1 hl).1 c hc A')
  obtain ⟨h₀', h₁', h₂', h'⟩ := hq.exists_isJoined_plainPath hP' hU0 (le_min_iff.1 hl).2
    (by linarith [(lt_min_iff.1 hb'.2).2]) hχ hJ' hJI hJJ
      (H' b' ⟨hb'.1, hb₂.2⟩ l (le_min_iff.1 hl).2 c hc A'')
  exact (h.tail (.data _ A' A'' _ h₁ h₁' h₂)).trans h'.symm

end FurtherProofs.FloerNaturality

end
