/-
A regular disc times a constant generator.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductDiscChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductZero
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.StaticChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre

/-!
# Regular discs times constant generators

A regular disc of one factor times a constant generator `y` of a diagram is regular for every
structure that is triangular near the product and along it is the product with a path of the data
of the diagram.  The linearisation is diagonal, and its second block is the operator of the
constant disc at `y`, which is bijective.

## Main results

* `FurtherProofs.NeckTriangles.isRegularDisc_prod_generator`: the regular product.
-/

open Set Metric Filter MeasureTheory SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.TorusChart
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerTheory.BorderedUniqueness

variable {D : PointedDiagram} {A : NearlySymmetricData D} {m d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {Z : Type*}
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **A regular disc times a constant generator is regular.** -/
theorem isRegularDisc_prod_generator (hd : m + D.d = d) (hp : 2 < p) (hp' : p ≠ ⊤)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : A.IsPath K) (y : D.Generator) {JX : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X}
    (hJX : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) JX) {TαX TβX : Set X} {x x' : X}
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : TR.IsRegularDisc p JX TαX TβX x x' v)
    {F : OpenPartialHomeomorph (X × SymmetricProductSpace D.Surface D.d) Z}
    (hF : ContMDiffOn ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F F.source)
    (hF' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) ∞ F.symm
      F.target)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {Tα Tβ : Set Z} {O : Set (X × SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hOF : O ⊆ F.source) (hxO : (x, y.1) ∈ O) (hx'O : (x', y.1) ∈ O) (hvO : ∀ z, (v z, y.1) ∈ O)
    (hTα : ∀ q ∈ O, F q ∈ Tα ↔ q.1 ∈ TαX ∧ q.2 ∈ torus (range ∘ D.lower))
    (hTβ : ∀ q ∈ O, F q ∈ Tβ ↔ q.1 ∈ TβX ∧ q.2 ∈ torus (range ∘ D.upper))
    (htri : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ O, ∃ L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
      ∀ (α : Fin m → ℂ) (τ : Fin D.d → ℂ),
        J s (F q) (mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin d → ℂ) F q
            ((α, τ) : (Fin m → ℂ) × (Fin D.d → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin d → ℂ) F q
            ((JX s q.1 α, L τ) : (Fin m → ℂ) × (Fin D.d → ℂ)))
    (halong : ∀ q ∈ strip, ∀ τ : Fin D.d → ℂ,
      J q.1 (F (stripForm v q, y.1)) (mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ))
          𝓘(ℝ, Fin d → ℂ) F (stripForm v q, y.1) ((0, τ) : (Fin m → ℂ) × (Fin D.d → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin d → ℂ) F
          (stripForm v q, y.1) ((0, K q.1 y.1 τ) : (Fin m → ℂ) × (Fin D.d → ℂ)))
    {u : C(closedBall (0 : ℂ) 1, Z)} (hu : ∀ z, u z = F (v z, y.1)) :
    TR.IsRegularDisc p J Tα Tβ (F (x, y.1)) (F (x', y.1)) u := by
  subst hd
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ := Continuation.exists_tamedCoordinates A y hK
  -- a neighbourhood of the disc and one of the generator with product in `O`
  obtain ⟨UA, UB, hUA, hUB, hsubA, hyUB, hUO⟩ :=
    generalized_tube_lemma (((isCompact_range v.continuous).insert x').insert x)
      (isCompact_singleton (x := y.1)) hO (by
        rintro ⟨a, b⟩ ⟨ha, rfl⟩
        rcases ha with rfl | rfl | ⟨z, rfl⟩
        exacts [hxO, hx'O, hvO z])
  -- the turned chart at the generator, with values in this neighbourhood
  set N := G.source ∩ (fun w => (extChartAt 𝓘(ℝ, Fin D.d → ℂ) y.1).symm (G w)) ⁻¹' UB
  have hN : IsOpen N := ((continuousOn_extChartAt_symm y.1).comp G.continuousOn
    fun w hw => hGt (G.map_source hw)).isOpen_inter_preimage G.open_source hUB
  have hN0 : (0 : Fin D.d → ℂ) ∈ N := ⟨h0, by
    show (extChartAt 𝓘(ℝ, Fin D.d → ℂ) y.1).symm (G 0) ∈ UB
    rw [hG0, (extChartAt 𝓘(ℝ, Fin D.d → ℂ) y.1).left_inv (mem_extChartAt_source y.1)]
    exact hyUB rfl⟩
  set G' := G.restrOpen N hN
  have hGt' : G'.target ⊆ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) y.1).target := fun w hw => hGt hw.1
  have hGs : ContDiffOn ℝ ∞ G' G'.source := hG.mono fun w hw => hw.1
  have hGs' : ContDiffOn ℝ ∞ G'.symm G'.target := hG'.mono fun w hw => hw.1
  obtain ⟨ΨB, VB, WB, ρB, hB, hturn, hzero⟩ :=
    Continuation.exists_isDiscChart_turnedChart (x := y.1) (G := G') ⟨h0, hN0⟩ hG0 hGt' hGs hGs'
      (fun w hw => hα w hw.1) fun w hw => hβ w hw.1
  set ΦB := Continuation.turnedChart y.1 G'
  -- the chart along the disc, recentred
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hc₀, ξ₀, hsec₀, hreg₀⟩ := hv
  obtain ⟨ΦA, ΨA, VA, WA, ρ, RA, hA, hρB, hmapsA, ξ, hsec, hregs⟩ :=
    hc₀.exists_recentre hp hp' hsec₀ hUA (hsubA (mem_insert _ _))
      (hsubA (mem_insert_of_mem _ (mem_insert _ _)))
      (fun z => hsubA (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self z))))
      hB.radius_pos
  have hregA := hregs JX (EuclideanSpace ℝ (Fin 0)) 0 hreg₀
  have hB' : TR.IsDiscChart (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 y.1 ΦB ΨB VB WB
      ρ 0 :=
    { hB with
      radius_pos := hA.radius_pos
      subset_source := fun q hq => hB.subset_source ⟨hq.1, ball_subset_ball hρB hq.2⟩
      edge_zero := fun t w hw => hB.edge_zero t w (ball_subset_ball hρB hw)
      edge_one := fun t w hw => hB.edge_one t w (ball_subset_ball hρB hw) }
  have hmaps : ∀ q ∈ VA, ∀ q' ∈ VB, (ΦA q, ΦB q') ∈ O := fun q hq q' hq' =>
    hUO ⟨hmapsA hq, (hturn q' hq').2.2⟩
  obtain ⟨Ψ, V, W, R, hC, hVsub⟩ := exists_productDiscChart hOF hF hF' hA hB' hmaps hTα hTβ
  -- the structure along the disc
  have hext : ∀ q, stripForm u q = F (stripForm v q, y.1) ∧ (stripForm v q, y.1) ∈ O := fun q => by
    simp only [stripForm, diskExtension]
    split_ifs <;> exact ⟨hu _, hvO _⟩
  have hblock : ∀ q ∈ strip, ∀ r : X × SymmetricProductSpace D.Surface D.d,
      r = (stripForm v q, y.1) → ∀ (α : Fin m → ℂ) (τ : Fin D.d → ℂ),
        J q.1 (F r) (mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (m + D.d) → ℂ) F r
            ((α, τ) : (Fin m → ℂ) × (Fin D.d → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (m + D.d) → ℂ) F r
            ((JX q.1 r.1 α, K q.1 y.1 τ) : (Fin m → ℂ) × (Fin D.d → ℂ)) := by
    rintro q hq _ rfl α τ
    obtain ⟨L, hL⟩ := htri q.1 hq.1 _ (hext q).2
    have hinj := (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨hF.mdifferentiableOn (by simp), hF'.mdifferentiableOn (by simp)⟩ (hOF (hext q).2)).1
    have h := hinj ((hL 0 τ).symm.trans (halong q hq τ))
    rw [hL, show L τ = K q.1 y.1 τ from congrArg Prod.snd h]
  -- the coefficients
  have hcoef : ∀ q ∈ strip, ∀ w ∈ ball (0 : Fin (m + D.d) → ℂ) ρ,
      ∀ L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
      (∀ (α : Fin m → ℂ) (τ : Fin D.d → ℂ),
        J q.1 (F (ΦA (q, leftVec w), ΦB (q, rightVec w)))
          (mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (m + D.d) → ℂ) F
            (ΦA (q, leftVec w), ΦB (q, rightVec w)) ((α, τ) : (Fin m → ℂ) × (Fin D.d → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (m + D.d) → ℂ) F
          (ΦA (q, leftVec w), ΦB (q, rightVec w))
          ((JX q.1 (ΦA (q, leftVec w)) α, L τ) : (Fin m → ℂ) × (Fin D.d → ℂ))) →
      (∀ z, leftVec (GLUB.chartA (productChart F ΦA ΦB) J (q, w) z) =
          GLUB.chartA ΦA JX (q, leftVec w) (leftVec z) ∧
        rightVec (GLUB.chartA (productChart F ΦA ΦB) J (q, w) z) =
          GLUB.chartA ΦB (fun _ _ => L) (q, rightVec w) (rightVec z)) ∧
      leftVec (GLUB.chartB (productChart F ΦA ΦB) J (q, w)) = GLUB.chartB ΦA JX (q, leftVec w) ∧
      rightVec (GLUB.chartB (productChart F ΦA ΦB) J (q, w)) =
        CR.diagTerm (fun k _ => Continuation.halfAngles D.d k) (0, 0) (rightVec w) := by
    intro q hq w hw L hL
    have hVq : (q, w) ∈ V := hC.subset_source (mk_mem_prod hq hw)
    obtain ⟨hAq, hBq⟩ := hVsub _ hVq
    have hOq := hmaps _ hAq _ hBq
    obtain ⟨e₁, e₂, e₃⟩ := productChart_coefficients hF hF'
      (hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hAq))
      (hB'.contMDiffOn.contMDiffAt (hB'.isOpen_source.mem_nhds hBq)) (hOF hOq)
      (hA.isInvertible _ hAq) (hB'.isInvertible _ hBq) (hC.isInvertible _ hVq) hL
    exact ⟨e₁, e₂, e₃.trans (Continuation.turnedChart_coefficients hGt' hGs hGs'
      (q := (q, rightVec w)) (hturn _ hBq)).1⟩
  have hsmA := isSmoothStripCoeff_chart (P := EuclideanSpace ℝ (Fin 0)) hA hJX
  have hsmB := isSmoothStripCoeff_chart (P := EuclideanSpace ℝ (Fin 0)) hB' hK.1
  have hsm := isSmoothStripCoeff_chart (P := EuclideanSpace ℝ (Fin 0)) hC hJ
  set a := TR.chartLead (productChart F ΦA ΦB) fun _ : EuclideanSpace ℝ (Fin 0) => J
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hsec
  have hball : ∀ q, leftIncl m D.d (CR.rep ξ q) ∈ ball (0 : Fin (m + D.d) → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((pi_norm_lt_iff hA.radius_pos).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans_lt ((hle q).trans_lt hr))
      fun i => by simp [leftIncl, hA.radius_pos]))
  -- the second block along the disc is the structure along the constant disc
  have hlead : ∀ q ∈ strip, rightLead a ξ q = GLUB.chartA ΦB K (q, 0) := fun q hq => by
    obtain ⟨e₁, -⟩ := hcoef q hq _ (hball q) (K q.1 y.1) (hblock q hq _ (by
      rw [(parts_leftIncl _).1, (parts_leftIncl _).2, hzero q, hval q hq]))
    ext1 z
    show rightVec (GLUB.chartA (productChart F ΦA ΦB) J (q, leftIncl m D.d (CR.rep ξ q))
      (rightIncl m D.d z)) = _
    rw [(e₁ _).2, (parts_leftIncl _).2, (parts_rightIncl z).2]
    show (GLUB.fibreDeriv ΦB (q, 0)).inverse (K q.1 y.1 (GLUB.fibreDeriv ΦB (q, 0) z)) =
      (GLUB.fibreDeriv ΦB (q, 0)).inverse
        (K q.1 (ΦB (q, 0)) (GLUB.fibreDeriv ΦB (q, 0) z))
    rw [hzero q]
  have hs0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : Fin D.d → ℂ)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin D.d → ℂ) ρ :=
    ⟨trivial, mem_ball_self hA.radius_pos⟩
  have hKs : ContDiffOn ℝ ∞ (rightLead a ξ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hsmB.contDiffOn_lead.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun q hq => ⟨hq, hs0⟩).congr hlead
  have hturned : ∀ q ∈ strip, ∀ z, Continuation.quarterTurn D.d q.1 (rightLead a ξ q z) =
      changeCoords (PathCoefficients.coefficients K y.1) G (q.1, 0)
        (Continuation.quarterTurn D.d q.1 z) := fun q hq z => by
    have h := (Continuation.turnedChart_coefficients hGt' hGs hGs' (J := K)
      (q := (q, (0 : Fin D.d → ℂ))) (by rw [map_zero]; exact ⟨h0, hN0⟩)).2 z
    rw [map_zero] at h
    rw [hlead q hq]
    exact h
  have hqinj : ∀ (s : ℝ) (z w : Fin D.d → ℂ), Continuation.quarterTurn D.d s z =
      Continuation.quarterTurn D.d s w → z = w := fun s z w h => by
    rw [← (Continuation.quarterTurn_quarterTurnBack s z).2, h,
      (Continuation.quarterTurn_quarterTurnBack s w).2]
  have hstat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, rightLead a ξ (s, t) = rightLead a ξ (s, t') :=
    fun s hs t t' => ContinuousLinearMap.ext fun z => hqinj s _ _
      ((hturned (s, t) ⟨hs, trivial⟩ z).trans (hturned (s, t') ⟨hs, trivial⟩ z).symm)
  have hbij := TR.bijective_linOperator_of_turned (p := p) Continuation.standardForm_skew
    Continuation.standardForm_smul_I (fun z hz => Continuation.standardForm_pos hz)
    Continuation.standardForm_real hKs
    (fun q hq z => by
      rw [hlead q hq]
      exact GLUB.chartA_chartA hK.1.1 hq.1
        (hB'.isInvertible (q, 0)
          (hB'.subset_source (mk_mem_prod hq (mem_ball_self hA.radius_pos)))) z)
    (fun q hq z hz => by
      rw [← Continuation.standardForm_smul_I]
      have ht : ∀ w, Complex.I • TR.endRotation (Continuation.halfAngles D.d) q.1 w =
          Continuation.quarterTurn D.d q.1 w := fun w => by simp [Continuation.quarterTurn]
      rw [ht, ht, hturned q hq]
      exact htame K hK q.1 hq.1 _ fun h => hz (hqinj q.1 _ _ (h.trans (map_zero _).symm)))
    hp hp' Continuation.halfAngles_ne (le_refl (0 : ℝ)) (fun s hs t _ => hstat s hs t 0)
    fun s hs t _ => hstat s hs t (-0)
  obtain ⟨C, hb⟩ := (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ)))
    ).exists_bound_of_continuousOn (hKs.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨ξ', hrep, hregP⟩ := exists_isRegularZero_of_parts hp hp' hsmA hsm _
    (fun q hq w hw z => by
      have hVq : (q, w) ∈ V := hC.subset_source (mk_mem_prod hq hw)
      obtain ⟨L, hL⟩ := htri q.1 hq.1 _ (hmaps _ (hVsub _ hVq).1 _ (hVsub _ hVq).2)
      obtain ⟨e₁, -⟩ := hcoef q hq w hw L hL
      exact ⟨(e₁ z).1, fun h => (e₁ z).2.trans (by rw [h, map_zero])⟩)
    (fun q hq w hw => by
      have hVq : (q, w) ∈ V := hC.subset_source (mk_mem_prod hq hw)
      obtain ⟨L, hL⟩ := htri q.1 hq.1 _ (hmaps _ (hVsub _ hVq).1 _ (hVsub _ hVq).2)
      exact (hcoef q hq w hw L hL).2)
    hr hle hregA ⟨C, fun q hq => hstat q.1 hq.1 q.2 0 ▸ hb (q.1, 0) ⟨hq.1, rfl⟩⟩ hbij.2
  refine ⟨_, Ψ, V, W, ρ, R, hC, ξ', ⟨⟨r, hr, fun q => ?_⟩, fun q hq => ?_⟩, hregP⟩
  · rw [hrep]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hle q))).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans (hle q))
      fun i => by simpa [leftIncl] using (norm_nonneg _).trans (hle q))
  · rw [(hext q).1, hrep, hval q hq, productChart, (parts_leftIncl _).1, (parts_leftIncl _).2]
    exact congrArg (fun z => F (ΦA (q, CR.rep ξ q), z)) (hzero q).symm

end FurtherProofs.NeckTriangles

end
