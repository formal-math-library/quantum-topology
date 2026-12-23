/-
Generic regularity for a family of paths of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Generic regularity for a family of paths

Let a space of parameters be mapped continuously to the paths of the data of a diagram, and let
there be, at each parameter and for finitely many directions, a family of parameters for which the
paths are smooth and move with given velocities.  If at every non-constant disc no functional that
vanishes on the range of the linearised equation vanishes on the terms of all velocities, then the
parameters whose paths have only regular non-constant discs contain a dense countable
intersection of open sets.

## Main definitions and results

* `FurtherProofs.FloerNaturality.chartVelocity`: the change of the equation with the path.
* `FurtherProofs.FloerNaturality.fderiv_stripMap_velocity`: it is the derivative in a parameter.
* `FurtherProofs.FloerNaturality.exists_isGδ_dense_isMinusRegular`: generic regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.TR FloerAnalysis.GLUB

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The change of the equation at `u = Φ (·, ξ₀)` when the path changes with the velocity `V`, read
in the fibre of the chart family. -/
def chartVelocity {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (Φ : (ℝ × ℝ) × E → X) (V : EndomorphismPath 𝓘(ℝ, E) X) (u : ℝ × ℝ → X)
    (ξ₀ : ℝ × ℝ → E) (q : ℝ × ℝ) : E :=
  (fibreDeriv Φ (q, ξ₀ q)).inverse (flatPath V q.1 (u q) (flatDeriv u q (0, 1)))

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of the equation of a family of paths along a parameter is the combination of
the terms of the velocities. -/
theorem fderiv_stripMap_velocity {m : ℕ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {v : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {U : Set (EuclideanSpace ℝ (Fin m))}
    {ρ R : ℝ} (h : IsStripCoeff U ρ R (chartLead Φ J) (chartZero Φ J)) (h0 : 0 ∈ U)
    {u : ℝ × ℝ → X} {ξ : StripSections d p}
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => flatPath (J (r • a)) q.1 (u q)) (∑ i, a i • flatPath (v i) q.1 (u q)) 0)
    (hΦ : ∀ q ∈ openStrip,
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, CR.rep ξ q))
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) (hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = u q)
    (hform : ∀ w : EuclideanSpace ℝ (Fin m) × StripSections d p,
      fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ) w =ᵐ[volume.restrict strip]
        fun q => fderiv ℝ (jetExpr (chartLead Φ J) (chartZero Φ J) q) (0, CR.jet ξ q)
          (w.1, CR.jet w.2 q))
    (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ) (a, 0) =ᵐ[volume.restrict strip]
      fun q => ∑ i, a i • chartVelocity Φ (v i) u (CR.rep ξ) q := by
  refine (hform (a, 0)).trans ?_
  filter_upwards [jet_ae_eq_fderiv (hξ.of_le (by simp)),
    Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      ((volume : Measure (ℝ × ℝ)).restrict strip), ae_mem_openStrip] with q e₁ e₂ hq
  set z : Jet d := (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
    with hz
  have hl : HasDerivAt (fun r : ℝ => ((r • a, z) : EuclideanSpace ℝ (Fin m) × Jet d))
      (a, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) z)
  have h₁ := (differentiableAt_jetExpr_of_mem_strip h (openStrip_subset_strip hq) h0
    (z := z) (hρ q hq)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h₂ := hasDerivAt_jetExpr_param (Φ := Φ) (J := J) (γ := fun r => r • a) (x := q) (z := z)
    (A := ∑ i, a i • flatPath (v i) q.1 (u q)) (by
      simp only [hz, hu q hq]
      exact hder q hq a)
  have hsec : fibreDeriv Φ (q, CR.rep ξ q) (fderiv ℝ (CR.rep ξ) q (0, 1)) +
      baseDeriv Φ (q, CR.rep ξ q) (0, 1) = flatDeriv u q (0, 1) := by
    rw [add_comm, ← mfderiv_chart_section (hΦ q hq)
      ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp)), flatDeriv,
      flatDeriv, EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu)]
  rw [e₁, show (CR.jet (0 : StripSections d p)) q = 0 from e₂]
  refine (h₁.unique h₂).trans ?_
  simp only [hz, hsec, chartVelocity, sum_apply, smul_apply, map_sum, map_smul]

end General

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {J : A.PathsOf} {m : ℕ}
  {v : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EuclideanSpace ℝ (Fin m) → A.PathsOf}

/-- The family `F` of paths goes through `J`, is smooth in an open set of parameters about `0` and
moves there along the coordinates with the velocities `v`. -/
structure HasVelocities (J : A.PathsOf)
    (v : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (F : EuclideanSpace ℝ (Fin m) → A.PathsOf) : Prop where
  zero : F 0 = J
  continuousAt : ContinuousAt F 0
  smooth : ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ 0 ∈ U ∧
    ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) => coefficients (F b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
  hasDerivAt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : SymmetricProductSpace D.Surface D.d)
    (a : EuclideanSpace ℝ (Fin m)), HasDerivAt (fun r : ℝ => flatPath (F (r • a)).1 s z)
      (∑ i, a i • flatPath (v i) s z) 0

/-- In a chart family such a family of paths gives coefficients of the strip equation. -/
theorem HasVelocities.exists_isStripCoeff (hF : HasVelocities J v F)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), 0 ∈ U ∧
      IsStripCoeff U ρ (R + 1) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) := by
  obtain ⟨U, hU, h0, hsm⟩ := hF.smooth
  exact ⟨U, h0, isStripCoeff_of_paths h hU F hsm⟩

/-- Along a parameter the equation moves with the terms of the velocities. -/
theorem HasVelocities.fderiv_stripMap (hF : HasVelocities J v F) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ) (a, 0) =ᵐ[volume.restrict strip]
      fun q => ∑ i, a i • chartVelocity Φ (v i) (stripForm u) (CR.rep ξ) q := by
  obtain ⟨U, h0, hsc⟩ := hF.exists_isStripCoeff h
  have hs : IsOpenStripSolution J.1 (stripForm u) x.1 y.1 :=
    IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  obtain ⟨r, hr, hb⟩ := hξ.1
  have h₁ : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => flatPath (F (r • a)).1 q.1 (stripForm u q))
      (∑ i, a i • flatPath (v i) q.1 (stripForm u q)) 0 :=
    fun q hq a => hF.hasDerivAt q.1 (Ioo_subset_Icc_self hq.1) _ a
  have h₂ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ))
      𝓘(ℝ, Fin D.d → ℂ) Φ (q, CR.rep ξ q) := fun q hq =>
    (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds
      (h.rep_mem_source hξ (openStrip_subset_strip hq)))).mdifferentiableAt (by simp)
  have h₃ := contDiffOn_rep h hξ hs.smooth
  have h₄ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ :=
    fun q _ => mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have h₅ : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q :=
    fun q hq => (hξ.2 q (openStrip_subset_strip hq)).symm
  have h₆ := fun w => fderiv_stripMap_ae (z := ((0 : EuclideanSpace ℝ (Fin m)), ξ)) hp hp' hsc
    ⟨h0, r, hr, hb⟩ w
  exact fderiv_stripMap_velocity (J := fun c => (F c).1) hsc h0 h₁ h₂ h₃ h₄ h₅ h₆ a

/-- In the sections the derivative of the equation is the linearisation at the path. -/
theorem HasVelocities.comp_inr (hF : HasVelocities J v F) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    (fderiv ℝ (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (StripSections D.d p)) =
        linearisation Φ J.1 ξ := by
  obtain ⟨U, h0, hsc⟩ := hF.exists_isStripCoeff h
  have hd := ((contDiffOn_stripMap (p := p) hp hp' hsc).contDiffAt
    ((isOpen_stripDomain hp hp' hsc.isOpen ρ).mem_nhds (x := (0, ξ)) ⟨h0, hξ⟩)).differentiableAt
      (by simp)
  have hd' := ((contDiffOn_stripMap (p := p) hp hp' (isStripCoeff_const h (EuclideanSpace ℝ (Fin 0))
    (F 0))).contDiffAt ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (x := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)
  rw [fderiv_slice Φ (fun c => (F c).1) 0 ξ hd hd', hF.zero]

/-- **Finitely many directions are enough.**  If no functional other than zero vanishes on the
range of the linearisation at a disc and on the terms of all velocities, some family has an onto
derivative there. -/
theorem exists_surjective_fderiv (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hfred : (linearisation Φ J.1 ξ).IsFredholm) {Y : Type*}
    {w : Y → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {G : ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → A.PathsOf}
    (hG : ∀ {m : ℕ} (z : Fin m → Y), HasVelocities J (w ∘ z) (G z))
    (hcok : ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ,
      (∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0) →
      (∀ (Z : Y) (hm : MemLp (chartVelocity Φ (w Z) (stripForm u) (CR.rep ξ)) p
        (volume.restrict strip)), l (hm.toLp _) = 0) → l = 0) :
    ∃ (m : ℕ) (z : Fin m → Y), Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (G z c).1) (chartZero Φ fun c => (G z c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ)) := by
  let T : ∀ {m : ℕ} (z : Fin m → Y), EuclideanSpace ℝ (Fin m) × StripSections D.d p →L[ℝ]
      Lp (Fin D.d → ℂ) p (volume.restrict strip) := fun {m} z => fderiv ℝ
    (stripMap (p := p) (chartLead Φ fun c => (G z c).1) (chartZero Φ fun c => (G z c).1))
      ((0 : EuclideanSpace ℝ (Fin m)), ξ)
  have hcol : ∀ {m : ℕ} (z : Fin m → Y) (i : Fin m), T z (EuclideanSpace.single i 1, 0)
      =ᵐ[volume.restrict strip] chartVelocity Φ (w (z i)) (stripForm u) (CR.rep ξ) :=
    fun {m} z i => ((hG z).fderiv_stripMap hp hp' h hu hξ _).trans
      (Eventually.of_forall fun q => by simp [ite_smul])
  set col : Y → Lp (Fin D.d → ℂ) p (volume.restrict strip) := fun Z =>
    T (fun _ : Fin 1 => Z) (EuclideanSpace.single 0 1, 0)
  obtain ⟨m, z, hz⟩ := exists_finite_augmentation (R := (linearisation Φ J.1 ξ).range)
    hfred.isClosed_range hfred.finite_coker col fun l hl hY => hcok l (fun ξ' => hl _ ⟨ξ', rfl⟩)
      fun Z hm => (congrArg l (Lp.ext (hm.coeFn_toLp.trans
        (hcol (fun _ : Fin 1 => Z) 0).symm))).trans (hY Z)
  refine ⟨m, z, fun η => ?_⟩
  obtain ⟨-, ⟨ξ', rfl⟩, c, rfl⟩ := hz η
  refine ⟨(∑ i, c i • EuclideanSpace.single i (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ i, c i • EuclideanSpace.single i (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin m) × StripSections D.d p) =
      (0, ξ') + ∑ i, c i • (EuclideanSpace.single i (1 : ℝ), (0 : StripSections D.d p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  show T z _ = _
  rw [hsplit, map_add, map_sum]
  refine congrArg₂ (· + ·) (DFunLike.congr_fun ((hG z).comp_inr hp hp' h hξ.1) ξ')
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  exact congrArg (c i • ·) (Lp.ext ((hcol z i).trans (hcol (fun _ : Fin 1 => z i) 0).symm))

/-- Where a family has an onto derivative at the section of a disc, its small singular parameters
near this disc are null. -/
theorem HasVelocities.isNullSingularAt (hF : HasVelocities J v F) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ))) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : SymmetricProductSpace D.Surface D.d → E) (k : ℕ) :
    IsNullSingularAt (diagramPiece A e k) (IsRegularPieceDisc A p) F u := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have hindex := hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  obtain ⟨U, h0, hsc⟩ := hF.exists_isStripCoeff h
  have : FiniteDimensional ℝ ((fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ)).comp (ContinuousLinearMap.inr ℝ
          (EuclideanSpace ℝ (Fin m)) (StripSections D.d p))).ker := by
    rw [hF.comp_inr hp hp' h hξ.1]
    exact (hindex J x y u hu Φ Ψ V W ρ R h ξ hξ).1.finite_ker
  have hconst : ∀ (c : EuclideanSpace ℝ (Fin m)) (η : StripSections D.d p),
      (c, η) ∈ stripDomain (d := D.d) (p := p) U ρ → DifferentiableAt ℝ
      (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1))
      ((0 : EuclideanSpace ℝ (Fin 0)), η) := fun c η hcη =>
    ((contDiffOn_stripMap (p := p) hp hp'
      (isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) (F c))).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), η)) ⟨mem_univ _, hcη.2⟩)).differentiableAt (by simp)
  have hsec : ∀ O ∈ 𝓝 ξ, ∃ N ∈ 𝓝 u, ∃ δ > 0, ∀ c, ‖c‖ < δ → ∀ w ∈ N, IsDisc A (F c) x y w →
      ∃ η ∈ O, IsSectionOf Φ ρ η w ∧
        stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) (c, η) = 0 := by
    intro O hO
    have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) => (F q.1, q.2))
        (𝓝 0 ×ˢ 𝓝 u) (𝓝 (J, u)) := by
      rw [nhds_prod_eq]
      exact (hF.zero ▸ hF.continuousAt.tendsto).prodMap tendsto_id
    obtain ⟨s, hs, N, hN, hsub⟩ := mem_prod_iff.1 (ht.eventually
      (eventually_exists_section_mem h hp hp' hindex hu hξ (fun J v => hasSmoothDiscs A x y J v)
        hO))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨N, hN, δ, hδ, fun c hc w hw hQ => ?_⟩
    obtain ⟨⟨η, hη⟩, hin⟩ := hsub (mk_mem_prod (hball (mem_ball_zero_iff.2 hc)) hw) hQ
    exact ⟨η, hin η hη, hη, IsDisc.stripMap_eq_zero (F := F) h hQ hη⟩
  obtain ⟨N, hN, δ, hδ, hnull⟩ := exists_nhds_null_singular h (J := fun c => (F c).1)
    (isOpen_stripDomain hp hp' hsc.isOpen ρ) (contDiffOn_stripMap hp hp' hsc) hconst
    (show ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := D.d) (p := p) U ρ from
      ⟨h0, hξ.1⟩) hsurj (u := u) (fun c w => IsDisc A (F c) x y w) hsec
  refine ⟨_, inter_mem hN (eventually_ends_eq hu.1), δ, hδ, measure_mono_null ?_ hnull⟩
  rintro c ⟨hc, w, ⟨hwp, hwN, hwends⟩, hnot⟩
  obtain ⟨x', y', hdw⟩ := exists_isDisc_of_mem_diagramPiece hwp
  obtain ⟨rfl, rfl⟩ := hwends x' y' hdw.1
  exact ⟨hc, w, hwN, hdw, fun hw' => hnot ⟨_, _, hdw, hw'⟩⟩

/-- A family with more velocities has an onto derivative where that of another is onto. -/
theorem HasVelocities.surjective_of_covering {m₀ : ℕ}
    {v₀ : Fin m₀ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {F₀ : EuclideanSpace ℝ (Fin m₀) → A.PathsOf} (hF₀ : HasVelocities J v₀ F₀)
    (hF : HasVelocities J v F) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hcov : ∀ i, ∃ j, v j = v₀ i) {ξ : StripSections D.d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F₀ c).1) (chartZero Φ fun c => (F₀ c).1))
        ((0 : EuclideanSpace ℝ (Fin m₀)), ξ))) :
    Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        ((0 : EuclideanSpace ℝ (Fin m)), ξ)) := by
  classical
  obtain ⟨U₀, h0₀, hsc₀⟩ := hF₀.exists_isStripCoeff h
  obtain ⟨U, h0, hsc⟩ := hF.exists_isStripCoeff h
  choose τ hτ using hcov
  refine surjective_fderiv_stripMap_of_covering hp hp' hsc₀ hsc h0₀ h0 (by rw [hF₀.zero, hF.zero])
    (fun a => WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (τ · = j), a i)
    (fun a s hs z => ⟨_, hF₀.hasDerivAt s hs z a, (hF.hasDerivAt s hs z _).congr_deriv ?_⟩)
    ⟨h0₀, hξ⟩ hsurj
  show (∑ j, (∑ i ∈ Finset.univ.filter (τ · = j), a i) • flatPath (v j) s z) =
    ∑ i, a i • flatPath (v₀ i) s z
  rw [← Finset.sum_fiberwise Finset.univ τ fun i => a i • flatPath (v₀ i) s z]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).trans
    (Finset.sum_congr rfl fun i hi => ?_)
  rw [← hτ i, (Finset.mem_filter.1 hi).2]

/-- **Null sets of singular parameters.**  If no functional other than zero vanishes on the range
of the linearisation at a disc and on the terms of all velocities, then for finitely many
directions and every family in directions containing them the singular parameters are null at the
discs near it. -/
theorem exists_finset_isNullSingularAt (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {Y : Type*}
    {w : Y → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {G : ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → A.PathsOf}
    (hG : ∀ {m : ℕ} (z : Fin m → Y), HasVelocities J (w ∘ z) (G z))
    (hcok : ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ,
      (∀ ξ', l (linearisation Φ J.1 ξ₀ ξ') = 0) →
      (∀ (Z : Y) (hm : MemLp (chartVelocity Φ (w Z) (stripForm u) (CR.rep ξ₀)) p
        (volume.restrict strip)), l (hm.toLp _) = 0) → l = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : SymmetricProductSpace D.Surface D.d → E) (k : ℕ) :
    ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (z : Fin m → Y), ↑Ys ⊆ range z →
      ∀ v ∈ diagramPiece A e k J ∩ N,
        IsNullSingularAt (diagramPiece A e k) (IsRegularPieceDisc A p) (G z) v := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have hindex := hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  have hfred := (hindex J x y u hu Φ Ψ V W ρ R h ξ₀ hξ₀).1
  obtain ⟨m₀, z₀, hsurj⟩ := exists_surjective_fderiv hp hp' h hu hξ₀ hfred hG hcok
  obtain ⟨U, h0, hsc⟩ := (hG z₀).exists_isStripCoeff h
  set f₀ := stripMap (p := p) (chartLead Φ fun c => (G z₀ c).1) (chartZero Φ fun c => (G z₀ c).1)
  have hopen := isOpen_stripDomain (d := D.d) (p := p) hp hp' hsc.isOpen ρ
  have hmem : ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀) ∈ stripDomain (d := D.d) (p := p) U ρ :=
    ⟨h0, hξ₀.1⟩
  have hι : ContinuousAt (fun ξ : StripSections D.d p => ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) ξ₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hfd : ContinuousAt (fun ξ => fderiv ℝ f₀ ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) ξ₀ :=
    (((contDiffOn_stripMap hp hp' hsc).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem)).comp_of_eq hι rfl
  have : FiniteDimensional ℝ ((fderiv ℝ f₀ ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m₀)) (StripSections D.d p))).ker := by
    rw [(hG z₀).comp_inr hp hp' h hξ₀.1]
    exact hfred.finite_ker
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀))
  have hO : ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective
      (fderiv ℝ f₀ ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) :=
    hfd.eventually (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))
  have hsec := eventually_exists_section_mem h hp hp' hindex hu hξ₀
    (fun J v => hasSmoothDiscs A x y J v) hO
  rw [nhds_prod_eq] at hsec
  refine ⟨Finset.univ.image z₀, _, hsec.curry.self_of_nhds.and (eventually_ends_eq hu.1),
    fun {m} z hz v hv => ?_⟩
  obtain ⟨hvp, hsecv, hends⟩ := hv
  obtain ⟨x', y', hdv⟩ := exists_isDisc_of_mem_diagramPiece hvp
  obtain ⟨rfl, rfl⟩ := hends x' y' hdv.1
  obtain ⟨⟨ξ, hξ⟩, hall⟩ := hsecv hdv
  exact (hG z).isNullSingularAt hp hp' h hdv hξ ((hG z₀).surjective_of_covering (hG z) hp hp' h
    (fun i => (hz (Finset.mem_image_of_mem z₀ (Finset.mem_univ i))).imp fun j hj => by simp [hj])
    hξ.1 (hall ξ hξ)) e k

/-- **Generic regularity for a family of paths.**  See the introduction of the file. -/
theorem exists_isGδ_dense_isMinusRegular (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 Y : Type*} [TopologicalSpace 𝒥] [BaireSpace 𝒥] [FirstCountableTopology 𝒥]
    {σ : 𝒥 → A.PathsOf} (hσ : Continuous σ)
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ J {m : ℕ} (y : Fin m → Y), family J y 0 = J)
    (hcont : ∀ J {m : ℕ} (y : Fin m → Y), ContinuousAt (family J y) 0)
    (hsm : ∀ J {m : ℕ} (y : Fin m → Y), ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ 0 ∈ U ∧
      ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
          coefficients (σ (family J y b.1)).1 x₀ b.2)
        (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (V : 𝒥 → Y → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hder : ∀ J {m : ℕ} (y : Fin m → Y) (x₀ : SymmetricProductSpace D.Surface D.d)
      (q : ℝ × (Fin D.d → ℂ)),
      q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
      ∀ a : EuclideanSpace ℝ (Fin m),
        HasDerivAt (fun r : ℝ => coefficients (σ (family J y (r • a))).1 x₀ q)
          (∑ i, a i • coefficients (V J (y i)) x₀ q) 0)
    (hcok : ∀ (J : 𝒥) (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), IsDisc A (σ J) x y u →
      (∃ z z', u z ≠ u z') →
      ∀ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
        (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
        (V' : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
        (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
        IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V' W ρ R →
        ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
        ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ,
          (∀ ξ', l (linearisation Φ (σ J).1 ξ ξ') = 0) →
          (∀ (Z : Y) (hm : MemLp (chartVelocity Φ (V J Z) (stripForm u) (CR.rep ξ)) p
            (volume.restrict strip)), l (hm.toLp _) = 0) → l = 0) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, D.IsMinusRegular p (σ J).1 := by
  obtain ⟨N, e, T⟩ := A.toNearlySymmetricData.exists_isStripTarget
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_diskMaps D
  have hsmooth := hasSmoothDiscs A
  have hindex := hasDiscIndex_of_smooth hp hp' hsmooth
  have hvel : ∀ J {m : ℕ} (y : Fin m → Y),
      HasVelocities (σ J) (V J ∘ y) fun c => σ (family J y c) := fun J {m} y =>
    { zero := congrArg σ (hzero J y)
      continuousAt := hσ.continuousAt.comp (hcont J y)
      smooth := hsm J y
      hasDerivAt := fun s hs z a => by
        have hself : ∀ K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
            flatPath K s z = coefficients K z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z) :=
          fun K => (coefficients_self K s z).symm
        simp only [hself]
        exact hder J y z _ ⟨hs, mem_extChartAt_target z⟩ a }
  obtain ⟨G, hGδ, hGd, hG⟩ := exists_isGδ_dense_regular
    (pieces := fun k J => diagramPiece A e k (σ J))
    (Reg := fun J u => IsRegularPieceDisc A p (σ J) u)
    family hzero hcont
    (fun k Jn J₀ hJ => isSeqCompactFamily_diagramPiece T k (σ ∘ Jn) (σ J₀)
      ((hσ.tendsto J₀).comp hJ))
    (fun k Jn J₀ hJ => hasOpenRegularity hp hp' hindex hsmooth e T k (σ ∘ Jn) (σ J₀)
      ((hσ.tendsto J₀).comp hJ))
    (fun k J u hu => by
      obtain ⟨x, y, hd⟩ := exists_isDisc_of_mem_diagramPiece hu
      obtain ⟨Φ, Ψ, V', W, ρ, R, h, ξ₀, hξ₀⟩ := GLUA.hasDiscCharts A p (σ J) x y u hd
      exact exists_finset_isNullSingularAt hp hp' h hd hξ₀ (fun {m} y => hvel J y)
        (hcok J x y u hd (exists_ne_of_mem_diagramPiece hu) Φ Ψ V' W ρ R h ξ₀ hξ₀) e k)
  refine ⟨G, hGδ, hGd, fun J hJ x y φ u hu hne => ?_⟩
  obtain ⟨hd, -⟩ := mem_moduliSpace_iff_isDisc.1 hu
  obtain ⟨hs, hends⟩ := hsmooth x y (σ J) u hd
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := exists_mem_diagramPiece T.contMDiff T.isClosedEmbedding.injective hd hs hends
    ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩
  obtain ⟨x', y', hd', hr⟩ := hG J hJ k u hk
  obtain ⟨rfl, rfl⟩ := hd.generators_eq hd'
  exact hr

end FurtherProofs.FloerNaturality
