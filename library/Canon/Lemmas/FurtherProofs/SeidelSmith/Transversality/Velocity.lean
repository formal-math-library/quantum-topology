/-
Families of paths with given velocities, and the equation of discs for them.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TR.CoveringFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Families of paths with given velocities

A family of tamed paths through `J` moves at `J` with a linear combination of given velocities,
fields of endomorphisms.  At a disc of `J`, a section of a chart family, the derivative of the
equation in the parameters has as columns the velocities, applied to the derivative of the disc
in the second direction and pulled back to the fibres.  When these columns complete the range of
the linearised equation, the equation of every family whose velocities contain the given ones has
an onto derivative.

## Main definitions and results

* `SeidelSmith.IsDiscBetween Tα Tβ J x y u`: the discs.
* `SeidelSmith.IsFamilyThrough 𝒥 J Z U F`: the families.
* `SeidelSmith.velocityTerm Φ Z u ξ`: the columns.
* `SeidelSmith.fderiv_stripMap_velocity`: the derivative in the parameters.
* `SeidelSmith.IsStraightPair.surjective_fderiv_family`: the onto derivative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath flatDeriv fibreDeriv baseDeriv)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap chartLead chartZero jetExpr
  IsStripCoeff stripDomain linearisation Jet)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The disc `u` of the path `J` from `x` to `y`, with its edges in the two subsets. -/
structure IsDiscBetween (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop where
  left_mem : x ∈ Tα ∩ Tβ
  right_mem : y ∈ Tα ∩ Tβ
  isWhitneyDisk : IsWhitneyDisk Tα Tβ x y u
  isHolomorphicDisk : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u

/-- The family `F` of paths in `𝒥`, smooth over the open set `U` of parameters, is `J` at `0` and
moves there with the velocities `∑ i, a i • Z i`. -/
structure IsFamilyThrough {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (J : 𝒥) {m : ℕ}
    (Z : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → 𝒥) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  apply_zero : F 0 = J
  continuousAt : ContinuousAt F 0
  contDiffOn : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin d → ℂ)) =>
    coefficients (F b.1).1 x₀ b.2)
    (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
  hasDerivAt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : EuclideanSpace ℝ (Fin m)),
    HasDerivAt (fun r : ℝ => flatPath (F (r • a)).1 s x) (∑ i, a i • flatPath (Z i) s x) 0

/-- The velocity `Z` applied to the derivative of the strip map `u` in the second direction, in
the fibre of a chart family in which `u` is the section `ξ`. -/
def velocityTerm (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Z : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (u : ℝ × ℝ → X) (ξ : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ) : Fin d → ℂ :=
  (fibreDeriv Φ (q, ξ q)).inverse (flatPath Z q.1 (u q) (flatDeriv u q (0, 1)))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of the equation in the parameters of a family with given velocities is the
combination of their terms. -/
theorem fderiv_stripMap_velocity [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {m : ℕ}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Z : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Jt : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))} {ρ R : ℝ}
    (h : IsStripCoeff U ρ R (chartLead Φ Jt) (chartZero Φ Jt)) (h0 : 0 ∈ U) {u : ℝ × ℝ → X}
    {ξ : StripSections d p}
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => flatPath (Jt (r • a)) q.1 (u q)) (∑ i, a i • flatPath (Z i) q.1 (u q)) 0)
    (hΦ : ∀ q ∈ openStrip,
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, CR.rep ξ q))
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) (hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = u q)
    (hform : ∀ w : EuclideanSpace ℝ (Fin m) × StripSections d p,
      fderiv ℝ (stripMap (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) w =ᵐ[volume.restrict strip]
        fun q => fderiv ℝ (jetExpr (chartLead Φ Jt) (chartZero Φ Jt) q) (0, CR.jet ξ q)
          (w.1, CR.jet w.2 q))
    (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (stripMap (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) (a, 0) =ᵐ[volume.restrict strip]
      fun q => ∑ i, a i • velocityTerm Φ (Z i) u (CR.rep ξ) q := by
  refine (hform (a, 0)).trans ?_
  filter_upwards [TR.jet_ae_eq_fderiv (hξ.of_le (by simp)),
    Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      ((volume : Measure (ℝ × ℝ)).restrict strip), TR.ae_mem_openStrip] with q e₁ e₂ hq
  set z : Jet d := (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
  have h1 := TR.hasDerivAt_jetExpr_param (Φ := Φ) (J := Jt) (γ := fun r => r • a) (x := q)
    (z := z) (A := ∑ i, a i • flatPath (Z i) q.1 (u q))
    ((hder q hq a).congr_of_eventuallyEq (Eventually.of_forall fun r =>
      congrArg (flatPath (Jt (r • a)) q.1) (hu q hq)))
  have h2 : HasDerivAt (fun r : ℝ => ((r • a, z) : EuclideanSpace ℝ (Fin m) × Jet d)) (a, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) z)
  have h3 := (TR.differentiableAt_jetExpr h hq (z := (0, z)) h0
    (hρ q hq)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have hsec : fibreDeriv Φ (q, z.1) z.2.2 + baseDeriv Φ (q, z.1) (0, 1) = flatDeriv u q (0, 1) := by
    rw [add_comm, ← GLUB.mfderiv_chart_section (hΦ q hq)
      ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))]
    have he : (fun q => Φ (q, CR.rep ξ q)) =ᶠ[𝓝 q] u :=
      eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin d → ℂ => L (0, 1)) he.mfderiv_eq
  rw [e₁, show (CR.jet (0 : StripSections d p)) q = 0 from e₂]
  refine (h3.unique h1).trans ?_
  rw [hsec]
  simp only [velocityTerm, sum_apply, smul_apply, map_sum, map_smul]
  rfl

namespace IsStraightPair

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} (hT : IsStraightPair (d := d) Tα Tβ)

include hT

/-- The equation of a family is onto at a disc when, with the linearised equation, the terms of
some of its velocities span. -/
theorem surjective_fderiv_family (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) {J : 𝒥}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J.1 x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hsec : IsSectionOf Φ ρ ξ u)
    {n m : ℕ} {Z : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Z' : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hZ' : ∀ i, ∃ j, Z' j = Z i)
    (hm : ∀ i, MemLp (velocityTerm Φ (Z i) (stripForm u) (CR.rep ξ)) p (volume.restrict strip))
    (hspan : ∀ η, ∃ ξ', ∃ c : Fin n → ℝ,
      linearisation Φ J.1 ξ ξ' + ∑ i, c i • (hm i).toLp _ = η)
    {U : Set (EuclideanSpace ℝ (Fin m))} {F : EuclideanSpace ℝ (Fin m) → 𝒥}
    (hF : IsFamilyThrough J Z' U F) :
    Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        (0, ξ)) := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk (h𝒥 _ J.2).1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := TR.contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (TR.openStrip_subset_strip hq)
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (TR.openStrip_subset_strip hq)).symm
  intro η
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const (h𝒥 _ J.2) hΦ P₀
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  set Jt : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun c => (F c).1
  have habF := hT.isStripCoeff hΦ hF.isOpen Jt (fun c _ => h𝒥 _ (F c).2) hF.contDiffOn
  have hdomF : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := d) (p := p) U ρ :=
    ⟨hF.zero_mem, r, hr, hb⟩
  set T := fderiv ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) with hTdef
  have hdiffF : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) :=
    ((TR.contDiffOn_stripMap hp hp' habF).contDiffAt
      ((TR.isOpen_stripDomain hp hp' hF.isOpen ρ).mem_nhds hdomF)).differentiableAt (by simp)
  have hJ0 : Jt 0 = J.1 := congrArg Subtype.val hF.apply_zero
  have hdiff₀ : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ fun _ : P₀ => Jt 0)
      (chartZero Φ fun _ : P₀ => Jt 0)) ((0 : P₀), ξ) := by
    rw [hJ0]
    exact ((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
      ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt (by simp)
  have hslice := TR.fderiv_slice Φ Jt 0 ξ hdiffF hdiff₀
  rw [hJ0] at hslice
  choose j hj using hZ'
  have hcol : ∀ i, T (EuclideanSpace.single (j i) 1, 0) = (hm i).toLp _ := fun i => by
    refine Lp.ext ((fderiv_stripMap_velocity (Z := Z') (u := stripForm u) habF hF.zero_mem
      (fun q hq a => hF.hasDerivAt _ (Ioo_subset_Icc_self hq.1) _ a)
      (fun q hq => (hΦ.contMDiffOn.contMDiffAt
        (hΦ.isOpen_source.mem_nhds (hV q hq))).mdifferentiableAt (by simp)) hξ hρ huq
      (fun w => TR.fderiv_stripMap_ae hp hp' habF hdomF w) _).trans
        (EventuallyEq.trans (Eventually.of_forall fun q => ?_) (hm i).coeFn_toLp.symm))
    simp [ite_smul, hj i]
  obtain ⟨ξ', c, hc⟩ := hspan η
  refine ⟨(∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin m) × StripSections d p) =
      (0, ξ') + ∑ i, c i • (EuclideanSpace.single (j i) (1 : ℝ), (0 : StripSections d p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hcol i])
  exact DFunLike.congr_fun hslice ξ'

end IsStraightPair

end SeidelSmith
