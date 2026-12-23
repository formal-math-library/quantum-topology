/-
Generic regularity of discs with conditions at points that may move.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Generic

/-!
# Generic regularity of discs with conditions

Pairs of a parameter and a disc satisfy finitely many smooth conditions on the parameter and the
section of the disc.  If some velocities complete the range of the linearised equation together with
these conditions, then for a generic path of the stock the discs and the conditions are cut out
transversally.  So there are no such pairs if there are too many conditions.

## Main definitions

* `SeidelSmith.totalDeriv`: the linearised equation with the derivative of the conditions.
* `SeidelSmith.LocalConditions`: conditions on the discs between two points.
* `SeidelSmith.LocalConditions.HasDirections`: velocities that complete the range.
* `SeidelSmith.LocalConditions.IsRegularAt`: transversality.

## Main results

* `SeidelSmith.IsPathStock.exists_isGδ_dense_of_mem_conditions`: generic regularity.
* `SeidelSmith.LocalConditions.IsRegularAt.finrank_le`: the number of conditions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap chartLead chartZero
  linearisation stripDomain IsNullSingularAt)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linearised equation at a section together with the derivative of the conditions `G` at the
parameter and the section. -/
def totalDeriv (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : P × StripSections d p → F) (z : P × StripSections d p) :
    P × StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) × F :=
  ((linearisation Φ J z.2).comp (ContinuousLinearMap.snd ℝ P _)).prod (fderiv ℝ G z)

section Operators

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L]
  [NormedSpace ℝ L]

theorem finiteDimensional_ker_prod [FiniteDimensional ℝ P] {A : W →L[ℝ] L} (B : P × W →L[ℝ] F)
    (hA : FiniteDimensional ℝ A.ker) :
    FiniteDimensional ℝ ((A.comp (ContinuousLinearMap.snd ℝ P W)).prod B).ker := by
  have h1 : FiniteDimensional ℝ ((A.comp (ContinuousLinearMap.snd ℝ P W)).comp
      (ContinuousLinearMap.inr ℝ P W)).ker := hA
  have := finiteDimensional_ker_of_comp_inr (A.comp (ContinuousLinearMap.snd ℝ P W))
  exact Submodule.finiteDimensional_of_le (S₂ := (A.comp (ContinuousLinearMap.snd ℝ P W)).ker)
    fun w hw => congrArg Prod.fst hw

theorem tendsto_prod {ι : Type*} {l : Filter ι} {A : ι → W →L[ℝ] L} {A₀ : W →L[ℝ] L}
    {B : ι → P × W →L[ℝ] F} {B₀ : P × W →L[ℝ] F} (hA : Tendsto A l (𝓝 A₀))
    (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun i => ((A i).comp (ContinuousLinearMap.snd ℝ P W)).prod (B i)) l
      (𝓝 ((A₀.comp (ContinuousLinearMap.snd ℝ P W)).prod B₀)) := by
  have h1 : Continuous fun A : W →L[ℝ] L => A.comp (ContinuousLinearMap.snd ℝ P W) := by fun_prop
  have h2 : Continuous fun A : (P × W →L[ℝ] L) × (P × W →L[ℝ] F) => A.1.prod A.2 :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  exact (h2.tendsto (A₀.comp (ContinuousLinearMap.snd ℝ P W), B₀)).comp
    (((h1.tendsto A₀).comp hA).prodMk_nhds hB)

/-- Operators that are onto together remain so under small changes. -/
theorem eventually_surjective_prod [CompleteSpace W] [CompleteSpace L] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ F] {ι : Type*} {l : Filter ι} {A : ι → W →L[ℝ] L} {A₀ : W →L[ℝ] L}
    {B : ι → P × W →L[ℝ] F} {B₀ : P × W →L[ℝ] F} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀))
    (hker : FiniteDimensional ℝ A₀.ker)
    (hsurj : Function.Surjective ((A₀.comp (ContinuousLinearMap.snd ℝ P W)).prod B₀)) :
    ∀ᶠ i in l, Function.Surjective (((A i).comp (ContinuousLinearMap.snd ℝ P W)).prod (B i)) := by
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ F
  have := finiteDimensional_ker_prod B₀ hker
  exact (tendsto_prod hA hB).eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))

end Operators

/-- The equation of a family of paths together with the conditions `G`. -/
def totalMap (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) {m : ℕ}
    (K : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : P × StripSections d p → F) (z : EuclideanSpace ℝ (Fin m) × P × StripSections d p) :
    Lp (Fin d → ℂ) p (volume.restrict strip) × F :=
  (stripMap (chartLead Φ K) (chartZero Φ K) (z.1, z.2.2), G z.2)

section Total

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {m : ℕ}
  {K : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {G : P × StripSections d p → F} {D : Set (P × StripSections d p)}
  {D' : Set (EuclideanSpace ℝ (Fin m) × StripSections d p)}

theorem contDiffOn_totalMap (hs : ContDiffOn ℝ ∞ (stripMap (chartLead Φ K) (chartZero Φ K)) D')
    (hG : ContDiffOn ℝ ∞ G D) :
    ContDiffOn ℝ ∞ (totalMap Φ K G) {z | (z.1, z.2.2) ∈ D' ∧ z.2 ∈ D} :=
  (hs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
    fun _ hz => hz.1).prodMk (hG.comp contDiff_snd.contDiffOn fun _ hz => hz.2)

theorem fderiv_totalMap {z : EuclideanSpace ℝ (Fin m) × P × StripSections d p}
    (hs : DifferentiableAt ℝ (stripMap (chartLead Φ K) (chartZero Φ K)) (z.1, z.2.2))
    (hG : DifferentiableAt ℝ G z.2) (w : EuclideanSpace ℝ (Fin m) × P × StripSections d p) :
    fderiv ℝ (totalMap Φ K G) z w =
      (fderiv ℝ (stripMap (chartLead Φ K) (chartZero Φ K)) (z.1, z.2.2) (w.1, w.2.2),
        fderiv ℝ G z.2 w.2) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) × P × StripSections d p => (z.1, z.2.2))
      ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ P _).comp
        (ContinuousLinearMap.snd ℝ _ _))) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp z hasFDerivAt_snd)
  have h2 : HasFDerivAt (totalMap Φ K G) _ z :=
    (HasFDerivAt.comp z hs.hasFDerivAt h1).prodMk
      (HasFDerivAt.comp z hG.hasFDerivAt hasFDerivAt_snd)
  rw [h2.fderiv]
  rfl

end Total

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Y : Type*}
  {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- Smooth conditions on the pairs of a parameter and a section of a chart family, for the discs
from `x` to `y`.  They hold for the pairs in the set `𝒬`. -/
structure LocalConditions (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Tα Tβ : Set X) (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X))
    (𝒬 : Set (P × C(closedBall (0 : ℂ) 1, X))) (x y : X) where
  /-- The chart family. -/
  chart : (ℝ × ℝ) × (Fin d → ℂ) → X
  /-- Its inverse. -/
  coord : (ℝ × ℝ) × X → Fin d → ℂ
  /-- The domain of the chart family. -/
  source : Set ((ℝ × ℝ) × (Fin d → ℂ))
  /-- The domain of the inverse. -/
  target : Set ((ℝ × ℝ) × X)
  /-- The radius of the chart family. -/
  radius : ℝ
  /-- The time after which the chart family does not depend on the time. -/
  time : ℝ
  isDiscChart : IsDiscChart Tα Tβ x y chart coord source target radius time
  /-- The conditions. -/
  toFun : P × StripSections d p → F
  /-- The domain of the conditions. -/
  domain : Set (P × StripSections d p)
  isOpen_domain : IsOpen domain
  contDiffOn : ContDiffOn ℝ ∞ toFun domain
  eq_zero : ∀ K ∈ 𝒥, ∀ z ∈ domain, ∀ w, (z.1, w) ∈ 𝒬 → IsDiscBetween Tα Tβ K x y w →
    IsSectionOf chart radius z.2 w → toFun z = 0

namespace LocalConditions

variable {𝒬 : Set (P × C(closedBall (0 : ℂ) 1, X))} (L : LocalConditions p F Tα Tβ 𝒥 𝒬 x y)

/-- The equation for `J` and the conditions cut out the pair `v`. -/
def IsRegularAt (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (v : P × C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ ξ : StripSections d p, IsSectionOf L.chart L.radius ξ v.2 ∧ (v.1, ξ) ∈ L.domain ∧
    Function.Surjective (totalDeriv L.chart J L.toFun (v.1, ξ))

/-- Some velocities complete the range of the linearised equation at the disc `v.2` together with
the conditions. -/
def HasDirections
    (vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (v : P × C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ ξ : StripSections d p, IsSectionOf L.chart L.radius ξ v.2 ∧ (v.1, ξ) ∈ L.domain ∧
    ∃ (m : ℕ) (Z : Fin m → Y) (hm : ∀ i, MemLp
        (velocityTerm L.chart (vel (Z i) J) (stripForm v.2) (CR.rep ξ)) p (volume.restrict strip)),
      ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin m → ℝ),
        linearisation L.chart J ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧
          fderiv ℝ L.toFun (v.1, ξ) (0, ξ') = c

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The number of conditions** at a regular pair is at most the number of the parameters and the
index of the disc. -/
theorem IsRegularAt.finrank_le [FiniteDimensional ℝ P]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : P × C(closedBall (0 : ℂ) 1, X)}
    (h : L.IsRegularAt J v) {n : ℕ} (hv : IsRegularOfIndex p Tα Tβ J x y v.2 n) :
    Module.finrank ℝ F ≤ Module.finrank ℝ P + n := by
  obtain ⟨ξ, hξ, -, hs⟩ := h
  obtain ⟨-, hfin, hn⟩ := hv _ _ _ _ _ _ L.isDiscChart ξ hξ
  set D := linearisation L.chart J ξ
  let k : P × D.ker →ₗ[ℝ] F := (fderiv ℝ L.toFun (v.1, ξ)).toLinearMap.comp
    (LinearMap.prodMap LinearMap.id D.ker.subtype)
  have hk : Function.Surjective k := fun c => by
    obtain ⟨w, hw⟩ := hs (0, c)
    exact ⟨(w.1, ⟨w.2, congrArg Prod.fst hw⟩), congrArg Prod.snd hw⟩
  rw [← hn, ← Module.finrank_prod]
  exact k.finrank_le_finrank_of_surjective hk

end LocalConditions

namespace IsPathStock

variable (S : IsPathStock Tα Tβ 𝒥 vel) (hT : IsStraightPair (d := d) Tα Tβ)

include S hT

/-- The equation of a family is smooth near a section of a disc. -/
theorem exists_contDiffOn_family (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {m : ℕ} (Z : Fin m → Y) : ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ (stripMap (p := p) (chartLead Φ fun c => (S.family J Z c).1)
        (chartZero Φ fun c => (S.family J Z c).1)) (stripDomain U ρ) := by
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Z
  exact ⟨U, h₁.isOpen, h₁.zero_mem, TR.contDiffOn_stripMap hp hp' (hT.isStripCoeff h h₁.isOpen
    (fun c => (S.family J Z c).1) (fun c _ => S.isTamedPath _ (S.family J Z c).2) h₁.contDiffOn)⟩

/-- At a fixed parameter the derivative of the equation of a family is the linearised equation. -/
theorem fderiv_family_section (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {m : ℕ} (Z : Fin m → Y) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hs : ContDiffOn ℝ ∞ (stripMap (p := p) (chartLead Φ fun c => (S.family J Z c).1)
      (chartZero Φ fun c => (S.family J Z c).1)) (stripDomain U ρ)) {c : EuclideanSpace ℝ (Fin m)}
    {ξ : StripSections d p} (hc : (c, ξ) ∈ stripDomain U ρ) (ξ' : StripSections d p) :
    fderiv ℝ (stripMap (p := p) (chartLead Φ fun c => (S.family J Z c).1)
      (chartZero Φ fun c => (S.family J Z c).1)) (c, ξ) (0, ξ') =
        linearisation Φ (S.family J Z c).1 ξ ξ' := by
  have h1 := (hs.contDiffAt ((TR.isOpen_stripDomain hp hp' hU ρ).mem_nhds hc)).differentiableAt
    (by simp)
  have h2 := ((TR.contDiffOn_stripMap (p := p) hp hp' (hT.isStripCoeff_const
    (S.isTamedPath _ (S.family J Z c).2) h (EuclideanSpace ℝ (Fin 0)))).contDiffAt
      ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hc.2⟩)).differentiableAt (by simp)
  exact DFunLike.congr_fun (TR.fderiv_slice Φ (fun c => (S.family J Z c).1) c ξ h1 h2) ξ'

/-- The derivative of the equation of a family at the section of a disc. -/
theorem fderiv_family_eq (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J.1 x y u)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) {m : ℕ} {Z : Fin m → Y}
    (hm : ∀ i, MemLp (velocityTerm Φ (vel (Z i) J.1) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip)) (ξ' : StripSections d p) (a : Fin m → ℝ) :
    fderiv ℝ (stripMap (p := p) (chartLead Φ fun c => (S.family J Z c).1)
      (chartZero Φ fun c => (S.family J Z c).1)) (0, ξ) (WithLp.toLp 2 a, ξ') =
        linearisation Φ J.1 ξ ξ' + ∑ i, a i • (hm i).toLp _ := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk (S.isTamedPath _ J.2).1 hu.isWhitneyDisk
      hu.isHolomorphicDisk
  have hξs : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := TR.contDiffOn_rep h hξ hs.smooth
  obtain ⟨r, hr, hb⟩ := hξ.1
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Z
  have hsc := hT.isStripCoeff h h₁.isOpen (fun c => (S.family J Z c).1)
    (fun c _ => S.isTamedPath _ (S.family J Z c).2) h₁.contDiffOn
  have hdom : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := d) (p := p) U ρ :=
    ⟨h₁.zero_mem, r, hr, hb⟩
  have h1 := S.fderiv_family_section hT hp hp' h J Z h₁.isOpen
    (TR.contDiffOn_stripMap hp hp' hsc) hdom ξ'
  rw [h₁.apply_zero] at h1
  rw [← h1, ← sub_eq_iff_eq_add', ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  refine Lp.ext ((fderiv_stripMap_velocity (u := stripForm u) hsc h₁.zero_mem
    (fun q hq a => h₁.hasDerivAt _ (Ioo_subset_Icc_self hq.1) _ a)
    (fun q hq => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds
      (h.rep_mem_source hξ (TR.openStrip_subset_strip hq)))).mdifferentiableAt (by simp)) hξs
    (fun q _ => mem_ball_zero_iff.2 ((hb q).trans_lt hr))
    (fun q hq => (hξ.2 q (TR.openStrip_subset_strip hq)).symm)
    (fun w => TR.fderiv_stripMap_ae hp hp' hsc hdom w) _).trans ?_)
  have h2 : ∀ᵐ q ∂volume.restrict strip, ∀ i, (hm i).toLp _ q =
      velocityTerm Φ (vel (Z i) J.1) (stripForm u) (CR.rep ξ) q :=
    ae_all_iff.2 fun i => (hm i).coeFn_toLp
  have h3 : ∀ᵐ q ∂volume.restrict strip, ∀ i, (a i • (hm i).toLp _ : Lp _ p _) q =
      a i • (hm i).toLp _ q := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
  filter_upwards [h2, h3, Lp.coeFn_finsetSum Finset.univ fun i => a i • (hm i).toLp _]
    with q h4 h5 h6
  rw [h6]
  simp [h4, h5]

/-- A family whose directions contain those of another has at least the derivatives of that one. -/
theorem exists_fderiv_family_eq (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {m₀ : ℕ} {Z₀ : Fin m₀ → Y} {m : ℕ} {Z : Fin m → Y} (hcov : ∀ i, ∃ j, Z j = Z₀ i)
    {ξ : StripSections d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (a : EuclideanSpace ℝ (Fin m₀)) : ∃ b : EuclideanSpace ℝ (Fin m), ∀ ξ' : StripSections d p,
      fderiv ℝ (stripMap (chartLead Φ fun c => (S.family J Z c).1)
        (chartZero Φ fun c => (S.family J Z c).1)) (0, ξ) (b, ξ') =
      fderiv ℝ (stripMap (chartLead Φ fun c => (S.family J Z₀ c).1)
        (chartZero Φ fun c => (S.family J Z₀ c).1)) (0, ξ) (a, ξ') := by
  classical
  obtain ⟨U₀, h₀⟩ := S.exists_isFamilyThrough J Z₀
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Z
  choose σ hσ using hcov
  let b (a : EuclideanSpace ℝ (Fin m₀)) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (σ · = j), a i
  refine ⟨b a, fun ξ' => TR.fderiv_stripMap_comparison hp hp'
    (hT.isStripCoeff h h₀.isOpen _ (fun c _ => S.isTamedPath _ (S.family J Z₀ c).2) h₀.contDiffOn)
    (hT.isStripCoeff h h₁.isOpen _ (fun c _ => S.isTamedPath _ (S.family J Z c).2) h₁.contDiffOn)
    h₀.zero_mem h₁.zero_mem (by rw [h₀.apply_zero, h₁.apply_zero]) b
    (fun a s hs z => ⟨_, h₀.hasDerivAt s hs z a, (h₁.hasDerivAt s hs z _).congr_deriv ?_⟩)
    ⟨h₀.zero_mem, hξ⟩ (a, ξ')⟩
  set T : Y → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun Z => GLUB.flatPath (vel Z J.1) s z
  change (∑ j, (∑ i ∈ Finset.univ.filter (σ · = j), a i) • T (Z j)) = ∑ i, a i • T (Z₀ i)
  rw [← Finset.sum_fiberwise Finset.univ σ fun i => a i • T (Z₀ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_smul (f := fun i => a i) (x := T (Z j))).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hσ i, (Finset.mem_filter.1 hi).2]

/-- The derivative of the equation of a family with conditions. -/
theorem fderiv_totalMap_family (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {m : ℕ} (Z : Fin m → Y) {G : P × StripSections d p → F}
    {D : Set (P × StripSections d p)} (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D)
    {z : P × StripSections d p} (hz : z ∈ D) (hb : ∃ r < ρ, ∀ q, ‖CR.rep z.2 q‖ ≤ r)
    (w : EuclideanSpace ℝ (Fin m) × P × StripSections d p) :
    fderiv ℝ (totalMap Φ (fun c => (S.family J Z c).1) G) (0, z) w =
      (fderiv ℝ (stripMap (chartLead Φ fun c => (S.family J Z c).1)
        (chartZero Φ fun c => (S.family J Z c).1)) (0, z.2) (w.1, w.2.2), fderiv ℝ G z w.2) := by
  obtain ⟨U, hU, hU0, hs⟩ := S.exists_contDiffOn_family hT hp hp' h J Z
  exact fderiv_totalMap (z := (0, z)) ((hs.contDiffAt ((TR.isOpen_stripDomain hp hp' hU ρ).mem_nhds
    (x := (0, z.2)) ⟨hU0, hb⟩)).differentiableAt (by simp))
    ((hG.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)) w

variable (hfred : ∀ J ∈ 𝒥, HasFredholmDiscs p Tα Tβ J)

include hfred

/-- Where some velocities complete the range of the linearised equation with the conditions, the
equation of their family is onto with the conditions, also at the sections near by. -/
theorem eventually_surjective_totalMap [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]
    (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (J : 𝒥)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J.1 x y u) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) {G : P × StripSections d p → F} {D : Set (P × StripSections d p)}
    (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) {t : P} (ht : (t, ξ) ∈ D) {m : ℕ} {Z : Fin m → Y}
    (hm : ∀ i, MemLp (velocityTerm Φ (vel (Z i) J.1) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip))
    (hspan : ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin m → ℝ),
      linearisation Φ J.1 ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧ fderiv ℝ G (t, ξ) (0, ξ') = c) :
    ∀ᶠ z in 𝓝 (t, ξ), Function.Surjective
      (fderiv ℝ (totalMap Φ (fun c => (S.family J Z c).1) G) (0, z)) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ F
  obtain ⟨U, hU, hU0, hs⟩ := S.exists_contDiffOn_family hT hp hp' h J Z
  set f := totalMap (P := P) Φ (fun c => (S.family J Z c).1) G
  have hO : IsOpen {z : EuclideanSpace ℝ (Fin m) × P × StripSections d p |
      (z.1, z.2.2) ∈ stripDomain U ρ ∧ z.2 ∈ D} :=
    ((TR.isOpen_stripDomain hp hp' hU ρ).preimage (by fun_prop)).inter (hD.preimage continuous_snd)
  have hmem : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := d) (p := p) U ρ := ⟨hU0, hξ.1⟩
  have hder := S.fderiv_totalMap_family hT hp hp' h J Z hD hG ht hξ.1
  have hsurj : Function.Surjective (fderiv ℝ f (0, t, ξ)) := fun ⟨η, c⟩ => by
    obtain ⟨ξ', a, h1, h2⟩ := hspan η c
    refine ⟨(WithLp.toLp 2 a, 0, ξ'), ?_⟩
    rw [hder, S.fderiv_family_eq hT hp hp' h J hu hξ hm, h1, h2]
  have hinr : (fderiv ℝ f (0, t, ξ)).comp (ContinuousLinearMap.inr ℝ _ _) =
      totalDeriv Φ J.1 G (t, ξ) := by
    obtain ⟨U₁, h₁⟩ := S.exists_isFamilyThrough J Z
    refine ContinuousLinearMap.ext fun w => (hder (0, w)).trans ?_
    rw [S.fderiv_family_section hT hp hp' h J Z hU hs hmem, h₁.apply_zero]
    rfl
  have h1 : FiniteDimensional ℝ ((fderiv ℝ f (0, t, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (P × StripSections d p))).ker :=
    hinr ▸ finiteDimensional_ker_prod _ (hfred J.1 J.2 x y u hu Φ Ψ V W ρ R h ξ hξ).finite_ker
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f (0, t, ξ))
  have hc : ContinuousAt (fun z : P × StripSections d p => fderiv ℝ f (0, z)) (t, ξ) :=
    (((contDiffOn_totalMap hs hG).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds (x := (0, t, ξ)) ⟨hmem, ht⟩)).comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl
  exact hc.eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))

/-- So near such a disc the equations of the larger families are onto with the conditions. -/
theorem exists_finset_surjective_totalMap [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]
    (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (J : 𝒥)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J.1 x y u) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) {G : P × StripSections d p → F} {D : Set (P × StripSections d p)}
    (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) {t : P} (ht : (t, ξ) ∈ D) {m : ℕ} {Z : Fin m → Y}
    (hm : ∀ i, MemLp (velocityTerm Φ (vel (Z i) J.1) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip))
    (hspan : ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin m → ℝ),
      linearisation Φ J.1 ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧ fderiv ℝ G (t, ξ) (0, ξ') = c) :
    ∃ Ys : Finset Y, ∀ᶠ v in 𝓝 (t, u), IsDiscBetween Tα Tβ J.1 x y v.2 →
      ∃ η : StripSections d p, IsSectionOf Φ ρ η v.2 ∧ (v.1, η) ∈ D ∧ ∀ {m' : ℕ} (Y' : Fin m' → Y),
        ↑Ys ⊆ range Y' → Function.Surjective
          (fderiv ℝ (totalMap Φ (fun c => (S.family J Y' c).1) G) (0, v.1, η)) := by
  classical
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 ((hD.eventually_mem ht).and
    (S.eventually_surjective_totalMap hT hfred hp hp' h J hu hξ hD hG ht hm hspan))
  have hsec := hT.eventually_exists_section_mem (S.isTamedPath _ J.2) (hfred _ J.2) h hp hp' hu
    hξ hO₂
  rw [nhds_prod_eq] at hsec ⊢
  refine ⟨Finset.univ.image Z, ?_⟩
  filter_upwards [(hsec.curry.self_of_nhds).prod_inr (𝓝 t), Eventually.prod_inl hO₁ (𝓝 u)]
    with v hv hv₁ hd
  obtain ⟨⟨η, hη⟩, hall⟩ := hv (S.isTamedPath _ J.2) hd
  obtain ⟨hηD, hη'⟩ := hsub (mk_mem_prod hv₁ (hall η hη))
  refine ⟨η, hη, hηD, fun {m'} Y' hY => fun l => ?_⟩
  obtain ⟨w, hw⟩ := hη' l
  obtain ⟨b, hb⟩ := S.exists_fderiv_family_eq hT hp hp' h J (Z₀ := Z) (Z := Y')
    (fun i => hY (Finset.mem_image_of_mem Z (Finset.mem_univ i))) hη.1 w.1
  refine ⟨(b, w.2), ?_⟩
  rw [S.fderiv_totalMap_family hT hp hp' h J Y' hD hG hηD hη.1, hb, ← hw,
    S.fderiv_totalMap_family hT hp hp' h J Z hD hG hηD hη.1]

/-- The discs near `v` of small parameters of a family have sections near that of `v`. -/
theorem exists_section_family (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {v : C(closedBall (0 : ℂ) 1, X)} (hv : IsDiscBetween Tα Tβ J.1 x y v)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) {m : ℕ} (Z : Fin m → Y)
    {O : Set (StripSections d p)} (hO : O ∈ 𝓝 ξ) : ∃ N ∈ 𝓝 v, ∃ δ > 0, ∀ c, ‖c‖ < δ → ∀ w ∈ N,
      IsDiscBetween Tα Tβ (S.family J Z c).1 x y w → ∃ η ∈ O, IsSectionOf Φ ρ η w := by
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Z
  have hc : Tendsto (fun c => (S.family J Z c).1) (𝓝 0) (𝓝 J.1) := by
    have hc := (continuous_subtype_val.tendsto (S.family J Z 0)).comp h₁.continuousAt.tendsto
    rwa [h₁.apply_zero] at hc
  have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) × C(closedBall (0 : ℂ) 1, X) =>
      ((S.family J Z q.1).1, q.2)) (𝓝 0 ×ˢ 𝓝 v) (𝓝 (J.1, v)) := by
    rw [nhds_prod_eq]
    exact hc.prodMap tendsto_id
  obtain ⟨s, hs, N, hN, hsub⟩ := mem_prod_iff.1 (ht.eventually
    (hT.eventually_exists_section_mem (S.isTamedPath _ J.2) (hfred _ J.2) h hp hp' hv hξ hO))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨N, hN, δ, hδ, fun c hc w hw hd => ?_⟩
  obtain ⟨⟨η, hη⟩, hin⟩ := hsub (mk_mem_prod (hball (mem_ball_zero_iff.2 hc)) hw)
    (S.isTamedPath _ (S.family J Z c).2) hd
  exact ⟨η, hin η hη, hη⟩

/-- Where the equation of a family is onto with the conditions, its small singular parameters near
the disc are null. -/
theorem isNullSingularAt_of_conditions [T2Space X] [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]
    (hfin : (Tα ∩ Tβ).Finite) (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : 𝒥) {v : C(closedBall (0 : ℂ) 1, X)} (hv : IsDiscBetween Tα Tβ J.1 x y v)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) {G : P × StripSections d p → F}
    {D : Set (P × StripSections d p)} (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) {t : P}
    (ht : (t, ξ) ∈ D) {m : ℕ} (Z : Fin m → Y)
    (hsurj : Function.Surjective
      (fderiv ℝ (totalMap Φ (fun c => (S.family J Z c).1) G) (0, t, ξ)))
    {𝒬 : Set (P × C(closedBall (0 : ℂ) 1, X))}
    {Reg : 𝒥 → P × C(closedBall (0 : ℂ) 1, X) → Prop}
    (hcond : ∀ K : 𝒥, ∀ z ∈ D, ∀ w, (z.1, w) ∈ 𝒬 → IsDiscBetween Tα Tβ K.1 x y w →
      IsSectionOf Φ ρ z.2 w →
        G z = 0 ∧ (Function.Surjective (totalDeriv Φ K.1 G z) → Reg K (z.1, w)))
    {piece : 𝒥 → Set (P × C(closedBall (0 : ℂ) 1, X))}
    (hpiece : ∀ K, ∀ w ∈ piece K, w ∈ 𝒬 ∧ ∃ x y, IsDiscBetween Tα Tβ K.1 x y w.2) :
    IsNullSingularAt piece Reg (S.family J Z) (t, v) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ F
  obtain ⟨U, hU, hU0, hs⟩ := S.exists_contDiffOn_family hT hp hp' h J Z
  set f := totalMap (P := P) Φ (fun c => (S.family J Z c).1) G
  have hO : IsOpen {z : EuclideanSpace ℝ (Fin m) × P × StripSections d p |
      (z.1, z.2.2) ∈ stripDomain U ρ ∧ z.2 ∈ D} :=
    ((TR.isOpen_stripDomain hp hp' hU ρ).preimage (by fun_prop)).inter (hD.preimage continuous_snd)
  -- the derivative in the parameter of the conditions and the section
  have hinr : ∀ z : EuclideanSpace ℝ (Fin m) × P × StripSections d p,
      (z.1, z.2.2) ∈ stripDomain U ρ → z.2 ∈ D →
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ _ _) =
        totalDeriv Φ (S.family J Z z.1).1 G z.2 := fun z hz hzD => by
    refine ContinuousLinearMap.ext fun w => (fderiv_totalMap ((hs.contDiffAt
      ((TR.isOpen_stripDomain hp hp' hU ρ).mem_nhds hz)).differentiableAt (by simp))
      ((hG.contDiffAt (hD.mem_nhds hzD)).differentiableAt (by simp)) (0, w)).trans ?_
    rw [S.fderiv_family_section hT hp hp' h J Z hU hs hz]
    rfl
  have hmem : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := d) (p := p) U ρ := ⟨hU0, hξ.1⟩
  have h0 : (S.family J Z 0).1 = J.1 :=
    congrArg Subtype.val (S.exists_isFamilyThrough J Z).choose_spec.apply_zero
  have : FiniteDimensional ℝ ((fderiv ℝ f (0, t, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (P × StripSections d p))).ker := by
    rw [hinr (0, t, ξ) hmem ht, h0]
    exact finiteDimensional_ker_prod _ (hfred J.1 J.2 x y v hv Φ Ψ V W ρ R h ξ hξ).finite_ker
  obtain ⟨B, hB, hzB, hBD, hnull⟩ := exists_nhds_null_singular_parameters volume hO
    (contDiffOn_totalMap hs hG) (z₀ := (0, t, ξ)) ⟨hmem, ht⟩ hsurj
  obtain ⟨O₁, hO₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1 (hB.mem_nhds hzB)
  obtain ⟨O₂, hO₂, O₃, hO₃, hsub'⟩ := mem_nhds_prod_iff.1 hO'
  obtain ⟨N, hN, δ, hδ, hsec⟩ := S.exists_section_family hT hfred hp hp' h J hv hξ Z hO₃
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO₁
  refine ⟨O₂ ×ˢ (N ∩ _), prod_mem_nhds hO₂ (inter_mem hN (eventually_ends_eq (d := d) hfin
    hv.isWhitneyDisk)), min δ ε, lt_min hδ hε, measure_mono_null ?_ hnull⟩
  rintro c ⟨hc, w, ⟨hwp, hw₁, hwN, hwends⟩, hnot⟩
  obtain ⟨hw𝒬, x', y', hdw⟩ := hpiece _ w hwp
  obtain ⟨rfl, rfl⟩ := hwends _ x' y' hdw
  obtain ⟨η, hη, hwη⟩ := hsec c (hc.trans_le (min_le_left _ _)) w.2 hwN hdw
  have hz : (c, w.1, η) ∈ B := hsub ⟨hball (mem_ball_zero_iff.2 (hc.trans_le (min_le_right _ _))),
    hsub' ⟨hw₁, hη⟩⟩
  obtain ⟨hz₁, hz₂⟩ := hBD hz
  obtain ⟨hG0, hreg⟩ := hcond (S.family J Z c) (w.1, η) hz₂ w.2 hw𝒬 hdw hwη
  refine ⟨(c, w.1, η), ⟨hz, Prod.ext (IsDiscBetween.stripMap_eq_zero
    (F := fun c => (S.family J Z c).1) h (S.isTamedPath _ (S.family J Z c).2).1 hdw hwη) hG0,
      fun hs => hnot (hreg ?_)⟩, rfl⟩
  rwa [hinr _ hz₁ hz₂] at hs

/-- The linearised equation and the conditions remain onto together along convergent discs. -/
theorem eventually_surjective_totalDeriv [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]
    (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {J₀ : 𝒥} {J : ℕ → 𝒥}
    (hJ : Tendsto J atTop (𝓝 J₀)) {u₀ : P × C(closedBall (0 : ℂ) 1, X)}
    {u : ℕ → P × C(closedBall (0 : ℂ) 1, X)} (hlim : Tendsto u atTop (𝓝 u₀))
    (h₀ : IsDiscBetween Tα Tβ J₀.1 x y u₀.2)
    (hu : ∀ᶠ n in atTop, IsDiscBetween Tα Tβ (J n).1 x y (u n).2) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u₀.2) {G : P × StripSections d p → F}
    {D : Set (P × StripSections d p)} (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D)
    (hmem : (u₀.1, ξ₀) ∈ D) (hsurj : Function.Surjective (totalDeriv Φ J₀.1 G (u₀.1, ξ₀))) :
    ∀ᶠ n in atTop, ∃ ξ, IsSectionOf Φ ρ ξ (u n).2 ∧ ((u n).1, ξ) ∈ D ∧
      Function.Surjective (totalDeriv Φ (J n).1 G ((u n).1, ξ)) := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ F
  have hJt : ∀ K : 𝒥, IsTamedPath Tα Tβ K.1 := fun K => S.isTamedPath _ K.2
  have hJ' := (continuous_subtype_val.tendsto J₀).comp hJ
  have hu₂ := (continuous_snd.tendsto u₀).comp hlim
  have hex : ∀ᶠ n in atTop, ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ (u n).2 := by
    filter_upwards [(hJ'.prodMk_nhds hu₂).eventually (hT.eventually_exists_section_mem (hJt J₀)
      (hfred _ J₀.2) h hp hp' h₀ hξ₀ univ_mem), hu] with n hn hd
    exact (hn (hJt _) hd).1
  set ξ : ℕ → StripSections d p := fun n =>
    if h : ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ (u n).2 then h.choose else ξ₀
  have hξ : ∀ᶠ n in atTop, IsSectionOf Φ ρ (ξ n) (u n).2 := hex.mono fun n h => by
    simp only [ξ, dif_pos h]
    exact h.choose_spec
  have ht := hT.tendsto_section (hJt J₀) (hfred _ J₀.2) h hp hp' h₀ hξ₀ (fun n => hJt (J n)) hJ'
    hu₂ hu hξ
  have hz : Tendsto (fun n => ((u n).1, ξ n)) atTop (𝓝 (u₀.1, ξ₀)) :=
    ((continuous_fst.tendsto u₀).comp hlim).prodMk_nhds ht
  have hlin := TR.tendsto_linearisation hp hp' h (fun n => (hJt (J n)).1) (hJt J₀).1
    (fun n => hT.isStripCoeff_const (hJt (J n)) h _) (hT.isStripCoeff_const (hJt J₀) h _) hJ'
    hξ₀.1 ht
  have hder := ((hG.continuousOn_fderiv_of_isOpen hD (by simp)).continuousAt
    (hD.mem_nhds hmem)).tendsto.comp hz
  filter_upwards [hξ, hz.eventually (hD.mem_nhds hmem), eventually_surjective_prod hlin hder
    (hfred J₀.1 J₀.2 x y u₀.2 h₀ Φ Ψ V W ρ R h ξ₀ hξ₀).finite_ker hsurj] with n h1 h2 h3
  exact ⟨ξ n, h1, h2, h3⟩

/-- **Generic regularity of discs with conditions.**  For a generic path of the stock the pairs of a
parameter and a disc in a closed part `𝒬` of the set `𝒬'` are regular, when every such pair has
conditions that hold on `𝒬'`, from a given set `𝒞`, and velocities that complete the range. -/
theorem exists_isGδ_dense_of_mem_conditions [BaireSpace 𝒥] [FirstCountableTopology 𝒥]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ F] (hp : 2 < p) (hp' : p ≠ ⊤) {N : ℕ}
    {e : X → EuclideanSpace ℝ (Fin N)} (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e)
    {𝒬 𝒬' : Set (P × C(closedBall (0 : ℂ) 1, X))} (hsub : 𝒬 ⊆ 𝒬')
    (h𝒬 : ∀ (J : ℕ → 𝒥) (J₀ : 𝒥) (v : ℕ → P × C(closedBall (0 : ℂ) 1, X)) (v₀),
      Tendsto J atTop (𝓝 J₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ 𝒬 ∧ ∃ x y, IsDiscBetween Tα Tβ (J n).1 x y (v n).2) →
      (∃ x y, IsDiscBetween Tα Tβ J₀.1 x y v₀.2) → v₀ ∈ 𝒬)
    {𝒞 : ∀ x y, Set (LocalConditions p F Tα Tβ 𝒥 𝒬' x y)}
    (hspan : ∀ J ∈ 𝒥, ∀ x y, ∀ v ∈ 𝒬, IsDiscBetween Tα Tβ J x y v.2 → (∃ z z', v.2 z ≠ v.2 z') →
      ∃ L ∈ 𝒞 x y, L.HasDirections vel J v) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ x y, ∀ v ∈ 𝒬, IsDiscBetween Tα Tβ J.1 x y v.2 →
      (∃ z z', v.2 z ≠ v.2 z') → ∃ L ∈ 𝒞 x y, L.IsRegularAt J.1 v := by
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space X := hemb.t2Space
  have : RegularSpace X := hemb.isInducing.regularSpace
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have hfin : (Tα ∩ Tβ).Finite := inter_comm Tβ Tα ▸ T.finite_inter
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  let Reg : 𝒥 → P × C(closedBall (0 : ℂ) 1, X) → Prop := fun J v =>
    ∃ x y, IsDiscBetween Tα Tβ J.1 x y v.2 ∧ ∃ L ∈ 𝒞 x y, L.IsRegularAt J.1 v
  let piece : ℕ → 𝒥 → Set (P × C(closedBall (0 : ℂ) 1, X)) := fun k J =>
    (closedBall 0 k.unpair.1 ×ˢ pieceSet Tα Tβ e (k.unpair.2 + 1) J.1) ∩ 𝒬
  have hpiece : ∀ k K, ∀ w ∈ piece k K, w ∈ 𝒬 ∧ ∃ x y, IsDiscBetween Tα Tβ K.1 x y w.2 :=
    fun k K w hw => ⟨hw.2, exists_isDiscBetween_of_mem_pieceSet hw.1.2⟩
  have hcpt : ∀ k, TR.IsSeqCompactFamily (piece k) := fun k J J₀ hJ u hu => by
    obtain ⟨φ, u₀, hφ, hu₀, hlim⟩ := hT.isSeqCompactFamily_pieceSet T S.isTamedPath (hk _) J J₀ hJ
      (fun n => (u n).2) fun n => (hu n).1.2
    obtain ⟨t, ht, ψ, hψ, hlim'⟩ := (isCompact_closedBall (0 : P) k.unpair.1).tendsto_subseq
      (x := fun n => (u (φ n)).1) fun n => (hu _).1.1
    have h1 := hlim'.prodMk_nhds (hlim.comp hψ.tendsto_atTop)
    exact ⟨φ ∘ ψ, (t, u₀), hφ.comp hψ, ⟨⟨ht, hu₀⟩, h𝒬 (J ∘ φ ∘ ψ) J₀ _ _
      (hJ.comp (hφ.comp hψ).tendsto_atTop) h1 (fun n => hpiece k _ _ (hu _))
      (exists_isDiscBetween_of_mem_pieceSet hu₀)⟩, h1⟩
  have hreg : ∀ k, TR.IsRegularityOpen (piece k) Reg := by
    rintro k J J₀ hJ u u₀ hu hu₀ hlim ⟨x, y, h₀, L, hL, ξ₀, hξ₀, hmem, hs⟩
    have hd : ∀ᶠ n in atTop, IsDiscBetween Tα Tβ (J n).1 x y (u n).2 := by
      filter_upwards [((continuous_snd.tendsto _).comp hlim).eventually
        (eventually_ends_eq (d := d) hfin h₀.isWhitneyDisk)] with n hn
      obtain ⟨x', y', hd⟩ := exists_isDiscBetween_of_mem_pieceSet (hu n).1.2
      obtain ⟨rfl, rfl⟩ := hn _ x' y' hd
      exact hd
    filter_upwards [hd, S.eventually_surjective_totalDeriv hT hfred hp hp' L.isDiscChart hJ hlim h₀
      hd hξ₀ L.isOpen_domain L.contDiffOn hmem hs] with n hn hξ using ⟨x, y, hn, L, hL, hξ⟩
  have hpert : ∀ (k : ℕ) (J : 𝒥), ∀ u ∈ piece k J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (Z : Fin m → Y), ↑Ys ⊆ range Z → ∀ v ∈ piece k J ∩ N,
        IsNullSingularAt (piece k) Reg (S.family J Z) v := by
    intro k J u hu
    obtain ⟨x, y, hd⟩ := exists_isDiscBetween_of_mem_pieceSet hu.1.2
    obtain ⟨L, hL, ξ₀, hξ₀, hmem, m₀, Z₀, hm, hdir⟩ :=
      hspan _ J.2 x y u hu.2 hd (exists_ne_of_mem_pieceSet (hk _) hu.1.2)
    obtain ⟨Ys, hev⟩ := S.exists_finset_surjective_totalMap hT hfred hp hp' L.isDiscChart J hd hξ₀
      L.isOpen_domain L.contDiffOn hmem hm hdir
    refine ⟨Ys, _, hev.and ((continuous_snd.tendsto u).eventually
      (eventually_ends_eq (d := d) hfin hd.isWhitneyDisk)), fun {m} Z hZ v hv => ?_⟩
    obtain ⟨hvp, hsurj, he⟩ := hv
    obtain ⟨x', y', hdv⟩ := exists_isDiscBetween_of_mem_pieceSet hvp.1.2
    obtain ⟨rfl, rfl⟩ := he _ x' y' hdv
    obtain ⟨ξ, hξ, hξD, hs⟩ := hsurj hdv
    exact S.isNullSingularAt_of_conditions hT hfred hfin hp hp' L.isDiscChart J hdv hξ
      L.isOpen_domain L.contDiffOn hξD Z (hs Z hZ) (fun K z hz w hw hdw hwz =>
        ⟨L.eq_zero K.1 K.2 z hz w (hsub hw) hdw hwz,
          fun h => ⟨_, _, hdw, L, hL, z.2, hwz, hz, h⟩⟩)
        (hpiece k)
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular
    (fun J {_} y => S.family J y)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.apply_zero)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.continuousAt) hcpt hreg hpert
  refine ⟨G, hGδ, hGd, fun J hJ x y v hv𝒬 hv hne => ?_⟩
  have hJt := S.isTamedPath _ J.2
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJt hv.left_mem hv.right_mem hv.isWhitneyDisk hv.isHolomorphicDisk
  obtain ⟨k, hk⟩ := exists_mem_pieceSet T.contMDiff hemb.injective hv.left_mem hv.right_mem hJt.1
    hv.isWhitneyDisk hv.isHolomorphicDisk hsm hends hne
  obtain ⟨n, hn⟩ := exists_nat_ge ‖v.1‖
  obtain ⟨x', y', hv', h⟩ := hG J hJ (Nat.pair n k) v ⟨⟨by simpa using hn, by simpa using hk⟩, hv𝒬⟩
  obtain ⟨rfl, rfl⟩ := hv'.ends_eq hv
  exact h

/-- The same for any conditions. -/
theorem exists_isGδ_dense_of_conditions [BaireSpace 𝒥] [FirstCountableTopology 𝒥]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ F] (hp : 2 < p) (hp' : p ≠ ⊤) {N : ℕ}
    {e : X → EuclideanSpace ℝ (Fin N)} (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e)
    {𝒬 𝒬' : Set (P × C(closedBall (0 : ℂ) 1, X))} (hsub : 𝒬 ⊆ 𝒬')
    (h𝒬 : ∀ (J : ℕ → 𝒥) (J₀ : 𝒥) (v : ℕ → P × C(closedBall (0 : ℂ) 1, X)) (v₀),
      Tendsto J atTop (𝓝 J₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ 𝒬 ∧ ∃ x y, IsDiscBetween Tα Tβ (J n).1 x y (v n).2) →
      (∃ x y, IsDiscBetween Tα Tβ J₀.1 x y v₀.2) → v₀ ∈ 𝒬)
    (hspan : ∀ J ∈ 𝒥, ∀ x y, ∀ v ∈ 𝒬, IsDiscBetween Tα Tβ J x y v.2 → (∃ z z', v.2 z ≠ v.2 z') →
      ∃ L : LocalConditions p F Tα Tβ 𝒥 𝒬' x y, L.HasDirections vel J v) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ x y, ∀ v ∈ 𝒬, IsDiscBetween Tα Tβ J.1 x y v.2 →
      (∃ z z', v.2 z ≠ v.2 z') →
        ∃ L : LocalConditions p F Tα Tβ 𝒥 𝒬' x y, L.IsRegularAt J.1 v := by
  simpa only [mem_univ, true_and] using S.exists_isGδ_dense_of_mem_conditions hT hfred hp hp' T hsub
    h𝒬 (𝒞 := fun _ _ => univ) (by simpa only [mem_univ, true_and] using hspan)

end IsPathStock

end SeidelSmith
