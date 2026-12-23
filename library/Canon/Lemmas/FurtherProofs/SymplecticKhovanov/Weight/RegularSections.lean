/-
For almost every phase and height the discs over the bigon with one pole are cut out transversally.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonTime
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits

/-!
# Regular discs over the bigon with one pole

The residue along a disc and the place of the pole on the bigon do not change if the disc is
translated in time, but the time of the disc does.  So for almost every phase and height all three
conditions on the discs over the bigon with one pole are cut out transversally.

## Main results

* `SeidelSmith.HasResidue.translate`: the pole of a translate.
* `SeidelSmith.IsSuspension.isOverBigon`, `SeidelSmith.IsOverBigon.eq_corners_of_isWhitneyDisk`: the
  discs over the bigon are those between its corners.
* `SeidelSmith.IsSuspension.ae_exists_isRegularAt`: almost every phase and height is regular.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Translate

variable {X : Type*} [TopologicalSpace X] {O : Set X} {f : X → ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
  {a r : ℂ}

/-- The pole of a translate. -/
theorem HasResidue.translate (h : HasResidue O f (stripForm u) a r) (t : ℝ) :
    HasResidue O f (stripForm (FloerAnalysis.translate t u)) (a - t * Complex.I) r := by
  have key : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → stripForm (FloerAnalysis.translate t u)
      (Complex.equivRealProdCLM z) = stripForm u (Complex.equivRealProdCLM (z + t * Complex.I)) :=
    fun z hz => (NICE.stripForm_translate t u (q := Complex.equivRealProdCLM z)
      ⟨hz, mem_univ _⟩).trans (congrArg _ (Prod.ext (by simp) (by simp)))
  have hre : ∀ z : ℂ, (z + t * Complex.I).re = z.re := fun z => by simp
  refine ⟨by simpa using h.re_mem, fun z hz => ?_, h.ne_zero, ?_⟩
  · rw [eq_sub_iff_add_eq, ← h.eq_zero_iff _ (by rwa [hre]), SymplecticKhovanov.planeForm,
      SymplecticKhovanov.planeForm, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, key z hz]
  · have h1 : HasDerivAt (fun z => SymplecticKhovanov.planeForm f (stripForm u) (z + t * Complex.I))
        r⁻¹ (a - t * Complex.I) := by
      refine HasDerivAt.comp_add_const _ _ ?_
      rw [sub_add_cancel]
      exact h.hasDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show (a - t * Complex.I).re ∈ Ioo (0 : ℝ) 1 by simpa using h.re_mem)] with z hz
    exact congrArg f (key z (Ioo_subset_Icc_self hz))

/-- The residues along a disc do not change under translation. -/
theorem HasResidue.residueAlong_translate (h : HasResidue O f (stripForm u) a r) (t : ℝ)
    (p : X → ℂ) : residueAlong O f p (stripForm (FloerAnalysis.translate t u)) =
      residueAlong O f p (stripForm u) := by
  rw [h.residueAlong_eq, (h.translate t).residueAlong_eq, NICE.stripForm_translate t u
    (q := Complex.equivRealProdCLM (a - t * Complex.I))
      ⟨by simpa using Ioo_subset_Icc_self h.re_mem, mem_univ _⟩]
  congr 3
  exact Prod.ext (by simp) (by simp)

end Translate

section Bigon

variable {X : Type*} [TopologicalSpace X] {v : C(closedBall (0 : ℂ) 1, X × PlanePair)} {θ : ℝ}

/-- A disc over the bigon leaves the region of rest. -/
theorem IsOverBigon.exists_notMem_restRegion (hv : IsOverBigon θ v) :
    ∃ z, (v z).2 ∉ restRegion := by
  have hq : ((1 / 2 : ℝ), -θ) ∈ HeegaardFloer.strip := ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  refine ⟨StripPath.stripPoint (-θ, ⟨1 / 2, hq.1⟩), ?_⟩
  have h1 := position_planeBigon (q := (1 / 2, -θ + θ)) ⟨hq.1, mem_univ _⟩
  rw [show v _ = stripForm v (1 / 2, -θ) from StripPath.stripArc_eq_stripForm v (-θ) ⟨1 / 2, hq.1⟩,
    hv _ hq, restRegion, mem_ofPred_eq, h1, show position rightCorner = 1 / 2 from
      position_corner true]
  norm_num

/-- The ends of a disc over the bigon. -/
theorem IsOverBigon.eq_corners_of_isWhitneyDisk {Tα Tβ : Set (X × PlanePair)} {x y : X × PlanePair}
    (hv : IsOverBigon θ v) (hw : IsWhitneyDisk Tα Tβ x y v) :
    x.2 = corners (true, false) ∧ y.2 = corners (true, true) := by
  have hq (t : ℝ) : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  have hlim {l : Filter ℝ} {l' : Filter (ℝ × ℝ)} {p : X × PlanePair} {ζ : puncturedPlane} [l.NeBot]
      (h₀ : Tendsto (fun t : ℝ => ((0 : ℝ), t)) l l')
      (h₁ : Tendsto (fun t : ℝ => ((0 : ℝ), t + θ)) l l') (h : Tendsto (stripForm v) l' (𝓝 p))
      (h' : Tendsto (stripForm planeBigon) l' (𝓝 ζ)) : p.2 = (rightCorner, ζ) :=
    tendsto_nhds_unique ((continuous_snd.tendsto _).comp (h.comp h₀))
      ((tendsto_const_nhds.prodMk_nhds (h'.comp h₁)).congr fun t => (hv _ (hq t)).symm)
  have hbot (s : ℝ) : Tendsto (fun t : ℝ => ((0 : ℝ), t + s)) atBot GLUB.stripBot :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_atBot_add_const_right _ _ tendsto_id),
      tendsto_principal.2 (.of_forall fun t => hq _)⟩
  have htop (s : ℝ) : Tendsto (fun t : ℝ => ((0 : ℝ), t + s)) atTop GLUB.stripTop :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ _ tendsto_id),
      tendsto_principal.2 (.of_forall fun t => hq _)⟩
  exact ⟨hlim (by simpa using hbot 0) (hbot θ) (GLUB.tendsto_stripForm_atBot hw)
    (GLUB.tendsto_stripForm_atBot isWhitneyDisk_planeBigon), hlim (by simpa using htop 0) (htop θ)
    (GLUB.tendsto_stripForm_atTop hw) (GLUB.tendsto_stripForm_atTop isWhitneyDisk_planeBigon)⟩

end Bigon

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X}
  {u : C(closedBall (0 : ℂ) 1, X × PlanePair)} {x y : X × PlanePair} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Between the corners of the bigon all discs lie over its translates. -/
theorem IsSuspension.isOverBigon (hA : IsSuspension K O' A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) (hx : x.2 = corners (true, false))
    (hy : y.2 = corners (true, true)) : IsOverBigon (bigonTime u) u := by
  obtain ⟨w, v, rfl, -, hv⟩ := hA.exists_prodMk_bigon (x := x.1) (y := y.1)
    (by rwa [← hx, ← hy, Prod.mk.eta, Prod.mk.eta])
  intro q hq
  rw [← hv q hq]
  unfold stripForm diskExtension
  split <;> rfl

/-- **For almost every phase and height** the three conditions on the discs over the bigon with one
pole are cut out transversally, if the discs over the bigon are regular. -/
theorem IsSuspension.ae_exists_isRegularAt [T2Space X] [SecondCountableTopology X]
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
    (hfred : HasFredholmDiscs p (restingSet L₀) (movingSet F L₁) A)
    (hc : (restingSet L₀ ∩ movingSet F L₁).Countable)
    (hz : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ¬(x.1 ∈ O ∧ f x.1 = 0))
    (hreg : ∀ x y w θ, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w → IsOverBigon θ w →
      IsRegularDisc p A (restingSet L₀) (movingSet F L₁) x y w) :
    ∀ᵐ c : Fin 2 → ℝ, ∀ x y w θ, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      IsOverBigon θ w → w ∈ poleDiscs (Prod.fst ⁻¹' O)
        (((1 + c 0 * Complex.I : ℂ) • f) ∘ Prod.fst) bigonPlace (c 1) univ →
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
        h.IsGermAt {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w}
          (sectionConditions O ((1 + c 0 * Complex.I : ℂ) • f) (c 1)) w ∧
        h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w := by
  have key : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ y ∈ restingSet L₀ ∩ movingSet F L₁,
      ∀ᵐ c : Fin 2 → ℝ, ∀ w θ, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      IsOverBigon θ w → w ∈ poleDiscs (Prod.fst ⁻¹' O)
        (((1 + c 0 * Complex.I : ℂ) • f) ∘ Prod.fst) bigonPlace (c 1) univ →
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
        h.IsGermAt {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w}
          (sectionConditions O ((1 + c 0 * Complex.I : ℂ) • f) (c 1)) w ∧
        h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w := by
    intro x hx y hy
    by_cases hxy : x.2 = corners (true, false) ∧ y.2 = corners (true, true)
    swap
    · exact .of_forall fun c w θ hw hθ =>
        absurd (hθ.eq_corners_of_isWhitneyDisk hw.isWhitneyDisk) hxy
    set M := {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w} with hM
    have hθ : ∀ w ∈ M, IsOverBigon (bigonTime w) w := fun w hw => hA.isOverBigon hw hxy.1 hxy.2
    have hg := IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)
    have hf' := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
    refine (hg.ae_exists_isRegularAt hf' hp hp' hT hJ hfred (hz x hx) (hz y hy) (M := M)
      (fun w hw => hw) (fun w hw a r h => ⟨hreg x y w _ hw (hθ w hw), ((h.eq_zero_iff a
        (Ioo_subset_Icc_self h.re_mem)).2 rfl).1, ((hθ w hw).bigonPlace_eq
          ⟨Ioo_subset_Icc_self h.re_mem, mem_univ _⟩).1⟩) (fun w hw => exists_isGermOff_bigonTime
            ((hθ w hw).bigonPlace_eq PointCondition.centre_mem_strip).1 _)
              (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 0 → ℝ))).mono fun c hc w θ hwM hwθ hw => ?_
    obtain ⟨h, hh, hr⟩ := hc w ⟨hwM, hw⟩ (Subsingleton.elim _ _)
    obtain ⟨a, s, r, -, hres, -⟩ := hw
    replace hres := hres.of_const_smul (f := f ∘ Prod.fst) (one_add_mul_I_ne_zero (c 0))
    have hgerm := hh.map (phaseForm (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) (c 0) (c 1))
    simp only [phaseForm_poleValues] at hgerm
    refine ⟨_, hgerm, ?_⟩
    set e : Fin (2 + 2 + 1) → ℝ := Fin.append (Fin.append (Complex.basisOneI.equivFunL 0)
      (Complex.basisOneI.equivFunL 0)) ![1] with he
    have htr : Tendsto (fun t => translate t w) (𝓝 0) (𝓝[M] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => hwM.translate hJ.1 t⟩
      have h1 : Tendsto (fun t => translate t w) (𝓝 0) (𝓝 (translate 0 w)) :=
        (continuous_comp_diskShift.tendsto ((0 : ℝ), w)).comp
          (tendsto_id.prodMk_nhds tendsto_const_nhds)
      rwa [FarFloer.Signs.translate_zero_eq] at h1
    have hval : HasDerivAt (fun t : ℝ => h.value (stripForm (translate t w))) e 0 := by
      set P := poleValues (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace (fun u => ![bigonTime u]) w
        with hP
      refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => P + t • e) ?_ ?_
      · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add P
      · filter_upwards [htr.eventually hh.2] with t ht
        rw [← ht, poleValues, hres.residueAlong_translate, hres.residueAlong_translate,
          ((hθ w hwM).translate t).bigonTime_eq]
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
            simp only [hP, poleValues, e, Pi.add_apply, Pi.smul_apply, Fin.append_left,
              Fin.append_right] <;> simp
        · simp [hP, poleValues, e]
    refine h.isRegularAt_map_of_translate hp hp' hT hJ hwM hh.1 hr hval ?_
      (ℓ := .proj (Fin.natAdd (2 + 2) 0)) (fun z => ?_) ?_
    · rw [phaseForm_apply, splitValues_append]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
      rw [Fin.append_left]
      fin_cases i <;> simp
    · rw [phaseForm_apply, phaseForm_apply]
      funext i
      fin_cases i <;> rfl
    · change e (Fin.natAdd (2 + 2) 0) ≠ 0
      rw [he, Fin.append_right]
      simp
  have h1 := (ae_ball_iff hc).2 fun x hx => (ae_ball_iff hc).2 fun y hy => key x hx y hy
  exact h1.mono fun c h x y w θ hw => h x hw.left_mem y hw.right_mem w θ hw

end SeidelSmith
