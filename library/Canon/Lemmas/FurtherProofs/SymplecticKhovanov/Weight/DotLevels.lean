/-
For almost every phase and height the discs with one pole and a dot are cut out transversally.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CentrePoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotSections

/-!
# Regular discs over the bigon with one pole and a dot

If the discs over translates of the bigon with a dot are cut out transversally, then for almost
every phase and height so are those with one pole of this phase and height, and for almost every
residue those with this residue, too.

## Main results

* `SeidelSmith.IsSuspension.ae_exists_isRegularAt_dots`: almost every phase and height is regular.
* `SeidelSmith.IsSuspension.ae_dotResidue`: almost every residue is regular.
* `SeidelSmith.IsSuspension.ae_hasRegularDots`: **all discs of the sum formula are regular.**
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ} {τ : ℝ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c₀ : ℂ}
  (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
  (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))
  (hs : ∀ q ∈ H.fibre c₀, Function.Surjective (H.form q))
include hA hf hO hL hs

/-- Near a disc over a translate of the bigon with one pole and a dot the four conditions and the
residue are together a mean. -/
theorem IsSuspension.exists_isGermAt_dotResidue {P : Set (ℝ × ℝ)} {x y w}
    (hw : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w)
    (hwP : w ∈ H.discs c₀ ∩ movedSections O f τ P) :
    ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2 + 1),
      h.IsGermAt {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u} (fun u => Fin.append
        (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) w := by
  have hf' := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  obtain ⟨hwH, ⟨a, s, r, -, hres, -⟩, θ, hθ⟩ := hwP
  obtain ⟨h, hh⟩ := (IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)).exists_isGermOff hf'
    hA.isAlmostComplexPath hw.isHolomorphicDisk hres
    ⟨((hres.eq_zero_iff a (Ioo_subset_Icc_self hres.re_mem)).2 rfl).1,
      (hθ.bigonPlace_eq ⟨Ioo_subset_Icc_self hres.re_mem, mem_univ _⟩).1⟩ (τ * Complex.I)
    (ContinuousLinearMap.pi ![Complex.imCLM, Complex.reCLM])
    (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM) (e := H.mean) rfl subset_rfl
    (PointCondition.isGermOff_mean hwH (hs _ hwH) _)
  have hgerm := (hh.isGermAt (isNearOff_nhds hf'.isClosed (hw.notMem_ends hL).1
    (hw.notMem_ends hL).2) (M := {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u})
      fun u hu => hu.isHolomorphicDisk).map
        (ContinuousLinearMap.pi fun i => .proj (![3, 4, 0, 2, 1] i))
  refine ⟨_, hgerm.1, hgerm.2.mono fun u hu => Eq.trans (funext fun i => ?_) hu⟩
  fin_cases i <;> rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [SecondCountableTopology X]
  [Finite ↥(restingSet L₀ ∩ movingSet F L₁)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} (hp : 2 < p) (hp' : p ≠ ⊤)
  (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- **For almost every phase and height** the conditions on the discs over translates of the bigon
with one pole and a dot are cut out transversally, if the discs with a dot are. -/
theorem IsSuspension.ae_exists_isRegularAt_dots
    (hreg : ∀ {x y w a r}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∃ θ, IsOverBigon θ w) → HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm w) a r →
        w ∈ H.discs c₀ → (∃ n, IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n) ∧
          H.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w) :
    ∀ᵐ c : Fin 2 → ℝ, ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ H.discs c₀ ∩ movedSections O ((1 + c 0 * Complex.I : ℂ) • f) (c 1) univ →
        ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
          h.IsGermAt {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u}
            (dotConditions H O ((1 + c 0 * Complex.I : ℂ) • f) (c 1)) w ∧
          h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w := by
  have key : ∀ x y : ↥(restingSet L₀ ∩ movingSet F L₁), ∀ᵐ c : Fin 2 → ℝ,
      ∀ w, IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w →
      w ∈ H.discs c₀ ∩ movedSections O ((1 + c 0 * Complex.I : ℂ) • f) (c 1) univ →
        ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
          h.IsGermAt {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y u}
            (dotConditions H O ((1 + c 0 * Complex.I : ℂ) • f) (c 1)) w ∧
          h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w := by
    intro x y
    by_cases hxy : x.1.2 = corners (true, false) ∧ y.1.2 = corners (true, true)
    swap
    · exact .of_forall fun c w hw hwP =>
        absurd (hwP.2.2.choose_spec.eq_corners_of_isWhitneyDisk hw.isWhitneyDisk) hxy
    set M₀ := {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w}
    set M := {w ∈ M₀ | H.mean.IsDefinedAt (stripForm w)} with hM
    have hnhds : ∀ w ∈ M, M ∈ 𝓝[M₀] w := fun w hw => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (MeanCondition.eventually_isDefinedAt hw.2))
    have hθ : ∀ w ∈ M₀, IsOverBigon (bigonTime w) w := fun w hw => hA.isOverBigon hw hxy.1 hxy.2
    have hz : ∀ q : ↥(restingSet L₀ ∩ movingSet F L₁), ¬(q.1.1 ∈ O ∧ f q.1.1 = 0) :=
      fun q => hL q (.inl q.2.1)
    have hae := (IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)).ae_exists_isRegularAt_level
      (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hp hp' hT hJ
      (PointCondition.hasFredholmDiscs_of_extendsLocally hT hJ hF hp hp') (hz x) (hz y) (M := M)
      (fun w hw => hw.1) (C := H.conditions) (L := .id ℝ _) (a₀ := PointCondition.parts c₀)
      (fun w hw a r h => ⟨⟨((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl).1,
        ((hθ w hw.1).bigonPlace_eq ⟨Ioo_subset_Icc_self h.re_mem, mem_univ _⟩).1⟩,
          fun hwc e he => ?_⟩)
      (fun w hw => ⟨H.mean, rfl, subset_rfl, hw.2, fun _ _ => .of_forall fun _ _ =>
        PointCondition.value_mean.symm⟩) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 0 → ℝ))
    · refine hae.mono fun c hc w hw ⟨hwH, hwP⟩ => ?_
      have hwM : w ∈ M := ⟨hw, PointCondition.isDefinedAt_mean.2 ⟨hwH.1, hs _ hwH⟩⟩
      obtain ⟨h, hh, hr⟩ := hc w ⟨hwM, hwP.1⟩ (congrArg PointCondition.parts hwH.2)
        (Subsingleton.elim _ _)
      have hg := hh.map ((swapForm 2 2).comp (phaseForm (.id ℝ _) (c 0) (c 1)))
      refine ⟨_, ⟨hg.1, ?_⟩, hr _ _ fun b =>
        ⟨firstForm 2 2 b, Fin.append (lastForm 2 2 b) 0, fun z h1 h2 => ?_⟩⟩
      · filter_upwards [hg.2.filter_mono (nhdsWithin_le_of_mem (hnhds w hwM))] with u hu
        rw [← hu, ContinuousLinearMap.comp_apply, phaseForm_poleValues, swapForm_append]
        rfl
      · rw [phaseForm_apply] at h2
        rw [ContinuousLinearMap.comp_apply, phaseForm_apply, swapForm_append]
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]
          exact congrFun h1 i
        · rw [Fin.append_right]
          exact (Fin.append_left _ _ i).symm.trans ((congrFun h2 i).trans (Fin.append_left _ _ i))
    · have hwH : w ∈ H.discs c₀ := ⟨(PointCondition.isDefinedAt_mean.1 hw.2).1,
        Complex.ext (congrFun hwc 0) (congrFun hwc 1)⟩
      obtain ⟨⟨n, hn⟩, hr⟩ := hreg hw.1 ⟨_, hθ w hw.1⟩ h hwH
      set φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y :=
        Quot.mk _ ⟨w, hw.1.isWhitneyDisk⟩
      have hφ := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 y.2 (φ := φ)
      have hMφ := nhdsWithin_le_of_mem (nhdsWithin_mono w (fun u hu => (hφ.1 hu).1) (hnhds w hw))
      exact MeanCondition.IsGermAt.isRegularAt hT hJ
        (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2 φ) (hφ.2 ⟨hw.1, rfl⟩) hn (h := H.mean)
        (G := H.conditions)
        ⟨hw.2, .of_forall fun _ => PointCondition.value_mean.symm⟩ ⟨he.1, he.2.filter_mono hMφ⟩
        (hr.mean hwH.1)
  exact (ae_all_iff.2 fun x => ae_all_iff.2 fun y => key x y).mono fun c hc x y w hw =>
    hc ⟨x, hw.left_mem⟩ ⟨y, hw.right_mem⟩ w hw

/-- **Almost every residue is regular.**  If the four conditions are cut out transversally, then for
almost every number so are they together with the residue at the discs with this residue. -/
theorem IsSuspension.ae_dotResidue
    (hreg : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ H.discs c₀ ∩ movedSections O f τ univ →
        (∃ n, IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n) ∧
        ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
          h.IsGermAt {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u}
            (dotConditions H O f τ) w ∧
          h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w) :
    ∀ᵐ δ : ℝ, ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ H.discs c₀ ∩ movedSections O f τ univ → sectionResidue O f w = δ →
        ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2 + 1),
          h.IsGermAt {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u} (fun u =>
            Fin.append (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) w ∧
          h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w := by
  have hM := fun {u} {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 y.2 (φ := φ)
  have key : ∀ x y : ↥(restingSet L₀ ∩ movingSet F L₁), ∀ᵐ δ : ℝ, _ := fun x y =>
    ae_exists_isRegularAt_of_isCutOut (a := x) (a' := y) (f := sectionResidue O f) hp hp' hα hβ hT
      hJ hF (fun φ => hA.isCutOut_dots (τ := τ) hf hO hL hs isOpen_univ φ) (fun φ w hw => by
        obtain ⟨hn, h, hh, hr⟩ := hreg (hM.1 hw.2).1 hw.1
        exact ⟨hn, h, ⟨hh.1, hh.2.filter_mono (nhdsWithin_mono w fun u hu => (hM.1 hu).1)⟩, hr⟩)
      fun φ w hw => by
        obtain ⟨h, hh⟩ := hA.exists_isGermAt_dotResidue hf hO hL hs (hM.1 hw.2).1 hw.1
        exact ⟨h, hh.1, hh.2.filter_mono (nhdsWithin_mono w fun u hu => (hM.1 hu).1)⟩
  refine (ae_all_iff.2 fun x => ae_all_iff.2 fun y => key x y).mono fun δ hδ x y w hw hwP hwδ => ?_
  obtain ⟨x, rfl⟩ : ∃ q : ↥(restingSet L₀ ∩ movingSet F L₁), q = x := ⟨⟨x, hw.left_mem⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ q : ↥(restingSet L₀ ∩ movingSet F L₁), q = y := ⟨⟨y, hw.right_mem⟩, rfl⟩
  set φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y :=
    Quot.mk _ ⟨w, hw.isWhitneyDisk⟩
  have hφ := hM.2 ⟨hw, (rfl : _ = φ)⟩
  obtain ⟨h, hh⟩ := hA.exists_isGermAt_dotResidue hf hO hL hs hw hwP
  obtain ⟨g, hg, hr⟩ := hδ x y φ w ⟨hwP, hφ⟩ hwδ
  obtain ⟨n, hn⟩ := (hreg hw hwP).1
  exact ⟨h, hh, hg.isRegularAt hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2 φ) hφ hn
    ⟨hh.1, hh.2.filter_mono (nhdsWithin_mono w fun u hu => (hM.1 hu).1)⟩ hr⟩

/-- **The discs over translates of the bigon with one pole and a dot are regular** for almost every
phase, height and residue, if those with a dot are.  Where a pole is a limit of points that satisfy
the condition, one of countably many pairs of functions shall vanish that are cut out transversally
on the centres of discs. -/
theorem IsSuspension.ae_hasRegularDots
    {deg : X × PlanePair → ℤ} {I : Set ℝ} {ι : Type*} [Countable ι]
    {g : ι → Fin 2 → PointCondition (d + (1 + 1)) (X × PlanePair)}
    (hH : ∀ q ∈ closure (H.fibre c₀), ¬(q.1 ∈ O ∧ f q.1 = 0) → q ∈ H.fibre c₀)
    (hI : ∀ τ ∈ I, ∀ q ∈ closure (H.fibre c₀), q.1 ∈ O → f q.1 = 0 →
      q.2 = (rightCorner, stripForm planeBigon (1 / 2, τ)) → ∃ i, ∀ k, q ∈ (g i k).fibre 0)
    (hg : ∀ {x y w} i, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∃ θ, IsOverBigon θ w) → (∀ k, stripForm w PointCondition.centre ∈ (g i k).fibre 0) →
        PointCondition.AreRegularAt (g i) p (restingSet L₀) (movingSet F L₁) A x y w)
    (hidx : ∀ {x y w a r}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∃ θ, IsOverBigon θ w) → HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm w) a r →
        ∃ n : ℕ, (n : ℤ) = deg x - deg y + 2 ∧
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n)
    (hreg : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∃ θ, IsOverBigon θ w) → w ∈ H.discs c₀ →
        H.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w)
    (hcorner : ∀ {x y v}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y v →
      v ∈ H.discs c₀ ∩ cornerDiscs O f →
        (∃ n : ℕ, (n : ℤ) = deg x - deg y ∧
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y v n) ∧
          H.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y v) :
    ∀ᵐ c : Fin 2 → ℝ, c 1 ∈ I → ∀ᵐ δ : ℝ, ∀ s₀ s₁ : ℝ,
      (∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w → deg x - deg y ≤ 3 →
        w ∈ H.discs c₀ ∩
          movedSections O ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Icc s₀ s₁ ×ˢ Ici δ) →
          w ∈ movedSections O ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Ioo s₀ s₁ ×ˢ Ici δ)) →
      HasRegularDots p A (restingSet L₀) (movingSet F L₁) deg O ((1 + c 0 * Complex.I : ℂ) • f)
        (c 1) δ s₀ s₁ H c₀ := by
  have hfred := PointCondition.hasFredholmDiscs_of_extendsLocally hT hJ hF hp hp'
  have h1 := hA.ae_exists_isRegularAt_dots hf hO hL hs hp hp' hα hβ hT hJ hF
    fun {x y w a r} hw hθ h hwH => ⟨(hidx hw hθ h).imp fun n hn => hn.2, hreg hw hθ hwH⟩
  have h2 := ae_all_iff.2 fun i => hA.ae_le_index (g := g i) hf hO hp hp' hT hJ hfred
    (fun x hx => hL x (.inl hx.1)) (hg i)
  filter_upwards [h1, h2] with c hc hc' hcI
  have hc0 := one_add_mul_I_ne_zero (c 0)
  have hzero : ∀ x, ((1 + c 0 * Complex.I : ℂ) • f) x = 0 ↔ f x = 0 := fun x => by simp [hc0]
  set f' := (1 + c 0 * Complex.I : ℂ) • f with hf'
  have hidx' : ∀ {x y w P}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ movedSections O f' (c 1) P → ∃ n : ℕ, (n : ℤ) = deg x - deg y + 2 ∧
        IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n := by
    rintro x y w P hw ⟨⟨a, s, r, -, h, -⟩, hθ⟩
    exact hidx hw hθ (h.of_const_smul (f := f ∘ Prod.fst) hc0)
  have h3 := hA.ae_dotResidue (τ := c 1) (fun r => (hf r).const_smul hc0) hO
    (fun q hq h => hL q hq ⟨h.1, (hzero _).1 h.2⟩) hs hp hp' hα hβ hT hJ hF fun {x y w} hw hwP =>
      ⟨(hidx' hw hwP.2).imp fun n hn => hn.2, hc hw hwP⟩
  refine h3.mono fun δ hδ s₀ s₁ hB => {
    surjective_form := hs
    mem_discs := fun {x y v} hv hxy hvH hvP => ?_
    exists_index := fun {x y w} hw hwP => hidx' hw hwP
    exists_isRegularAt := fun {x y w} hw _ hwP =>
      hc hw ⟨hwP.1, movedSections_mono (subset_univ _) hwP.2⟩
    exists_isRegularAt_residue := fun {x y w} hw _ hwP => ?_
    mem_of_le := fun {x y w} => hB
    isRegularAt_corner := fun {x y v} hv hvP =>
      hcorner hv ⟨hvP.1, hvP.2.1, fun z h => hvP.2.2 z ⟨h.1, (hzero _).2 h.2⟩⟩ }
  · by_cases hq : (stripForm v PointCondition.centre).1 ∈ O ∧
      f (stripForm v PointCondition.centre).1 = 0
    swap
    · exact hH _ hvH hq
    exfalso
    rcases hvP with hvP | hvP
    · obtain ⟨⟨a, s, r, -, h, hgs⟩, θ, hθ⟩ := id hvP
      have hcentre : Complex.equivRealProdCLM (1 / 2) = PointCondition.centre := by
        ext <;> norm_num [PointCondition.centre]
      obtain rfl := (h.eq_zero_iff (1 / 2) (by norm_num)).1
        (by simpa only [SymplecticKhovanov.planeForm, Function.comp_apply, hcentre, hzero,
          mem_preimage] using hq)
      have hθc : θ = c 1 := by
        rw [← hθ.bigonTime_eq, bigonTime, ← hcentre, hgs]
        simp
      obtain ⟨i, hi⟩ := hI (c 1) hcI _ hvH hq.1 hq.2
        ((hθ _ PointCondition.centre_mem_strip).trans (by
          rw [hθc, PointCondition.centre, zero_add]))
      obtain ⟨n, hn, hr⟩ := hidx' hv hvP
      have h4 := hc' i hv hi (movedSections_mono (subset_univ _) hvP) hr
      rw [Fintype.card_fin] at h4
      omega
    · refine hvP.2 (StripPath.stripPoint (0, ⟨1 / 2, by norm_num⟩)) ?_
      rw [show v _ = _ from StripPath.stripArc_eq_stripForm v 0 ⟨1 / 2, by norm_num⟩]
      exact ⟨hq.1, (hzero _).2 hq.2⟩
  · have h4 : w ∈ movedSections O f' (c 1) (Icc s₀ s₁ ×ˢ (univ ∩ {δ})) := by
      rw [univ_inter]
      exact hwP.2
    exact hδ hw ⟨hwP.1, movedSections_mono (subset_univ _) hwP.2⟩
      ((setOf_movedSections _ _ _).superset h4).2

end SeidelSmith
