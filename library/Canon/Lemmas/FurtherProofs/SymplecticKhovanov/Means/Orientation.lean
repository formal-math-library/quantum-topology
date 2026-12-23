/-
Discs cut out by one condition less than their index are an oriented one-manifold.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateAgree
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SameSlope
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SectionInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules

/-!
# The orientation of discs cut out by conditions

Let transverse conditions, one less than the index, cut out a set of discs.  Near each of its discs
one more mean is a coordinate, and the order that it gives depends only on the sign of its
derivative together with those of the conditions.  So the means with the sign one orient the set.

## Main results

* `SeidelSmith.IsCutOut.exists_positiveCoordinate`: a positive coordinate near a disc.
* `SeidelSmith.IsCutOut.isOrientingFamily_positiveCoordinates`: the orientation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {ξ : StripSections d p}
  {w : C(closedBall (0 : ℂ) 1, X)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The opposite of the last condition gives the opposite sign. -/
theorem HasFieldSign.neg_last {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ}
    {Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w (fun v => Fin.append (Λ v) (Λ' v)) ε) :
    HasFieldSign o J φ w (fun v => Fin.append (Λ v) (-Λ' v)) (-ε) := by
  have h1 := h.mulVec (Matrix.diagonal (Fin.append (fun _ => 1) fun _ => -1))
  convert h1 using 1
  · funext v i
    rw [Matrix.mulVec_diagonal]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · simp [Matrix.det_diagonal, Fin.prod_univ_add]

/-- A matrix that replaces the last coordinate by a linear form. -/
theorem exists_matrix_replace_last (b : Fin (k + 1) → ℝ) :
    ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, B.det = b (Fin.natAdd k 0) ∧
      ∀ (x : Fin k → ℝ) (y : Fin 1 → ℝ),
        B.mulVec (Fin.append x y) = Fin.append x fun _ => b ⬝ᵥ Fin.append x y := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i =>
    Fin.addCases (fun i => Pi.single (Fin.castAdd 1 i) 1) (fun _ => b) i
  have h1 (i : Fin k) : B (Fin.castAdd 1 i) = Pi.single (Fin.castAdd 1 i) 1 := by simp [B]
  have h2 (i : Fin 1) : B (Fin.natAdd k i) = b := by simp [B]
  refine ⟨B, ?_, fun x y => funext fun i => ?_⟩
  · rw [Matrix.det_of_isLowerTriangular B fun i j hij => ?_, Fin.prod_univ_add]
    · simp [h1, h2]
    · replace hij : i < j := hij
      revert hij
      refine Fin.addCases (fun i hij => ?_) (fun i hij => ?_) i
      · rw [h1, Pi.single_eq_of_ne hij.ne']
      · rw [Fin.lt_def, Fin.val_natAdd] at hij
        omega
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Matrix.mulVec, h1]
    · simp [Matrix.mulVec, h2]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A function that is a mean near a disc is the same mean near the discs nearby. -/
theorem MeanCondition.IsGermAt.eventually {h : MeanCondition d X k}
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hh : h.IsGermAt M G w) :
    ∀ᶠ u in 𝓝[M] w, h.IsGermAt M G u :=
  (eventually_nhdsWithin_of_eventually_nhds (eventually_isDefinedAt hh.1)).and
    (eventually_eventually_nhdsWithin.2 hh.2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The derivatives of two means at the sections of a chart family, near a disc where they are
defined, are continuous in the section. -/
theorem MeanCondition.exists_continuousAt_slopes {l : ℕ} (h : MeanCondition d X k)
    (g : MeanCondition d X l) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    (hh : h.IsDefinedAt (stripForm w)) (hg : g.IsDefinedAt (stripForm w)) :
    ∃ E : StripSections d p → StripSections d p →L[ℝ] Fin (k + l) → ℝ, ContinuousAt E ξ ∧
      ∀ᶠ η in 𝓝 ξ, ∀ v : C(closedBall (0 : ℂ) 1, X), IsSectionOf Φ ρ η v →
        ∀ ζ : StripSections d p, E η ζ = Fin.append
          (h.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep ζ q))
          (g.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep ζ q)) := by
  obtain ⟨hO, hs, hd⟩ := h.contDiffOn_value hp hp' hc
  obtain ⟨hO', hs', hd'⟩ := g.contDiffOn_value hp hp' hc
  let A : (Fin k → ℝ) × (Fin l → ℝ) →L[ℝ] Fin (k + l) → ℝ := ContinuousLinearMap.pi <|
    Fin.addCases (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
      fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hA (x : Fin k → ℝ) (y : Fin l → ℝ) : A (x, y) = Fin.append x y := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [A]
  have h1 := hO.mem_nhds (hh.section_mem hc hξ)
  have h1' := hO'.mem_nhds (hg.section_mem hc hξ)
  refine ⟨fun η => A.comp ((fderiv ℝ (fun η : StripSections d p =>
    h.value fun q => Φ (q, CR.rep η q)) η).prod (fderiv ℝ (fun η : StripSections d p =>
      g.value fun q => Φ (q, CR.rep η q)) η)), ?_, ?_⟩
  · refine continuousAt_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (ContinuousAt.prodMk ?_ ?_))
    · exact (hs.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt h1
    · exact (hs'.continuousOn_fderiv_of_isOpen hO' (by simp)).continuousAt h1'
  · filter_upwards [h1, h1'] with η hη hη' v hv ζ
    refine (hA _ _).trans (congrArg₂ Fin.append ?_ ?_)
    · exact (hd η hη ζ).trans (h.slope_congr
        (fun q hq => (hv.2 q (h.support_subset_strip hq)).symm) fun _ _ => rfl)
    · exact (hd' η hη' ζ).trans (g.slope_congr
        (fun q hq => (hv.2 q (g.support_subset_strip hq)).symm) fun _ _ => rfl)

section Rules

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- The derivatives of conditions and of one more mean that have a sign other than zero complete
the linearised equation to a bijection. -/
theorem bijective_of_hasFieldSign {h : MeanCondition d X k} {g : MeanCondition d X 1}
    (hh : h.IsDefinedAt (stripForm w)) (hg : g.IsDefinedAt (stripForm w))
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    (hs : Function.Surjective (linearisation Φ J ξ)) {ε : ℤ} (hε : ε ≠ 0)
    (hsign : HasFieldSign o J φ w (fun v =>
      Fin.append (h.slope (stripForm w) v) (g.slope (stripForm w) v)) ε) :
    Function.Bijective fun v : StripSections d p => (linearisation Φ J ξ v,
      (h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)),
      g.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) := by
  obtain ⟨Lh, -, hLh⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  have hb := HasFieldSign.bijective hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ) hc hw
    hξ hsign hε
  simp only [← hLh, ← hLg] at hb ⊢
  exact (bijective_prod_iff_ker (D := (linearisation Φ J ξ).toLinearMap) hs
    (Lh.toLinearMap.prod Lg.toLinearMap)).2
      ((Function.Bijective.of_comp_iff' (Fin.appendEquiv k 1).bijective _).1 hb)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A section in the kernel at a disc that is not zero is not zero at an inner point. -/
theorem exists_fibreDeriv_ne_zero (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    {η : StripSections d p} (hη : η ≠ 0) : ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q) ≠ 0 := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  by_contra! h0
  have h1 : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), CR.rep η q = 0 := fun q hq => by
    have h2 : (Transverse.chartRep Φ J (CR.rep ξ)).coframe q
        (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q)) = CR.rep η q := DFunLike.congr_fun
      ((hS.isOver_chartRep hc hw hξ).2.1 q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩).2 (CR.rep η q)
    rw [← h2, h0 q hq, map_zero]
  refine hη (Orientation.eq_zero_of_rep (funext fun q => ?_))
  by_cases hq : q ∈ HeegaardFloer.strip
  · refine EqOn.of_subset_closure (g := 0) h1 (CR.continuousOn_rep η) continuousOn_const
      (prod_mono_left Ioo_subset_Icc_self) ?_ hq
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  · exact CR.rep_of_notMem _ hq

/-- **Another last condition.**  Let conditions with one more have a sign at a disc.  Where they
vanish, any other condition is a multiple of the last one, and taken in its place it changes the
sign by the sign of the factor. -/
theorem HasFieldSign.exists_last (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    {Λ Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ} {g g' : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ} {ε : ℤ}
    (hε : ε ≠ 0) (h : HasFieldSign o J φ w (fun v => Fin.append (Λ v) (g v)) ε)
    {L : StripSections d p →ₗ[ℝ] Fin k → ℝ} {l l' : StripSections d p →ₗ[ℝ] Fin 1 → ℝ}
    (hL : ∀ v, L v = Λ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hL' : ∀ v, linearisation Φ J ξ v = 0 →
      L v = Λ' fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hl : ∀ v, l v = g fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hl' : ∀ v, l' v = g' fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) :
    ∃ b : ℝ, HasFieldSign o J φ w (fun v => Fin.append (Λ' v) (g' v))
        ((SignType.sign b : ℤ) * ε) ∧
      ∀ η, linearisation Φ J ξ η = 0 → L η = 0 → l' η 0 = l η 0 * b := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hb := HasFieldSign.bijective hT hJ hS hc hw hξ h hε
  simp only [← hL, ← hl] at hb
  let A : StripSections d p →ₗ[ℝ] Fin (k + 1) → ℝ := LinearMap.pi <|
    Fin.addCases (fun i => (LinearMap.proj i).comp L) fun i => (LinearMap.proj i).comp l
  have hA (v) : A v = Fin.append (L v) (l v) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [A]
  let e := LinearEquiv.ofBijective (A.domRestrict (linearisation Φ J ξ).toLinearMap.ker) (by
    convert hb using 1
    exact funext fun v => hA v.1)
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.proj 0).comp l').comp
    ((linearisation Φ J ξ).toLinearMap.ker.subtype.comp e.symm.toLinearMap)
  have hf (v : StripSections d p) (hv : linearisation Φ J ξ v = 0) : f (A v) = l' v 0 := by
    have h2 : e.symm (A v) = ⟨v, hv⟩ := (LinearEquiv.symm_apply_eq e).2 rfl
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
    rfl
  obtain ⟨B, hB, hB'⟩ := exists_matrix_replace_last fun i => f (Pi.single i 1)
  have hsum (x : Fin (k + 1) → ℝ) : f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm]
  refine ⟨B.det, HasFieldSign.congr hT hJ hS hc hw hξ (h.mulVec B) fun v hv => ?_,
    fun η hη h0 => ?_⟩
  · rw [← hL' v hv, ← hl', ← hL, ← hl, hB', ← hA, ← hsum, hf v hv]
    exact congrArg _ (funext fun i => congrArg _ (Subsingleton.elim i 0))
  · have h4 : A η = l η 0 • Pi.single (Fin.natAdd k 0) 1 := by
      rw [hA, h0]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have h5 : Fin.castAdd 1 i ≠ Fin.natAdd k 0 := fun h => by simp [Fin.ext_iff] at h; omega
        simp [h5]
      · simp [Subsingleton.elim i 0]
    rw [← hf η hη, h4, map_smul, smul_eq_mul, hB]

/-- **Positivity.**  Let conditions together with each of two more have one sign at a disc.  Where
the conditions vanish and the first of these two is positive, the second is positive. -/
theorem pos_of_hasFieldSign (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    {Λ Λ' : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ} {g g' : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ} {ε : ℤ}
    (hε : ε ≠ 0) (h : HasFieldSign o J φ w (fun v => Fin.append (Λ v) (g v)) ε)
    (h' : HasFieldSign o J φ w (fun v => Fin.append (Λ' v) (g' v)) ε)
    {L : StripSections d p →ₗ[ℝ] Fin k → ℝ} {l l' : StripSections d p →ₗ[ℝ] Fin 1 → ℝ}
    (hL : ∀ v, L v = Λ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hL' : ∀ v, linearisation Φ J ξ v = 0 →
      L v = Λ' fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hl : ∀ v, l v = g fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    (hl' : ∀ v, l' v = g' fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))
    {η : StripSections d p} (hη : linearisation Φ J ξ η = 0) (h0 : L η = 0) (h1 : 0 < l η 0) :
    0 < l' η 0 := by
  obtain ⟨b, hb, hbη⟩ := HasFieldSign.exists_last hp hp' hα hβ hT hJ hF hw hc hξ hε h hL hL' hl hl'
  have h3 : (SignType.sign b : ℤ) = 1 :=
    mul_right_cancel₀ hε ((hb.unique hJ.1 h').trans (one_mul ε).symm)
  rw [hbη η hη h0]
  refine mul_pos h1 ?_
  rcases lt_trichotomy b 0 with h5 | h5 | h5
  · simp [sign_neg h5] at h3
  · simp [h5] at h3
  · exact h5

variable [T2Space X] (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S) (w : S)
include h𝒥 hG

/-- **One more mean is a coordinate** near a disc, if it completes the equation and the conditions
to a bijection, positive or negative according to the sign. -/
theorem IsCutOut.exists_hasFieldSign (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ w.1) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm w.1))
    (hb : Function.Bijective fun v : StripSections d p => (linearisation Φ J ξ v,
      (h.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)),
      g.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      HasFieldSign o J φ w.1 (fun v =>
        Fin.append (h.slope (stripForm w.1) v) (g.slope (stripForm w.1) v)) ε ∧
      (ε = 1 → ∃ f ∈ positiveCoordinates o J φ G S, w ∈ f.1) := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hwM := hG.subset w.2
  obtain ⟨E, hE, hev⟩ := h.exists_continuousAt_slopes g hp hp' hc hξ hh.1 hg
  obtain ⟨ε, hε, hsign⟩ := exists_eventually_hasFieldSign (o := o) h𝒥 hJ hS hc hwM hξ hE (by
    have h1 := hev.self_of_nhds w.1 hξ
    rw [hT.fderiv_equation hJ hp hp' hc hξ]
    simp only [h1]
    exact (Function.bijective_id.prodMap (Fin.appendEquiv k 1).bijective).comp hb)
  obtain ⟨γ, η, hγ, hγξ, -, -, -, hsec⟩ :=
    hG.exists_section_inverse hp hp' hα hβ hT hJ hF hc hξ hh hg hb
  have hall : ∀ᶠ η in 𝓝 ξ, ∀ u : S, IsSectionOf Φ ρ η u.1 → HasFieldSign o J φ u.1 (fun v =>
      Fin.append (h.slope (stripForm u.1) v) (g.slope (stripForm u.1) v)) ε := by
    filter_upwards [hev, hsign] with η h1 h2 u hu
    exact h2 u.1 (hG.subset u.2) hu _ fun ζ => (h1 u.1 hu ζ).symm
  refine ⟨ε, hε, hall.self_of_nhds w hξ, ?_⟩
  rintro rfl
  set U := interior {u : S | IsSectionOf Φ ρ (γ (g.value (stripForm u.1) 0)) u.1 ∧
    HasFieldSign o J φ u.1 (fun v =>
      Fin.append (h.slope (stripForm u.1) v) (g.slope (stripForm u.1) v)) 1 ∧
    h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u.1 ∧
    g.IsDefinedAt (stripForm u.1)} with hU
  refine ⟨(U, fun u => g.value (stripForm u.1) 0), ⟨isOpen_interior, fun u hu => ?_,
    fun u hu u' hu' he => ?_, fun u hu => ?_⟩, mem_interior_iff_mem_nhds.2 ?_⟩
  · exact ((continuous_apply 0).continuousAt.comp
      ((MeanCondition.continuousAt_value (interior_subset hu).2.2.2).comp
        continuous_subtype_val.continuousAt)).continuousWithinAt
  · have h1 := (interior_subset hu).1
    have h2 := (interior_subset hu').1
    rw [show g.value (stripForm u.1) 0 = g.value (stripForm u'.1) 0 from he] at h1
    exact Subtype.ext (h1.disc_unique (hG.subset u.2).2.1 (hG.subset u'.2).2.1 h2)
  · obtain ⟨-, h1, h2, h3⟩ := interior_subset hu
    exact ⟨h, g, h2, h3, .of_forall fun _ => rfl, h1⟩
  · filter_upwards [hsec _ hall, (hG.tendsto_val w).eventually hh.eventually,
      continuous_subtype_val.continuousAt.eventually (MeanCondition.eventually_isDefinedAt hg)]
      with u h1 h2 h3 using ⟨h1.2, h1.1 u h1.2, h2, h3⟩

/-- **A positive coordinate near a disc** of index one more than the number of conditions. -/
theorem IsCutOut.exists_positiveCoordinate
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 (k + 1)) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w.1) :
    ∃ f ∈ positiveCoordinates o J φ G S, w ∈ f.1 := by
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨-, hfin, hn⟩ := hreg Φ Ψ V W ρ R hc ξ hξ
  obtain ⟨L, -, hL⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh.1
  have hsE : Function.Surjective ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap) :=
    fun z => (hr Φ Ψ V W ρ R hc ξ hξ z).imp fun v hv =>
      (congrArg (Prod.mk (linearisation Φ J ξ v)) (hL v)).trans hv
  obtain ⟨hfin', hk⟩ := finrank_ker_prod_add (linearisation Φ J ξ).toLinearMap L.toLinearMap hsE
  rw [Module.finrank_fin_fun] at hk
  have hk1 : Module.finrank ℝ ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap).ker = 1 := by
    omega
  have : Module.Free ℝ ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap).ker :=
    Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨η, hη⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hk1
  obtain ⟨q, hq, hqη⟩ := exists_fibreDeriv_ne_zero hp hp' hα hβ hT hJ hF hwM hc hξ
    (η := η) fun h0 => hne (Subtype.ext h0)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hqη
  obtain ⟨g, hg, hgℓ⟩ := MeanCondition.exists_slope_eq_apply w.1 hq (ℓ := ℓ) fun h0 => hℓ (by
    rw [h0, zero_apply])
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  have hb := FarFloer.Signs.bijective_prod_of_ne_zero
    ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap)
    ((LinearMap.proj 0).comp Lg.toLinearMap) hsE hη
    (fun v hv => (hspan ⟨v, hv⟩).imp fun _ h => congrArg Subtype.val h)
    (by
      change Lg η 0 ≠ 0
      rw [hLg, hgℓ]
      exact hℓ)
  have hb' : ∀ e : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ), Function.Bijective fun v : StripSections d p =>
      (linearisation Φ J ξ v, L v, e (Lg v)) := fun e => by
    convert (Function.bijective_id.prodMap (Function.bijective_id.prodMap
      ((Equiv.funUnique (Fin 1) ℝ).symm.trans e).bijective)).comp
        ((Equiv.prodAssoc _ _ _).bijective.comp hb) using 2 with v
    exact congrArg (fun z => (linearisation Φ J ξ v, L v, e z))
      ((Equiv.funUnique (Fin 1) ℝ).symm_apply_apply (Lg v)).symm
  simp only [hL, hLg] at hb'
  obtain ⟨ε, hε, hsign, hpos⟩ := hG.exists_hasFieldSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 w hc hξ hh
    hg (hb' (Equiv.refl _))
  rcases hε with rfl | rfl
  · exact hpos rfl
  obtain ⟨ε, -, hsign', hpos'⟩ := hG.exists_hasFieldSign (o := o) (g := g.neg) hp hp' hα hβ hT hJ hF
    h𝒥 w hc hξ hh hg (by simpa only [g.slope_neg, Equiv.neg_apply] using hb' (Equiv.neg _))
  refine hpos' (HasFieldSign.unique hJ.1 hsign' ?_)
  simpa only [g.slope_neg, neg_neg] using hsign.neg_last

omit h𝒥 in
/-- **One order.**  Means that together with the conditions have one sign order the nearby discs
alike. -/
theorem IsCutOut.exists_nhds_order_iff {n : ℕ}
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 n) {h h' : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    (hh' : h'.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    {g g' : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm w.1))
    (hg' : g'.IsDefinedAt (stripForm w.1)) {ε : ℤ} (hε : ε ≠ 0)
    (hs : HasFieldSign o J φ w.1 (fun v =>
      Fin.append (h.slope (stripForm w.1) v) (g.slope (stripForm w.1) v)) ε)
    (hs' : HasFieldSign o J φ w.1 (fun v =>
      Fin.append (h'.slope (stripForm w.1) v) (g'.slope (stripForm w.1) v)) ε) :
    ∃ N ∈ 𝓝 w, ∀ u ∈ N, ∀ v ∈ N,
      g.value (stripForm u.1) 0 < g.value (stripForm v.1) 0 ↔
        g'.value (stripForm u.1) 0 < g'.value (stripForm v.1) 0 := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨Lh, -, hLh⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh.1
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  obtain ⟨Lg', hLg', hLg''⟩ := g'.hasStrictFDerivAt_value hp hp' hc hξ hg'
  obtain ⟨γ, η, hγ, hγξ, hη, hη0, hη1, hsec⟩ := hG.exists_section_inverse hp hp' hα hβ hT hJ hF hc
    hξ hh hg (bijective_of_hasFieldSign hp hp' hα hβ hT hJ hF hh.1 hg hwM hc hξ
      (hreg _ _ _ _ _ _ hc ξ hξ).1 hε hs)
  have hpos : 0 < Lg' η 0 := pos_of_hasFieldSign hp hp' hα hβ hT hJ hF hwM hc hξ hε hs hs'
    (L := Lh.toLinearMap) (l := Lg.toLinearMap) (l' := Lg'.toLinearMap) hLh (fun v hv =>
      (hLh v).trans (hh.slope_eq hT hJ hS hc hwM hξ hreg hh' hv)) hLg hLg'' hη ((hLh η).trans hη0)
    (by
      change 0 < Lg η 0
      rw [hLg, hη1]
      exact one_pos)
  have hder := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
    0).hasStrictFDerivAt.comp ξ hLg').comp_hasStrictDerivAt_of_eq _ hγ hγξ.symm
  obtain ⟨N, hN, hmono⟩ := FarFloer.Signs.exists_nhds_strictMonoOn hder hpos
  have hcont : ContinuousAt (fun u : S => g.value (stripForm u.1) 0) w :=
    (continuous_apply 0).continuousAt.comp ((MeanCondition.continuousAt_value hg).comp
      continuous_subtype_val.continuousAt)
  refine ⟨_, (hcont.eventually_mem hN).and (hsec _ univ_mem), fun u hu v hv => ?_⟩
  have hval (u : S) (hu : IsSectionOf Φ ρ (γ (g.value (stripForm u.1) 0)) u.1) :
      g'.value (stripForm u.1) 0 =
        g'.value (fun q => Φ (q, CR.rep (γ (g.value (stripForm u.1) 0)) q)) 0 :=
    congrFun (g'.value_congr fun q hq => hu.2 q (g'.support_subset_strip hq)) 0
  rw [hval u hu.2.2, hval v hv.2.2]
  exact (hmono.lt_iff_lt hu.1 hv.1).symm

end Rules

/-- **The orientation.**  Discs cut out transversally by one condition less than their index are a
one-manifold, oriented by the positive coordinates. -/
theorem IsCutOut.isOrientingFamily_positiveCoordinates [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) :
    GLUB.IsOrientingFamily (positiveCoordinates o J φ G S) ∧
      ∀ w : S, ∃ e : OpenPartialHomeomorph S ℝ, w ∈ e.source := by
  refine ⟨⟨fun f hf => hf.1, fun f hf => hf.2.1, fun f hf => hf.2.2.1, fun w => ?_,
    fun f hf f' hf' w hw => ?_⟩, fun w => ?_⟩
  · obtain ⟨h1, h, hh, hr⟩ := hreg w.1 w.2
    exact hG.exists_positiveCoordinate hp hp' hα hβ hT hJ hF h𝒥 w h1 hh hr
  · obtain ⟨h, g, hh, hg, he, hs⟩ := hf.2.2.2 w hw.1
    obtain ⟨h', g', hh', hg', he', hs'⟩ := hf'.2.2.2 w hw.2
    obtain ⟨N, hN, hord⟩ := hG.exists_nhds_order_iff hp hp' hα hβ hT hJ hF w (hreg w.1 w.2).1 hh hh'
      hg hg' one_ne_zero hs hs'
    refine ⟨_, inter_mem hN (he.and he'), fun u hu v hv => ?_⟩
    rw [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
    exact hord u hu.1 v hv.1
  · obtain ⟨h1, h, hh, hr⟩ := hreg w.1 w.2
    exact hG.exists_lineChart hp hp' hα hβ hT hJ hF w h1 hh hr

end SeidelSmith
