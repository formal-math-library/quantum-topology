/-
The half turn of the strips of a family of paths.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedChart

/-!
# Turned strips

The half turn of the strip exchanges its edges and its ends.  It carries the holomorphic strips of a
family of paths for two tori to those of the turned family for the tori in the other order, keeps
their regularity, and turns a family that joins two paths into one that joins the reversed paths in
the other order.  So there are as many strips of index zero and each multiplicity.

## Main definitions

* `FurtherProofs.FloerNaturality.turnedStrips K`: the turned family.

## Main results

* `FurtherProofs.FloerNaturality.halfTurn_mem_continuationModuli`: the strips.
* `FurtherProofs.FloerNaturality.isRegularMember_halfTurn`: their regularity.
* `FurtherProofs.FloerNaturality.IsLowRegularJoining.turned`: the joining.
* `FurtherProofs.FloerNaturality.continuationCount_turnedStrips`: the numbers of strips.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The family of paths turned by the half turn `(s, t) ↦ (1 - s, -t)` of the strip. -/
def turnedStrips (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) : ℝ → EndomorphismPath 𝓘(ℝ, E) X :=
  fun t => Duality.reversePath 𝓘(ℝ, E) (K (-t))

/-- A family turned twice is the family. -/
theorem turnedStrips_turnedStrips (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) :
    turnedStrips (turnedStrips K) = K := by
  funext t
  simp only [turnedStrips, neg_neg]
  exact Duality.reversePath_reversePath _ _

/-- The time of the opposite point of the disc is the opposite one. -/
theorem stripTime_neg (z : ℂ) : stripTime (-z) = -stripTime z := by
  have h : Complex.I * (1 + Complex.I * -z) / (1 - Complex.I * -z) =
      -(Complex.I * (1 + Complex.I * z) / (1 - Complex.I * z))⁻¹ := by
    rw [inv_div, neg_div', mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    rcases eq_or_ne (1 + Complex.I * z) 0 with h | h
    · simp [h]
    · rw [div_eq_div_iff h (mul_ne_zero Complex.I_ne_zero h)]
      linear_combination ((1 - Complex.I * z) * (1 + Complex.I * z)) * Complex.I_sq
  rw [stripTime, stripTime, h, norm_neg, norm_inv, Real.log_inv]
  ring

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The turned family of a smooth family of almost complex structures is one. -/
theorem isAlmostComplexFamily_turnedStrips {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
    (h : IsAlmostComplexFamily 𝓘(ℝ, E) fun s t => K t s) :
    IsAlmostComplexFamily 𝓘(ℝ, E) fun s t => turnedStrips K t s := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s hs t => h.1 _ (hmem s hs) (-t), ?_⟩
  have hφ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => ((1 - a.1.1, -a.1.2), a.2) :=
    (((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd
  exact h.2.comp hφ.contMDiffOn fun a ha => ⟨⟨hmem _ ha.1.1, mem_univ _⟩, ha.2⟩

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- **A holomorphic strip turns into one** of the turned family, in the turned class. -/
theorem halfTurn_mem_continuationModuli {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, E) (fun s t => K t s) Tα Tβ x y φ) :
    Duality.halfTurn u ∈ continuationModuli 𝓘(ℝ, E) (fun s t => turnedStrips K t s) Tβ Tα y x
      (Duality.classEquiv φ) := by
  obtain ⟨hK, hw, rfl, hsm, hh⟩ := hu
  refine ⟨isAlmostComplexFamily_turnedStrips hK, Duality.isWhitneyDisk_halfTurn hw, rfl, ?_, ?_⟩
  · rw [show diskExtension (Duality.halfTurn u) = diskExtension u ∘ Neg.neg from
      funext (Duality.diskExtension_halfTurn u)]
    exact hsm.comp contDiff_neg.contMDiff.contMDiffOn fun z hz => by simpa using hz
  · intro z hz
    have hz' : -z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (-z) :=
      (hsm.contMDiffAt (isOpen_ball.mem_nhds hz')).mdifferentiableAt (by simp)
    have hneg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Neg.neg : ℂ → ℂ) z
        (-ContinuousLinearMap.id ℝ ℂ) := (hasFDerivAt_id z).neg.hasMFDerivAt
    have hder : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ Neg.neg) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (-z)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      (hd.hasMFDerivAt.comp z hneg).mfderiv
    have hs : turnedStrips K (stripTime z) (stripCoordinate z) =
        K (stripTime (-z)) (stripCoordinate (-z)) := by
      rw [stripTime_neg, Duality.stripCoordinate_neg (mem_ball_zero_iff.1 hz)]
      rfl
    rw [show diskExtension (Duality.halfTurn u) = diskExtension u ∘ Neg.neg from
      funext (Duality.diskExtension_halfTurn u), hder]
    refine Eq.trans ?_ (DFunLike.congr_fun (congrFun hs (diskExtension u (-z))) _).symm
    set L := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (-z) with hL
    exact (map_neg L Complex.I).trans ((congrArg Neg.neg (hh (-z) hz')).trans
      ((map_neg (K (stripTime (-z)) (stripCoordinate (-z)) (diskExtension u (-z))) _).symm.trans
        (congrArg _ (map_neg L (1 : ℂ)).symm)))

/-- A holomorphic strip of the turned family comes from one of the family. -/
theorem halfTurn_mem_of_turnedStrips {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, E) (fun s t => turnedStrips K t s) Tβ Tα y x
      (Duality.classEquiv φ)) :
    Duality.halfTurn u ∈ continuationModuli 𝓘(ℝ, E) (fun s t => K t s) Tα Tβ x y φ := by
  have hv := halfTurn_mem_continuationModuli hu
  rwa [turnedStrips_turnedStrips, show Duality.classEquiv (Duality.classEquiv φ) = φ from
    Duality.classMap_classMap φ] at hv

/-- A holomorphic disc of the reversed path comes from one of the path. -/
theorem halfTurn_mem_of_reversePath {J : EndomorphismPath 𝓘(ℝ, E) X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, E) (Duality.reversePath 𝓘(ℝ, E) J) Tβ Tα y x
      (Duality.classEquiv φ)) :
    Duality.halfTurn u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ := by
  have hv := Duality.halfTurn_mem_moduliSpace 𝓘(ℝ, E) hu
  erw [Duality.reversePath_reversePath] at hv
  rwa [show Duality.classEquiv (Duality.classEquiv φ) = φ from Duality.classMap_classMap φ] at hv

end Moduli

section Joining

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

/-- A turned joining joins the reversed paths in the other order. -/
theorem isPathJoining_turnedStrips (h : Continuation.IsPathJoining K J₀ J₁ T) :
    Continuation.IsPathJoining (turnedStrips K) (Duality.reversePath 𝓘(ℝ, E) J₁)
      (Duality.reversePath 𝓘(ℝ, E) J₀) T where
  isPath t := Duality.isAlmostComplexPath_reversePath 𝓘(ℝ, E) (h.isPath (-t))
  eq_bot t ht := congrArg _ (h.eq_top (-t) (by linarith))
  eq_top t ht := congrArg _ (h.eq_bot (-t) (by linarith))
  contDiffOn x₀ := by
    have hg : ContDiff ℝ ∞ fun a : ℝ × (ℝ × E) => (-a.1, (1 - a.2.1, a.2.2)) :=
      contDiff_fst.neg.prodMk ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
    exact (h.contDiffOn x₀).comp hg.contDiffOn fun a ha =>
      ⟨mem_univ _, ⟨by linarith [ha.2.1.2], by linarith [ha.2.1.1]⟩, ha.2.2⟩

end Joining

section Regular

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y : X}

/-- **A turned strip is regular for the turned family.** -/
theorem isRegularMember_halfTurn {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
    (h : Continuation.IsRegularMember p K Tα Tβ x y u) :
    Continuation.IsRegularMember p (turnedStrips K) Tβ Tα y x (Duality.halfTurn u) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, ⟨⟨r, hr, hle⟩, hξ⟩, hreg⟩ := h
  have ht : ∀ x : ℝ × ℝ, (StripTurn.turn x).2 = -x.2 := fun x => by rw [StripTurn.turn_apply]
  refine ⟨_, _, _, _, ρ, R, StripTurn.isDiscChart_turn hc, StripTurn.turnSection d p ξ,
    ⟨⟨r, hr, fun q => ?_⟩, fun q hq => ?_⟩,
    StripTurn.isRegularZero_turn (fun x z => ?_) (fun x z => ?_) hreg⟩
  · rw [StripTurn.rep_turnSection]
    exact hle _
  · rw [StripTurn.stripForm_halfTurn u hq, hξ _ (StripTurn.turn_mem_strip_iff.2 hq),
      StripTurn.rep_turnSection]
    rfl
  · exact (StripTurn.chartA_turnFamily Φ (K (-x.2)) (x, z.2)).trans
      (by rw [Continuation.familyLead, TR.chartLead, ht])
  · exact (StripTurn.chartB_turnFamily Φ (K (-x.2)) (x, z.2)).trans
      (by rw [Continuation.familyZero, TR.chartZero, ht])

end Regular

section Diagram

/-- A map whose turned map is constant is constant. -/
theorem exists_halfTurn_ne {X : Type*} [TopologicalSpace X] {u : C(closedBall (0 : ℂ) 1, X)}
    (h : ∃ z z', u z ≠ u z') : ∃ z z', Duality.halfTurn u z ≠ Duality.halfTurn u z' := by
  obtain ⟨z, z', hz⟩ := h
  have h2 : ∀ z : closedBall (0 : ℂ) 1, Duality.halfTurn u (Duality.negDisk z) = u z := fun z =>
    congrArg u (Subtype.ext (neg_neg (z : ℂ)))
  exact ⟨Duality.negDisk z, Duality.negDisk z', by rwa [h2, h2]⟩

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- A class and the turned one have the same indices. -/
theorem isMaslovIndex_classEquiv_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ) :
    IsMaslovIndex (range ∘ D.upper) (range ∘ D.lower) (Duality.classEquiv φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ :=
  Duality.hasClassMaslovIndex_classEquiv_iff (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ μ

/-- The reversed path of one that is regular in low index is so for the interchanged diagram. -/
theorem isLowRegular_dual (h : IsLowRegular p S J₀) :
    IsLowRegular (D := Duality.dual D) p (Duality.dualGenerator D ⁻¹' S)
      (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J₀) := by
  intro x hx y hy φ μ hμ hμ1 u hu hne
  obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
  have hreg := StripTurn.isRegularDisc_halfTurn (h (Duality.dualGenerator D y) hy
    (Duality.dualGenerator D x) hx ψ μ ((isMaslovIndex_classEquiv_iff
      (x := Duality.dualGenerator D y) (y := Duality.dualGenerator D x) ψ μ).1 hμ) hμ1
    (Duality.halfTurn u) (halfTurn_mem_of_reversePath hu) (exists_halfTurn_ne hne))
  rwa [Duality.halfTurn_halfTurn] at hreg

/-- **The turned joining** joins the reversed paths for the interchanged diagram. -/
theorem isLowRegularJoining_turnedStrips (h : IsLowRegularJoining A p S K J₀ J₁ T) :
    IsLowRegularJoining (Duality.dualData A) p (Duality.dualGenerator D ⁻¹' S) (turnedStrips K)
      (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J₁) (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J₀) T where
  joins := isPathJoining_turnedStrips h.joins
  isPath t := Duality.isPath_reversePath (h.isPath (-t))
  bot := isLowRegular_dual h.top
  top := isLowRegular_dual h.bot
  members x hx y hy φ μ hμ hμ1 u hu hne := by
    obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
    have hreg := isRegularMember_halfTurn (h.members (Duality.dualGenerator D y) hy
      (Duality.dualGenerator D x) hx ψ μ ((isMaslovIndex_classEquiv_iff
        (x := Duality.dualGenerator D y) (y := Duality.dualGenerator D x) ψ μ).1 hμ) hμ1
      (Duality.halfTurn u) (halfTurn_mem_of_turnedStrips hu) (exists_halfTurn_ne hne))
    rwa [Duality.halfTurn_halfTurn] at hreg

/-- **The numbers of strips** of the turned family are those of the family. -/
theorem continuationCount_turnedStrips (z : D.Surface) (x y : D.Generator) (n : ℤ) :
    continuationCount (range ∘ D.upper) (range ∘ D.lower) z (fun s t => turnedStrips K t s) y.1 x.1
        n =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) z (fun s t => K t s) x.1 y.1 n := by
  refine congrArg (Nat.cast (R := ZMod 2)) ((congrArg Set.ncard ?_).trans
    (ncard_image_of_injective _ (LeftInverse.injective Duality.halfTurn_halfTurn)))
  ext u
  constructor
  · rintro ⟨φ, hμ, hn, hu⟩
    obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
    exact ⟨Duality.halfTurn u, ⟨ψ, fun μ => (isMaslovIndex_classEquiv_iff ψ μ).symm.trans (hμ μ),
      fun n => (Duality.hasClassMultiplicity_classEquiv_iff ψ n).symm.trans (hn n),
      halfTurn_mem_of_turnedStrips hu⟩, Duality.halfTurn_halfTurn u⟩
  · rintro ⟨w, ⟨φ, hμ, hn, hw⟩, rfl⟩
    exact ⟨Duality.classEquiv φ, fun μ => (isMaslovIndex_classEquiv_iff φ μ).trans (hμ μ),
      fun n => (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hn n),
      halfTurn_mem_continuationModuli hw⟩

end Diagram

end FurtherProofs.FloerNaturality
