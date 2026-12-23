/-
The equations of the two factors of a disc of a scaled split path.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Parameters

/-!
# Pairs of discs at a scaled split path

On the pairs of tuples in two disjoint open sets that hold the cores, a scaled split path is the
product of multiplication by `i` with the right path scaled by the cut-off of the left tuple.  So a
pair of discs solves its equation exactly when the left disc is holomorphic and the right disc
solves the equation of the right path scaled by the cut-off of the left one.

## Main results

* `FloerTheory.BorderedUniqueness.IsScaledSplit.exists_cutoff`: the formula on the pairs.
* `FloerTheory.BorderedUniqueness.isHolomorphicDisk_appendTuple_iff`: the equations.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ} {O₁ O₂ : Set S} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)

include hO₁ hO₂ hd

/-- **The cut-off of a scaled split path**, with the formula on all pairs of tuples in open sets
about the cores. -/
theorem IsScaledSplit.exists_cutoff {C K : Set S} (hCO : C ⊆ O₁) (hKO : K ⊆ O₂)
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace S dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {U : Set (SymmetricProductSpace S dL)}
    {P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))}
    (h : IsScaledSplit C K J U P) :
    ∃ χ : SymmetricProductSpace S dL → ℝ, ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∉ U, χ x = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : SymmetricProductSpace S (dL + dR),
        (∃ r ∈ points t, r ∉ C ∪ K) → ∀ v : Fin (dL + dR) → ℂ, P s t v = Complex.I • v) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ (Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).source,
        ∀ (v : Fin dL → ℂ) (τ : Fin dR → ℂ),
          P s (Stab.appendTuple q) (appendDeriv q (v, τ)) = appendDeriv q (Complex.I • v,
            Scaling.scaleToI (χ q.1) (Scaling.modelMap (J s q.2)) τ) := by
  obtain ⟨χ, hχ, hI, hC, h1, h⟩ := h
  refine ⟨χ, hχ, hI, h1, fun s hs t ⟨r, hr, hrC⟩ => (h s hs).2 t ?_, fun s hs q hq v τ => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    rw [Stab.points_appendTuple, Multiset.mem_add] at hr
    exact hrC (hr.imp (fun h => hq.1 r h) fun h => hq.2 r h)
  · rw [eq_blockPath_of_forall hO₁ hO₂ hd hCO hKO hJK hC hs (h s hs).1 (h s hs).2 fun _ _ => rfl]
    exact blockMap_apply hO₁ hO₂ hd hq v τ

variable {χ : SymmetricProductSpace S dL → ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
  {P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))}
  (hprod : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ q ∈ (Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).source,
      ∀ (v : Fin dL → ℂ) (τ : Fin dR → ℂ),
        P s (Stab.appendTuple q) (appendDeriv q (v, τ)) = appendDeriv q (Complex.I • v,
          Scaling.scaleToI (χ q.1) (Scaling.modelMap (J s q.2)) τ))
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
  (hu : ∀ z, u z = Stab.appendTuple (v z, w z))
  (hv : ∀ z, ∀ r ∈ points (v z), r ∈ O₁) (hw : ∀ z, ∀ r ∈ points (w z), r ∈ O₂)

include hprod hu hv hw

/-- **The equations of the factors.**  A pair is a holomorphic disc of the split path exactly when
the left disc is holomorphic and the right disc solves the scaled equation. -/
theorem isHolomorphicDisk_appendTuple_iff :
    IsHolomorphicDisk 𝓘(ℝ, Fin (dL + dR) → ℂ) P u ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin dL → ℂ) (complexStructurePath (SymmetricProductSpace S dL)) v ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dR → ℂ) ∞ (diskExtension w) (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension w) z Complex.I =
          Scaling.scaledPath (fun _ _ => χ (diskExtension v z)) J (stripCoordinate z)
            (diskExtension w z) (planeDeriv (diskExtension w) z 1) := by
  set Θ := Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd
  set f : ℂ → SymmetricProductSpace S dL × SymmetricProductSpace S dR :=
    fun z => (diskExtension v z, diskExtension w z) with hf
  have hmem : ∀ z, f z ∈ Θ.source := fun z => by
    simp only [hf, diskExtension]
    split_ifs <;> exact ⟨hv _, hw _⟩
  have hext : diskExtension u = fun z => Stab.appendTuple (f z) :=
    funext (diskExtension_appendTuple hu)
  have hsmooth : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ) ∞ (diskExtension u) z ↔
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z := fun z => by
    refine ⟨fun h => ?_, fun h => hext ▸ ((Stab.contMDiffOn_blockChart_real hO₁ hO₂
      hd).contMDiffAt (Θ.open_source.mem_nhds (hmem z))).comp z h⟩
    refine (((Stab.contMDiffOn_blockChart_symm_real hO₁ hO₂ hd).contMDiffAt
      (Θ.open_target.mem_nhds ?_)).comp z h).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
    · rw [hext]
      exact Θ.map_source (hmem z)
    · rw [Function.comp_apply, hext]
      exact (Θ.left_inv (hmem y)).symm
  have hderiv : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z →
      ∀ η : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ) (diskExtension u) z η :
          Fin (dL + dR) → ℂ) =
        appendDeriv (f z) (planeDeriv (diskExtension v) z η,
          planeDeriv (diskExtension w) z η) := fun z h η => by
    have hmd := h.mdifferentiableAt (by simp)
    have hh := HasMFDerivAt.comp z (((Stab.contMDiffOn_blockChart_real hO₁ hO₂ hd).contMDiffAt
      (Θ.open_source.mem_nhds (hmem z))).mdifferentiableAt (by simp)).hasMFDerivAt
      (hmd.fst.hasMFDerivAt.prodMk hmd.snd.hasMFDerivAt)
    rw [hext]
    exact DFunLike.congr_fun (hh.mfderiv :) η
  have hequation : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z →
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ) (diskExtension u) z Complex.I =
        P (stripCoordinate z) (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ) (diskExtension u) z (1 : ℂ))) ↔
      planeDeriv (diskExtension v) z Complex.I = Complex.I • planeDeriv (diskExtension v) z 1 ∧
        planeDeriv (diskExtension w) z Complex.I =
          Scaling.scaledPath (fun _ _ => χ (diskExtension v z)) J (stripCoordinate z)
            (diskExtension w z) (planeDeriv (diskExtension w) z 1)) := fun z hz h => by
    have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    have hR : (P (stripCoordinate z) (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ) (diskExtension u) z (1 : ℂ)) :
          Fin (dL + dR) → ℂ) =
        appendDeriv (f z) (Complex.I • planeDeriv (diskExtension v) z 1,
          Scaling.scaleToI (χ (f z).1) (Scaling.modelMap (J (stripCoordinate z) (f z).2))
            (planeDeriv (diskExtension w) z 1)) := by
      rw [hderiv z h, congrFun hext z]
      exact hprod _ hs (f z) (hmem z) _ _
    refine ((iff_of_eq (congrArg₂ (· = ·) (hderiv z h Complex.I) hR)).trans
      ⟨fun he => ?_, fun he => congrArg _ (Prod.ext he.1 he.2)⟩)
    have hinj := (appendDeriv_inverse hO₁ hO₂ hd (hmem z)).1
    exact Prod.ext_iff.1 ((hinj _).symm.trans ((congrArg _ he).trans (hinj _)))
  constructor
  · rintro ⟨hus, hue⟩
    have hfs : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ)
        ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z := fun z hz =>
      (hsmooth z).1 (hus.contMDiffAt (isOpen_ball.mem_nhds hz))
    exact ⟨⟨fun z hz => (hfs z hz).fst.contMDiffWithinAt,
        fun z hz => ((hequation z hz (hfs z hz)).1 (hue z hz)).1⟩,
      fun z hz => (hfs z hz).snd.contMDiffWithinAt,
      fun z hz => ((hequation z hz (hfs z hz)).1 (hue z hz)).2⟩
  · rintro ⟨⟨hvs, hve⟩, hws, hwe⟩
    have hfs : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ)
        ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z := fun z hz =>
      (hvs.contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk
        (hws.contMDiffAt (isOpen_ball.mem_nhds hz))
    exact ⟨fun z hz => ((hsmooth z).2 (hfs z hz)).contMDiffWithinAt,
      fun z hz => (hequation z hz (hfs z hz)).2 ⟨hve z hz, hwe z hz⟩⟩

end FloerTheory.BorderedUniqueness

end
