/-
The two parts of a disc of a scaled product.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.MixedEnergy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The parts of discs of scaled products

A disc of a scaled product whose points stay in the two parts is a pair of a holomorphic disc of
left tuples and a disc of the right tuples scaled by the cut-off at the left one.  A scaled disc of
a based diagram, whose scaling is smooth on the closed strip and trivial near both ends, is smooth
up to the boundary and converges exponentially at its ends, being a continuation disc.

## Main results

* `FloerTheory.BorderedUniqueness.isHolomorphicDisk_parts_of_blockPath`: the two parts.
* `FloerTheory.BorderedUniqueness.contDiffOn_comp_stripForm`: the scaling on the closed strip.
* `FloerTheory.BorderedUniqueness.IsScaledDisc.isSmoothUpToBoundary_and_hasExponentialEnds`: the
  regularity of scaled discs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FarFloer.Based
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Parts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ} {O₁ O₂ : Set S} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)

/-- **The parts of a disc of a scaled product.**  The left part is holomorphic and the right one
solves the equation of the path scaled by the cut-off at the left one. -/
theorem isHolomorphicDisk_parts_of_blockPath {χ : SymmetricProductSpace S dL → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (dL + dR) → ℂ) (blockPath hO₁ hO₂ hd χ J) u)
    (hvw : ∀ z, u z = Stab.appendTuple (v z, w z)) (hv : ∀ z, ∀ r ∈ points (v z), r ∈ O₁)
    (hw : ∀ z, ∀ r ∈ points (w z), r ∈ O₂) :
    IsHolomorphicDisk 𝓘(ℝ, Fin dL → ℂ) (complexStructurePath (SymmetricProductSpace S dL)) v ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dR → ℂ) ∞ (diskExtension w) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension w) z Complex.I =
        Scaling.scaledPath (fun _ _ => χ (diskExtension v z)) J (stripCoordinate z)
          (diskExtension w z) (planeDeriv (diskExtension w) z 1) := by
  set e := OpenPartialHomeomorph.ofSet O₁ hO₁
  have he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source := contMDiffOn_id
  have hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target := contMDiffOn_id
  have hg : gluePair (d := dL) (m := dR) e = Stab.appendTuple := by
    funext q
    refine SymmetricProductSpace.ext ?_
    rw [points_gluePair, Stab.points_appendTuple]
    simp [e]
  set f : ℂ → SymmetricProductSpace S dL × SymmetricProductSpace S dR :=
    fun y => (diskExtension v y, diskExtension w y)
  have hm : ∀ y, f y ∈ blockPairs e O₂ := fun y => by
    simp only [f, diskExtension]
    split_ifs <;> exact ⟨hv _, hw _⟩
  have hfu : diskExtension u = fun y => Stab.appendTuple (f y) := funext fun y => by
    simp only [f, diskExtension]
    split_ifs <;> exact hvw _
  have hf : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) ∞ f z := fun z hz =>
    contMDiffAt_of_gluePair_comp he hes hO₂ hd hm (by
      rw [hg, ← hfu]
      exact hu.1.contMDiffAt (isOpen_ball.mem_nhds hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dL → ℂ) (diskExtension v) z Complex.I =
        Complex.I • (show Fin dL → ℂ from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dL → ℂ) (diskExtension v) z (1 : ℂ)) ∧
      planeDeriv (diskExtension w) z Complex.I =
        Scaling.scaledPath (fun _ _ => χ (diskExtension v z)) J (stripCoordinate z)
          (diskExtension w z) (planeDeriv (diskExtension w) z 1) := by
    intro z hz
    have hsrc : f z ∈ (Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).source :=
      (Stab.mem_blockChart_source hO₁ hO₂ hd).2 ⟨(hm z).1, (hm z).2⟩
    have hmd := (hf z hz).mdifferentiableAt (by simp)
    have hD : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (dL + dR) → ℂ)
        (fun y => Stab.appendTuple (f y)) z a = appendDeriv (f z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dL → ℂ) (diskExtension v) z a,
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin dR → ℂ) (diskExtension w) z a) := fun a => by
      have h := mfderiv_gluePair_comp he hes hO₂ hd hmd (hm z) a
      rw [hg] at h
      exact h
    have hinv := (appendDeriv_inverse hO₁ hO₂ hd hsrc).1
    have heq := hu.2 z hz
    rw [hfu, hD, hD] at heq
    have h := congrArg (blockDerivInv hO₁ hO₂ hd (Stab.appendTuple (f z)))
      (heq.trans (blockMap_apply hO₁ hO₂ hd hsrc (χ := χ) (K := J (stripCoordinate z)) _ _))
    exact Prod.ext_iff.1 ((hinv _).symm.trans (h.trans (hinv _)))
  exact ⟨⟨fun z hz => (hf z hz).fst.contMDiffWithinAt, fun z hz => (key z hz).1⟩,
    fun z hz => (hf z hz).snd.contMDiffWithinAt, fun z hz => (key z hz).2⟩

end Parts

section Regularity

variable {D : BasedDiagram}

/-- A smooth function along a disc that is smooth up to the boundary is smooth on the closed
strip. -/
theorem contDiffOn_comp_stripForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : IsSmoothUpToBoundary 𝓘(ℝ, E) v) {χ : X → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiffOn ℝ ∞ (fun p => χ (stripForm v p)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  refine contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn ?_)
  rw [show stripForm v = (diskExtension v ∘ stripMap) ∘ Complex.equivRealProdCLM.symm from
    funext (StripDisc.stripForm_eq v)]
  intro p hp
  set w : ℂ := Complex.equivRealProdCLM.symm p
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by
    rw [StripDisc.re_equivRealProdCLM_symm]
    exact hp.1
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (stripMap ∘ Complex.equivRealProdCLM.symm) p :=
    ((StripDisc.contDiffAt_stripMap (n := ∞) hE).comp p
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt).contMDiffAt
  rw [Function.comp_assoc]
  have hmem : stripMap w ∈ closedBall (0 : ℂ) 1 \ {Complex.I, -Complex.I} :=
    ⟨StripDisc.stripMap_mem_closedBall hre, by
      simp [FloerAnalysis.stripMap_ne_I hre, HeegaardFloer.stripMap_ne_neg_I hE]⟩
  refine ContMDiffWithinAt.comp p (g := diskExtension v)
    (f := stripMap ∘ Complex.equivRealProdCLM.symm) (hv (stripMap w) hmem)
    hs.contMDiffWithinAt fun q hq => ⟨StripDisc.stripMap_mem_closedBall ?_, ?_⟩
  · rw [StripDisc.re_equivRealProdCLM_symm]
    exact hq.1
  · have hq' : (Complex.equivRealProdCLM.symm q).re ∈ Icc (0 : ℝ) 1 := by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hq.1
    simp [FloerAnalysis.stripMap_ne_I hq', HeegaardFloer.stripMap_ne_neg_I
      (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hq'.1 hq'.2)]

/-- **Scaled discs are regular up to the boundary.**  Let a scaled disc of a path of data be
scaled by a function that is smooth on the closed strip and one for large times.  It is smooth up
to the boundary and converges exponentially at its ends. -/
theorem IsScaledDisc.isSmoothUpToBoundary_and_hasExponentialEnds (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    {c : ℂ → ℝ} (hu : IsScaledDisc J c u) {ρ : ℝ × ℝ → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (Icc (0 : ℝ) 1 ×ˢ univ))
    (hρI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ρ (s, t) ∈ Icc (0 : ℝ) 1) {T : ℝ}
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ |t| → ρ (s, t) = 1)
    (hc : ∀ z ∈ ball (0 : ℂ) 1, c z = ρ (stripCoordinate z, stripTime z)) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  set K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun t => if T ≤ |t| then J else Scaling.scaledPath (fun s _ => ρ (s, t)) J with hK
  have hKs : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, K t s = Scaling.scaledPath (fun _ _ => ρ (s, t)) J s := by
    intro t s hs
    funext q
    by_cases h : T ≤ |t|
    · rw [show K t = J from if_pos h]
      show _ = Scaling.scaleToI (E := Fin D.d → ℂ) (ρ (s, t)) (Scaling.modelMap (J s q))
      rw [hT s hs t h]
      exact (Scaling.scaleToI_one (E := Fin D.d → ℂ)
        (ContinuousLinearMap.ext fun v => hJ.1.1 s hs q v)
        (A.isUnit_scaling hJ hs q (right_mem_Icc.2 zero_le_one)).1).symm
    · rw [show K t = Scaling.scaledPath (fun s _ => ρ (s, t)) J from if_neg h]
      rfl
  have hρt : ∀ t, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × SymmetricProductSpace D.Surface D.d => ρ (q.1, t))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun t =>
    ((hρ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs =>
      ⟨hs, mem_univ _⟩).contMDiffOn (s := Icc (0 : ℝ) 1)).comp contMDiff_fst.contMDiffOn
      fun q hq => hq.1
  have hKp : ∀ t, A.IsPath (K t) := fun t => by
    by_cases h : T ≤ |t|
    · rw [show K t = J from if_pos h]
      exact hJ
    · rw [show K t = Scaling.scaledPath (fun s _ => ρ (s, t)) J from if_neg h]
      exact Scaling.isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.metric_mul_I hJ (hρt t)
        fun s hs _ => hρI s hs t
  have hj : Continuation.IsPathJoining K J J T :=
    { isPath := fun t => (hKp t).1
      eq_bot := fun t ht => if_pos (le_trans (by linarith) (neg_le_abs t))
      eq_top := fun t ht => if_pos (ht.trans (le_abs_self t))
      contDiffOn := fun x₀ a ha => by
        obtain ⟨hu₁, hu₂, -⟩ := A.coefficients_scaledPath hJ (hρI a.2.1 ha.2.1 a.1) x₀ ha.2
        refine (ContDiffAt.comp_contDiffWithinAt
          (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
          (f := fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => (ρ (a.2.1, a.1), coefficients J x₀ a.2)) a
          (Scaling.contDiffAt_scaleToI hu₁ hu₂)
          (((hρ.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).contDiffOn
            fun b hb => ⟨hb.2.1, mem_univ _⟩) a ha).prodMk
            (((HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀).comp
              contDiff_snd.contDiffOn fun b hb => hb.2) a ha))).congr_of_eventuallyEq_of_mem ?_ ha
        filter_upwards [self_mem_nhdsWithin] with b hb
        show coefficients (K b.1) x₀ b.2 = _
        rw [show coefficients (K b.1) x₀ b.2 =
            coefficients (Scaling.scaledPath (fun _ _ => ρ (b.2.1, b.1)) J) x₀ b.2 by
          simp only [HeegaardFloer.PathCoefficients.coefficients, hKs b.1 b.2.1 hb.2.1]; rfl]
        exact (A.coefficients_scaledPath hJ (hρI b.2.1 hb.2.1 b.1) x₀ hb.2).2.2 }
  refine Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A hj hKp
    (φ := Quot.mk _ ⟨u, hW⟩) ⟨hj.isAlmostComplexFamily, hW, rfl, hu.contMDiffOn, fun z hz => ?_⟩
  refine (hu.equation z hz).trans ?_
  show _ = K (stripTime z) (stripCoordinate z) _ _
  rw [hKs _ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz), hc z hz]
  rfl

end Regularity

end FloerTheory.BorderedUniqueness

end
