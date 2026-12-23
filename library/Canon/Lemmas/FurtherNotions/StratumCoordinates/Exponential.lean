/-
Configurations near a stratum in the coordinates of an exponential map.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Reparametrisation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Exponential maps near a stratum

The coordinates near a stratum of the compactified configurations displace the centre of each block
by scaled screens.  Here the displacement by vector addition is compared with the one by a map like
the exponential map of a metric read in coordinates.  Each is the other after a smooth change of the
parameters; for one direction the centres of mass for the exponential map are found with the inverse
function theorem.

## Main definitions and results

* `FurtherNotions.StratumCoordinates.IsExponentialNear`: a map like an exponential map near a point.
* `FurtherNotions.StratumCoordinates.exists_parameters_of_isExponentialNear` and
  `FurtherNotions.StratumCoordinates.exists_isExponentialNear_parameters`: the changes of the
  parameters.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

/-- A map that is smooth near a point and has an injective derivative there has a local inverse
that is smooth near the image. -/
theorem exists_localInverse {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : W → W} {a : W} (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z)
    (hd : ∀ v, fderiv ℝ f a v = 0 → v = 0) :
    ∃ g : W → W, g (f a) = a ∧ (∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ ∀ᶠ z in 𝓝 a, g (f z) = z := by
  have := FiniteDimensional.complete ℝ W
  have hfa := hf.self_of_nhds
  let A : W ≃L[ℝ] W := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f a).toLinearMap
    ((injective_iff_map_eq_zero _).2 hd)).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : W →L[ℝ] W) a := (hfa.differentiableAt (by simp)).hasFDerivAt
  let P := hfa.toOpenPartialHomeomorph f hA (by simp)
  have haP : a ∈ P.source := hfa.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hfP : f a ∈ P.target := P.map_source haP
  have hinv : P.symm (f a) = a := P.left_inv haP
  have hnear : ∀ᶠ z in 𝓝 a, fderiv ℝ f z ∈ range ((↑) : (W ≃L[ℝ] W) → W →L[ℝ] W) := by
    have h1 : ContinuousAt (fderiv ℝ f) a :=
      (hfa.fderiv_right (m := 0) (by simp)).continuousAt
    refine h1.eventually (p := fun L => L ∈ range ((↑) : (W ≃L[ℝ] W) → W →L[ℝ] W)) ?_
    rw [hA.fderiv]
    exact ContinuousLinearEquiv.nhds A
  have hback : Tendsto P.symm (𝓝 (f a)) (𝓝 a) := by
    have := P.continuousAt_symm hfP
    rwa [ContinuousAt, hinv] at this
  refine ⟨P.symm, hinv, ?_, P.eventually_right_inverse hfP, P.eventually_left_inverse haP⟩
  filter_upwards [hback.eventually (hf.and hnear), P.open_target.mem_nhds hfP] with y hy hyP
  obtain ⟨B, hB⟩ := hy.2
  refine P.contDiffAt_symm hyP (f₀' := B) ?_ hy.1
  rw [hB]
  exact (hy.1.differentiableAt (by simp)).hasFDerivAt

/-- Near the point `a` the map `E` behaves like an exponential map read in coordinates: it is
smooth, fixes the points and has the identity as derivative in the vector. -/
structure IsExponentialNear (E : E3 × E3 → E3) (a : E3) : Prop where
  contDiffAt : ∀ᶠ z in 𝓝 (a, (0 : E3)), ContDiffAt ℝ ∞ E z
  apply_zero : ∀ᶠ b in 𝓝 a, E (b, 0) = b
  fderiv_apply : ∀ w, fderiv ℝ E (a, 0) (0, w) = w

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3} {E : E3 × E3 → E3} {a : E3}

/-- The derivative at `(a, 0)` of a map like an exponential map near `a` is the sum of the two
increments. -/
theorem IsExponentialNear.fderiv_prod (hE : IsExponentialNear E a) (b w : E3) :
    fderiv ℝ E (a, 0) (b, w) = b + w := by
  have hd : DifferentiableAt ℝ E (a, 0) := hE.contDiffAt.self_of_nhds.differentiableAt (by simp)
  have h1 : HasFDerivAt (fun b : E3 => E (b, 0))
      ((fderiv ℝ E (a, 0)).comp (ContinuousLinearMap.inl ℝ E3 E3)) a :=
    hd.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a (0 : E3))
  have h2 : fderiv ℝ E (a, 0) (b, 0) = b := by
    have h3 := h1.congr_of_eventuallyEq (hE.apply_zero.mono fun b hb => hb.symm)
    exact (DFunLike.congr_fun (h3.unique (hasFDerivAt_id a)) b :)
  rw [show ((b, w) : E3 × E3) = (b, 0) + (0, w) by simp, map_add, h2, hE.fderiv_apply]

/-- The logarithm of a map like an exponential map. -/
theorem IsExponentialNear.exists_log (hE : IsExponentialNear E a) :
    ∃ L : E3 × E3 → E3, (∀ᶠ z in 𝓝 (a, a), ContDiffAt ℝ ∞ L z) ∧
      (∀ᶠ z in 𝓝 (a, a), E (z.1, L z) = z.2) ∧ L (a, a) = 0 ∧
      ∀ᶠ z in 𝓝 (a, (0 : E3)), L (z.1, E z) = z.2 := by
  let f : E3 × E3 → E3 × E3 := fun z => (z.1, E z)
  have hf : ∀ᶠ z in 𝓝 (a, (0 : E3)), ContDiffAt ℝ ∞ f z :=
    hE.contDiffAt.mono fun z hz => contDiffAt_fst.prodMk hz
  have hfa : f (a, 0) = (a, a) := by simp only [f, hE.apply_zero.self_of_nhds]
  have hd : ∀ v, fderiv ℝ f (a, 0) v = 0 → v = 0 := by
    intro v hv
    have h1 : HasFDerivAt f ((ContinuousLinearMap.fst ℝ E3 E3).prod (fderiv ℝ E (a, 0)))
        (a, (0 : E3)) := hasFDerivAt_fst.prodMk
      (hE.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    obtain ⟨h2, h3⟩ := hv
    rw [show v = (v.1, v.2) from rfl, hE.fderiv_prod] at h3
    have h4 : v.1 = 0 := h2
    rw [h4, zero_add] at h3
    exact Prod.ext h4 h3
  obtain ⟨g, hg0, hgs, hfg, hgf⟩ := exists_localInverse hf hd
  rw [hfa] at hg0 hgs hfg
  refine ⟨fun z => (g z).2, hgs.mono fun z hz => hz.snd, hfg.mono fun z hz => ?_, by
    beta_reduce; rw [hg0], hgf.mono fun z hz => congrArg Prod.snd hz⟩
  have h1 : (g z).1 = z.1 := (congrArg Prod.fst hz :)
  have h2 : E (g z) = z.2 := (congrArg Prod.snd hz :)
  rw [← h1]
  exact h2

/-! ### Configurations in the coordinates of an exponential map -/

/-- A function that is constant on the sets of the family is constant on the block of each point. -/
theorem eq_of_mem_nestedBlock {A : Type*} {f : Fin m → A}
    (hf : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, f i = f j) {i j : Fin m} (hj : j ∈ nestedBlock 𝒮 i) :
    f j = f i := by
  simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq] at hj
  rcases hj with rfl | ⟨S, ⟨hS, hi⟩, hj⟩
  · rfl
  · exact hf S hS j hj i hi

/-- A function that is constant on the sets of the family has its value at a point as mean over the
block of this point. -/
theorem blockMean_nestedBlock {f : Fin m → E3}
    (hf : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, f i = f j) (i : Fin m) :
    blockMean (nestedBlock 𝒮 i) f = f i :=
  blockMean_eq_of_const (Finset.mem_insert_self i _) fun _ hj => eq_of_mem_nestedBlock hf hj

/-- The mean over a set is a smooth function of the configuration. -/
theorem contDiff_blockMean (A : Finset (Fin m)) :
    ContDiff ℝ ∞ fun v : Fin m → E3 => blockMean A v :=
  (ContDiff.sum fun j _ => contDiff_apply ℝ E3 j).const_smul _

variable {p : Fin m → E3} {E : Fin m → E3 × E3 → E3}

/-- The coordinates of the flat metric in those of an exponential map. -/
theorem exists_parameters_of_isExponentialNear (h : IsStratumPoint 𝒮 x u)
    (hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j) (hE : ∀ i, IsExponentialNear (E i) (p i))
    (hcongr : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, E i = E j) :
    ∃ (N : Set (StratumParameters 𝒮)) (Ψ : StratumParameters 𝒮 → StratumParameters 𝒮)
      (u' : ↥𝒮 → Fin m → E3), IsOpen N ∧ (p, u, 0) ∈ N ∧ ContDiffOn ℝ ∞ Ψ N ∧
      IsStratumPoint 𝒮 x u' ∧ Ψ (p, u, 0) = (p, u', 0) ∧
      (∀ q ∈ N, (∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S) ∧
      ∀ q ∈ N, ∀ i, stratumDisplacement (Ψ q) i =
        E i (blockMean (nestedBlock 𝒮 i) q.1, tail q i) := by
  let G : Fin m → StratumParameters 𝒮 × E3 → E3 := fun i r =>
    E i (blockMean (nestedBlock 𝒮 i) r.1.1, r.2)
  have hs : ∀ i, ContDiff ℝ ∞ fun r : StratumParameters 𝒮 × E3 =>
      (blockMean (nestedBlock 𝒮 i) r.1.1, r.2) := fun i =>
    ((contDiff_blockMean _).comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd
  have hval : ∀ i, (blockMean (nestedBlock 𝒮 i) p, (0 : E3)) = (p i, 0) := fun i => by
    rw [blockMean_nestedBlock hp]
  have hG : ∀ i, ∀ᶠ r in 𝓝 (((p, u, 0) : StratumParameters 𝒮), (0 : E3)),
      ContDiffAt ℝ ∞ (G i) r := fun i => by
    have h1 := (hs i).continuous.tendsto (((p, u, 0) : StratumParameters 𝒮), (0 : E3))
    beta_reduce at h1
    rw [hval] at h1
    exact (h1.eventually (hE i).contDiffAt).mono fun r hr => hr.comp r (hs i).contDiffAt
  have hinj : ∀ i v, fderiv ℝ (G i) (((p, u, 0) : StratumParameters 𝒮), (0 : E3)) (0, v) = 0 →
      v = 0 := by
    intro i v hv
    have h1 : HasFDerivAt (fun w : E3 => G i ((p, u, 0), w))
        ((fderiv ℝ (G i) (((p, u, 0) : StratumParameters 𝒮), (0 : E3))).comp
          (ContinuousLinearMap.inr ℝ _ _)) 0 :=
      ((hG i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : E3)
        (hasFDerivAt_prodMk_right _ (0 : E3))
    have h2 : HasFDerivAt (fun w : E3 => G i ((p, u, 0), w))
        ((fderiv ℝ (E i) (p i, 0)).comp (ContinuousLinearMap.inr ℝ _ _)) 0 := by
      simp only [G, blockMean_nestedBlock hp]
      exact ((hE i).contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : E3)
        (hasFDerivAt_prodMk_right _ (0 : E3))
    have h3 : fderiv ℝ (G i) (((p, u, 0) : StratumParameters 𝒮), (0 : E3)) (0, v) =
      fderiv ℝ (E i) (p i, 0) (0, v) := (DFunLike.congr_fun (h1.unique h2) v :)
    rwa [h3, (hE i).fderiv_apply] at hv
  obtain ⟨N, Ψ, u', hN, hq₀, hΨ, hu', hΨ₀, hpos, heq⟩ := exists_reparametrisation h p hG
    (fun S hS i hi j hj => by
      simp only [G, hcongr S hS i hi j hj, nestedBlock_congr h.nested hS hi hj]) hinj
  refine ⟨N, Ψ, u', hN, hq₀, hΨ, hu', hΨ₀.trans ?_, hpos, fun q hq i => (heq q hq i).2⟩
  refine Prod.ext (funext fun i => ?_) rfl
  show E i (blockMean (nestedBlock 𝒮 i) p, 0) = p i
  rw [blockMean_nestedBlock hp, (hE i).apply_zero.self_of_nhds]

/-- The coordinates of an exponential map in those of the flat metric. -/
theorem exists_isExponentialNear_parameters (h : IsStratumPoint 𝒮 x u)
    (hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j) (hE : ∀ i, IsExponentialNear (E i) (p i))
    (hcongr : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, E i = E j) :
    ∃ (N : Set (StratumParameters 𝒮)) (Ψ : StratumParameters 𝒮 → StratumParameters 𝒮)
      (u' : ↥𝒮 → Fin m → E3), IsOpen N ∧ (p, u, 0) ∈ N ∧ ContDiffOn ℝ ∞ Ψ N ∧
      IsStratumPoint 𝒮 x u' ∧ Ψ (p, u, 0) = (p, u', 0) ∧
      (∀ q ∈ N, (∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S) ∧
      ∀ q ∈ N, ∀ i, stratumDisplacement q i =
        E i (blockMean (nestedBlock 𝒮 i) (Ψ q).1, tail (Ψ q) i) := by
  classical
  set q₀ : StratumParameters 𝒮 := (p, u, 0)
  have hmean := blockMean_nestedBlock hp
  -- the centres of mass
  let B : Fin m → (Fin m → E3) →L[ℝ] E3 := fun i =>
    ((nestedBlock 𝒮 i).card : ℝ)⁻¹ • ∑ j ∈ nestedBlock 𝒮 i, ContinuousLinearMap.proj j
  have hB : ∀ i z, B i z = blockMean (nestedBlock 𝒮 i) z := fun i z => by
    simp [B, blockMean]
  let A : Fin m → (Fin m → E3) →L[ℝ] E3 × E3 := fun i =>
    (B i).prod (ContinuousLinearMap.proj i - B i)
  have hA₀ : ∀ i, A i p = (p i, 0) := fun i => by
    refine Prod.ext ((hB i p).trans (hmean i)) ?_
    show p i - B i p = 0
    rw [hB, hmean, sub_self]
  let f : (Fin m → E3) → Fin m → E3 := fun z i => E i (A i z)
  have hf : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z := by
    have h1 : ∀ i, ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (fun z => E i (A i z)) z := fun i => by
      have h2 := (A i).continuous.tendsto p
      rw [hA₀] at h2
      exact (h2.eventually (hE i).contDiffAt).mono fun z hz => hz.comp z (A i).contDiff.contDiffAt
    exact (eventually_all.2 h1).mono fun z hz => contDiffAt_pi.2 hz
  have hfp : f p = p := funext fun i => by
    simp only [f, hA₀, (hE i).apply_zero.self_of_nhds]
  have hfd : ∀ v, fderiv ℝ f p v = v := by
    intro v
    funext i
    have h1 : HasFDerivAt (fun z => E i (A i z)) ((fderiv ℝ (E i) (p i, 0)).comp (A i)) p := by
      refine HasFDerivAt.comp p ?_ (A i).hasFDerivAt
      rw [hA₀]
      exact ((hE i).contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 := hasFDerivAt_pi'.1 (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt i
    refine (DFunLike.congr_fun (h3.unique h1) v).trans ?_
    show fderiv ℝ (E i) (p i, 0) (B i v, v i - B i v) = v i
    rw [(hE i).fderiv_prod, add_sub_cancel]
  obtain ⟨Z, hZp, hZ, hfZ, -⟩ := exists_localInverse hf fun v hv => (hfd v).symm.trans hv
  rw [hfp] at hZp hZ hfZ
  -- the logarithm at the centres
  have key := fun (E' : E3 × E3 → E3) (a : E3) (h : IsExponentialNear E' a) => h.exists_log
  choose! L hL hEL hL₀ hLE using key
  have hd₀ : stratumDisplacement q₀ = p := funext fun i =>
    stratumDisplacement_stratum h (y := p) (fun i j hij => by
      rcases (h.eq_iff i j).1 hij with rfl | ⟨S, hS, hi, hj⟩
      · rfl
      · exact hp S hS i hi j hj) i
  have hdisp : ContDiffOn ℝ ∞ (fun q : StratumParameters 𝒮 => stratumDisplacement q)
      (screenDomain 𝒮) := contDiffOn_pi.2 fun i => contDiffOn_stratumDisplacement i
  have hq₀ : q₀ ∈ screenDomain 𝒮 := mem_screenDomain h p 0
  let b : Fin m → StratumParameters 𝒮 → E3 := fun i q =>
    blockMean (nestedBlock 𝒮 i) (Z (stratumDisplacement q))
  have htend : Tendsto (fun q : StratumParameters 𝒮 => stratumDisplacement q) (𝓝 q₀) (𝓝 p) := by
    have h1 := hdisp.continuousOn.continuousAt (isOpen_screenDomain.mem_nhds hq₀)
    rwa [ContinuousAt, hd₀] at h1
  have hb : ∀ i, ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ (b i) q := fun i => by
    filter_upwards [htend.eventually hZ, isOpen_screenDomain.mem_nhds hq₀] with q hq hqs
    exact (contDiff_blockMean _).contDiffAt.comp q
      (hq.comp q (hdisp.contDiffAt (isOpen_screenDomain.mem_nhds hqs)))
  have hb₀ : ∀ i, b i q₀ = p i := fun i => by simp only [b, hd₀, hZp, hmean]
  let I : Fin m → StratumParameters 𝒮 × E3 → E3 × E3 := fun i r =>
    (b i r.1, blockMean (nestedBlock 𝒮 i) r.1.1 + r.2)
  have hI : ∀ i, ∀ᶠ r in 𝓝 (q₀, (0 : E3)), ContDiffAt ℝ ∞ (I i) r := fun i =>
    ((continuous_fst.tendsto (q₀, (0 : E3))).eventually (hb i)).mono fun r hr =>
      (hr.comp r contDiffAt_fst).prodMk ((((contDiff_blockMean _).comp
        (contDiff_fst.comp contDiff_fst)).add contDiff_snd).contDiffAt)
  have hI₀ : ∀ i w, I i (q₀, w) = (p i, p i + w) := fun i w => by
    show (b i q₀, blockMean (nestedBlock 𝒮 i) p + w) = _
    rw [hb₀, hmean]
  have hI₁ : ∀ i, Tendsto (I i) (𝓝 (q₀, 0)) (𝓝 (p i, p i)) := fun i => by
    have h1 := (hI i).self_of_nhds.continuousAt
    rwa [ContinuousAt, hI₀, add_zero] at h1
  let G : Fin m → StratumParameters 𝒮 × E3 → E3 := fun i r => L (E i) (p i) (I i r)
  have hG : ∀ i, ∀ᶠ r in 𝓝 (q₀, (0 : E3)), ContDiffAt ℝ ∞ (G i) r := fun i =>
    (((hI₁ i).eventually (hL _ _ (hE i))).and (hI i)).mono fun r hr => hr.1.comp r hr.2
  have hinj : ∀ i v, fderiv ℝ (G i) (q₀, (0 : E3)) (0, v) = 0 → v = 0 := by
    intro i v hv
    have h1 : HasFDerivAt (fun w : E3 => G i (q₀, w))
        ((fderiv ℝ (G i) (q₀, (0 : E3))).comp (ContinuousLinearMap.inr ℝ _ _)) 0 :=
      ((hG i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : E3)
        (hasFDerivAt_prodMk_right _ (0 : E3))
    have h2 : G i (q₀, 0) = 0 := by simp only [G, hI₀, add_zero, hL₀ _ _ (hE i)]
    have h3 : HasFDerivAt (fun w : E3 => E i (p i, G i (q₀, w)))
        ((fderiv ℝ (E i) (p i, 0)).comp ((0 : E3 →L[ℝ] E3).prod
          ((fderiv ℝ (G i) (q₀, (0 : E3))).comp (ContinuousLinearMap.inr ℝ _ _)))) 0 := by
      refine HasFDerivAt.comp (0 : E3) ?_ ((hasFDerivAt_const (p i) (0 : E3)).prodMk h1)
      rw [h2]
      exact ((hE i).contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h4 : (fun w : E3 => E i (p i, G i (q₀, w))) =ᶠ[𝓝 0] fun w => p i + w := by
      have h5 : Tendsto (fun w : E3 => I i (q₀, w)) (𝓝 0) (𝓝 (p i, p i)) :=
        (hI₁ i).comp ((continuous_const.prodMk continuous_id).tendsto' _ _ rfl)
      filter_upwards [h5.eventually (hEL _ _ (hE i))] with w hw
      show E i (p i, L (E i) (p i) (I i (q₀, w))) = p i + w
      rw [hI₀] at hw ⊢
      exact hw
    have h6 := h3.unique (((hasFDerivAt_id (0 : E3)).const_add (p i)).congr_of_eventuallyEq h4)
    have h7 : fderiv ℝ (E i) (p i, 0) (0, fderiv ℝ (G i) (q₀, (0 : E3)) (0, v)) = v :=
      (DFunLike.congr_fun h6 v :)
    rwa [(hE i).fderiv_apply, hv, eq_comm] at h7
  have hblock : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, nestedBlock 𝒮 i = nestedBlock 𝒮 j :=
    fun S hS i hi j hj => nestedBlock_congr h.nested hS hi hj
  obtain ⟨N, Ψ, u', hN, hqN, hΨ, hu', hΨ₀, hpos, heq⟩ := exists_reparametrisation h p hG
    (fun S hS i hi j hj => by
      simp only [G, I, b, hcongr S hS i hi j hj, hblock S hS i hi j hj, hp S hS i hi j hj]) hinj
  have hnear : ∀ᶠ q in 𝓝 q₀, q ∈ N ∧ (∀ i, ContDiffAt ℝ ∞ (b i) q) ∧
      f (Z (stratumDisplacement q)) = stratumDisplacement q ∧
      ∀ i, L (E i) (p i) ((A i (Z (stratumDisplacement q))).1,
        E i (A i (Z (stratumDisplacement q))))
        = (A i (Z (stratumDisplacement q))).2 := by
    refine (hN.eventually_mem hqN).and ((eventually_all.2 hb).and ((htend.eventually hfZ).and
      (eventually_all.2 fun i => ?_)))
    have h1 : Tendsto (fun q : StratumParameters 𝒮 => A i (Z (stratumDisplacement q))) (𝓝 q₀)
        (𝓝 (p i, 0)) := by
      rw [← hA₀]
      refine ((A i).continuous.tendsto p).comp (Tendsto.comp ?_ htend)
      have h2 := hZ.self_of_nhds.continuousAt
      rwa [ContinuousAt, hZp] at h2
    exact h1.eventually (hLE _ _ (hE i))
  obtain ⟨N', hN', hNo', hqN'⟩ := eventually_nhds_iff.1 hnear
  refine ⟨N', fun q => (fun i => b i q, (Ψ q).2), u', hNo', hqN', ?_, hu', ?_,
    fun q hq => hpos q (hN' q hq).1, fun q hq i => ?_⟩
  · exact (contDiffOn_pi.2 fun i q hq => ((hN' q hq).2.1 i).contDiffWithinAt).prodMk
      (hΨ.mono fun q hq => (hN' q hq).1).snd
  · exact Prod.ext (funext hb₀) (congrArg Prod.snd hΨ₀ :)
  · obtain ⟨hqN, -, hfz, hl⟩ := hN' q hq
    set z := Z (stratumDisplacement q) with hz
    have hfi : ∀ j, E j (A j z) = stratumDisplacement q j := congrFun hfz
    have hmb : blockMean (nestedBlock 𝒮 i) (fun j => b j q) = b i q :=
      blockMean_nestedBlock (f := fun j => b j q)
        (fun S hS j hj k hk => by simp only [b, hblock S hS j hj k hk]) i
    have hw : ∀ j, G j (q, tail q j) = z j - b j q := fun j => by
      have h1 : I j (q, tail q j) = ((A j z).1, E j (A j z)) :=
        Prod.ext (hB j z).symm (hfi j).symm
      show L (E j) (p j) (I j (q, tail q j)) = _
      rw [h1, hl j]
      exact congrArg (z j - ·) (hB j z)
    have h0 : blockMean (nestedBlock 𝒮 i) (Ψ q).1 = 0 := by
      rw [show (Ψ q).1 = z - fun j => b j q from
        funext fun j => (heq q hqN j).1.trans (hw j), ← hB, map_sub, hB, hB, hmb]
      exact sub_self _
    have ht : tail (Ψ q) i = z i - b i q := by
      have h1 : blockMean (nestedBlock 𝒮 i) (Ψ q).1 + tail (Ψ q) i = z i - b i q :=
        (heq q hqN i).2.trans (hw i)
      rwa [h0, zero_add] at h1
    show stratumDisplacement q i = E i (blockMean (nestedBlock 𝒮 i) (fun j => b j q), tail (Ψ q) i)
    rw [hmb, ht, ← hfi i]
    exact congrArg (E i) (Prod.ext (hB i z) (congrArg (z i - ·) (hB i z)))

end FurtherNotions.StratumCoordinates

end
