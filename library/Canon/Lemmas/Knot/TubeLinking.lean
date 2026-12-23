/-
Linking numbers of curves carried by two tubes from one solid torus.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Knot.TubeShrink
import Mathlib.Topology.Homotopy.Lifting

/-!
# Linking numbers inside a tube

Let `A` and `B` be tubes of two knots of `ℝ³` that preserve orientation and whose cores have
linking number zero with their parallels, and let curves `a i` of the solid torus be carried by
them to the components of two links.  Then two components of the first link have the same Gauss
linking integral as the corresponding components of the second.

The difference of the two linking numbers with the `j`-th curve is a homomorphism on the group of
the solid torus without that curve.  It vanishes on the meridian of the curve, so it only depends
on the free homotopy class in the solid torus, and it vanishes on the parallels far out.

## Main results

* `Knot.linkingIntegral_comp_int_mul`: multiples of closed curves link bilinearly.
* `Knot.Tube.exists_continuous_lift_to_coordinates`: maps into an open solid torus lift to
  `ℝ × ℂ`.
* `Knot.Tube.linkingIntegral_apply_eq`: the linking integrals of the two links agree.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Real

noncomputable section

namespace Knot

/-- Running two closed curves `n` and `m` times multiplies their Gauss linking integral by
`n * m`. -/
theorem linkingIntegral_comp_int_mul {c d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hd : ContDiff ℝ 1 d) (hpc : Periodic c (2 * π)) (hpd : Periodic d (2 * π))
    (hne : ∀ s t, c s ≠ d t) (n m : ℤ) :
    linkingIntegral (fun s => c (n * s)) (fun t => d (m * t)) =
      n * m * linkingIntegral c d := by
  have right : ∀ {K δ : ℝ → EuclideanSpace ℝ (Fin 3)} (_ : ContDiff ℝ 1 K) (_ : ContDiff ℝ 1 δ)
      (_ : Periodic K (2 * π)) (_ : Periodic δ (2 * π)) (_ : ∀ s t, K s ≠ δ t) (k : ℤ),
      linkingIntegral K (fun t => δ (k * t)) = k * linkingIntegral K δ := by
    intro K δ hK hδ hpK hpδ hKδ k
    have hδk : ContDiff ℝ 1 fun t : ℝ => δ (k * t) := hδ.comp (contDiff_const.mul contDiff_id)
    have hpk : Periodic (fun t : ℝ => δ (k * t)) (2 * π) := fun t => by
      show δ (k * (t + 2 * π)) = δ (k * t)
      rw [mul_add]; exact hpδ.int_mul k _
    have hE : ∀ z, curveLoop δ hδ.continuous hpδ z ∉ range K := fun z ⟨s, hs⟩ => by
      obtain ⟨t, ht⟩ := curveLoop_mem_range δ hδ.continuous hpδ z
      exact hKδ s t (hs.trans ht.symm)
    have hl : ∀ z, curveLoop _ hδk.continuous hpk z ∉ range K := fun z ⟨s, hs⟩ => by
      obtain ⟨t, ht⟩ := curveLoop_mem_range _ hδk.continuous hpk z
      exact hKδ s _ (hs.trans ht.symm)
    rw [← linkingWith_mul_eq hK hpK hδk _ hl (curveLoop_exp _ _ _),
      ← linkingWith_mul_eq hK hpK hδ _ hE (curveLoop_exp _ _ _)]
    have : linkingWith hK hpK _ hl = k * linkingWith hK hpK _ hE := by
      refine loopLinking_eq_mul_of_lift hK hpK _ _ (θ := fun s => k * s) (by fun_prop)
        (fun s => by ring) fun s => Subtype.ext ?_
      show curveLoop _ hδk.continuous hpk (Circle.exp _) = curveLoop _ hδ.continuous hpδ _
      rw [curveLoop_exp, curveLoop_exp]
      congr 1
      ring
    rw [this]
    push_cast
    ring
  have hcn : ContDiff ℝ 1 fun t : ℝ => c (n * t) := hc.comp (contDiff_const.mul contDiff_id)
  have hpn : Periodic (fun t : ℝ => c (n * t)) (2 * π) := fun t => by
    show c (n * (t + 2 * π)) = c (n * t)
    rw [mul_add]; exact hpc.int_mul n _
  rw [right hcn hd hpn hpd (fun s t => hne _ _) m,
    linkingIntegral_symm hcn hd fun s t => hne _ _, right hd hc hpd hpc
      (fun s t => (hne t s).symm) n,
    linkingIntegral_symm hd hc fun s t => (hne t s).symm]
  ring

namespace Tube

section lift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A map of a simply connected space into the open solid torus of a tube lifts to `ℝ × ℂ`. -/
theorem exists_continuous_lift_to_coordinates (A : Tube L) (i : Fin n) {Y : Type*}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(Y, M)) (hf : ∀ y, f y ∈ range (A i)) :
    ∃ g : C(Y, ℝ × ℂ), ∀ y, A i (g y) = f y := by
  let r : C(Y, AddCircle (2 * π) × ℂ) :=
    ⟨fun y => (A.rangeHomeomorph i).symm ⟨f y, hf y⟩,
      (A.rangeHomeomorph i).symm.continuous.comp (f.continuous.subtype_mk _)⟩
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (r y₀).1
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
      ((⟨Prod.fst, continuous_fst⟩ : C(AddCircle (2 * π) × ℂ, AddCircle (2 * π))).comp r) y₀ x₀ hx₀
  refine ⟨⟨fun y => (θ y, (r y).2), θ.continuous.prodMk (continuous_snd.comp r.continuous)⟩,
    fun y => ?_⟩
  have h1 : ((θ y : AddCircle (2 * π)), (r y).2) = r y := Prod.ext (congrFun hθ y) rfl
  show A i (θ y, (r y).2) = f y
  rw [← A.coe_rangeHomeomorph_coe i, h1]
  exact congrArg Subtype.val ((A.rangeHomeomorph i).apply_symm_apply ⟨f y, hf y⟩)

/-- Two lifts to `ℝ × ℂ` of one map into a solid torus differ by whole turns. -/
theorem exists_int_of_apply_comp_eq (A : Tube L) (i : Fin n) {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] [Nonempty Y] {g g' : Y → ℝ × ℂ} (hg : Continuous g)
    (hg' : Continuous g') (h : ∀ y, A i (g y) = A i (g' y)) :
    ∃ k : ℤ, ∀ y, g' y = g y + ((k : ℝ) * (2 * π), (0 : ℂ)) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  choose _ hw k hk using fun y => A.injective (h y).symm
  have hk' : Continuous fun y => (k y : ℝ) := by
    have : (fun y => (k y : ℝ)) = fun y => ((g' y).1 - (g y).1) / (2 * π) := funext fun y => by
      rw [hk y, mul_div_assoc, div_self hπ, mul_one]
    rw [this]
    exact ((continuous_fst.comp hg').sub (continuous_fst.comp hg)).div_const _
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hk'
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨k y₀, fun y => Prod.ext ?_ ?_⟩
  · have := hk y
    rw [PreconnectedSpace.constant inferInstance hkc (x := y) (y := y₀)] at this
    show (g' y).1 = (g y).1 + _
    linarith
  · show (g' y).2 = (g y).2 + 0
    rw [add_zero, hw y]

/-- A tube with closed tube inside a set gives one that lies inside it. -/
theorem exists_forall_mem_of_closedTube_subset [IsManifold (𝓡 3) ∞ M] (T : Tube L) {U : Set M}
    (h : T.closedTube ⊆ U) : ∃ T' : Tube L, ∀ i p, T' i p ∈ U := by
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, radialShrink 1 p.2) :=
    contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => zero_le_one)
  refine ⟨{
    toFun := fun i p => T i (p.1, radialShrink 1 p.2)
    contMDiff' := fun i => by
      have := (T.contMDiff_self i).comp hΦ.contMDiff
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact this
    periodic' := fun i t w => T.periodic i t _
    mfderiv_injective' := fun i p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have e : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((T i) ∘ fun p : ℝ × ℂ => (p.1, radialShrink 1 p.2)) p =
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, radialShrink 1 p.2)).comp
            (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => (p.1, radialShrink 1 p.2)) p) :=
        mfderiv_comp p (((T.contMDiff_self i).mdifferentiable (by simp)) _)
          ((hΦ.contMDiff.mdifferentiable (by simp)) _)
      show Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((T i) ∘ fun p : ℝ × ℂ => (p.1, radialShrink 1 p.2)) p)
      rw [e, mfderiv_eq_fderiv]
      exact (T.mfderiv_self_injective i _).comp (fderiv_prod_radialShrink_injective zero_le_one p)
    injective' := fun i j s t w w' h => by
      obtain ⟨hij, hw, hk⟩ := T.injective h
      exact ⟨hij, radialShrink_injective zero_le_one hw, hk⟩
    core' := fun i t => by simp [T.core] }, fun i p => h ?_⟩
  refine mem_iUnion.2 ⟨i, (p.1, radialShrink 1 p.2), ⟨mem_univ _, ?_⟩, rfl⟩
  have := mul_normSq_radialShrink_lt zero_le_one p.2
  rw [one_mul, Complex.normSq_eq_norm_sq] at this
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (radialShrink 1 p.2)]

end lift

section space

variable {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The determinant of the derivative of a tube of `ℝ³` at a point. -/
private def spaceFrameDet (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℂ) : ℝ :=
  GaussLinking.det3 (coords3 (fderiv ℝ F p (1, 0))) (coords3 (fderiv ℝ F p (0, 1)))
    (coords3 (fderiv ℝ F p (0, Complex.I)))

/-- A tube of positive frame at one point of the core has positive frame everywhere. -/
private theorem spaceFrameDet_pos (A : Tube K) (hA : 0 < A.coreFrameDet 0) (p : ℝ × ℂ) :
    0 < spaceFrameDet (A 0) p := by
  have hc : Continuous (spaceFrameDet (A 0)) := by
    have h := (A.contDiff_apply 0).continuous_fderiv (by simp)
    have := fun v : ℝ × ℂ => coords3.continuous.comp (h.clm_apply (continuous_const (y := v)))
    unfold spaceFrameDet GaussLinking.det3
    have h1 := this (1, 0)
    have h2 := this (0, 1)
    have h3 := this (0, Complex.I)
    fun_prop
  by_contra hle
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ (0, 0))
    hc.continuousOn ⟨not_lt.1 hle, hA.le⟩
  have hinj := A.mfderiv_injective 0 q
  rw [mfderiv_eq_fderiv_of_euclidean] at hinj
  exact det3_fderiv_ne_zero hinj hq

/-- The determinant of a frame is multiplicative. -/
private theorem spaceFrameDet_comp {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {G : ℝ × ℂ → ℝ × ℂ}
    {p : ℝ × ℂ} (hF : DifferentiableAt ℝ F (G p)) (hG : DifferentiableAt ℝ G p) :
    spaceFrameDet (fun x => F (G x)) p =
      GaussLinking.det3
          ((fderiv ℝ G p (1, 0)).1, (fderiv ℝ G p (1, 0)).2.re, (fderiv ℝ G p (1, 0)).2.im)
          ((fderiv ℝ G p (0, 1)).1, (fderiv ℝ G p (0, 1)).2.re, (fderiv ℝ G p (0, 1)).2.im)
          ((fderiv ℝ G p (0, Complex.I)).1, (fderiv ℝ G p (0, Complex.I)).2.re,
            (fderiv ℝ G p (0, Complex.I)).2.im) * spaceFrameDet F (G p) := by
  set u : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ :=
    coords3.toContinuousLinearMap.comp (fderiv ℝ F (G p)) with hu
  have e : fderiv ℝ (fun x => F (G x)) p = (fderiv ℝ F (G p)).comp (fderiv ℝ G p) :=
    fderiv_comp p hF hG
  have hfrac : ∀ v : ℝ × ℂ, u v =
      v.1 • u (1, 0) + v.2.re • u (0, 1) + v.2.im • u (0, Complex.I) := by
    intro v
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  unfold spaceFrameDet
  rw [e]
  simp only [ContinuousLinearMap.comp_apply]
  show GaussLinking.det3 (u _) (u _) (u _) = _
  rw [hfrac (fderiv ℝ G p (1, 0)), hfrac (fderiv ℝ G p (0, 1)),
    hfrac (fderiv ℝ G p (0, Complex.I))]
  show _ = _ * GaussLinking.det3 (u (1, 0)) (u (0, 1)) (u (0, Complex.I))
  simp only [GaussLinking.det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  ring

private theorem sign_mul_of_pos {c x : ℝ} (hx : 0 < x) : Real.sign (c * x) = Real.sign c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hx)]
  · rw [zero_mul]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hx)]

/-- A curve of the solid torus and a parallel outside it have linking number zero under a tube
whose core has linking number zero with its parallel. -/
theorem linkingIntegral_apply_far_eq_zero (C : Tube K)
    (hC0 : linkingIntegral (K 0) (fun s => C 0 (s, 1)) = 0) {c : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c)
    {m : ℤ} (hm : ∀ s, c (s + 2 * π) = c s + ((m : ℝ) * (2 * π), (0 : ℂ))) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : ∀ s, ‖(c s).2‖ < R) (k : ℤ) :
    linkingIntegral (fun u => C 0 (c u)) (fun t => C 0 ((k : ℝ) * t, (R : ℂ))) = 0 := by
  have hCs : ContDiff ℝ ∞ (C 0) := C.contDiff_apply 0
  let p : ℝ → ℝ × ℂ := fun s => (s, (R : ℂ))
  have step1 : linkingIntegral (fun u => C 0 (c u)) (fun t => C 0 (p ((k : ℝ) * t))) =
      linkingIntegral (fun u => C 0 ((m : ℝ) * u, 0)) (fun t => C 0 (p ((k : ℝ) * t))) := by
    let τ : ℝ → ℝ := fun u => Real.smoothTransition u
    have h := linkingIntegral_eq_of_contDiff_family
      (g₁ := fun v u => C 0 ((1 - τ v) • c u + τ v • ((m : ℝ) * u, (0 : ℂ))))
      (g₂ := fun _ t => C 0 (p ((k : ℝ) * t)))
      ((hCs.of_le ENat.LEInfty.out).comp (((contDiff_const.sub
          (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
          ((hc.of_le ENat.LEInfty.out).comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          ((contDiff_const.mul contDiff_snd).prodMk contDiff_const))))
      ((hCs.of_le ENat.LEInfty.out).comp
        ((contDiff_const.mul contDiff_snd).prodMk contDiff_const))
      (fun v u => by
        refine C.apply_eq_iff.2 ⟨rfl, by simp [hm u], m, ?_⟩
        simp [hm u]; ring)
      (fun _ t => by
        refine C.apply_eq_iff.2 ⟨rfl, rfl, k, ?_⟩
        show (k : ℝ) * (t + 2 * π) - (k : ℝ) * t = (k : ℝ) * (2 * π)
        ring)
      (fun v s t h => by
        have h2 := congrArg norm (C.injective h).2.1
        simp only [Prod.smul_snd, smul_zero, add_zero, norm_smul,
          Real.norm_eq_abs, Complex.norm_real] at h2
        rw [abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one v)),
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at h2
        have := mul_le_of_le_one_left (norm_nonneg (c s).2)
          (show 1 - τ v ≤ 1 by have := Real.smoothTransition.nonneg v; simp only [τ]; linarith)
        linarith [hR s])
      0 1
    simpa [τ] using h
  have step2 : linkingIntegral (fun u => C 0 (u, 0)) (fun t => C 0 (p t)) =
      linkingIntegral (fun u => C 0 (u, 0)) (fun t => C 0 (t, 1)) := by
    have h := linkingIntegral_eq_of_contDiff_family
      (g₁ := fun _ u => C 0 (u, (0 : ℂ)))
      (g₂ := fun v t => C 0 (t, ((1 + (R - 1) * Real.smoothTransition v : ℝ) : ℂ)))
      ((hCs.of_le ENat.LEInfty.out).comp (contDiff_snd.prodMk contDiff_const))
      ((hCs.of_le ENat.LEInfty.out).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul
          (Real.smoothTransition.contDiff.comp contDiff_fst))))))
      (fun _ u => C.periodic 0 u 0) (fun _ t => C.periodic 0 t _)
      (fun v s t h => by
        have h2 : (0 : ℝ) = 1 + (R - 1) * Real.smoothTransition v :=
          Complex.ofReal_injective ((Complex.ofReal_zero).trans (C.injective h).2.1)
        nlinarith [Real.smoothTransition.nonneg v])
      1 0
    simpa [p] using h
  rw [step1]
  have hne : ∀ s t, C 0 (s, (0 : ℂ)) ≠ C 0 (p t) := fun s t h => by
    have := congrArg norm (C.injective h).2.1
    simp only [norm_zero, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at this
    linarith
  rw [show (fun u => C 0 ((m : ℝ) * u, (0 : ℂ))) =
      fun u => (fun u => C 0 (u, (0 : ℂ))) ((m : ℝ) * u) from rfl,
    linkingIntegral_comp_int_mul (c := fun u => C 0 (u, (0 : ℂ))) (d := fun t => C 0 (p t))
      ((hCs.of_le ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const))
      ((hCs.of_le ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const))
      (fun u => C.periodic 0 u 0) (fun t => C.periodic 0 t _) hne m (k),
    step2, show (fun u => C 0 (u, (0 : ℂ))) = K 0 from funext (C.core 0), hC0, mul_zero]

/-- Two components carried from one solid torus by tubes with positive frames and zero framing
have the same linking integrals. -/
theorem linkingIntegral_apply_eq (A : Tube K) (B : Tube K') (hA : 0 < A.coreFrameDet 0)
    (hB : 0 < B.coreFrameDet 0)
    (hA0 : linkingIntegral (K 0) (fun s => A 0 (s, 1)) = 0)
    (hB0 : linkingIntegral (K' 0) (fun s => B 0 (s, 1)) = 0) {n : ℕ} {a : Fin n → ℝ → ℝ × ℂ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    {S S' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hS : ∀ i s, S i s = A 0 (a i s))
    (hS' : ∀ i s, S' i s = B 0 (a i s)) {i j : Fin n} (hij : i ≠ j) :
    linkingIntegral (S i) (S j) = linkingIntegral (S' i) (S' j) := by
  have hAs : ContDiff ℝ ∞ (A 0) := A.contDiff_apply 0
  have hBs : ContDiff ℝ ∞ (B 0) := B.contDiff_apply 0
  -- the curves move by whole turns in a period
  have hturn : ∀ i, ∃ m : ℤ, ∀ s, a i (s + 2 * π) = a i s + ((m : ℝ) * (2 * π), (0 : ℂ)) :=
    fun i => A.exists_int_of_apply_comp_eq 0 (ha i).continuous
      ((ha i).continuous.comp (continuous_id.add continuous_const)) fun s => by
      show A 0 (a i s) = A 0 (a i (s + 2 * π))
      rw [← hS, ← hS, (S.periodic i) s]
  choose m hm using hturn
  have hiff : ∀ {x y : ℝ × ℂ}, B 0 x = B 0 y → A 0 x = A 0 y := fun {x y} h => by
    obtain ⟨-, hw, hk⟩ := B.injective h
    exact A.apply_eq_iff.2 ⟨rfl, hw, hk⟩
  -- a tube of the `j`-th component inside the solid torus
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨range (A 0), (A.isOpenMap 0).isOpen_range⟩
  obtain ⟨T₀, hT₀⟩ := exists_closedTube_subset (S.component j) U.isOpen (fun x hx => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨a j t, (hS j t).symm⟩)
  obtain ⟨T, hT⟩ := T₀.exists_forall_mem_of_closedTube_subset hT₀
  have hTs : ContDiff ℝ ∞ (T 0) := T.contDiff_apply 0
  obtain ⟨g, hg⟩ := A.exists_continuous_lift_to_coordinates 0 ⟨T 0, hTs.continuous⟩ (hT 0)
  simp only [ContinuousMap.coe_mk] at hg
  have hgs : ContDiff ℝ ∞ g := A.contDiff_of_apply_comp 0 g.continuous (by
    rw [show (fun p => A 0 (g p)) = T 0 from funext hg]
    exact hTs.contMDiff)
  obtain ⟨k₀, hk₀⟩ := A.exists_int_of_apply_comp_eq 0 g.continuous
    (g' := fun p : ℝ × ℂ => g (p.1 + 2 * π, p.2))
    (g.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    fun p => by rw [hg, hg]; exact (T.periodic 0 p.1 p.2).symm
  obtain ⟨k₁, hk₁⟩ := A.exists_int_of_apply_comp_eq 0 (ha j).continuous
    (g' := fun t : ℝ => g (t, 0)) (g.continuous.comp (continuous_id.prodMk continuous_const))
    fun t => by rw [hg, T.core]; exact (hS j t).symm
  have hgd : ∀ p, fderiv ℝ (T 0) p = (fderiv ℝ (A 0) (g p)).comp (fderiv ℝ g p) := fun p => by
    rw [← show (fun p => A 0 (g p)) = T 0 from funext hg]
    exact fderiv_comp p ((hAs.differentiable (by simp)) _) ((hgs.differentiable (by simp)) _)
  have hginj : ∀ p, Function.Injective (fderiv ℝ g p) := fun p v w hvw => by
    have h := T.mfderiv_injective 0 p
    rw [mfderiv_eq_fderiv_of_euclidean, hgd] at h
    exact h (congrArg (fderiv ℝ (A 0) (g p)) hvw)
  let T' : Tube (S'.component j) :=
    { toFun := fun _ p => B 0 (g p)
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (hBs.comp hgs).contMDiff
      periodic' := fun _ t w => by
        rw [hk₀ (t, w)]
        exact B.apply_eq_iff.2 ⟨rfl, by simp, k₀, by simp⟩
      mfderiv_injective' := fun _ p => by
        rw [mfderiv_eq_fderiv_of_euclidean,
          fderiv_fun_comp p ((hBs.differentiable (by simp)) _) ((hgs.differentiable (by simp)) _)]
        have h := B.mfderiv_injective 0 (g p)
        rw [mfderiv_eq_fderiv_of_euclidean] at h
        exact h.comp (hginj p)
      injective' := fun k l s t w w' h => by
        have h' := hiff h
        rw [hg, hg] at h'
        obtain ⟨-, hw, hk⟩ := T.injective h'
        exact ⟨Subsingleton.elim k l, hw, hk⟩
      core' := fun _ t => by
        show B 0 (g (t, 0)) = S' j t
        rw [hk₁ t, hS']
        exact B.apply_eq_iff.2 ⟨rfl, by simp, k₁, by simp⟩ }
  have hsign : Real.sign (T.coreFrameDet 0) = Real.sign (T'.coreFrameDet 0) := by
    have e1 : T.coreFrameDet 0 = spaceFrameDet (fun p => A 0 (g p)) (0, 0) := by
      rw [show (fun p => A 0 (g p)) = T 0 from funext hg]; rfl
    have e2 : T'.coreFrameDet 0 = spaceFrameDet (fun p => B 0 (g p)) (0, 0) := rfl
    rw [e1, e2, spaceFrameDet_comp ((hAs.differentiable (by simp)) _) 
        ((hgs.differentiable (by simp)) _),
      spaceFrameDet_comp ((hBs.differentiable (by simp)) _) ((hgs.differentiable (by simp)) _),
      sign_mul_of_pos (spaceFrameDet_pos A hA _), sign_mul_of_pos (spaceFrameDet_pos B hB _)]
  -- the difference of the two linking numbers on the solid torus without the component
  let TU := T.restrict U (fun k t => ⟨a j t, (hS j t).symm⟩) hT
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range hAs.continuous)
  set X := ↥(range ((S.component j).restrict U (fun k t => ⟨a j t, (hS j t).symm⟩) 0))ᶜ
  have hpathX : PathConnectedSpace X :=
    isPathConnected_iff_pathConnectedSpace.1 (TU.isPathConnected_compl_range 0)
  let ρ : C(U, AddCircle (2 * π) × ℂ) :=
    ⟨fun x => (A.rangeHomeomorph 0).symm x, (A.rangeHomeomorph 0).symm.continuous⟩
  have hρ : ∀ p, ∀ h : A 0 p ∈ U, B.circleMap 0 (ρ ⟨A 0 p, h⟩) = B 0 p := fun p h => by
    have : ρ ⟨A 0 p, h⟩ = ((p.1 : AddCircle (2 * π)), p.2) :=
      (A.rangeHomeomorph 0).symm_apply_eq.2 (Subtype.ext rfl)
    rw [this]; rfl
  let fA : C(X, ↥(range (S j))ᶜ) :=
    ⟨fun x => ⟨(x.1 : EuclideanSpace ℝ (Fin 3)), fun ⟨t, ht⟩ => x.2 ⟨t, Subtype.ext ht⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let fB : C(X, ↥(range (S' j))ᶜ) :=
    ⟨fun x => ⟨B.circleMap 0 (ρ x.1), fun ⟨t, ht⟩ => by
      obtain ⟨⟨y, p, rfl⟩, hy⟩ := x
      exact hy ⟨t, Subtype.ext ((hS j t).trans (hiff
        ((hS' j t).symm.trans (ht.trans (hρ p ⟨p, rfl⟩)))))⟩⟩,
      ((B.continuous_circleMap 0).comp (ρ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hSj : ∀ {Z : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (l : Fin n), ContDiff ℝ 1 (Z l) :=
    fun {Z} l => (Z.contDiff l).of_le ENat.LEInfty.out
  have hmem : ∀ p : ℝ × ℂ, A 0 p ∈ U := fun p => ⟨p, rfl⟩
  -- loops of the complement given by curves of the coordinates
  have mkLoop : ∀ (c : ℝ → ℝ × ℂ) (d : ℤ), Continuous c →
      (∀ t, c (t + 2 * π) = c t + ((d : ℝ) * (2 * π), (0 : ℂ))) →
      (∀ t u, A 0 (c t) ≠ S j u) →
      ∃ ℓ : C(Circle, X), ∀ t, ((ℓ (Circle.exp t)).1 : EuclideanSpace ℝ (Fin 3)) = A 0 (c t) := by
    intro c d hc hp hne
    have hcont : Continuous fun t => (⟨⟨A 0 (c t), hmem _⟩, fun ⟨u, hu⟩ =>
        hne t u (congrArg Subtype.val hu).symm⟩ : X) :=
      ((hAs.continuous.comp hc).subtype_mk _).subtype_mk _
    refine ⟨curveLoop _ hcont fun t => Subtype.ext (Subtype.ext ?_), fun t =>
      congrArg (fun x : X => (x.1 : EuclideanSpace ℝ (Fin 3))) (curveLoop_exp _ hcont _ t)⟩
    show A 0 (c (t + 2 * π)) = A 0 (c t)
    rw [hp]
    exact A.apply_eq_iff.2 ⟨rfl, by simp, d, by simp⟩
  -- the value of the difference on a loop given in coordinates
  have value : ∀ {b : X} (g : FundamentalGroup X b) (ℓ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g ℓ → ∀ (c : ℝ → ℝ × ℂ), ContDiff ℝ 1 c →
      (∀ t, ((ℓ (Circle.exp t)).1 : EuclideanSpace ℝ (Fin 3)) = A 0 (c t)) →
      ((Multiplicative.toAdd (linkingHom (hSj j) (S.periodic j) (fA b)
          (FundamentalGroup.map fA b g) /
        linkingHom (hSj j) (S'.periodic j) (fB b) (FundamentalGroup.map fB b g)) : ℤ) : ℝ) *
          (4 * π) =
      linkingIntegral (S j) (fun t => A 0 (c t)) - linkingIntegral (S' j) (fun t => B 0 (c t)) := by
    intro b g ℓ hg c hc hℓ
    have hAc : ContDiff ℝ 1 fun t => A 0 (c t) := (hAs.of_le ENat.LEInfty.out).comp hc
    have hBc : ContDiff ℝ 1 fun t => B 0 (c t) := (hBs.of_le ENat.LEInfty.out).comp hc
    rw [linkingHom_eq_linkingWith (hSj j) (S.periodic j) fA hg
        ⟨fun z => (fA (ℓ z)).1, continuous_subtype_val.comp (fA.continuous.comp ℓ.continuous)⟩
        (fun z => (fA (ℓ z)).2) fun z => rfl,
      linkingHom_eq_linkingWith (hSj j) (S'.periodic j) fB hg
        ⟨fun z => (fB (ℓ z)).1, continuous_subtype_val.comp (fB.continuous.comp ℓ.continuous)⟩
        (fun z => (fB (ℓ z)).2) fun z => rfl,
      ← linkingWith_mul_eq (hSj j) (S.periodic j) hAc
        ⟨fun z => (fA (ℓ z)).1, continuous_subtype_val.comp (fA.continuous.comp ℓ.continuous)⟩
        (fun z => (fA (ℓ z)).2) hℓ,
      ← linkingWith_mul_eq (hSj j) (S'.periodic j) hBc
        ⟨fun z => (fB (ℓ z)).1, continuous_subtype_val.comp (fB.continuous.comp ℓ.continuous)⟩
        (fun z => (fB (ℓ z)).2) fun t => by
          show B.circleMap 0 (ρ (ℓ (Circle.exp t)).1) = B 0 (c t)
          rw [← hρ (c t) (hmem _)]
          exact congrArg _ (congrArg ρ (Subtype.ext (hℓ t)))]
    simp only [toAdd_div, toAdd_ofAdd]
    push_cast
    ring
  -- a meridian of the component
  have hmer0 : ∀ u t : ℝ, T 0 (0, Complex.exp (t * Complex.I)) ≠ S j u := fun u t h => by
    rw [show S j u = S.component j 0 u from rfl, ← T.core 0 u] at h
    exact Complex.exp_ne_zero _ (T.injective h).2.1
  have hcμ : ContDiff ℝ 1 fun t : ℝ => g (0, Complex.exp (t * Complex.I)) :=
    (hgs.of_le ENat.LEInfty.out).comp
      (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  obtain ⟨ℓμ, hℓμ⟩ := mkLoop (fun t => g (0, Complex.exp (t * Complex.I))) 0 hcμ.continuous
    (fun t => by
      have : Complex.exp (((t + 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      show g _ = g _ + _
      rw [this]
      simp) fun t u => by rw [hg]; exact hmer0 u t
  let μ : Path (ℓμ 1) (ℓμ 1) := FundamentalGroup.circleLoop ℓμ
  have hμ : ∀ s : I, ((μ s).1 : U) = TU 0 (0, Complex.exp (2 * π * s * Complex.I)) := fun s => by
    apply Subtype.ext
    show ((ℓμ (Circle.exp (2 * π * s))).1 : EuclideanSpace ℝ (Fin 3)) = T 0 _
    rw [hℓμ, hg]; push_cast; rfl
  let φ : FundamentalGroup X (ℓμ 1) →* Multiplicative ℤ :=
    ((linkingHom (hSj j) (S.periodic j) (fA _)).comp (FundamentalGroup.map fA _)) /
      ((linkingHom (hSj j) (S'.periodic j) (fB _)).comp (FundamentalGroup.map fB _))
  have hφ0 : ∀ {x : Multiplicative ℤ}, ((Multiplicative.toAdd x : ℤ) : ℝ) * (4 * π) = 0 →
      x = 1 := by
    intro x h
    rcases mul_eq_zero.1 h with h | h
    · exact toAdd_eq_zero.1 (by exact_mod_cast h)
    · exact absurd h (by positivity)
  have hmerval : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = 1 := hφ0 <| by
    rw [show φ _ = _ / _ from rfl]
    refine (value _ ℓμ (FundamentalGroup.representsLoop_circleClass ℓμ) _ hcμ hℓμ).trans ?_
    have e1 : (fun t : ℝ => A 0 (g (0, Complex.exp (t * Complex.I)))) = T.meridian 0 0 :=
      funext fun t => hg _
    have e2 : (fun t : ℝ => B 0 (g (0, Complex.exp (t * Complex.I)))) = T'.meridian 0 0 :=
      funext fun t => rfl
    rw [e1, e2, show S j = S.component j 0 from rfl, show S' j = S'.component j 0 from rfl,
      T.linkingIntegral_meridian, T'.linkingIntegral_meridian, hsign, sub_self]
  obtain ⟨Φ, hΦ⟩ := TU.exists_monoidHom_comp_eq_of_map_meridian 0 μ hμ φ hmerval
  -- the two loops
  have hai : ∀ t u, A 0 (a i t) ≠ S j u := fun t u h => by
    rw [← hS] at h; exact hij (S.injective h).1
  obtain ⟨ℓ, hℓ⟩ := mkLoop (a i) (m i) (ha i).continuous (hm i) hai
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ u, ‖(a j u).2‖ < R := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      (ha j).continuous.snd.continuousOn
    refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun u => ?_⟩
    have hper : Periodic (fun u => (a j u).2) (2 * π) := fun u => by simp [hm j u]
    obtain ⟨v, hv, e⟩ := hper.exists_mem_Ico₀ (by positivity) u
    rw [e]
    linarith [hC v (Ico_subset_Icc_self hv), le_max_left C 0]
  have hc₁ : ContDiff ℝ ∞ fun t : ℝ => ((m i : ℝ) * t, (R : ℂ)) :=
    (contDiff_const.mul contDiff_id).prodMk contDiff_const
  have hfar : ∀ t u, A 0 ((m i : ℝ) * t, (R : ℂ)) ≠ S j u := fun t u h => by
    rw [hS] at h
    have := congrArg norm (A.injective h).2.1
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith [hR u]
  obtain ⟨ℓ', hℓ'⟩ := mkLoop _ (m i) hc₁.continuous (fun t => by
    refine Prod.ext ?_ (by simp); show (m i : ℝ) * (t + 2 * π) = (m i : ℝ) * t + _; ring) hfar
  -- they are freely homotopic in the solid torus
  let incl : C(X, U) := ⟨Subtype.val, continuous_subtype_val⟩
  have hhom : (incl.comp ℓ).Homotopic (incl.comp ℓ') := by
    refine FundamentalGroup.homotopic_of_square
      ⟨fun q => ⟨A 0 ((1 - (q.1 : ℝ)) • a i (2 * π * q.2) +
        (q.1 : ℝ) • ((m i : ℝ) * (2 * π * q.2), (R : ℂ))), hmem _⟩, ?_⟩ (fun q => ?_)
      (fun t => ?_) fun t => ?_
    · exact (hAs.continuous.comp ((((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).smul ((ha i).continuous.comp (by fun_prop))).add (by
          fun_prop)))).subtype_mk
          _
    · apply Subtype.ext
      have := hm i 0
      rw [zero_add] at this
      show A 0 _ = A 0 _
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, this]
      exact (A.apply_eq_iff.2 ⟨rfl, by simp, m i, by simp; ring⟩).symm
    · apply Subtype.ext
      show ((ℓ (Circle.exp _)).1 : EuclideanSpace ℝ (Fin 3)) = A 0 _
      simp [hℓ]
    · apply Subtype.ext
      show ((ℓ' (Circle.exp _)).1 : EuclideanSpace ℝ (Fin 3)) = A 0 _
      simp [hℓ']
  obtain ⟨g₁, hg₁⟩ := FundamentalGroup.exists_representsLoop (ℓμ 1) ℓ
  obtain ⟨g₂, hg₂⟩ := FundamentalGroup.exists_representsLoop (ℓμ 1) ℓ'
  have hsameval : φ g₁ = φ g₂ := by
    rw [hΦ, hΦ]
    exact FundamentalGroup.RepresentsLoop.map_eq Φ ((hg₁.map incl).of_homotopic hhom) (hg₂.map incl)
  have v₁ := value g₁ ℓ hg₁ _ ((ha i).of_le ENat.LEInfty.out) hℓ
  have v₂ := value g₂ ℓ' hg₂ _ (hc₁.of_le ENat.LEInfty.out) hℓ'
  have v := v₁.symm.trans ((congrArg (fun x : Multiplicative ℤ =>
    ((Multiplicative.toAdd x : ℤ) : ℝ) * (4 * π)) hsameval).trans v₂)
  rw [show S j = fun u => A 0 (a j u) from funext (hS j),
    show S' j = fun u => B 0 (a j u) from funext (hS' j),
    linkingIntegral_apply_far_eq_zero A hA0 (ha j) (hm j) hR1 hR,
    linkingIntegral_apply_far_eq_zero B hB0 (ha j) (hm j) hR1 hR, sub_self] at v
  have final : linkingIntegral (S j) (S i) = linkingIntegral (S' j) (S' i) := by
    rw [funext (hS j), funext (hS' j), funext (hS i), funext (hS' i)]
    linarith
  rw [S.linkingIntegral_symm hij, S'.linkingIntegral_symm hij, final]

end space

end Tube

end Knot
