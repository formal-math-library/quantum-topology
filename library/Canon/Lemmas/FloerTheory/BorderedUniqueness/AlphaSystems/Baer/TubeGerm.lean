/-
A germ of a map near the lifts of two loops of a torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.LatticeCell
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The germ between two pairs of loops

Two pairs of lifted loops which agree near their ends have tubes: a point beside the path `γ` is
`γ t + s i γ'(t)`.  Sending the tubes of the one pair to those of the other defines, near the
graph, a local diffeomorphism which commutes with the lattice and is the identity near it.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.LoopPair.exists_germ`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer.LoopPair

/-- The point beside the path at the parameters `re` and `im`. -/
private def tube (P : LoopPair) (i : Fin 2) (z : ℂ) : ℂ :=
  P.path i z.re + (z.im : ℂ) * (Complex.I * deriv (P.path i) z.re)

private theorem tube_ofReal (P : LoopPair) (i : Fin 2) (t : ℝ) :
    tube P i t = P.path i t := by simp [tube]

private theorem exists_tube_domain (P : LoopPair) (i : Fin 2) :
    ∃ ε > (0 : ℝ), ContDiffOn ℝ ∞ (tube P i) {z : ℂ | z.re ∈ Ioo (-ε) (1 + ε)} ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ (tube P i) t) := by
  obtain ⟨ε, hε, hs⟩ := P.smooth i
  have hre : MapsTo Complex.re {z : ℂ | z.re ∈ Ioo (-ε) (1 + ε)} (Ioo (-ε) (1 + ε)) := fun _ h => h
  have hd : ContDiffOn ℝ ∞ (deriv (P.path i)) (Ioo (-ε) (1 + ε)) :=
    hs.deriv_of_isOpen isOpen_Ioo (by simp)
  refine ⟨ε, hε, ((hs.comp Complex.reCLM.contDiff.contDiffOn hre).add
    ((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffOn.mul (contDiffOn_const.mul
      (hd.comp Complex.reCLM.contDiff.contDiffOn hre)))), fun t ht => ?_⟩
  have hti : t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set d := deriv (P.path i) t
  have h1 : HasFDerivAt (fun z : ℂ => P.path i z.re)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight d).comp Complex.reCLM) (t : ℂ) :=
    ((hs.contDiffAt (isOpen_Ioo.mem_nhds hti)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      (t : ℂ) Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => (z.im : ℂ) * (Complex.I * deriv (P.path i) z.re))
      ((Complex.I * d) • (Complex.ofRealCLM.comp Complex.imCLM)) (t : ℂ) := by
    have hg := (((hd.contDiffAt (isOpen_Ioo.mem_nhds hti)).differentiableAt
      (by simp)).hasFDerivAt.comp (t : ℂ) Complex.reCLM.hasFDerivAt).const_mul Complex.I
    refine ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.mul hg).congr_fderiv ?_
    simp [d]
  have h : ∀ v, fderiv ℝ (tube P i) t v = d * v := fun v => by
    have h12 : HasFDerivAt (tube P i) _ (t : ℂ) := h1.add h2
    rw [h12.fderiv]
    refine Complex.ext ?_ ?_ <;> simp [mul_comm]; ring
  intro v w hvw
  rw [h, h] at hvw
  exact mul_left_cancel₀ (P.deriv_ne i t ht) hvw

/-- Where two tubes agree modulo the lattice, so do the tubes of the other pair. -/
private theorem eventually_tubes_agree {P P' : LoopPair}
    (h : ∀ i, P.path i =ᶠ[𝓝 0] P'.path i ∧ P.path i =ᶠ[𝓝 1] P'.path i) (i j : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((s : ℂ), (t : ℂ)), tube P i p.1 - tube P j p.2 ∈ lattice →
      tube P' i p.1 - tube P' j p.2 = tube P i p.1 - tube P j p.2 := by
  obtain ⟨εi, hεi, hi, hii⟩ := exists_tube_domain P i
  obtain ⟨εj, hεj, hj, -⟩ := exists_tube_domain P j
  have hoi : IsOpen {z : ℂ | z.re ∈ Ioo (-εi) (1 + εi)} := isOpen_Ioo.preimage Complex.continuous_re
  have hoj : IsOpen {z : ℂ | z.re ∈ Ioo (-εj) (1 + εj)} := isOpen_Ioo.preimage Complex.continuous_re
  have hsm : (s : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (-εi) (1 + εi)} := by
    simp only [mem_ofPred_eq, Complex.ofReal_re]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htm : (t : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (-εj) (1 + εj)} := by
    simp only [mem_ofPred_eq, Complex.ofReal_re]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousAt (fun p : ℂ × ℂ => tube P i p.1 - tube P j p.2) ((s : ℂ), (t : ℂ)) :=
    (ContinuousAt.comp (f := Prod.fst) (x := ((s : ℂ), (t : ℂ)))
      (hi.continuousOn.continuousAt (hoi.mem_nhds hsm)) continuousAt_fst).sub
      (ContinuousAt.comp (f := Prod.snd) (x := ((s : ℂ), (t : ℂ)))
        (hj.continuousOn.continuousAt (hoj.mem_nhds htm)) continuousAt_snd)
  have hval : tube P i (s : ℂ) - tube P j (t : ℂ) = P.path i s - P.path j t := by
    rw [tube_ofReal, tube_ofReal]
  by_cases hd : P.path i s - P.path j t ∈ lattice
  swap
  · filter_upwards [hcont.preimage_mem_nhds (isClosed_lattice.isOpen_compl.mem_nhds
      (show tube P i (s : ℂ) - tube P j (t : ℂ) ∈ (lattice : Set ℂ)ᶜ from hval ▸ hd))] with p hp
    exact fun hp' => absurd hp' hp
  rcases P.eq_of_sub_mem hs ht hd with ⟨hsl, htl⟩ | ⟨rfl, rfl⟩
  · have hend : ∀ (l : Fin 2) (r : ℝ), r ∈ Icc (0 : ℝ) 1 → P.path l r ∈ lattice →
        ∀ᶠ z : ℂ in 𝓝 (r : ℂ), tube P' l z = tube P l z := by
      intro l r hr hl
      have hr01 : r = 0 ∨ r = 1 := P.eq_zero_or_one_of_mem_lattice hr hl
      have hev : ∀ᶠ x in 𝓝 r, P.path l x = P'.path l x ∧
          deriv (P.path l) x = deriv (P'.path l) x := by
        rcases hr01 with rfl | rfl
        exacts [(h l).1.and (h l).1.deriv, (h l).2.and (h l).2.deriv]
      filter_upwards [(Complex.continuous_re.tendsto' (r : ℂ) r rfl).eventually hev] with z hz
      simp [tube, hz.1, hz.2]
    filter_upwards [(continuousAt_fst.eventually (hend i s hs hsl)),
      (continuousAt_snd.eventually (hend j t ht htl))] with p h1 h2
    exact fun _ => by rw [h1, h2]
  · -- near one point of an edge the tube is injective
    have hdiff : ContDiffAt ℝ ∞ (tube P i) (s : ℂ) := hi.contDiffAt (hoi.mem_nhds hsm)
    set e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo _
      (show Function.Injective (fderiv ℝ (tube P i) s).toLinearMap from
        hii s hs)).toContinuousLinearEquiv
    have he : HasFDerivAt (tube P i) (e : ℂ →L[ℝ] ℂ) (s : ℂ) :=
      (hdiff.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    set g := hdiff.toOpenPartialHomeomorph (tube P i) he (by simp)
    have hsrc := hdiff.mem_toOpenPartialHomeomorph_source he (by simp)
    have hsmall : ∀ᶠ p : ℂ × ℂ in 𝓝 ((s : ℂ), (s : ℂ)),
        tube P i p.1 - tube P i p.2 ∈ lattice → tube P i p.1 - tube P i p.2 = 0 := by
      have hb := hcont.preimage_mem_nhds (ball_mem_nhds _ one_pos)
      filter_upwards [hb] with p hp hl
      refine eq_zero_of_mem_lattice_of_norm_lt hl ?_
      simpa [hval, mem_ball, dist_eq_norm] using hp
    filter_upwards [hsmall, continuousAt_fst.eventually (g.open_source.mem_nhds hsrc),
      continuousAt_snd.eventually (g.open_source.mem_nhds hsrc)] with p hp h1 h2 hl
    rw [g.injOn h1 h2 (sub_eq_zero.1 (hp hl)), sub_self, sub_self]

/-- **The germ.**  Near the graph of one pair a local diffeomorphism commuting with the lattice
carries the pair to the other one and is the identity near the origin. -/
theorem exists_germ {P P' : LoopPair}
    (h : ∀ i, P.path i =ᶠ[𝓝 0] P'.path i ∧ P.path i =ᶠ[𝓝 1] P'.path i) :
    ∃ (W : Set ℂ) (F : ℂ → ℂ), IsOpen W ∧ P.graph ⊆ W ∧
      (∀ z ∈ W, ∀ v ∈ lattice, z + v ∈ W ∧ F (z + v) = F z + v) ∧
      (∀ z ∈ W, ContDiffAt ℝ ∞ F z ∧ Function.Injective (fderiv ℝ F z)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F (P.path i t) = P'.path i t) ∧ ∀ᶠ z in 𝓝 0, F z = z := by
  classical
  choose ε hε hsm hinj using exists_tube_domain P
  choose ε' hε' hsm' hinj' using exists_tube_domain P'
  have hD : ∀ᶠ z in 𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1), ∀ i,
      ContDiffAt ℝ ∞ (tube P i) z ∧ ContDiffAt ℝ ∞ (tube P' i) z ∧
      Function.Injective (fderiv ℝ (tube P i) z) ∧ Function.Injective (fderiv ℝ (tube P' i) z) := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    refine eventually_all.2 fun i => ?_
    have key : ∀ (Q : LoopPair) (e : ℝ), e > 0 →
        ContDiffOn ℝ ∞ (tube Q i) {z : ℂ | z.re ∈ Ioo (-e) (1 + e)} →
        Function.Injective (fderiv ℝ (tube Q i) t) → ∀ᶠ z in 𝓝 (t : ℂ),
          ContDiffAt ℝ ∞ (tube Q i) z ∧ Function.Injective (fderiv ℝ (tube Q i) z) := by
      intro Q e he hs hi'
      have ho : IsOpen {z : ℂ | z.re ∈ Ioo (-e) (1 + e)} :=
        isOpen_Ioo.preimage Complex.continuous_re
      have hm : (t : ℂ) ∈ {z : ℂ | z.re ∈ Ioo (-e) (1 + e)} := by
        simp only [mem_ofPred_eq, Complex.ofReal_re]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      filter_upwards [ho.mem_nhds hm,
        ((hs.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hm))
          (ContinuousLinearMap.isOpen_injective.mem_nhds hi')] with z hz hzi
      exact ⟨hs.contDiffAt (ho.mem_nhds hz), hzi⟩
    filter_upwards [key P _ (hε i) (hsm i) (hinj i t ht),
      key P' _ (hε' i) (hsm' i) (hinj' i t ht)] with z h1 h2
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  set K := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hpair : ∀ᶠ p in 𝓝ˢ (K ×ˢ K), ∀ i j : Fin 2, tube P i p.1 - tube P j p.2 ∈ lattice →
      tube P' i p.1 - tube P' j p.2 = tube P i p.1 - tube P j p.2 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, _⟩ ⟨⟨s, hs, rfl⟩, t, ht, rfl⟩
    exact eventually_all.2 fun i => eventually_all.2 fun j => eventually_tubes_agree h i j hs ht
  obtain ⟨O₁, hO₁, hKO₁, hO₁p⟩ := eventually_nhdsSet_iff_exists.1 hD
  obtain ⟨O₂, hO₂, hKO₂, hO₂p⟩ := eventually_nhdsSet_iff_exists.1 hpair
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hO₂ hKO₂
  set B := O₁ ∩ (u ∩ v)
  have hB : IsOpen B := hO₁.inter (hu.inter hv)
  have hKB : K ⊆ B := subset_inter hKO₁ (subset_inter hKu hKv)
  have hag : ∀ a ∈ B, ∀ b ∈ B, ∀ i j, tube P i a - tube P j b ∈ lattice →
      tube P' i a - tube P' j b = tube P i a - tube P j b := fun a ha b hb =>
    hO₂p (a, b) (huv ⟨ha.2.1, hb.2.2⟩)
  let W : Set ℂ := ⋃ i, ⋃ w ∈ lattice, (fun a => w + tube P i a) '' B
  have hmem : ∀ z, z ∈ W ↔ ∃ i, ∃ a ∈ B, z - tube P i a ∈ lattice := fun z => by
    simp only [W, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, w, hw, a, ha, rfl⟩; exact ⟨i, a, ha, by simpa using hw⟩
    · rintro ⟨i, a, ha, hl⟩; exact ⟨i, _, hl, a, ha, sub_add_cancel _ _⟩
  let F : ℂ → ℂ := fun z => if hz : ∃ i, ∃ a ∈ B, z - tube P i a ∈ lattice then
    z - tube P hz.choose hz.choose_spec.choose + tube P' hz.choose hz.choose_spec.choose else z
  have hF : ∀ i, ∀ a ∈ B, ∀ z, z - tube P i a ∈ lattice →
      F z = z - tube P i a + tube P' i a := by
    intro i a ha z hz
    have hex : ∃ i, ∃ a ∈ B, z - tube P i a ∈ lattice := ⟨i, a, ha, hz⟩
    simp only [F, dif_pos hex]
    obtain ⟨hb, hbl⟩ := hex.choose_spec.choose_spec
    have hd : tube P i a - tube P hex.choose hex.choose_spec.choose ∈ lattice := by
      simpa using sub_mem hbl hz
    linear_combination -hag a ha _ hb i hex.choose hd
  have htube : ∀ i, ∀ a ∈ B, ∀ w ∈ lattice, F (w + tube P i a) = w + tube P' i a :=
    fun i a ha w hw => by rw [hF i a ha _ (by simpa using hw)]; ring
  have hloc : ∀ i, ∀ a ∈ B, ∀ w ∈ lattice, ∃ g : OpenPartialHomeomorph ℂ ℂ, a ∈ g.source ∧
      g.source ⊆ B ∧ (∀ b, g b = w + tube P i b) ∧ ∀ z ∈ g.target,
        ContDiffAt ℝ ∞ F z ∧ Function.Injective (fderiv ℝ F z) := by
    intro i a ha w hw
    obtain ⟨hs, -, hi', -⟩ := hO₁p a ha.1 i
    have hws : ContDiffAt ℝ ∞ (fun b => w + tube P i b) a := contDiffAt_const.add hs
    set e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo _
      (show Function.Injective (fderiv ℝ (tube P i) a).toLinearMap from hi')).toContinuousLinearEquiv
    have he : HasFDerivAt (fun b => w + tube P i b) (e : ℂ →L[ℝ] ℂ) a :=
      ((hs.differentiableAt (by simp)).hasFDerivAt.const_add w).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    refine ⟨(hws.toOpenPartialHomeomorph _ he (by simp)).restrOpen B hB,
      ⟨hws.mem_toOpenPartialHomeomorph_source he (by simp), ha⟩, fun b hb => hb.2,
      fun b => rfl, fun z hz => ?_⟩
    set g := (hws.toOpenPartialHomeomorph _ he (by simp)).restrOpen B hB
    set b := g.symm z
    have hb : b ∈ g.source := g.map_target hz
    obtain ⟨hbs, hbs', hbi, hbi'⟩ := hO₁p b hb.2.1 i
    set e' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo _
      (show Function.Injective (fderiv ℝ (tube P i) b).toLinearMap from
        hbi)).toContinuousLinearEquiv
    have hg' : HasFDerivAt g (e' : ℂ →L[ℝ] ℂ) b :=
      ((hbs.differentiableAt (by simp)).hasFDerivAt.const_add w).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hsymm : ContDiffAt ℝ ∞ g.symm z :=
      g.contDiffAt_symm hz hg' (contDiffAt_const.add hbs)
    have heq : F =ᶠ[𝓝 z] fun y => w + tube P' i (g.symm y) := by
      filter_upwards [g.open_target.mem_nhds hz] with y hy
      conv_lhs => rw [← g.right_inv hy]
      exact htube i _ (g.map_target hy).2 w hw
    have hsmF : ContDiffAt ℝ ∞ F z :=
      (contDiffAt_const.add (hbs'.comp z hsymm)).congr_of_eventuallyEq heq
    refine ⟨hsmF, ?_⟩
    -- read through the tube the map is the other tube
    have hcomp : (F ∘ g) =ᶠ[𝓝 b] fun y => w + tube P' i y := by
      filter_upwards [g.open_source.mem_nhds hb] with y hy
      exact htube i y hy.2 w hw
    have hFd : DifferentiableAt ℝ F (g b) := by
      rw [g.right_inv hz]; exact hsmF.differentiableAt (by simp)
    have hd := fderiv_comp b hFd hg'.differentiableAt
    rw [hcomp.fderiv_eq, g.right_inv hz, hg'.fderiv, fderiv_const_add] at hd
    intro x y hxy
    obtain ⟨x', rfl⟩ := e'.surjective x
    obtain ⟨y', rfl⟩ := e'.surjective y
    exact congrArg _ (hbi' ((congrArg (fun L : ℂ →L[ℝ] ℂ => L x') hd).trans
      (hxy.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L y') hd).symm)))
  have haxis : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ B := fun t ht => hKB ⟨t, ht, rfl⟩
  refine ⟨W, F, ?_, ?_, ?_, ?_, fun i t ht => ?_, ?_⟩
  · refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
    obtain ⟨i, a, ha, hl⟩ := (hmem z).1 hz
    obtain ⟨g, hag', hgB, hg, -⟩ := hloc i a ha _ hl
    refine ⟨g.target, fun y hy => (hmem y).2 ⟨i, g.symm y, hgB (g.map_target hy), ?_⟩, g.open_target,
      by rw [show z = g a by rw [hg]; ring]; exact g.map_source hag'⟩
    rw [show y - tube P i (g.symm y) = z - tube P i a by
      have hy' := g.right_inv hy
      rw [hg] at hy'
      linear_combination -hy']
    exact hl
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.1 hi
    exact (hmem _).2 ⟨i, t, haxis t ht, by simpa [tube_ofReal] using hw⟩
  · intro z hz v hv
    obtain ⟨i, a, ha, hl⟩ := (hmem z).1 hz
    have hl' : z + v - tube P i a ∈ lattice := by
      rw [show z + v - tube P i a = z - tube P i a + v by ring]; exact add_mem hl hv
    exact ⟨(hmem _).2 ⟨i, a, ha, hl'⟩, by rw [hF i a ha _ hl, hF i a ha _ hl']; ring⟩
  · intro z hz
    obtain ⟨i, a, ha, hl⟩ := (hmem z).1 hz
    obtain ⟨g, hag', -, hg, hgF⟩ := hloc i a ha _ hl
    exact hgF z (by rw [show z = g a by rw [hg]; ring]; exact g.map_source hag')
  · have := htube i t (haxis t ht) 0 (zero_mem _)
    simpa [tube_ofReal] using this
  · have h0 : ((0 : ℝ) : ℂ) ∈ B := haxis 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨g, hg0, hgB, hg, -⟩ := hloc 0 _ h0 0 (zero_mem _)
    have hz0 : (0 : ℂ) = g ((0 : ℝ) : ℂ) := by rw [hg, tube_ofReal, P.start, zero_add]
    have hev : ∀ᶠ b in 𝓝 ((0 : ℝ) : ℂ), tube P' 0 b = tube P 0 b := by
      filter_upwards [(Complex.continuous_re.tendsto' _ 0 (Complex.ofReal_re 0)).eventually
        ((h 0).1.and (h 0).1.deriv)] with b hb
      simp [tube, hb.1, hb.2]
    rw [hz0]
    filter_upwards [g.open_target.mem_nhds (g.map_source hg0),
      (g.tendsto_symm hg0).eventually hev] with y hy he
    conv_lhs => rw [← g.right_inv hy, hg]
    rw [htube 0 _ (hgB (g.map_target hy)) 0 (zero_mem _), he, ← hg, g.right_inv hy]

end FloerTheory.BorderedUniqueness.Baer.LoopPair

end
