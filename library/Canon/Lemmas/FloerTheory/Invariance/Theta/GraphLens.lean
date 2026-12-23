/-
Lemmas only: the part between a core and a graph over it is a lens.
-/
import Canon.Lemmas.FloerAnalysis.HS.LensClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# The lens under a graph in a positive band

In a positive band let a lower circle be the core and let an upper circle contain an arc of a
graph that rises over the core at one end and falls back at the other.  If no other circle meets
the closed part between the arc and the core, and the upper circle only in the arc, this part is a
lens whose first corner is the rise.  Near the corners the upper circle is the graph, as a
continuous injective arc in an embedded circle covers a neighbourhood of its points.

## Main results

* `FloerTheory.Theta.eventually_mem_image_of_mem_range`: an arc in a circle is open in it.
* `FloerTheory.Theta.isLens_of_graph`: the lens.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Theta

/-- A continuous injective arc in the image of an embedded circle covers the points of the circle
near each of its points. -/
theorem eventually_mem_image_of_mem_range {X : Type*} [TopologicalSpace X] {c : Circle → X}
    (hc : IsEmbedding c) {γ : ℝ → X} {θ ε : ℝ} (hε : 0 < ε)
    (hγ : ContinuousOn γ (Ioo (θ - ε) (θ + ε))) (hinj : InjOn γ (Ioo (θ - ε) (θ + ε)))
    (hsub : ∀ s ∈ Ioo (θ - ε) (θ + ε), γ s ∈ range c) :
    ∀ᶠ x in 𝓝 (γ θ), x ∈ range c → x ∈ γ '' Ioo (θ - ε) (θ + ε) := by
  classical
  set I := Ioo (θ - ε) (θ + ε) with hI
  have hθ : θ ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := hsub θ hθ
  choose! τ hτ using hsub
  have hτc : ContinuousOn τ I :=
    hc.isInducing.continuousOn_iff.2 (hγ.congr fun s hs => by simp [hτ s hs])
  -- a real lift of the arc near its point
  set g : ℝ → ℝ := fun s => Complex.arg (((τ θ)⁻¹ * τ s : Circle) : ℂ)
  have hgat : ∀ s ∈ I, (((τ θ)⁻¹ * τ s : Circle) : ℂ) ∈ Complex.slitPlane →
      ContinuousWithinAt g I s :=
    fun s hs hsl => by
      have h2 : ContinuousWithinAt (fun s => (((τ θ)⁻¹ * τ s : Circle) : ℂ)) I s :=
        (continuous_subtype_val.comp (continuous_const_mul
          (τ θ)⁻¹)).continuousAt.comp_continuousWithinAt
          (hτc s hs)
      exact ContinuousAt.comp_continuousWithinAt (f := fun s => (((τ θ)⁻¹ * τ s : Circle) : ℂ))
        (Complex.continuousAt_arg hsl) h2
  have h1 : (((τ θ)⁻¹ * τ θ : Circle) : ℂ) ∈ Complex.slitPlane := by simp
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ∀ s ∈ Icc (θ - δ) (θ + δ),
      s ∈ I ∧ (((τ θ)⁻¹ * τ s : Circle) : ℂ) ∈ Complex.slitPlane := by
    have hev : ∀ᶠ s in 𝓝 θ, s ∈ I ∧ (((τ θ)⁻¹ * τ s : Circle) : ℂ) ∈ Complex.slitPlane := by
      have hnh : I ∈ 𝓝 θ := Ioo_mem_nhds hθ.1 hθ.2
      refine (eventually_mem_set.2 hnh).and ?_
      exact ((continuous_subtype_val.comp
        (continuous_const_mul (τ θ)⁻¹)).continuousAt.comp (hτc.continuousAt hnh)).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds h1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 2, half_pos hδ, fun s hs => hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hgc : ContinuousOn g (Icc (θ - δ) (θ + δ)) := fun s hs =>
    (hgat s (hδI s hs).1 (hδI s hs).2).mono fun s' hs' => (hδI s' hs').1
  have hgexp : ∀ s, τ θ * Circle.exp (g s) = τ s := fun s => by
    rw [Circle.exp_arg, mul_inv_cancel_left]
  have hgi : InjOn g (Icc (θ - δ) (θ + δ)) := fun s hs s' hs' e => by
    have e' : τ s = τ s' := by rw [← hgexp s, ← hgexp s', e]
    exact hinj (hδI s hs).1 (hδI s' hs').1 (by rw [← hτ s (hδI s hs).1, ← hτ s' (hδI s' hs').1, e'])
  have hg0 : g θ = 0 := by simp [g]
  -- the values cover an interval around zero
  obtain ⟨r, hr, hcover⟩ : ∃ r > 0, Ioo (-r) r ⊆ g '' Icc (θ - δ) (θ + δ) := by
    have hlt : θ - δ < θ + δ := by linarith
    have hmem : θ - δ ∈ Icc (θ - δ) (θ + δ) ∧ θ ∈ Icc (θ - δ) (θ + δ) ∧
        θ + δ ∈ Icc (θ - δ) (θ + δ) :=
      ⟨left_mem_Icc.2 hlt.le, ⟨by linarith, by linarith⟩, right_mem_Icc.2 hlt.le⟩
    have hIVT : uIcc (g (θ - δ)) (g (θ + δ)) ⊆ g '' Icc (θ - δ) (θ + δ) := by
      have := intermediate_value_uIcc (a := θ - δ) (b := θ + δ) (f := g)
        (by rwa [uIcc_of_le hlt.le])
      rwa [uIcc_of_le hlt.le] at this
    rcases hgc.strictMonoOn_of_injOn_Icc' hlt.le hgi with hm | hm
    · have ha := hm hmem.1 hmem.2.1 (by linarith)
      have hb := hm hmem.2.1 hmem.2.2 (by linarith)
      rw [hg0] at ha hb
      refine ⟨min (-g (θ - δ)) (g (θ + δ)), lt_min (by linarith) hb, fun y hy => hIVT ?_⟩
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith [hy.1, min_le_left (-g (θ - δ)) (g (θ + δ))],
        by linarith [hy.2, min_le_right (-g (θ - δ)) (g (θ + δ))]⟩
    · have ha := hm hmem.1 hmem.2.1 (by linarith)
      have hb := hm hmem.2.1 hmem.2.2 (by linarith)
      rw [hg0] at ha hb
      refine ⟨min (g (θ - δ)) (-g (θ + δ)), lt_min ha (by linarith), fun y hy => hIVT ?_⟩
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith [hy.1, min_le_right (g (θ - δ)) (-g (θ + δ))],
        by linarith [hy.2, min_le_left (g (θ - δ)) (-g (θ + δ))]⟩
  have hnear : ∀ᶠ u in 𝓝 t, u ∈ τ '' I := by
    have htθ : τ θ = t := hc.injective ((hτ θ hθ).trans ht.symm)
    have hev : ∀ᶠ u in 𝓝 t, Complex.arg (((τ θ)⁻¹ * u : Circle) : ℂ) ∈ Ioo (-r) r := by
      subst htθ
      refine ContinuousAt.eventually_mem (f := fun u : Circle =>
        Complex.arg (((τ θ)⁻¹ * u : Circle) : ℂ)) ?_ (isOpen_Ioo.mem_nhds ?_)
      · exact (Complex.continuousAt_arg h1).comp
          (f := fun u : Circle => (((τ θ)⁻¹ * u : Circle) : ℂ))
          (continuous_subtype_val.comp (continuous_const_mul (τ θ)⁻¹)).continuousAt
      · simpa using hr
    filter_upwards [hev] with u hu
    obtain ⟨s, hs, hsu⟩ := hcover hu
    refine ⟨s, (hδI s hs).1, ?_⟩
    rw [← hgexp s, hsu, Circle.exp_arg, mul_inv_cancel_left]
  rw [hc.isInducing.nhds_eq_comap t, eventually_comap] at hnear
  rw [← ht]
  filter_upwards [hnear] with x hx
  rintro ⟨u, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hx u rfl
  exact ⟨s, hs, (hτ s hs).symm⟩

variable {D : PointedDiagram} {G : ℝ × ℝ → D.Surface} {θ₁ θ₂ : ℝ} {h : ℝ → ℝ} {i : Fin D.d}

/-- **The part between a core and a graph over it is a lens** with the rise as first corner. -/
theorem isLens_of_graph (hG : IsBand G) (hpos : IsPositiveAt G 0) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ s, |h s| < 1) (hlt : θ₁ < θ₂) (hlt' : θ₂ < θ₁ + 2 * π) (h₁ : h θ₁ = 0)
    (h₂ : h θ₂ = 0) (hsign : ∀ s ∈ Ioo θ₁ θ₂, 0 < h s) (hrise : 0 < deriv h θ₁)
    (hfall : deriv h θ₂ < 0) (hl : range (D.lower i) = range fun s => G (s, 0))
    (hgraph : ∀ s ∈ Icc θ₁ θ₂, ∀ᶠ u in 𝓝 s, G (u, h u) ∈ range (D.upper i))
    (hupi : ∀ q : ℝ × ℝ, q.1 ∈ Icc θ₁ θ₂ → 0 ≤ q.2 → q.2 ≤ h q.1 → G q ∈ range (D.upper i) →
      q.2 = h q.1)
    (hother : ∀ q : ℝ × ℝ, q.1 ∈ Icc θ₁ θ₂ → 0 ≤ q.2 → q.2 ≤ h q.1 → ∀ j ≠ i,
      G q ∉ range (D.lower j) ∧ G q ∉ range (D.upper j))
    (htwo : (range (D.lower i) ∩ range (D.upper i)).Finite ∧
      (range (D.lower i) ∩ range (D.upper i)).ncard ≤ 2) :
    HS.IsLens D i (G '' {q | q.1 ∈ Ioo θ₁ θ₂ ∧ 0 < q.2 ∧ q.2 < h q.1})
      (G (θ₁, 0)) (G (θ₂, 0)) := by
  classical
  have hπ := Real.pi_pos
  set R := {q : ℝ × ℝ | q.1 ∈ Ioo θ₁ θ₂ ∧ 0 < q.2 ∧ q.2 < h q.1}
  set K := {q : ℝ × ℝ | q.1 ∈ Icc θ₁ θ₂ ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1}
  -- an open box with the closed part on which the band is injective
  set lo := θ₁ - (θ₁ + 2 * π - θ₂) / 4 with hlo
  set hi := θ₂ + (θ₁ + 2 * π - θ₂) / 4 with hhi
  set O : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1 with hO
  have hinj : InjOn G O := hG.injOn (fun p hp => abs_lt.2 hp.2) fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hKO : K ⊆ O := fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    by linarith [hq.2.1], by linarith [hq.2.2, le_abs_self (h q.1), hb q.1]⟩
  have hRK : R ⊆ K := fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩
  have hcont : Continuous G := hG.contMDiff.continuous
  have hopen : ∀ U : Set (ℝ × ℝ), IsOpen U → U ⊆ O → IsOpen (G '' U) := fun U hU hUO =>
    hG.isOpen_image hU fun q hq => abs_lt.2 (hUO hq).2
  -- the circles on the closed part
  have hA : ∀ q ∈ K, G q ∈ circleSet D.lower ↔ q.2 = 0 := fun q hq => by
    constructor
    · intro hm
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      by_cases hji : j = i
      · subst hji
        obtain ⟨s, hs⟩ := hl.subset hj
        exact (hG.injective q (s, 0) (abs_lt.2 (hKO hq).2) (by simp) hs.symm).1
      · exact absurd hj (hother q hq.1 hq.2.1 hq.2.2 j hji).1
    · intro h0
      refine mem_iUnion.2 ⟨i, hl.symm.subset ⟨q.1, ?_⟩⟩
      show G (q.1, 0) = G q
      rw [← h0]
  have hB : ∀ q ∈ K, G q ∈ circleSet D.upper ↔ q.2 = h q.1 := fun q hq => by
    constructor
    · intro hm
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      by_cases hji : j = i
      · subst hji
        exact hupi q hq.1 hq.2.1 hq.2.2 hj
      · exact absurd hj (hother q hq.1 hq.2.1 hq.2.2 j hji).2
    · intro he
      refine mem_iUnion.2 ⟨i, ?_⟩
      have := (hgraph q.1 hq.1).self_of_nhds
      rwa [← he] at this
  have hKR : ∀ q ∈ K, q ∉ R → G q ∈ range (D.lower i) ∪ range (D.upper i) := by
    intro q hq hqR
    rcases hq.2.1.eq_or_lt with y0 | y0
    · exact Or.inl (hl.symm.subset ⟨q.1, by show G (q.1, 0) = G q; rw [y0]⟩)
    rcases hq.2.2.eq_or_lt with y1 | y1
    · refine Or.inr ?_
      have := (hgraph q.1 hq.1).self_of_nhds
      rwa [← y1] at this
    refine absurd ⟨⟨hq.1.1.lt_of_ne fun e => ?_, hq.1.2.lt_of_ne fun e => ?_⟩, y0, y1⟩ hqR
    · rw [← e, h₁] at y1; linarith
    · rw [e, h₂] at y1; linarith
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hh.continuous.comp continuous_fst))))
      fun q hq => ⟨hq.1, Ioo_subset_Icc_self (hKO hq).2⟩
  obtain ⟨hconn, hχ⟩ := HS.euler_between (f := fun _ => (0 : ℝ)) continuous_const hh.continuous
    hlt hsign
  obtain ⟨hreg, hχ'⟩ := HS.mem_regions_image (a := range ∘ D.lower) (b := range ∘ D.upper)
    hcont.continuousOn hinj hopen (R := R)
    ((isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (hh.continuous.comp continuous_fst))))
    ⟨((θ₁ + θ₂) / 2, h ((θ₁ + θ₂) / 2) / 2), ⟨by simp only; linarith, by simp only; linarith⟩,
      half_pos (hsign _ ⟨by linarith, by linarith⟩),
      half_lt_self (hsign _ ⟨by linarith, by linarith⟩)⟩
    hconn hK hRK hKO
    (fun q hq => by
      rintro (hm | hm)
      exacts [hq.2.1.ne' ((hA q (hRK hq)).1 hm), hq.2.2.ne ((hB q (hRK hq)).1 hm)])
    fun q hq hqR hoff => hoff ((hKR q hq hqR).imp (fun e => mem_iUnion.2 ⟨i, e⟩)
      fun e => mem_iUnion.2 ⟨i, e⟩)
  have hmem : ∀ θ, θ = θ₁ ∨ θ = θ₂ →
      θ ∈ Icc θ₁ θ₂ ∧ h θ = 0 ∧ G (θ, 0) ∈ range (D.lower i) ∩ range (D.upper i) := fun θ hθ => by
    have hI : θ ∈ Icc θ₁ θ₂ := by rcases hθ with rfl | rfl <;> simp [hlt.le]
    have h0 : h θ = 0 := by rcases hθ with rfl | rfl <;> assumption
    refine ⟨hI, h0, hl.symm.subset ⟨θ, rfl⟩, ?_⟩
    have := (hgraph θ hI).self_of_nhds
    rwa [h0] at this
  have hne : G (θ₁, 0) ≠ G (θ₂, 0) := fun e => hlt.ne (congrArg Prod.fst (hinj
    (hKO ⟨left_mem_Icc.2 hlt.le, le_rfl, h₁.ge⟩) (hKO ⟨right_mem_Icc.2 hlt.le, le_rfl, h₂.ge⟩) e))
  -- the quarters at the corners
  have hcorner : ∀ θ, θ = θ₁ ∨ θ = θ₂ → ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * deriv h θ →
      HS.IsCornerQuarter (circleSet D.lower) (circleSet D.upper) (G '' R) (G (θ, 0))
        (if e = 1 then 0 else 3) := by
    intro θ hθ e he hslope
    obtain ⟨hI, h0, hlo', hup'⟩ := hmem θ hθ
    set P : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap with hP
    set z : ℂ := (θ : ℂ) with hz
    have hPz : P z = (θ, 0) := by simp [hP, hz]
    have hzO : z ∈ P ⁻¹' O := by
      show P z ∈ O
      rw [hPz]
      exact hKO ⟨hI, le_rfl, h0.ge⟩
    have hOo : IsOpen (P ⁻¹' O) := (isOpen_Ioo.prod isOpen_Ioo).preimage P.continuous
    have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G ∘ P) := hG.contMDiff.comp P.contMDiff
    have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G ∘ P) z : ℂ →L[ℝ] ℂ).det := by
      obtain ⟨m, hm, hme⟩ := HS.exists_pos_det_chartAt_comp (hφ.mdifferentiableAt (by simp))
        (mem_chart_source ℂ ((G ∘ P) z))
      have hc := ((HS.contDiffAt_chart_band hG (x₀ := (G ∘ P) z) (p := P z)
        (mem_chart_source ℂ ((G ∘ P) z))).differentiableAt one_ne_zero).hasFDerivAt.comp z
          P.hasFDerivAt
      have harea : (fderiv ℝ (chartAt ℂ ((G ∘ P) z) ∘ (G ∘ P)) z).det =
          HS.bandArea G (G (θ, 0)) (θ, 0) := by
        rw [show chartAt ℂ ((G ∘ P) z) ∘ (G ∘ P) = (fun q => chartAt ℂ ((G ∘ P) z) (G q)) ∘ P
          from rfl, hc.fderiv, ModelDisk.clm_det, HS.bandArea, comp_apply, hPz]
        simp [hP, ModelDisk.clmHol, ModelDisk.clmAnti, signedArea, Complex.normSq_apply]
        ring
      rw [harea] at hme
      exact pos_of_mul_pos_right (hme ▸ hG.bandArea_pos hpos (by simp)) hm.le
    rw [show G (θ, 0) = (G ∘ P) z by rw [comp_apply, hPz]]
    refine HS.exists_lensCorner hOo hφ.contMDiffOn
      (hinj.comp Complex.equivRealProdCLM.injective.injOn fun w hw => hw) hzO
      (u := fun w => -w.im) (v := fun w => h w.re - w.im) Complex.imCLM.contDiff.neg
      ((hh.comp Complex.reCLM.contDiff).sub Complex.imCLM.contDiff) (by simp [hz])
      (by simp [hz, h0]) he rfl ?_ ?_
    · have du : HasFDerivAt (fun w : ℂ => -w.im) (-Complex.imCLM) z :=
        (Complex.imCLM.hasFDerivAt (x := z)).neg
      have dv : HasFDerivAt (fun w : ℂ => h w.re - w.im)
          (deriv h θ • Complex.reCLM - Complex.imCLM) z :=
        HasFDerivAt.sub (((hh.differentiable (by simp)) θ).hasDerivAt.comp_hasFDerivAt_of_eq z
          (Complex.reCLM.hasFDerivAt (x := z)) (by simp [hz])) Complex.imCLM.hasFDerivAt
      rw [du.fderiv, dv.fderiv]
      simp only [_root_.neg_apply, _root_.sub_apply, _root_.smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        smul_eq_mul]
      nlinarith [mul_pos hdet hslope]
    -- the circles near the corner
    have hlow : ∀ᶠ q in 𝓝 (θ, (0 : ℝ)), G q ∈ circleSet D.lower ↔ q.2 = 0 := by
      have hoff : ∀ᶠ q in 𝓝 (θ, (0 : ℝ)), ∀ j ≠ i, G q ∉ range (D.lower j) := by
        refine eventually_all.2 fun j => ?_
        by_cases hji : j = i
        · exact Eventually.of_forall fun _ hne => absurd hji hne
        · exact (hcont.continuousAt.eventually_mem ((D.isCurveFamily_lower.isClosed_range
            j).isOpen_compl.mem_nhds (disjoint_left.1 (D.lower_disjoint (Ne.symm hji)) hlo'))).mono
            fun q hq _ => hq
      filter_upwards [hoff, (isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show ((θ, (0 : ℝ)) : ℝ × ℝ).2 ∈ Ioo (-1 : ℝ) 1 by norm_num)] with q hq hq2
      refine ⟨fun hm => ?_, fun h0 => mem_iUnion.2 ⟨i, hl.symm.subset ⟨q.1, ?_⟩⟩⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        obtain rfl : j = i := by_contra fun hji => hq j hji hj
        obtain ⟨s, hs⟩ := hl.subset hj
        exact (hG.injective q (s, 0) (abs_lt.2 hq2) (by simp) hs.symm).1
      · show G (q.1, 0) = G q
        rw [← h0]
    have hup : ∀ᶠ q in 𝓝 (θ, (0 : ℝ)), G q ∈ circleSet D.upper ↔ q.2 = h q.1 := by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hgraph θ hI).and
        (Ioo_mem_nhds (show lo < θ by linarith [hI.1]) (show θ < hi by linarith [hI.2])))
      have hsub : ∀ s ∈ Ioo (θ - ε) (θ + ε), G (s, h s) ∈ range (D.upper i) ∧ s ∈ Ioo lo hi :=
        fun s hs => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      have hcov := eventually_mem_image_of_mem_range
        (D.upper_isSmoothEmbedding i).isEmbedding (γ := fun s => G (s, h s)) hε
        (hcont.comp (continuous_id.prodMk hh.continuous)).continuousOn
        (fun s hs s' hs' e => congrArg Prod.fst (hinj ⟨(hsub s hs).2, abs_lt.1 (hb s)⟩
          ⟨(hsub s' hs').2, abs_lt.1 (hb s')⟩ e))
        fun s hs => (hsub s hs).1
      simp only [h0] at hcov
      have hoff : ∀ᶠ q in 𝓝 (θ, (0 : ℝ)), ∀ j ≠ i, G q ∉ range (D.upper j) := by
        refine eventually_all.2 fun j => ?_
        by_cases hji : j = i
        · exact Eventually.of_forall fun _ hne => absurd hji hne
        · exact (hcont.continuousAt.eventually_mem ((D.isCurveFamily_upper.isClosed_range
            j).isOpen_compl.mem_nhds (disjoint_left.1 (D.upper_disjoint (Ne.symm hji)) hup'))).mono
            fun q hq _ => hq
      filter_upwards [hoff, hcont.continuousAt.eventually hcov,
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (θ, (0 : ℝ)) ∈ O from hKO ⟨hI, le_rfl, h0.ge⟩),
        continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds θ hε)] with q hq hc hqO hqε
      refine ⟨fun hm => ?_, fun he => mem_iUnion.2 ⟨i, ?_⟩⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        obtain rfl : j = i := by_contra fun hji => hq j hji hj
        obtain ⟨s, hs, hsq⟩ := hc hj
        obtain rfl := hinj ⟨(hsub s hs).2, abs_lt.1 (hb s)⟩ hqO hsq
        rfl
      · have hq' : q.1 ∈ Ioo (θ - ε) (θ + ε) := by
          rw [Real.dist_eq, abs_lt] at hqε
          constructor <;> linarith [hqε.1, hqε.2]
        have := (hsub q.1 hq').1
        rwa [← he] at this
    have hin : ∀ᶠ q in 𝓝 (θ, (0 : ℝ)), 0 < q.2 → q.2 < h q.1 → q.1 ∈ Ioo θ₁ θ₂ := by
      have hd := ((hh.differentiable (by simp)) θ).hasDerivAt
      have hs : ∀ᶠ s in 𝓝 θ, s ∈ Ioo θ₁ θ₂ ∨ h s ≤ 0 := by
        rcases hθ with rfl | rfl
        · filter_upwards [eventually_lt_nhds hlt, eventually_nhdsWithin_iff.1
            ((hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hrise))]
            with s h2 hs
          rcases lt_trichotomy s θ with hlt'' | rfl | hgt
          · have := hs hlt''.ne
            rw [slope_def_field, h0, sub_zero] at this
            exact Or.inr (not_lt.1 fun hc => this.not_ge
              (div_nonpos_of_nonneg_of_nonpos hc.le (by linarith)))
          · exact Or.inr h0.le
          · exact Or.inl ⟨hgt, h2⟩
        · filter_upwards [eventually_gt_nhds hlt, eventually_nhdsWithin_iff.1
            ((hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_lt_nhds hfall))]
            with s h2 hs
          rcases lt_trichotomy s θ with hlt'' | rfl | hgt
          · exact Or.inl ⟨h2, hlt''⟩
          · exact Or.inr h0.le
          · have := hs hgt.ne'
            rw [slope_def_field, h0, sub_zero] at this
            exact Or.inr (not_lt.1 fun hc => this.not_ge (div_nonneg hc.le (by linarith)))
      filter_upwards [(continuous_fst.tendsto' (θ, (0 : ℝ)) θ rfl).eventually hs] with q hq y0 y1
      exact hq.resolve_right fun hle => by linarith
    filter_upwards [(P.continuous.tendsto' z (θ, 0) hPz).eventually
      ((hlow.and hup).and hin), hOo.mem_nhds hzO] with w hw hwO
    obtain ⟨⟨ha, hb'⟩, hc⟩ := hw
    simp only [hP, ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply] at ha hb' hc
    simp only [comp_apply, hP, ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply]
    refine ⟨ha.trans neg_eq_zero.symm, hb'.trans (eq_comm.trans sub_eq_zero.symm), ?_⟩
    rw [hinj.mem_image_iff (hRK.trans hKO) (show ((w.re, w.im) : ℝ × ℝ) ∈ O from hwO)]
    simp only [R, mem_ofPred_eq, neg_lt_zero, sub_pos]
    exact ⟨fun hR => hR.2, fun hy => ⟨hc hy.1 hy.2, hy⟩⟩
  refine ⟨hreg, hχ'.trans hχ, fun x hx => ?_, ?_, hne, ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := closure_minimal (image_mono hRK)
      (hK.image_of_continuousOn hcont.continuousOn).isClosed hx
    by_cases hqR : q ∈ R
    exacts [Or.inl (mem_image_of_mem _ hqR), Or.inr (hKR q hq hqR)]
  · refine ((eq_of_subset_of_ncard_le ?_ (by rw [ncard_pair hne]; exact htwo.2) htwo.1)).symm
    rintro _ (rfl | rfl)
    exacts [(hmem _ (Or.inl rfl)).2.2, (hmem _ (Or.inr rfl)).2.2]
  · simpa using hcorner θ₁ (Or.inl rfl) 1 (Or.inl rfl) (by simpa using hrise)
  · have := hcorner θ₂ (Or.inr rfl) (-1) (Or.inr rfl) (by linarith)
    rwa [if_neg (by norm_num)] at this

end FloerTheory.Theta

end
