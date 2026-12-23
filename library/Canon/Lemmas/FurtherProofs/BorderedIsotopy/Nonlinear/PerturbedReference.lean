/-
The references of perturbations of twisted curves.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.LevelSheets
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Perturbation

/-!
# References of perturbations of twisted curves

What a perturbation needs of the pair it tends to: it has the topological properties of an embedded
twisted curve, what the twist makes of it is immersed at the branch points of the deformation, and
two punctures at east infinity of one height stay apart, in the sense that nearby values over one
point of the strip do not differ by the exponential of something small.  Embedded twisted curves
have these properties.

## Main definitions

* `BorderedFloer.Isotopy.IsEmbeddedReference`: the properties.

## Main results

* `BorderedFloer.Isotopy.exists_apart`: curves keep their punctures at east infinity apart.
* `BorderedFloer.Isotopy.injective_mfderiv_centre`: curves are immersed at the branch points.
* `BorderedFloer.Isotopy.isEmbeddedReference_of_isCurve`: embedded curves are references.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

open EuclideanHalfSpace DiscBranchedCover BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type} [Fintype κ]

variable (H) in
/-- The properties of an embedded twisted curve that its perturbations inherit or use. -/
structure IsEmbeddedReference (D : DeformationData v ι κ) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X)
    (u : X → H.Surface) : Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- The punctures are finite in number and on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projection to the surface is continuous. -/
  continuous : Continuous u
  /-- That to the strip is a map to the strip. -/
  isStripMap : StripCover.IsStripMap v Pm Pp
  /-- The boundary conditions. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- The asymptotic generators. -/
  asymptotic : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1
  /-- Near them the twist does nothing far down and far up. -/
  fixed : (∀ q ∈ Pm, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.bot z a = a) ∧
    ∀ q ∈ Pp, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.top z a = a
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
      u q ∈ range (H.arc i)}.Subsingleton
  /-- The ray of the basepoint is not met. -/
  avoids : ∀ q, u q ∉ H.baseRay
  /-- The two projections separate the points. -/
  embedded : InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ
  /-- No set of chords is empty. -/
  nonempty_chords : ∀ ρ ∈ ρs, ρ.Nonempty
  /-- The chords at east infinity. -/
  chords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
    StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
      ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2
  /-- At the branch points of the deformation the twisted map is immersed. -/
  immersed_centre : ∀ i, 2 ≤ D.order i →
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.over v u ∘ (D.disc i).symm) 0)
  /-- Two punctures at east infinity of one height stay apart. -/
  apart : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' → ∃ c > (0 : ℝ),
    ∀ᶠ a : X × X in 𝓝 (q, q'), a.1 ∉ E → a.2 ∉ E → v a.1 = v a.2 → ∀ w : ℂ, ‖w‖ < c →
      H.endChart (u a.2) ≠ H.endChart (u a.1) * Complex.exp w

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}

open East Strips.East SectorPuncture in
/-- **Curves keep their punctures at east infinity apart.** -/
theorem exists_apart (h : IsCurveData H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {q q' : X} (hq : q ∈ E) (hq' : q' ∈ E) (hne : q ≠ q') (hv : v q = v q') :
    ∃ c > (0 : ℝ), ∀ᶠ a : X × X in 𝓝 (q, q'), a.1 ∉ E → a.2 ∉ E → v a.1 = v a.2 →
      ∀ w : ℂ, ‖w‖ < c → H.endChart (u a.2) ≠ H.endChart (u a.1) * Complex.exp w := by
  have := h.source.1
  have := h.source.2
  obtain ⟨t, lab, ht, hlab, hch⟩ := h.chords
  obtain ⟨hv1, hc1⟩ := hch ⟨q, hq⟩
  obtain ⟨hv2, hc2⟩ := hch ⟨q', hq'⟩
  set c₁ := (lab ⟨q, hq⟩).2
  set c₂ := (lab ⟨q', hq'⟩).2
  set T := t (lab ⟨q, hq⟩).1
  have htt : t (lab ⟨q', hq'⟩).1 = T := by
    have h1 := congrArg Complex.im (hv1.symm.trans (hv.trans hv2))
    simpa [T] using h1.symm
  have hcc : c₁ ≠ c₂ := fun hc => hne (congrArg Subtype.val
    (hlab.injOn (mem_univ _) (mem_univ _) (Prod.ext (ht.injective htt.symm) hc)))
  have hvT : v q = eastPoint T 0 := by simp [eastPoint, hv1, T]
  obtain ⟨w₀, hw₀, -⟩ := h.exists_isTautological
  obtain ⟨R, hR0, hR1, hfull⟩ := Adjunction.exists_full_halfDisc h hw₀ T
  obtain ⟨S, hS, hSinj, hSall⟩ := exists_sheets h hR0 hR1 fun ζ hζ => (hfull ζ hζ).1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  have hnotP : ∀ {p}, p ∈ E → p ∉ Pm ∪ Pp := fun hp h' =>
    disjoint_left.1 h.punctures.2.2.2 h' hp
  obtain ⟨i, hi⟩ := hSall 0 h0 q (hnotP hq) hvT
  obtain ⟨j, hj⟩ := hSall 0 h0 q' (hnotP hq') (hv ▸ hvT)
  obtain ⟨r₁, hr₁, hr₁R, g₁, hg₁, hg₁r, hlog₁⟩ :=
    IsSheet.exists_log_at (hS i) h hR0 hR1 hV hJ (c := c₁) (by rw [hi]; exact hq)
      (by rw [hi]; exact hc1)
  obtain ⟨r₂, hr₂, hr₂R, g₂, hg₂, hg₂r, hlog₂⟩ :=
    IsSheet.exists_log_at (hS j) h hR0 hR1 hV hJ (c := c₂) (by rw [hj]; exact hq')
      (by rw [hj]; exact hc2)
  set d := exponent H.toAnalyticBorderedDiagram c₁ - exponent H.toAnalyticBorderedDiagram c₂
  set A := H.angle c₁.2 - H.angle c₂.2
  have hA : d = 0 → 0 < |A| ∧ |A| < 2 * π := fun hd => by
    have hπ := Real.pi_pos
    obtain ⟨h1, h2⟩ := H.angle_spec.2 c₁.2
    obtain ⟨h3, h4⟩ := H.angle_spec.2 c₂.2
    refine ⟨abs_pos.2 fun hA0 => hcc ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    have e2 : c₁.2 = c₂.2 := H.angle_spec.1.injective (by linarith)
    refine Prod.ext (H.angle_spec.1.injective ?_) e2
    have h5 : exponent H.toAnalyticBorderedDiagram c₁ =
        exponent H.toAnalyticBorderedDiagram c₂ := by linarith
    rw [exponent, exponent, div_left_inj' hπ.ne', e2] at h5
    linarith
  -- the margin
  obtain ⟨m, hm, hm1, hmA⟩ : ∃ m > (0 : ℝ), m ≤ 1 ∧
      (d = 0 → 3 * m < |A| ∧ 3 * m < 2 * π - |A|) := by
    by_cases hd : d = 0
    · obtain ⟨h1, h2⟩ := hA hd
      refine ⟨min 1 (min (|A| / 4) ((2 * π - |A|) / 4)),
        lt_min one_pos (lt_min (by linarith) (by linarith)), min_le_left _ _, fun _ => ?_⟩
      have h3 := min_le_right 1 (min (|A| / 4) ((2 * π - |A|) / 4))
      constructor <;> linarith [min_le_left (|A| / 4) ((2 * π - |A|) / 4),
        min_le_right (|A| / 4) ((2 * π - |A|) / 4)]
    · exact ⟨1, one_pos, le_rfl, fun h' => absurd h' hd⟩
  have hgim : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r → DifferentiableOn ℂ g (ball 0 r) →
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g z).im = 0) →
      ∀ᶠ z in 𝓝 (0 : ℂ), |(g z).im| < m ∧ ‖g z‖ < ‖g 0‖ + 1 := fun {r g} hr hg hgr => by
    have hc : ContinuousAt g 0 := hg.continuousOn.continuousAt (ball_mem_nhds _ hr)
    exact ((Complex.continuous_im.continuousAt.comp hc).abs.eventually_lt continuousAt_const
      (by simp [Function.comp_apply, hgr 0 (mem_ball_self hr) (by simp), hm])).and
      (hc.norm.eventually_lt continuousAt_const (lt_add_one _))
  -- close to zero the logarithm outweighs the rest
  have hbig : d ≠ 0 → ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖g₁ 0‖ + ‖g₂ 0‖ + 3 < |d| * -Real.log ‖z‖ := fun hd =>
    (Tendsto.const_mul_atTop (abs_pos.2 hd) (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero))).eventually_gt_atTop _
  obtain ⟨r, hr, hrr⟩ : ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) r, (z ∈ ball 0 r₁ ∧ z ∈ ball 0 r₂) ∧
      (|(g₁ z).im| < m ∧ ‖g₁ z‖ < ‖g₁ 0‖ + 1) ∧ (|(g₂ z).im| < m ∧ ‖g₂ z‖ < ‖g₂ 0‖ + 1) ∧
      (z ≠ 0 → d ≠ 0 → ‖g₁ 0‖ + ‖g₂ 0‖ + 3 < |d| * -Real.log ‖z‖) := by
    refine Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and
      ((eventually_mem_set.2 (ball_mem_nhds _ hr₁)).and
        (eventually_mem_set.2 (ball_mem_nhds _ hr₂)))
      ((hgim hr₁ hg₁ hg₁r).and ((hgim hr₂ hg₂ hg₂r).and ?_)))
    by_cases hd : d = 0
    · exact Eventually.of_forall fun z _ h' => absurd hd h'
    · filter_upwards [eventually_nhdsWithin_iff.1 (hbig hd)] with z hz hz0 _
      exact hz hz0
  refine ⟨m, hm, ?_⟩
  have hN : ∀ {l p}, S l 0 = p →
      S l '' (ball 0 r ∩ (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im})) ∈ 𝓝 p := fun {l p} hp =>
    hp ▸ IsSheet.image_mem_nhds (hS l) h h0 (ball_mem_nhds _ hr)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hN hi) (hN hj)]
  rintro ⟨_, _⟩ ⟨⟨ζ, hζ, rfl⟩, ⟨ζ', hζ', rfl⟩⟩ hE hE' hvv w hw heq
  obtain rfl : ζ = ζ' := eastPoint_injective T
    (((hS i).lifts ζ hζ.2).2.symm.trans (hvv.trans ((hS j).lifts ζ' hζ'.2).2))
  have hζ0 : ζ ≠ 0 := fun e => hE (by rw [e, hi]; exact hq)
  obtain ⟨⟨hb₁, hb₂⟩, ⟨hi₁, hn₁⟩, ⟨hi₂, hn₂⟩, hlarge⟩ := hrr ζ hζ.1
  dsimp only at heq
  rw [(hlog₂ ζ ⟨hb₂, hζ.2.2⟩).2 hζ0, (hlog₁ ζ ⟨hb₁, hζ.2.2⟩).2 hζ0, ← Complex.exp_add] at heq
  obtain ⟨M, hM⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq.symm
  have hMre := congrArg Complex.re hM
  have hMim := congrArg Complex.im hM
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, upperLog_re] at hMre hMim
  norm_num at hMre hMim
  obtain ⟨hw1, hw2⟩ := abs_le.1 (Complex.abs_re_le_norm w)
  obtain ⟨hw3, hw4⟩ := abs_le.1 (Complex.abs_im_le_norm w)
  by_cases hd : d = 0
  · obtain ⟨h1, h2⟩ := hmA hd
    have he : exponent H.toAnalyticBorderedDiagram c₁ =
        exponent H.toAnalyticBorderedDiagram c₂ := by linarith
    rw [he] at hMim
    have hval : |A - 2 * π * M| < 3 * m := by
      obtain ⟨a1, a2⟩ := abs_lt.1 hi₁
      obtain ⟨a3, a4⟩ := abs_lt.1 hi₂
      rw [abs_lt]
      constructor <;> linarith
    have hπ := Real.pi_pos
    rcases lt_trichotomy M 0 with hM0 | rfl | hM0
    · have : (M : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hM0
      nlinarith [abs_lt.1 hval, neg_abs_le A]
    · simp at hval
      linarith
    · have : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      nlinarith [abs_lt.1 hval, le_abs_self A]
  · have h1 := hlarge hζ0 hd
    obtain ⟨b1, b2⟩ := abs_le.1 (Complex.abs_re_le_norm (g₁ ζ))
    obtain ⟨b3, b4⟩ := abs_le.1 (Complex.abs_re_le_norm (g₂ ζ))
    have h2 : |d * -Real.log ‖ζ‖| ≤ ‖g₁ 0‖ + ‖g₂ 0‖ + 3 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul] at h2
    nlinarith [le_abs_self (-Real.log ‖ζ‖), abs_nonneg d]

omit [Fintype κ] in
/-- At a branch point of the deformation what the twist makes of a curve is immersed. -/
theorem injective_mfderiv_centre [BorderedRiemannSurface X] (D : DeformationData v ι κ)
    (h : H.IsCurve J x y ρs Pm Pp E u v)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ), let w' : ℂ := J s a w
      w ≠ 0 → 0 < ((starRingEnd ℂ) w * w').im) {i : ι} (hi : 2 ≤ D.order i) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.over v u ∘ (D.disc i).symm) 0) := by
  obtain ⟨e, he, z₁, hz₁, ht, hp, rfl, hψ, hψd, hev⟩ :=
    IsPerturbation.exists_disc_change (H := H.toAnalyticBorderedDiagram) (D := D) i
      (mem_ball_self (D.cut i).rIn_pos)
  set U := H.over v u
  set z₁ := coord e ((D.disc i).symm 0)
  set ψ : ℂ → ℂ := fun a => coord e ((D.disc i).symm a)
  have h0 : (0 : ℂ) ∈ (D.disc i).target :=
    D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  have hq : (D.disc i).symm 0 ∈ (D.disc i).source := (D.disc i).map_target h0
  obtain ⟨hφ, hφ'⟩ := D.holomorphic i e he z₁ hz₁ ht (hp ▸ hq)
  -- the projection to the strip is critical there
  have hcrit : deriv (fun a => v (param e a)) z₁ = 0 := by
    have hev' : (fun a => v (param e a)) =ᶠ[𝓝 z₁]
        fun a => D.value i + D.disc i (param e a) ^ D.order i := by
      filter_upwards [((continuousOn_param e).continuousAt
        ((isOpen_preimage_target e).mem_nhds ht)).eventually ((D.disc i).open_source.mem_nhds
          (hp ▸ hq))] with a ha using D.eq_pow i _ ha
    rw [hev'.deriv_eq, deriv_const_add', deriv_fun_pow hφ, hp, (D.disc i).right_inv h0,
      zero_pow (by omega), mul_zero, zero_mul]
  obtain ⟨hsm, -, heq⟩ := h.holomorphic e he
  obtain ⟨hJeq, himm⟩ := heq z₁ ⟨hz₁, ht⟩
  have hU1 := himm.resolve_right (not_not.2 hcrit)
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ param e) z₁
  have hre : (v (param e z₁)).re ∈ Icc (0 : ℝ) 1 := h.strip _ fun hP =>
    D.inside i _ (hp ▸ hq) (h.punctures.2.1 (Or.inl hP))
  have hMinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hJw : ((J (v (param e z₁)).re (U (param e z₁))) (M 1) : ℂ) = M Complex.I := hJeq.symm
    have hp' := hpos _ hre (U (param e z₁)) (M 1) hU1
    rw [hJw] at hp'
    have hdec : M a = a.re • M 1 + a.im • M Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.real_smul, Complex.re_add_im]
    rw [ha] at hdec
    have him := congrArg (fun c : ℂ => ((starRingEnd ℂ) (M 1) * c).im) hdec
    simp only [mul_add, mul_zero, Complex.zero_im, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.mul_re, sub_zero] at him hp'
    have hb : a.im = 0 := by
      by_contra hb
      exact mul_ne_zero hb hp'.ne' (by linear_combination -him)
    rw [hb, zero_smul, add_zero, eq_comm, smul_eq_zero] at hdec
    exact Complex.ext (hdec.resolve_right hU1) hb
  have hψd' : deriv ψ 0 ≠ 0 := fun hd0 => by
    have hev' : (fun a => D.disc i (param e a)) ∘ ψ =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [(D.disc i).open_target.mem_nhds h0,
        ((D.disc i).continuousAt_symm h0).eventually_mem
          ((e.open_source.mem_nhds (hp ▸ param_mem_source e ⟨hz₁.le, ht⟩)))] with a ha hae
      show D.disc i (param e (coord e ((D.disc i).symm a))) = a
      rw [param_coord e hae, (D.disc i).right_inv ha]
    have := deriv_comp (0 : ℂ) hφ hψd
    rw [hev'.deriv_eq, deriv_id, hd0, mul_zero] at this
    exact one_ne_zero this
  have hsm' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ param e) z₁ := (hsm.contMDiffAt
    (((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)).mem_nhds
      ⟨hz₁, ht⟩)).mdifferentiableAt (by simp)
  rw [(hev U).mfderiv_eq,
    mfderiv_comp (0 : ℂ) hsm' (hψ.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv,
    hψd.fderiv_restrictScalars ℝ, hψd.hasDerivAt.hasFDerivAt.fderiv]
  intro (a : ℂ) (a' : ℂ) haa
  have h1 : (a : ℂ) * deriv ψ 0 = (a' : ℂ) * deriv ψ 0 := hMinj haa
  exact mul_right_cancel₀ (M₀ := ℂ) hψd' h1

omit [Fintype κ] in
/-- **An embedded curve is a reference.** -/
theorem isEmbeddedReference_of_isCurve (D : DeformationData v ι κ)
    (h : H.IsCurve J x y ρs Pm Pp E u v) {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hP₀ : P₀ ∈ H.structuresSplitOver V)
    (hJ : J = (P₀ : H.StructureFamily)) : IsEmbeddedReference H D x y ρs Pm Pp E u where
  source := h.source
  punctures := h.punctures
  continuous := h.continuous.1
  isStripMap := (isSimpleCurve_of_isCurve h).isStripMap
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  asymptotic := h.asymptotic
  fixed := h.fixed
  monotone := h.monotone
  avoids := h.avoids
  embedded := h.embedded
  nonempty_chords := h.nonempty_chords
  chords := h.chords
  immersed_centre i hi := by
    subst hJ
    have := h.source.2
    exact injective_mfderiv_centre D h (fun s hs a w hw => (hP₀.2 s hs).1 a w hw) hi
  apart q hq q' hq' hne hv := exists_apart (isSimpleCurve_of_isCurve h).toIsCurveData hV
    (fun s hs a ha w => by subst hJ; exact (hP₀.2 s hs).2 a ha w) hq hq' hne hv

end BorderedFloer.Isotopy
