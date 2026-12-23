/-
Open books with a bouquet of Legendrian loops in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetSection
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.EmbeddedSection
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PageDisc
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.RayExtension
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Bouquet

/-!
# Open books with Legendrian loops in a page

A closed contact three-manifold has an open book to which a multiple of the form is adapted and
that has a given bouquet of Legendrian loops in a page.

## Main definitions

* `FurtherProofs.ContactClass.IsStar g χ a`: the loops `g` are rays of the disc `χ` near their
  ends.

## Main results

* `FurtherProofs.ContactClass.IsBouquet.exists_openBook`: the open book.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function that is negative at a point and real to first order there has a constant argument to
first order. -/
theorem fderiv_div_norm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ℂ}
    {x : E} (hs : DifferentiableAt ℝ s x) (h0 : (s x).re < 0) (him : (s x).im = 0)
    (hd : ∀ v, (fderiv ℝ s x v).im = 0) : fderiv ℝ (fun z => s z / (‖s z‖ : ℂ)) x = 0 := by
  have hne : s x ≠ 0 := fun h => by simp [h] at h0
  have hn : DifferentiableAt ℝ (fun c : ℂ => (‖c‖ : ℂ)) (s x) :=
    Complex.ofRealCLM.differentiableAt.comp (s x) (differentiableAt_id.norm ℝ hne)
  have hU : DifferentiableAt ℝ (fun c : ℂ => c / (‖c‖ : ℂ)) (s x) := by
    simp only [div_eq_mul_inv]
    exact differentiableAt_fun_id.fun_mul (hn.fun_inv (by simpa using hne))
  ext v
  have h1 : HasFDerivAt (fun z => s z / (‖s z‖ : ℂ)) _ x := hU.hasFDerivAt.comp x hs.hasFDerivAt
  rw [h1.fderiv]
  set r := (fderiv ℝ s x v).re
  have hr : fderiv ℝ s x v = r := Complex.ext rfl (by simp [hd])
  have h2 : HasDerivAt (fun t : ℝ => s x + t * (r : ℂ)) (1 * r) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (r : ℂ)).const_add (s x)
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => s x + t * (r : ℂ))
    (l := fun c : ℂ => c / (‖c‖ : ℂ)) 0 (by simpa using hU.hasFDerivAt) h2
  have h4 : ((fun c : ℂ => c / (‖c‖ : ℂ)) ∘ fun t : ℝ => s x + t * (r : ℂ)) =ᶠ[𝓝 0]
      fun _ => -1 := by
    have h5 : ∀ᶠ t : ℝ in 𝓝 0, (s x).re + t * r < 0 :=
      (Continuous.tendsto' (by fun_prop) 0 (s x).re (by simp)).eventually_lt_const h0
    filter_upwards [h5] with t ht
    have h6 : s x + t * (r : ℂ) = (((s x).re + t * r : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    simp only [Function.comp_apply]
    rw [h6, Complex.norm_real, Real.norm_of_nonpos ht.le, Complex.ofReal_neg, div_neg,
      div_self (Complex.ofReal_ne_zero.2 ht.ne)]
  have h7 := h3.unique ((hasDerivAt_const (0 : ℝ) (-1 : ℂ)).congr_of_eventuallyEq h4)
  simpa [hr] using h7

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : Type*}
  {w : M} {g : κ → ℝ → M} {χ : ℂ → M} {a : κ × Bool → ℂ}

/-- Near the ends of the unit interval the curves `g` are rays of the disc `χ`, with different
directions `a`. -/
structure IsStar (g : κ → ℝ → M) (χ : ℂ → M) (a : κ × Bool → ℂ) : Prop where
  /-- The disc is smooth. -/
  contMDiffAt : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z
  /-- It is immersed. -/
  injective_mfderiv : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0)
  /-- The directions are different. -/
  injective : Injective a
  /-- They are unit vectors. -/
  norm_eq : ∀ p, ‖a p‖ = 1
  /-- The rays. -/
  eq_ray : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, g i u = χ (u * a (i, false)) ∧ g i (1 - u) = χ (u * a (i, true))

/-- The centre of the disc. -/
theorem IsStar.apply_zero [Nonempty κ] (h : IsStar g χ a) (hg : IsBouquet w g) : χ 0 = w := by
  have i := Classical.arbitrary κ
  have h1 := (h.eq_ray i).self_of_nhds.1
  rw [Complex.ofReal_zero, zero_mul] at h1
  exact h1.symm.trans (hg.apply_zero i)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {N : ℕ}
  {A : Ambient N} {ι : M → Space N} {r : Space N → M}

/-- Legendrian loops on an embedded contact manifold. -/
theorem IsContactEmbedding.isLegendrianBouquet (h : IsContactEmbedding A α ι r) [Nonempty κ]
    (hg : IsBouquet w g) (hleg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      α (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0) (hχ : IsStar g χ a)
    (hplane : ∀ z, α (χ 0) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z] = 0) :
    IsLegendrianBouquet A (fun i u => ι (g i u)) (ι w) (ι ∘ χ) a := by
  have hd : ∀ i u, deriv (fun u => ι (g i u)) u =
      spaceDeriv ι (g i u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)) := fun i u => by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply u ((h.contMDiff _).mdifferentiableAt (by simp))
      ((hg.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
  have hX : ∀ v, fderiv ℝ (ι ∘ χ) 0 v =
      spaceDeriv ι (χ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply 0 ((h.contMDiff _).mdifferentiableAt (by simp))
      (hχ.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) v
  exact
    { contDiff := fun i => (h.contMDiff.comp (hg.contMDiff i)).contDiff
      deriv_ne_zero := fun i u hu h0 => by
        rw [hd] at h0
        refine hg.mfderiv_ne_zero i u hu (ContinuousLinearMap.ext_ring ?_)
        exact (injective_iff_map_eq_zero _).1 (h.injective _) _ h0
      mem_carrier := fun i u => h.mem_carrier _
      a_deriv := fun i u hu => by
        rw [hd, h.a_apply, hleg i u hu]
      apply_zero := fun i => congrArg ι (hg.apply_zero i)
      apply_one := fun i => congrArg ι (hg.apply_one i)
      eq_of_eq := fun i k u hu v hv he => hg.eq_of_eq i k u hu v hv (h.leftInverse.injective he)
      contDiffAt := hχ.contMDiffAt.mono fun z hz => ((h.contMDiff _).comp z hz).contDiffAt
      injective_fderiv := fun v v' hv => by
        rw [hX, hX] at hv
        exact hχ.injective_mfderiv (h.injective _ hv)
      a_fderiv := fun v => by
        rw [hX, ← hχ.apply_zero hg]
        exact (h.a_apply _ _).trans (hplane v)
      injective := hχ.injective
      norm_eq := hχ.norm_eq
      eq_ray := fun i => (hχ.eq_ray i).mono fun u hu => hu.imp (congrArg ι) (congrArg ι) }

/-- **An open book with a bouquet of Legendrian loops in a page.**  Loops that are Legendrian on the
unit interval, with no other double points than their common point, which they leave and reach along
different rays of a disc tangent to the contact plane, lie in the page of angle `π` of an open book
to which a multiple of the contact form is adapted.  Outside the unit interval they can be changed
so that they stay in the page, and near the common point they are rays of a disc in the page.  The
page is tangent to the contact plane there. -/
theorem IsBouquet.exists_openBook [T2Space M] [CompactSpace M] [Finite κ] [Nonempty κ]
    {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α) (hg : IsBouquet w g)
    (hleg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      α (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0) (hχ : IsStar g χ a)
    (hplane : ∀ z, α (χ 0) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z] = 0) :
    ∃ (B : Manifold3.OpenBook o) (H : M → ℝ) (g' : κ → ℝ → M) (χ' : ℂ → M),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 < H x) ∧
      Manifold3.IsSupportingOpenBook.IsAdapted o B.binding B.proj (fun y => (H y)⁻¹ • α y) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g' i u = g i u) ∧ IsBouquet w g' ∧
      (∀ i u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g' i) u (1 : ℝ) ≠ 0) ∧
      (∀ i u, B.proj (g' i u) = -1 ∧ g' i u ∉ ⋃ j, range (B.binding j)) ∧ IsStar g' χ' a ∧
      (∀ᶠ z in 𝓝 0, B.proj (χ' z) = -1) ∧
      ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) B.proj (χ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 v) = 0 := by
  have : Nonempty M := ⟨w⟩
  obtain ⟨N, A, ι, r, h⟩ := exists_isContactEmbedding hα
  obtain ⟨ε, S, hε, hS, hpair, hturn, hreal, hdisc⟩ :=
    (h.isLegendrianBouquet hg hleg hχ hplane).exists_section
  obtain ⟨B, H, hL, hπ, hH, hpos, hB⟩ := h.exists_isAdapted hα hS hε hpair hturn
  have hw : χ 0 = w := hχ.apply_zero hg
  have hwA : ι (χ 0) ∈ A.carrier := h.mem_carrier _
  have hSw : S (ι (χ 0)) = -(‖S (ι (χ 0))‖ : ℂ) ∧ ε ≤ ‖S (ι (χ 0))‖ := by
    have h1 := hreal (Classical.arbitrary κ) 0 ⟨le_rfl, zero_le_one⟩
    rwa [hg.apply_zero, ← hw] at h1
  have hΦ : ∀ x, A.Φ (ι x) = ι x := fun x => A.Φ_eq _ (h.mem_carrier x)
  -- points of the page
  have hpage : ∀ x, (S (ι x)).im = 0 → (S (ι x)).re < 0 →
      B.proj x = -1 ∧ x ∉ ⋃ j, range (B.binding j) := fun x h1 h2 => by
    have h3 : S (ι x) = ((S (ι x)).re : ℂ) := Complex.ext rfl h1
    have h4 : ‖S (ι x)‖ = -(S (ι x)).re := by
      rw [h3, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonpos h2.le]
    refine ⟨?_, fun h5 => ?_⟩
    · rw [hπ]
      beta_reduce
      rw [h4, h3, Complex.ofReal_re, Complex.ofReal_neg, div_neg,
        div_self (Complex.ofReal_ne_zero.2 h2.ne)]
    · have h6 : S (ι x) = 0 := hL.le h5
      rw [h6, Complex.zero_re] at h2
      exact lt_irrefl _ h2
  have hneg : ∀ x, S (ι x) = -(‖S (ι x)‖ : ℂ) → ε ≤ ‖S (ι x)‖ →
      (S (ι x)).im = 0 ∧ (S (ι x)).re < 0 := fun x h1 h2 => by
    have h3 := congrArg Complex.re h1
    rw [Complex.neg_re, Complex.ofReal_re] at h3
    exact ⟨(congrArg Complex.im h1).trans (by simp), by linarith⟩
  -- the disc
  have hSΦ : ∀ y ∈ A.dom, ContDiffAt ℝ ∞ (S ∘ A.Φ) y := fun y hy =>
    (hS _ (A.mapsTo_Φ hy)).comp y ((A.contDiffOn_Φ y hy).contDiffAt (A.isOpen_dom.mem_nhds hy))
  obtain ⟨χ', hχ', hχi, hχ0, hχχ⟩ := h.exists_disc hχ.contMDiffAt hχ.injective_mfderiv hplane
    (f := fun y => (S (A.Φ y)).im) (by
      filter_upwards [A.isOpen_dom.mem_nhds (A.subset_dom hwA)] with y hy
      exact Complex.imCLM.contDiff.contDiffAt.comp y (hSΦ y hy)) (by
      rw [hΦ]
      exact (hneg _ hSw.1 hSw.2).1) (by
      have h1 := HasFDerivAt.comp (g := S) (f := A.Φ) (ι (χ 0)) (by
        rw [hΦ]
        exact ((hS _ hwA).differentiableAt (by simp)).hasFDerivAt)
        (((A.contDiffOn_Φ _ (A.subset_dom hwA)).contDiffAt
          (A.isOpen_dom.mem_nhds (A.subset_dom hwA))).differentiableAt (by simp)).hasFDerivAt
      have h2 : fderiv ℝ (fun y => (S (A.Φ y)).im) (ι (χ 0)) (A.reeb (ι (χ 0))) =
          (fderiv ℝ S (ι (χ 0)) (A.T (ι (χ 0)) (A.reeb (ι (χ 0))))).im :=
        congrArg (fun L : Space N →L[ℝ] ℝ => L (A.reeb (ι (χ 0))))
          (Complex.imCLM.hasFDerivAt.comp _ h1).fderiv
      have h3 := hturn _ hwA (by linarith [hSw.2])
      rw [hSw.1, map_neg, Complex.conj_ofReal, neg_mul, Complex.neg_im, Complex.im_ofReal_mul] at h3
      rw [h2, (A.reeb_spec hwA).1]
      intro h4
      rw [h4, mul_zero, neg_zero] at h3
      exact lt_irrefl _ h3)
  simp only [hΦ] at hχ0 hχχ
  have hχ1 : χ' 0 = χ 0 := hχχ.self_of_nhds (hneg _ hSw.1 hSw.2).1
  have hre : ∀ᶠ z in 𝓝 0, (S (ι (χ' z))).re < 0 := by
    have h1 : ContinuousAt (fun z => (S (ι (χ' z))).re) 0 :=
      Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := S) (f := fun z => ι (χ' z))
        (hS _ (h.mem_carrier _)).continuousAt
        (h.contMDiff.continuous.continuousAt.comp hχ'.self_of_nhds.continuousAt))
    refine h1.eventually_lt_const ?_
    beta_reduce
    rw [hχ1]
    exact (hneg _ hSw.1 hSw.2).2
  -- the loops
  have hon : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (S (ι (g i u))).im = 0 ∧ (S (ι (g i u))).re < 0 :=
    fun i u hu => hneg _ (hreal i u hu).1 (hreal i u hu).2
  have hray : ∀ p : κ × Bool, ∀ᶠ u : ℝ in 𝓝 0, (S (ι (χ (u * a p)))).im = 0 →
      χ' (u * a p) = χ (u * a p) := fun p =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually hχχ
  have hI : ∀ᶠ u : ℝ in 𝓝 0, u < 1 := Iio_mem_nhds one_pos
  have ha : ∀ p, a p ≠ 0 := fun p => norm_pos_iff.1 (by rw [hχ.norm_eq]; exact one_pos)
  have hext := fun i => exists_ray_extension (hg.contMDiff i) (χ := χ') (a := a (i, false))
    (b := a (i, true)) (U := {z | (ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ' z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ' z)) ∧ (S (ι (χ' z))).im = 0 ∧ (S (ι (χ' z))).re < 0})
    (fun u hu h0 => hg.mfderiv_ne_zero i u hu (ContinuousLinearMap.ext_ring h0)) (ha _) (ha _)
    ((hχ'.and hχi).and (hχ0.and hre)) (fun z hz => hz.1) (by
      filter_upwards [hχ.eq_ray i, hray (i, false), hI] with u h1 h2 h3 h4
      rw [h2 (by rw [← h1.1]; exact (hon i u ⟨h4, h3.le⟩).1), h1.1]) (by
      filter_upwards [hχ.eq_ray i, hray (i, true), hI] with u h1 h2 h3 h4
      rw [h2 (by rw [← h1.2]; exact (hon i (1 - u) ⟨by linarith, by linarith⟩).1), h1.2])
  choose g' hg' hg'd hg'g hg'U hg'r using hext
  refine ⟨B, H, g', χ', hH, hpos, hB, hg'g, ⟨hg', fun i u hu h0 => hg'd i u (by rw [h0]; rfl),
    fun i => (hg'g i 0 (by simp)).trans (hg.apply_zero i),
    fun i => (hg'g i 1 (by simp)).trans (hg.apply_one i), fun i k u hu v hv he => ?_⟩, hg'd,
    fun i u => ?_, ⟨hχ', hχi.self_of_nhds, hχ.injective, hχ.norm_eq, hg'r⟩, ?_, fun v => ?_⟩
  · rw [hg'g i u (Ioo_subset_Icc_self hu), hg'g k v hv] at he
    exact hg.eq_of_eq i k u hu v hv he
  · by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [hg'g i u hu]
      exact hpage _ (hon i u hu).1 (hon i u hu).2
    · obtain ⟨z, hz, he⟩ := hg'U i u hu
      rw [← he]
      exact hpage _ hz.2.1 hz.2.2
  · filter_upwards [hχ0, hre] with z h1 h2
    exact (hpage _ h1 h2).1
  · have h1 := hneg _ hSw.1 hSw.2
    have h2 : DifferentiableAt ℝ (ι ∘ χ) 0 := ((h.contMDiff _).comp 0
      hχ.contMDiffAt.self_of_nhds).contDiffAt.differentiableAt (by simp)
    have h3 : HasFDerivAt (fun z => S (ι (χ z))) _ 0 := HasFDerivAt.comp (g := S) (f := ι ∘ χ) 0
      ((hS _ hwA).differentiableAt (by simp)).hasFDerivAt h2.hasFDerivAt
    have h4 := fderiv_div_norm_eq_zero h3.differentiableAt h1.2 h1.1 fun v => by
      rw [h3.fderiv, ContinuousLinearMap.comp_apply, hw]
      exact hdisc (.of_forall fun z => h.mem_carrier _) v
    have h5 := mfderiv_comp_apply 0
      ((B.isOpenBook.1 _ (hpage _ h1.1 h1.2).2).1.mdifferentiableAt (by simp))
      (hχ.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) v
    rw [hπ, mfderiv_eq_fderiv] at h5
    rw [hπ]
    exact h5.symm.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4)

end FurtherProofs.ContactClass
