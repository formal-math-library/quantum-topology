/-
The lines of bordered fields as lines of invariant sections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedSection
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeCocycle
import Canon.Lemmas.FurtherTheory.ChernSimons.SectionPhase
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoLine

/-!
# The lines of invariant sections

For a compact simply connected group a generator of the line of a bordered field and a potential on
the universal total space give an invariant section, whose value at a section `q` of the bundle and
an extension of its boundary quotient is the generator times the phase of the two. So the line of
the field is the line of invariant sections.

## Main results

* `ChernSimons.UniversalData.sectionPhase_extension`: the phases of two extensions.
* `ChernSimons.UniversalData.sectionPhase_mul`: the phases of sections `q` and `q · g`.
* `ChernSimons.UniversalData.invariantLine_ext`: an invariant section is determined by one value.
* `ChernSimons.UniversalData.exists_invariantLine_equiv`: the isometry of the two lines.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex LieGroup
open FurtherTheory FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

/-- Elements that move a point to the same point are equal. -/
theorem PrincipalBundle.eq_of_smul_eq_smul {G B : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace B] (P : PrincipalBundle G B) {a b : G} {p : P.E} (h : op a • p = op b • p) :
    a = b := by
  refine mul_inv_eq_one.1 (P.eq_one_of_smul_eq (p := p) ?_)
  rw [op_mul, mul_smul, h, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

namespace PrincipalBundle.IsSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EB HB B : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : PrincipalBundle G B} {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]

/-- The quotient of two smooth maps to the total space over the same map to the base is smooth. -/
theorem contMDiff_of_smul_eq (hP : P.IsSmooth IB I IP) {EM HM M : Type} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {f f' : M → P.E} {g : M → G} (hf : ContMDiff J IP ∞ f)
    (hf' : ContMDiff J IP ∞ f') (hg : ∀ w, op (g w) • f w = f' w) : ContMDiff J I ∞ g := by
  intro z
  obtain ⟨e, hze, he, hesm, -⟩ := hP.exists_trivialization (P.proj (f z))
  have hsm : ∀ p ∈ e.source, ContMDiffAt IP I ∞ (fun p => (e p).2) p := fun p hp =>
    contMDiffAt_snd.comp p (hesm.contMDiffAt (e.open_source.mem_nhds hp))
  have hp : f z ∈ e.source := e.mem_source.2 hze
  have hp' : f' z ∈ e.source := e.mem_source.2 (by rw [← hg z, P.proj_smul]; exact hze)
  refine ((((hsm _ hp).comp z (hf z)).inv).mul
    ((hsm _ hp').comp z (hf' z))).congr_of_eventuallyEq ?_
  filter_upwards [(hf.continuous.tendsto z).eventually_mem (e.open_source.mem_nhds hp)] with w hw
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← hg w, he _ hw, inv_mul_cancel_left]

end PrincipalBundle.IsSmooth

namespace FurtherTheory.BorderedField.Section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : ChernSimons.BorderedField I G} (q : Section W)

/-- The one-form `q^*η` is smooth. -/
theorem isSmoothForm_form : IsSmoothForm W.IY q.form :=
  PrincipalBundle.IsConnection.isSmoothForm_comp_mfderiv W.isConnection q.contMDiff_toFun

/-- The integrand of the phase of a section is smooth. -/
theorem isSmoothForm_shift [FiniteDimensional ℝ E] (P : InvariantQuadraticForm I G)
    (Γ : q.Extension) : IsSmoothForm W.IY (gaugeForm P (oneForm fun y =>
      W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1) :=
  isSmoothForm_gaugeForm _ (PrincipalBundle.IsConnection.isSmoothForm_comp_mfderiv
    W.isConnection (q.contMDiff_shift Γ)) Γ.2.1

/-- An extension for `q` times `g` is one for `q · g`. -/
theorem exists_extension_mul {q q' : Section W} {g : W.carrier → G} (hg : ContMDiff W.IY I ∞ g)
    (h : ∀ y, q' y = op (g y) • q y) (Γ : q.Extension) : ∃ Γ' : q'.Extension, Γ'.1 = Γ.1 * g :=
  ⟨⟨Γ.1 * g, Γ.2.1.mul hg, (congrArg (· * (g ∘ W.incl)) Γ.2.2).trans (quotient_mul h).symm⟩, rfl⟩

end FurtherTheory.BorderedField.Section

/-- Invariant sections are equal if their elements of the Wess–Zumino–Witten lines are. -/
theorem FurtherTheory.BorderedField.InvariantLine.ext {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {W : ChernSimons.BorderedField I G} {P : InvariantQuadraticForm I G}
    {v w : InvariantLine W P} (h : ∀ q, v.eval q = w.eval q) : v = w :=
  Subtype.ext (a1 := (v : invariantLine W P)) (a2 := (w : invariantLine W P)) (lp.ext (funext h))

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)} {W : BorderedField I G}

/-- The value of a generator and the phase do not depend on the classifying map and the cycle. -/
theorem generator_mul_sectionPhase (hβ : D.IsPotential β) {u : D.Point W → Circle}
    (hu : ∀ a b x, D.IsTransition β a b x → u b = AddCircle.toCircle x * u a) (q : Section W)
    (Γ : q.Extension) (a b : D.Point W) :
    u b * AddCircle.toCircle (sectionPhase β q Γ b) =
      u a * AddCircle.toCircle (sectionPhase β q Γ a) := by
  have h := generator_mul_eq hβ hu (q.contMDiff_shift Γ) (q.proj_shift Γ) (q.shift_incl Γ) a b
  rw [sectionPhase, sectionPhase, sub_eq_add_neg, sub_eq_add_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_add, mul_left_comm, h, mul_left_comm,
    chainIntegral_eq_of_cycle W (q.isSmoothForm_shift D.form Γ) a.2.surface b.2.surface]

/-- The phases of sections `q` and `q · g`. -/
theorem sectionPhase_mul {q q' : Section W} {g : W.carrier → G} (hg : ContMDiff W.IY I ∞ g)
    (h : ∀ y, q' y = op (g y) • q y) {Γ : q.Extension} {Γ' : q'.Extension} (hΓ : Γ'.1 = Γ.1 * g)
    (a : D.Point W) :
    sectionPhase β q' Γ' a + (chainIntegral W.IY
        (gaugeForm D.form (pullback W.IY I Γ.1 (leftMaurerCartan I)) g) a.2.surface.chain :
          AddCircle (1 : ℝ)) =
      sectionPhase β q Γ a +
        (chainIntegral W.IY (gaugeForm D.form q.form g) a.2.surface.chain : AddCircle (1 : ℝ)) := by
  have hs : q'.shift Γ' = q.shift Γ := funext fun y => by
    have h1 : Γ'.1 y = Γ.1 y * g y := congrFun hΓ y
    rw [Section.shift, Section.shift, h, smul_smul, ← op_mul, h1, mul_inv_rev, mul_inv_cancel_left]
  have hq : ∀ y, q y = op (Γ.1 y) • q.shift Γ y := fun y => by
    rw [Section.shift, smul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]
  have h2 : _ = _ + gaugeForm D.form q.form g := gaugeForm_connection_mul D.form W.isConnection
    ((q.contMDiff_shift Γ).mdifferentiable (by simp)) (Γ.2.1.mdifferentiable (by simp))
    (hg.mdifferentiable (by simp)) hq
  have h3 := q'.isSmoothForm_shift D.form Γ'
  have h4 : pushChain (a.1.2.1.comp (q'.contMDiff_shift Γ')) 2 a.2.surface.chain =
      pushChain (a.1.2.1.comp (q.contMDiff_shift Γ)) 2 a.2.surface.chain :=
    pushChain_congr _ _ (fun y => congrArg a.1.1 (congrFun hs y)) _ _
  rw [hs, hΓ] at h3
  have h5 := congrArg (fun μ => chainIntegral W.IY μ a.2.surface.chain) h2
  rw [chainIntegral_add h3 (isSmoothForm_gaugeForm _ (isSmoothForm_maurerCartan.pullback Γ.2.1) hg),
    chainIntegral_add (q.isSmoothForm_shift D.form Γ)
      (isSmoothForm_gaugeForm _ (q.isSmoothForm_form) hg)] at h5
  rw [sectionPhase, sectionPhase, h4, hs, hΓ, sub_add_eq_add_sub, sub_add_eq_add_sub,
    ← AddCircle.coe_add, ← AddCircle.coe_add, h5]

omit [IsTopologicalGroup G] in
/-- The integrands for the inverse of an extension. -/
theorem chainIntegral_gaugeForm_inv (P : InvariantQuadraticForm I G) (q : Section W)
    (Γ : q.Extension) (y : SmoothSimplex W.IY W.carrier 2 →₀ ℤ) :
    chainIntegral W.IY (gaugeForm P q.form Γ.1⁻¹) y =
      -chainIntegral W.IY (gaugeForm P (oneForm fun y =>
        W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1) y := by
  have hΓ : ContMDiff W.IY I ∞ Γ.1⁻¹ := Γ.2.1.inv
  have h := gaugeForm_connection_mul P W.isConnection
    (q.contMDiff_toFun.mdifferentiable (by simp)) (hΓ.mdifferentiable (by simp))
    (Γ.2.1.mdifferentiable (by simp)) (f' := q.shift Γ) fun y => rfl
  have h1 : gaugeForm P q.form Γ.1⁻¹ + gaugeForm P (oneForm fun y =>
      W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1 = 0 := by
    refine h.symm.trans ?_
    rw [gaugeForm_maurerCartan_inv_self P (Γ.2.1.mdifferentiable (by simp)), add_zero,
      inv_mul_cancel]
    exact gaugeForm_const P _ 1
  have h2 := congrArg (fun μ => chainIntegral W.IY μ y) h1
  rw [chainIntegral_add (isSmoothForm_gaugeForm P q.isSmoothForm_form hΓ)
    (q.isSmoothForm_shift P Γ), chainIntegral_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- The phases of a section at two extensions differ by the integral of the lagrangian. -/
theorem sectionPhase_extension (hβ : D.IsPotential β) (q : Section W) (Γ₀ Γ₁ : q.Extension)
    (a : D.Point W) {c : SmoothSimplex I G 3 →₀ ℤ}
    (hc : chainBoundary 2 c =
      pushChain Γ₀.2.1 2 a.2.surface.chain - pushChain Γ₁.2.1 2 a.2.surface.chain) :
    sectionPhase β q Γ₁ a =
      (chainIntegral I (WessZuminoWitten.form D.form) c : AddCircle (1 : ℝ)) +
        sectionPhase β q Γ₀ a := by
  have := W.secondCountableTopology_carrier
  have hinv : ContMDiff I I ∞ fun g : G => g⁻¹ := contMDiff_id.inv
  have hs : ∀ Γ : q.Extension, ∀ y, a.1.1 (q.shift Γ y) = op (Γ.1 y)⁻¹ • a.1.1 (q y) := fun Γ y =>
    a.1.2.2.1 _ _
  have hF : ∀ Γ : q.Extension, ContMDiff W.IY D.IP ∞ fun y => op (Γ.1 y)⁻¹ • a.1.1 (q y) := fun Γ =>
    (a.1.2.1.comp (q.contMDiff_shift Γ)).congr fun y => (hs Γ y).symm
  have hc' : chainBoundary 2 (pushChain hinv 3 c) =
      pushChain Γ₀.2.1.inv 2 a.2.surface.chain - pushChain Γ₁.2.1.inv 2 a.2.surface.chain := by
    rw [chainBoundary_pushChain, hc, map_sub, pushChain_pushChain, pushChain_pushChain]
  have h := hβ.smul_sub_smul W.finrank_eq (a.1.2.1.comp q.contMDiff_toFun) Γ₀.2.1.inv Γ₁.2.1.inv
    (hF Γ₀) (hF Γ₁) W.contMDiff_incl a.2.chainBoundary_surface
    (funext fun x => congrArg (·⁻¹) (congrFun (Γ₀.2.2.trans Γ₁.2.2.symm) x)) hc'
  have hform : (oneForm fun x => D.connection ((a.1.1 ∘ q.toFun) x) ∘L
      mfderiv W.IY D.IP (a.1.1 ∘ q.toFun) x) = q.form :=
    congrArg oneForm (funext fun y => (comp_mfderiv_comp (a.1.2.1.mdifferentiable (by simp))
      (q.contMDiff_toFun.mdifferentiable (by simp)) D.connection y).trans
        (congrArg (fun L : TangentSpace W.IQ (q y) →L[ℝ] GroupLieAlgebra I G =>
          L ∘L mfderiv W.IY W.IQ q.toFun y) (a.1.2.2.2 (q y))))
  have hint : chainIntegral I (WessZuminoWitten.form D.form) (pushChain hinv 3 c) =
      -chainIntegral I (WessZuminoWitten.form D.form) c := by
    rw [chainIntegral_pushChain, pullback_inv_form, chainIntegral_neg]
  have hβs : ∀ Γ : q.Extension, pushChain (hF Γ) 2 a.2.surface.chain =
      pushChain (a.1.2.1.comp (q.contMDiff_shift Γ)) 2 a.2.surface.chain := fun Γ =>
    pushChain_congr _ _ (fun y => (hs Γ y).symm) _ _
  have hi : ∀ Γ : q.Extension, chainIntegral W.IY (gaugeForm D.form q.form fun y => (Γ.1 y)⁻¹)
      a.2.surface.chain = _ := fun Γ => chainIntegral_gaugeForm_inv D.form q Γ _
  rw [hform, hint, hi, hi, hβs, hβs, sub_eq_iff_eq_add] at h
  rw [sectionPhase, sectionPhase, h]
  simp only [AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_sub]
  abel

/-- The values of a generator as elements of the Wess–Zumino–Witten lines. -/
theorem exists_line_generator_apply (hβ : D.IsPotential β) {u : D.Point W → Circle}
    (hu : ∀ a b x, D.IsTransition β a b x → u b = AddCircle.toCircle x * u a) (q : Section W) :
    ∃ κ : WessZuminoWitten.line D.form W.orientation W.incl q.quotient, ‖κ‖ ≤ 1 ∧
      ∀ Γ a, κ.1 Γ = (u a * AddCircle.toCircle (sectionPhase β q Γ a) : Circle) := by
  obtain ⟨a₀⟩ := D.nonempty_point W
  let f : q.Extension → ℂ := fun Γ => (u a₀ * AddCircle.toCircle (sectionPhase β q Γ a₀) : Circle)
  have hf : ∀ Γ a, f Γ = (u a * AddCircle.toCircle (sectionPhase β q Γ a) : Circle) := fun Γ a =>
    congrArg Subtype.val (generator_mul_sectionPhase hβ hu q Γ a a₀)
  have hn : ∀ Γ, ‖f Γ‖ ≤ 1 := fun Γ => (Circle.norm_coe _).le
  let κ : lp (fun _ : q.Extension => ℂ) ∞ :=
    ⟨f, memℓp_infty ⟨1, by rintro _ ⟨Γ, rfl⟩; exact hn Γ⟩⟩
  refine ⟨⟨κ, fun Γ₀ Γ₁ y c hc => ?_⟩, lp.norm_le_of_forall_le zero_le_one hn, hf⟩
  obtain ⟨i, rfl⟩ := exists_index_of_surface W y
  show f Γ₁ = _ * f Γ₀
  rw [hf _ (a₀.1, i), hf _ (a₀.1, i), sectionPhase_extension hβ q Γ₀ Γ₁ (a₀.1, i) hc,
    AddCircle.toCircle_add, mul_left_comm, Circle.coe_mul]
  rfl

/-- The values of an invariant section at sections `q` and `q · g`. -/
theorem value_mul (v : InvariantLine W D.form) {q q' : Section W} {g : W.carrier → G}
    (hg : ContMDiff W.IY I ∞ g) (h : ∀ y, q' y = op (g y) • q y) {Γ : q.Extension}
    {Γ' : q'.Extension} (hΓ : Γ'.1 = Γ.1 * g) (y : SmoothFundamentalCycle W.orientation 2) :
    v.value q' Γ' = phase (-chainIntegral W.IY
      (gaugeForm D.form (pullback W.IY I Γ.1 (leftMaurerCartan I)) g) y.chain) *
        (v.value q Γ * phase (chainIntegral W.IY (gaugeForm D.form q.form g) y.chain)) := by
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one D.form
    (⟨g, hg, rfl⟩ : Extension I W.IY W.incl (g ∘ W.incl))
  have hκ' : (phase (chainIntegral W.IY (gaugeForm D.form q.form g) y.chain) • κ).1 ⟨g, hg, rfl⟩ =
      phase (chainIntegral W.IY (gaugeForm D.form q.form g) y.chain) := by
    show _ * κ.1 _ = _
    rw [hκ, mul_one]
  exact (((show invariantLine W D.form from v).2 q q' g hg h _
    (isCocycle_of_apply q.isSmoothForm_form hg y hκ')).2 Γ ⟨g, hg, rfl⟩ Γ' y hΓ).trans
      (congrArg (fun z => _ * (_ * z)) hκ')

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- Two invariant sections with one common value are equal. -/
theorem invariantLine_ext {v w : InvariantLine W D.form} {q₀ : Section W} (Γ₀ : q₀.Extension)
    (h : v.value q₀ Γ₀ = w.value q₀ Γ₀) : v = w := by
  obtain ⟨i⟩ := W.nonempty_index
  refine InvariantLine.ext fun q => ?_
  choose g hg using fun y => W.bundle.exists_smul_eq
    ((q₀.proj_toFun y).trans (q.proj_toFun y).symm)
  have hgs : ContMDiff W.IY I ∞ g :=
    W.isSmooth.contMDiff_of_smul_eq q₀.contMDiff_toFun q.contMDiff_toFun hg
  obtain ⟨Γ, hΓ⟩ := Section.exists_extension_mul hgs (fun y => (hg y).symm) Γ₀
  refine line_ext Γ ((value_mul v hgs (fun y => (hg y).symm) hΓ i.surface).trans (Eq.trans ?_
    (value_mul w hgs (fun y => (hg y).symm) hΓ i.surface).symm))
  rw [h]

/-- **The line of a bordered field is the line of invariant sections.** A generator and a potential
give an isometry whose values are the products of the generator and the phases. -/
theorem exists_invariantLine_equiv (hβ : D.IsPotential β) {u : D.Point W → Circle}
    (hu : ∀ a b x, D.IsTransition β a b x → u b = AddCircle.toCircle x * u a) :
    ∃ e : ℂ ≃ₗᵢ[ℂ] InvariantLine W D.form, ∀ (x : ℂ) (q : Section W) (Γ : q.Extension)
      (a : D.Point W), (e x).value q Γ =
        x * (u a * AddCircle.toCircle (sectionPhase β q Γ a) : Circle) := by
  choose κ hκ1 hκ using exists_line_generator_apply (W := W) hβ hu
  obtain ⟨a₀⟩ := D.nonempty_point W
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  let q₀ : Section W := ⟨f, hf, hfp, fun _ => 1, fun x => by rw [hfi, op_one, one_smul]⟩
  let Γ₀ : q₀.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
  let v : lp (fun q : Section W =>
      ↥(WessZuminoWitten.line D.form W.orientation W.incl q.quotient)) ∞ :=
    ⟨κ, memℓp_infty ⟨1, by rintro _ ⟨q, rfl⟩; exact hκ1 q⟩⟩
  have hv : v ∈ invariantLine W D.form := by
    refine fun q q' g hg h κ' hκ' => ⟨Section.quotient_mul h, fun Γ₁ Γ₂ Γ y hΓ => ?_⟩
    obtain ⟨i, rfl⟩ := exists_index_of_surface W y
    obtain ⟨Γ', hΓ'⟩ := Section.exists_extension_mul hg h Γ₁
    refine (isProduct_of_apply Γ₁ ⟨g, hg, rfl⟩ Γ' i.surface hΓ' ?_).2 Γ₁ Γ₂ Γ i.surface hΓ
    rw [hκ' ⟨g, hg, rfl⟩ i.surface 0 (by rw [map_zero, sub_self])]
    have h1 := sectionPhase_mul (β := β) hg h (Γ := Γ₁) (Γ' := Γ') hΓ' (a₀.1, i)
    refine (hκ q' Γ' (a₀.1, i)).trans (Eq.trans ?_
      (congrArg (fun z => _ * (z * _)) (hκ q Γ₁ (a₀.1, i)).symm))
    rw [eq_sub_of_add_eq h1, map_zero, phase, phase, phase, AddCircle.coe_neg, AddCircle.coe_zero,
      AddCircle.toCircle_zero, Circle.coe_one, mul_one, ← Circle.coe_mul, ← Circle.coe_mul,
      mul_assoc, ← AddCircle.toCircle_add, mul_left_comm, ← AddCircle.toCircle_add, neg_add_eq_sub]
  let v' : InvariantLine W D.form := (⟨v, hv⟩ : invariantLine W D.form)
  have hv1 : ‖v'‖ = 1 := by
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one hκ1) ?_
    have h1 : ‖v q₀‖ ≤ ‖v‖ := lp.norm_apply_le_norm (by simp) v q₀
    have h2 : ‖(κ q₀).1 Γ₀‖ ≤ ‖(κ q₀).1‖ := lp.norm_apply_le_norm (by simp) _ Γ₀
    rw [hκ q₀ Γ₀ a₀, Circle.norm_coe] at h2
    exact h2.trans h1
  let T : ℂ →ₗᵢ[ℂ] InvariantLine W D.form :=
    ⟨LinearMap.toSpanSingleton ℂ _ v', fun x => by
      rw [LinearMap.toSpanSingleton_apply, norm_smul, hv1, mul_one]⟩
  have hT : ∀ (x : ℂ) (q : Section W) (Γ : q.Extension) (a : D.Point W), (T x).value q Γ =
      x * (u a * AddCircle.toCircle (sectionPhase β q Γ a) : Circle) := fun x q Γ a =>
    congrArg (x * ·) (hκ q Γ a)
  refine ⟨LinearIsometryEquiv.ofSurjective T fun w => ?_, hT⟩
  have hne : ((u a₀ * AddCircle.toCircle (sectionPhase β q₀ Γ₀ a₀) : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  exact ⟨w.value q₀ Γ₀ / (u a₀ * AddCircle.toCircle (sectionPhase β q₀ Γ₀ a₀) : Circle),
    invariantLine_ext Γ₀ (by rw [hT _ _ _ a₀, div_mul_cancel₀ _ hne])⟩

end ChernSimons.UniversalData
