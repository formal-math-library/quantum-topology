/-
The values of invariant sections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantIsometry

/-!
# The values of invariant sections

For a compact simply connected group and an invariant form whose three-form has integral periods the
value of an invariant section at one section `q` of the bundle and one extension of `r⁻¹∂q` is an
isometry of the line of invariant sections with the complex numbers.

## Main results

* `FurtherTheory.BorderedField.InvariantLine.value_eq`: the values at sections `q` and `q · g`.
* `FurtherTheory.BorderedField.InvariantLine.eq_of_value_eq`: invariant sections with one common
  value are equal.
* `FurtherTheory.BorderedField.InvariantLine.exists_value_equiv`: the isometry.
-/

open Bundle MulOpposite Manifold LieGroup ChernSimons
open FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.BorderedField.InvariantLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : InvariantQuadraticForm I G} [Fact (HasIntegralPeriods I (form P))] {W : BorderedField I G}

omit [FiniteDimensional ℝ E] in
/-- The phase of a sum. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul, phase, phase]

/-- The values of an invariant section at sections `q` and `q · g`. -/
theorem value_eq (v : InvariantLine W P) {q q' : Section W} {g : W.carrier → G}
    (hg : ContMDiff W.IY I ∞ g) (h : ∀ y, q' y = op (g y) • q y) {Γ : q.Extension}
    {Γ' : q'.Extension} (hΓ : Γ'.1 = Γ.1 * g) (y : SmoothFundamentalCycle W.orientation 2) :
    v.value q' Γ' = phase (chainIntegral W.IY (gaugeForm P q.form g) y.chain - chainIntegral W.IY
      (gaugeForm P (pullback W.IY I Γ.1 (leftMaurerCartan I)) g) y.chain) * v.value q Γ := by
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one P
    (⟨g, hg, rfl⟩ : Extension I W.IY W.incl (g ∘ W.incl))
  have hκ' : (phase (chainIntegral W.IY (gaugeForm P q.form g) y.chain) • κ).1 ⟨g, hg, rfl⟩ =
      phase (chainIntegral W.IY (gaugeForm P q.form g) y.chain) := by
    show _ * κ.1 _ = _
    rw [hκ, mul_one]
  have h1 : ∀ (s t : ℝ) (z : ℂ), phase (-s) * (z * phase t) = phase (t - s) * z := fun s t z => by
    rw [sub_eq_neg_add, phase_add, mul_comm z, mul_assoc]
  exact (((show invariantLine W P from v).2 q q' g hg h _
    (isCocycle_of_apply q.isSmoothForm_form hg y hκ')).2 Γ ⟨g, hg, rfl⟩ Γ' y hΓ).trans
      ((congrArg (fun z => _ * (_ * z)) hκ').trans (h1 _ _ _))

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- Invariant sections with one common value are equal. -/
theorem eq_of_value_eq {v w : InvariantLine W P} {q₀ : Section W} (Γ₀ : q₀.Extension)
    (h : v.value q₀ Γ₀ = w.value q₀ Γ₀) : v = w := by
  obtain ⟨i⟩ := W.nonempty_index
  refine InvariantLine.ext fun q => ?_
  choose g hg using fun y => W.bundle.exists_smul_eq
    ((q₀.proj_toFun y).trans (q.proj_toFun y).symm)
  have hgs : ContMDiff W.IY I ∞ g :=
    W.isSmooth.contMDiff_of_smul_eq q₀.contMDiff_toFun q.contMDiff_toFun hg
  obtain ⟨Γ, hΓ⟩ := Section.exists_extension_mul hgs (fun y => (hg y).symm) Γ₀
  exact line_ext Γ ((value_eq v hgs (fun y => (hg y).symm) hΓ i.surface).trans
    ((congrArg (_ * ·) h).trans (value_eq w hgs (fun y => (hg y).symm) hΓ i.surface).symm))

variable (P) in
/-- There is an invariant section of norm one with value one at a given section and extension. -/
theorem exists_value_eq_one {q₀ : Section W} (Γ₀ : q₀.Extension) :
    ∃ v : InvariantLine W P, ‖v‖ = 1 ∧ v.value q₀ Γ₀ = 1 := by
  obtain ⟨i⟩ := W.nonempty_index
  choose g hg using fun (q : Section W) y => W.bundle.exists_smul_eq
    ((q₀.proj_toFun y).trans (q.proj_toFun y).symm)
  have hgs : ∀ q, ContMDiff W.IY I ∞ (g q) := fun q =>
    W.isSmooth.contMDiff_of_smul_eq q₀.contMDiff_toFun q.contMDiff_toFun (hg q)
  choose Γ hΓ using fun q => Section.exists_extension_mul (hgs q) (fun y => (hg q y).symm) Γ₀
  choose κ hκ using fun q => exists_line_apply_eq_one P (Γ q)
  let s (q : Section W) : ℝ := chainIntegral W.IY (gaugeForm P q₀.form (g q)) i.surface.chain -
    chainIntegral W.IY (gaugeForm P (pullback W.IY I Γ₀.1 (leftMaurerCartan I)) (g q))
      i.surface.chain
  have hs : ∀ q, (phase (s q) • κ q).1 (Γ q) = phase (s q) := fun q => by
    show _ * (κ q).1 (Γ q) = _
    rw [hκ, mul_one]
  have hn : ∀ q, ‖phase (s q) • κ q‖ = 1 := fun q => by
    rw [← norm_line_apply _ (Γ q), hs]
    exact Circle.norm_coe _
  let v : lp (fun q : Section W => ↥(WessZuminoWitten.line P W.orientation W.incl q.quotient)) ∞ :=
    ⟨fun q => phase (s q) • κ q, memℓp_infty ⟨1, by rintro _ ⟨q, rfl⟩; exact (hn q).le⟩⟩
  have hv : v ∈ invariantLine W P := by
    intro q q' h hh hq κ' hκ'
    have hgq : g q' = g q * h := funext fun y => W.bundle.eq_of_smul_eq_smul (p := q₀ y) (by
      rw [hg q', hq, ← hg q, smul_smul, ← op_mul]
      rfl)
    have h1 : (Γ q').1 = (Γ q).1 * h := by rw [hΓ, hΓ, hgq, mul_assoc]
    refine isProduct_of_apply (Γ q) ⟨h, hh, rfl⟩ (Γ q') i.surface h1 ?_
    have h2 : κ'.1 ⟨h, hh, rfl⟩ =
        phase (chainIntegral W.IY (gaugeForm P q.form h) i.surface.chain) := by
      rw [hκ' ⟨h, hh, rfl⟩ i.surface 0 (by rw [map_zero, sub_self]), map_zero, ← phase_add,
        add_zero]
    have hm := fun q => (hgs q).mdifferentiable (n := ∞) (by simp)
    have hθ : IsSmoothForm I (leftMaurerCartan I (G := G)) := isSmoothForm_maurerCartan
    have h3 : gaugeForm P q₀.form (g q * h) + _ =
        gaugeForm P q₀.form (g q) + gaugeForm P q.form h :=
      gaugeForm_connection_mul P W.isConnection (q₀.contMDiff_toFun.mdifferentiable (by simp))
        (hm q) (hh.mdifferentiable (by simp)) fun y => (hg q y).symm
    have h4 := gaugeForm_maurerCartan_mul P (Γ₀.2.1.mdifferentiable (by simp)) (hm q)
      (hh.mdifferentiable (by simp))
    have h5 := congrArg (fun μ => chainIntegral W.IY μ i.surface.chain) h3
    have h6 := congrArg (fun μ => chainIntegral W.IY μ i.surface.chain) h4
    rw [chainIntegral_add (isSmoothForm_gaugeForm P q₀.isSmoothForm_form ((hgs q).mul hh))
      (isSmoothForm_gaugeForm P (hθ.pullback (hgs q)) hh),
      chainIntegral_add (isSmoothForm_gaugeForm P q₀.isSmoothForm_form (hgs q))
      (isSmoothForm_gaugeForm P q.isSmoothForm_form hh)] at h5
    rw [chainIntegral_add (isSmoothForm_gaugeForm P (hθ.pullback Γ₀.2.1) ((hgs q).mul hh))
      (isSmoothForm_gaugeForm P (hθ.pullback (hgs q)) hh),
      chainIntegral_add (isSmoothForm_gaugeForm P (hθ.pullback Γ₀.2.1) (hgs q))
      (isSmoothForm_gaugeForm P (hθ.pullback (Γ₀.2.1.mul (hgs q))) hh)] at h6
    refine (hs q').trans (Eq.trans ?_ (congrArg₂ (fun a b => _ * (a * b)) (hs q) h2).symm)
    rw [← phase_add, ← phase_add, hΓ]
    refine congrArg phase ?_
    simp only [s, hgq]
    linear_combination h5 - h6
  have h1 : g q₀ = fun _ => 1 := funext fun y => W.bundle.eq_of_smul_eq_smul (p := q₀ y) (by
    rw [hg q₀, op_one, one_smul])
  have h2 : Γ q₀ = Γ₀ := Subtype.ext ((hΓ q₀).trans (by rw [h1]; exact mul_one Γ₀.1))
  refine ⟨(⟨v, hv⟩ : invariantLine W P), le_antisymm (lp.norm_le_of_forall_le zero_le_one fun q =>
    (hn q).le) ((hn q₀).symm.le.trans (lp.norm_apply_le_norm (by simp) v q₀)), ?_⟩
  refine (congrArg (phase (s q₀) • κ q₀).1 h2.symm).trans ((hs q₀).trans ?_)
  simp only [s, h1, gaugeForm_const, chainIntegral_zero, sub_zero]
  rw [phase, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one]

/-- **The value at a section and an extension** is an isometry of the line of invariant sections
with the complex numbers. -/
theorem exists_value_equiv {q : Section W} (Γ : q.Extension) :
    ∃ e : InvariantLine W P ≃ₗᵢ[ℂ] ℂ, ∀ v, e v = v.value q Γ := by
  obtain ⟨v₁, hv, hv1⟩ := exists_value_eq_one P Γ
  let T : ℂ →ₗᵢ[ℂ] InvariantLine W P := ⟨LinearMap.toSpanSingleton ℂ _ v₁, fun x => by
    rw [LinearMap.toSpanSingleton_apply, norm_smul, hv, mul_one]⟩
  have hT : ∀ x, (T x).value q Γ = x := fun x => (congrArg (x * ·) hv1).trans (mul_one x)
  let e := LinearIsometryEquiv.ofSurjective T fun v =>
    ⟨v.value q Γ, eq_of_value_eq Γ (hT _)⟩
  exact ⟨e.symm, fun v => (hT (e.symm v)).symm.trans
    (congrArg (InvariantLine.value · q Γ) (e.apply_symm_apply v))⟩

end FurtherTheory.BorderedField.InvariantLine
