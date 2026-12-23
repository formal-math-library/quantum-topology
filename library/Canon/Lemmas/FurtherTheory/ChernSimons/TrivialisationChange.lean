/-
The lines of invariant sections under a change of the trivialisation of the boundary.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantIsometry
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace

/-!
# Change of trivialisation

The values of an invariant section have one modulus, its norm. For sections `r = r' · δ` of a bundle
over the boundary the multiplication of the Wess–Zumino–Witten lines gives an isometry
`K_δ ⊗ L_{η, r} → L_{η, r'}`, and these isometries compose.

## Main results

* `ChernSimons.UniversalData.norm_value`: the modulus of the values of an invariant section.
* `ChernSimons.UniversalData.exists_change`: the isometry.
* `ChernSimons.UniversalData.change_comp`: composites.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex LieGroup
open FurtherTheory FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {W : BorderedField I G}

/-- The norm of an invariant section is the modulus of any of its values. -/
theorem norm_value (v : InvariantLine W D.form) {q : Section W} (Γ : q.Extension) :
    ‖v.value q Γ‖ = ‖v‖ := by
  obtain ⟨β, hβ⟩ := D.exists_potential fun c hc => D.cochain_pushChain_proj_eq_chernSimonsForm hc
  obtain ⟨u, hu⟩ := D.exists_generator hβ W
  obtain ⟨e, he⟩ := exists_invariantLine_equiv hβ hu
  obtain ⟨x, rfl⟩ := e.surjective v
  obtain ⟨a⟩ := D.nonempty_point W
  rw [he x q Γ a, norm_mul, Circle.norm_coe, mul_one, e.norm_map]

variable (D) in
/-- There is an invariant section with value one at given maps. -/
theorem exists_value_eq_one {q : Section W} (Γ : q.Extension) :
    ∃ v : InvariantLine W D.form, v.value q Γ = 1 := by
  obtain ⟨β, hβ⟩ := D.exists_potential fun c hc => D.cochain_pushChain_proj_eq_chernSimonsForm hc
  obtain ⟨u, hu⟩ := D.exists_generator hβ W
  obtain ⟨e, he⟩ := exists_invariantLine_equiv hβ hu
  obtain ⟨a⟩ := D.nonempty_point W
  exact ⟨e (u a * AddCircle.toCircle (sectionPhase β q Γ a) : Circle)⁻¹, by
    rw [he _ q Γ a, inv_mul_cancel₀ (Circle.coe_ne_zero _)]⟩

variable {η : W.bundle.connections I W.IQ W.isSmooth} {r r' : BoundarySection W}
  {δ : W.circles.carrier → G}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The quotient of two sections over the boundary extends to the surface. -/
theorem exists_extension_quotient (h : ∀ x, r.1 x = op (δ x) • r'.1 x) :
    ∃ g : W.carrier → G, ContMDiff W.IY I ∞ g ∧ g ∘ W.incl = δ := by
  have η : W.bundle.connections I W.IQ W.isSmooth := ⟨W.connection, W.isConnection⟩
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W η r)
  obtain ⟨f', hf', hfp', hfi'⟩ := exists_section_eq_boundarySection (withData W η r')
  choose g hg using fun y => W.bundle.exists_smul_eq ((hfp' y).trans (hfp y).symm)
  refine ⟨g, W.isSmooth.contMDiff_of_smul_eq hf' hf hg, funext fun x =>
    W.bundle.eq_of_smul_eq_smul (p := r'.1 x) ?_⟩
  rw [← h x]
  exact (congrArg (op (g (W.incl x)) • ·) (hfi' x)).symm.trans ((hg _).trans (hfi x))

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The boundary quotient of a section extends to the surface. -/
theorem _root_.FurtherTheory.BorderedField.Section.nonempty_extension (q : Section W) :
    Nonempty q.Extension := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  choose g hg using fun y => W.bundle.exists_smul_eq ((hfp y).trans (q.proj_toFun y).symm)
  refine ⟨⟨g, W.isSmooth.contMDiff_of_smul_eq hf q.contMDiff_toFun hg, funext fun x =>
    W.bundle.eq_of_smul_eq_smul (p := W.boundarySection x) ?_⟩⟩
  rw [← q.toFun_incl, ← hg, hfi]
  rfl

variable (D) in
/-- **The isometry of a change of trivialisation.** -/
theorem exists_change (h : ∀ x, r.1 x = op (δ x) • r'.1 x) :
    ∃ m : ↥(WessZuminoWitten.line D.form W.orientation W.incl δ) →ₗ[ℂ]
        InvariantLine (withData W η r) D.form →ₗ[ℂ] InvariantLine (withData W η r') D.form,
      (∀ κ v, ‖m κ v‖ = ‖κ‖ * ‖v‖) ∧ ∀ κ v (q : Section (withData W η r))
        (q' : Section (withData W η r')), q.toFun = q'.toFun →
          IsProduct D.form κ (v.eval q) ((m κ v).eval q') := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W η r)
  obtain ⟨g, hgs, hgδ⟩ := exists_extension_quotient h
  let q₁ : Section (withData W η r) := ⟨f, hf, hfp, fun _ => 1, fun x => by
    rw [hfi, op_one, one_smul]⟩
  let Γ₁ : q₁.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
  let q₂ : Section (withData W η r') := ⟨f, hf, hfp, δ, fun x => by
    rw [hfi]; exact h x⟩
  let Γ₂ : q₂.Extension := ⟨g, hgs, hgδ⟩
  obtain ⟨w, hw⟩ := exists_value_eq_one D Γ₂
  have hw1 : ‖w‖ = 1 := by rw [← norm_value w Γ₂, hw, norm_one]
  let m : ↥(WessZuminoWitten.line D.form W.orientation W.incl δ) →ₗ[ℂ]
      InvariantLine (withData W η r) D.form →ₗ[ℂ] InvariantLine (withData W η r') D.form :=
    LinearMap.mk₂ ℂ (fun κ v => (κ.1 ⟨g, hgs, hgδ⟩ * v.value q₁ Γ₁) • w)
      (fun κ κ' v => (congrArg (· • w) (add_mul _ _ _)).trans (add_smul _ _ _))
      (fun c κ v => (congrArg (· • w) (mul_assoc _ _ _)).trans (mul_smul _ _ _))
      (fun κ v v' => (congrArg (· • w) (mul_add _ _ _)).trans (add_smul _ _ _))
      (fun c κ v => (congrArg (· • w) (mul_left_comm _ _ _)).trans (mul_smul _ _ _))
  refine ⟨m, fun κ v => ?_, fun κ v q q' hq => ?_⟩
  · show ‖(κ.1 _ * v.value q₁ Γ₁) • w‖ = _
    rw [norm_smul, norm_mul, hw1, mul_one, norm_line_apply, norm_value]
  · choose k hk using fun y => W.bundle.exists_smul_eq ((hfp y).trans (q.proj_toFun y).symm)
    have hks : ContMDiff W.IY I ∞ k := W.isSmooth.contMDiff_of_smul_eq hf q.contMDiff_toFun hk
    have hk' : ∀ y, q' y = op (k y) • q₂ y := fun y => (congrFun hq y).symm.trans (hk y).symm
    obtain ⟨Γ, hΓ⟩ := Section.exists_extension_mul (q := q₁) hks (fun y => (hk y).symm) Γ₁
    obtain ⟨Γ', hΓ'⟩ := Section.exists_extension_mul (q := q₂) hks hk' Γ₂
    obtain ⟨i⟩ := W.nonempty_index
    have hΓk : Γ.1 = k := hΓ.trans (one_mul k)
    refine isProduct_of_apply (W := W) ⟨g, hgs, hgδ⟩ Γ Γ' i.surface (hΓ'.trans (by rw [hΓk])) ?_
    have h1 := value_mul v hks (fun y => (hk y).symm) hΓ i.surface
    have h2 := value_mul (m κ v) hks hk' hΓ' i.surface
    have h3 : (m κ v).value q₂ Γ₂ = κ.1 ⟨g, hgs, hgδ⟩ * v.value q₁ Γ₁ := by
      refine Eq.trans (b := κ.1 ⟨g, hgs, hgδ⟩ * v.value q₁ Γ₁ * w.value q₂ Γ₂) rfl ?_
      rw [hw, mul_one]
    rw [gaugeForm_maurerCartan_const, chainIntegral_zero, neg_zero] at h1
    refine h2.trans ?_
    rw [h3, hΓk, mul_assoc]
    refine congrArg (fun z => _ * (_ * z)) (Eq.symm (h1.trans ?_))
    rw [phase, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one, one_mul]
    rfl

/-- **Changes of trivialisation compose.** -/
theorem change_comp {r'' : BoundarySection W} {δ' δ'' : W.circles.carrier → G}
    (h : ∀ x, r.1 x = op (δ x) • r'.1 x) (h' : ∀ x, r'.1 x = op (δ' x) • r''.1 x)
    (h'' : ∀ x, r.1 x = op (δ'' x) • r''.1 x)
    {κ : WessZuminoWitten.line D.form W.orientation W.incl δ}
    {κ' : WessZuminoWitten.line D.form W.orientation W.incl δ'}
    {κ'' : WessZuminoWitten.line D.form W.orientation W.incl δ''}
    (hκ : IsProduct D.form κ' κ κ'') {w₁ : InvariantLine (withData W η r) D.form}
    {w₂ : InvariantLine (withData W η r') D.form} {w₃ w : InvariantLine (withData W η r'') D.form}
    (h₂ : ∀ q q', q.toFun = q'.toFun → IsProduct D.form κ (w₁.eval q) (w₂.eval q'))
    (h₃ : ∀ q q', q.toFun = q'.toFun → IsProduct D.form κ' (w₂.eval q) (w₃.eval q'))
    (hw : ∀ q q', q.toFun = q'.toFun → IsProduct D.form κ'' (w₁.eval q) (w.eval q')) : w₃ = w := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W η r)
  obtain ⟨g, hg, hgδ⟩ := exists_extension_quotient h
  obtain ⟨g', hg', hgδ'⟩ := exists_extension_quotient h'
  obtain ⟨i⟩ := W.nonempty_index
  have hδ : (g' * g) ∘ W.incl = δ'' := funext fun x =>
    W.bundle.eq_of_smul_eq_smul (p := r''.1 x) (by
      rw [← h'' x, h x, h' x, smul_smul, ← op_mul, ← hgδ, ← hgδ']
      rfl)
  let q₁ : Section (withData W η r) := ⟨f, hf, hfp, fun _ => 1, fun x => by
    rw [hfi, op_one, one_smul]⟩
  let q₂ : Section (withData W η r') := ⟨f, hf, hfp, δ, fun x => by rw [hfi]; exact h x⟩
  let q₃ : Section (withData W η r'') := ⟨f, hf, hfp, δ'', fun x => by rw [hfi]; exact h'' x⟩
  let Γ₁ : q₁.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
  let Γ₂ : q₂.Extension := ⟨g, hg, hgδ⟩
  let Γ₃ : q₃.Extension := ⟨g' * g, hg'.mul hg, hδ⟩
  refine invariantLine_ext Γ₃ (((h₃ q₂ q₃ rfl).2 ⟨g', hg', hgδ'⟩ Γ₂ Γ₃ i.surface rfl).trans
    (Eq.trans ?_ ((hw q₁ q₃ rfl).2 ⟨g' * g, hg'.mul hg, hδ⟩ Γ₁ Γ₃ i.surface (mul_one _).symm).symm))
  rw [(h₂ q₁ q₂ rfl).2 ⟨g, hg, hgδ⟩ Γ₁ Γ₂ i.surface (mul_one _).symm,
    hκ.2 ⟨g', hg', hgδ'⟩ ⟨g, hg, hgδ⟩ ⟨g' * g, hg'.mul hg, hδ⟩ i.surface rfl]
  have h0 : ∀ a, phase (-chainIntegral W.IY (gaugeForm D.form a Γ₁.1) i.surface.chain) = 1 :=
    fun a => phase_gaugeForm_const D.form a 1 _
  rw [h0, h0, one_mul, one_mul]
  ring

end ChernSimons.UniversalData
