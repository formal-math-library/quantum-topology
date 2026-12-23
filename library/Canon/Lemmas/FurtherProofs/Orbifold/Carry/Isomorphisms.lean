/-
Isomorphisms of the forms over the cylinders over two slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Isomorphisms of the forms over cylinders

An isomorphism of the one-forms over the cylinders over two closed three-orbifolds, which is an
isomorphism of pairs over each slice, carries the linear operators over the cylinders along. If it
carries one operator with constant terms to such an operator, it carries all terms to terms.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism`: isomorphisms which carry the critical
  connections and the gauge transformations along.
* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.symm`: the inverse isomorphism.
* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.term`: the image of a term.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.line_jets`: the operators with these terms.
* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.comp_comp_mem_lines`: the operators whose terms
  have given limits.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot (ImaginaryForm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- Functions which correspond almost everywhere. -/
private theorem ae_eq_symm {α L L' C C' : Type*} [MeasurableSpace α] {μ : Measure α} {e : L ≃ L'}
    {φ : C ≃ C'} {s : L → α → C} {s' : L' → α → C'} (h : ∀ f, s' (e f) =ᵐ[μ] fun t => φ (s f t))
    (f : L') : s (e.symm f) =ᵐ[μ] fun t => φ.symm (s' f t) := by
  obtain ⟨f, rfl⟩ := e.surjective f
  filter_upwards [h f] with t ht
  rw [ht, e.symm_apply_apply, φ.symm_apply_apply]

/-- Maps which correspond. -/
private theorem apply_symm_eq {X X' Y Y' : Type*} {a : X ≃ X'} {b : Y ≃ Y'} {G : X → Y}
    {G' : X' → Y'} (h : ∀ x, G' (a x) = b (G x)) (x : X') : G (a.symm x) = b.symm (G' x) := by
  rw [Equiv.eq_symm_apply, ← h, a.apply_symm_apply]

private theorem tendsto_of_forall_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {b : ℝ → X} {b' : ℝ → Y} (h : ∀ t, b' t = f (b t))
    {l : Filter ℝ} {ε : ℝ} {x : X} (hb : Tendsto (fun t => b (ε * t)) l (𝓝 x)) :
    Tendsto (fun t => b' (ε * t)) l (𝓝 (f x)) :=
  ((hf.tendsto x).comp hb).congr fun _ => (h _).symm

section Abstract

variable {S S' : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S']
  [NormedSpace ℝ S']

/-- An isomorphism carries operators along.  The operator `r.1` corresponds to `r.2`. -/
private def carryTerm (e : S ≃L[ℝ] S') (r : (S →L[ℝ] S) × (S' →L[ℝ] S')) (β : S →L[ℝ] S) :
    S' →L[ℝ] S' :=
  e.arrowCongr e (β - r.1) + r.2

private theorem exists_lipschitzWith_carryTerm (e : S ≃L[ℝ] S')
    (r : (S →L[ℝ] S) × (S' →L[ℝ] S')) : ∃ C, LipschitzWith C (carryTerm e r) := by
  let A := (e.arrowCongr e).toContinuousLinearMap
  refine ⟨‖A‖₊, .of_dist_le_mul fun β γ => ?_⟩
  have h1 : carryTerm e r β - carryTerm e r γ = A (β - γ) := by
    rw [carryTerm, carryTerm, add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rfl
  rw [dist_eq_norm, dist_eq_norm, h1]
  exact A.le_opNorm _

private theorem sub_apply_of_eq_carryTerm {e : S ≃L[ℝ] S'} {r : (S →L[ℝ] S) × (S' →L[ℝ] S')}
    {β : S →L[ℝ] S} {β' : S' →L[ℝ] S'} (h : β' = carryTerm e r β) (x : S) :
    (β' - r.2) (e x) = e ((β - r.1) x) := by
  simp [h, carryTerm]

/-- Operators which depend on their terms additively correspond if the terms do. -/
private theorem apply_eq_of_terms {B B' A A' L L' : Type*} [AddCommGroup B] [AddCommGroup B']
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    {l : B → A →L[ℝ] L} {v : B → L →L[ℝ] L} {j : A →L[ℝ] L} {l' : B' → A' →L[ℝ] L'}
    {v' : B' → L' →L[ℝ] L'} {j' : A' →L[ℝ] L'} (hl : ∀ b c, l (b + c) = l b + v c ∘L j)
    (hl' : ∀ b c, l' (b + c) = l' b + v' c ∘L j') {a : A ≃L[ℝ] A'} {d : L ≃L[ℝ] L'}
    (hj : ∀ K, j' (a K) = d (j K)) {b₀ b : B} {b₀' b' : B'}
    (h₀ : ∀ K, l' b₀' (a K) = d (l b₀ K)) (hv : ∀ f, v' (b' - b₀') (d f) = d (v (b - b₀) f))
    (K : A) : l' b' (a K) = d (l b K) := by
  have h1 := hl b₀ (b - b₀)
  have h2 := hl' b₀' (b' - b₀')
  rw [add_sub_cancel] at h1 h2
  simp [h1, h2, h₀, hj, hv]

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

namespace SliceDatum

/-- An isomorphism of the forms over the cylinders over two slices.  It carries the linearised
equations at critical connections and the gauge transformations along. -/
structure Isomorphism (N N' : SliceDatum I) where
  /-- The isomorphism of one-forms of class `L²_1`. -/
  jets : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N'.bundle.cylinder.imaginaryForms.jets
  /-- The isomorphism of square integrable forms. -/
  values : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N'.frame.cylinder.volume
  /-- The isomorphism of pairs over the slices. -/
  pairs : Completion (SmoothSection N.bundle.imaginaryPairs) ≃ₗᵢ[ℝ]
    Completion (SmoothSection N'.bundle.imaginaryPairs)
  /-- The critical connections which correspond. -/
  critical : {B // N.term.IsCritical B} ≃ {B // N'.term.IsCritical B}
  /-- The gauge transformations which correspond. -/
  gauge : N.bundle.gaugeGroup ≃ N'.bundle.gaugeGroup
  jetValue_jets (K : N.bundle.cylinder.imaginaryForms.jets) :
    N'.bundle.cylinder.imaginaryForms.jetValue (jets K) =
      values (N.bundle.cylinder.imaginaryForms.jetValue K)
  sliceEquiv_values (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N'.bundle.imaginaryPairs.sliceEquiv (toPairs N'.frame (values f)) =ᵐ[volume]
      fun t => pairs (N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f) t)
  isCarried_cuts (ε : ℝ) (hε : ε * ε = 1) (a : ℝ) (r : Ioi (0 : ℝ)) : (N.cuts ε hε a r).IsCarried
    (N'.cuts ε hε a r) jets values (jets.prodCongr jets) (values.prodCongr values)
  /-- The terms of two operators which correspond. -/
  reference : N.ZeroTerm × N'.ZeroTerm
  line_reference (K : N.bundle.cylinder.imaginaryForms.jets) :
    N'.line (.const ℝ reference.2) (jets K) = values (N.line (.const ℝ reference.1) K)
  line_critical (B : {B // N.term.IsCritical B}) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N'.line (.const ℝ (N'.term.limitTerm (critical B).2.1)) (jets K) =
      values (N.line (.const ℝ (N.term.limitTerm B.2.1)) K)
  critical_smul (g : N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    critical (g • B) = gauge g • critical B
  conjugateJets_jets (g : N.bundle.gaugeGroup) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N'.conjugateJets (gauge g) (jets K) = jets (N.conjugateJets g K)
  conjugateLp_values (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N'.conjugateLp (gauge g) (values f) = values (N.conjugateLp g f)

namespace Isomorphism

variable {N N' : SliceDatum I} (Φ : N.Isomorphism N')

private theorem line_symm (B : {B // N'.term.IsCritical B})
    (K : N'.bundle.cylinder.imaginaryForms.jets) :
    N.line (.const ℝ (N.term.limitTerm (Φ.critical.symm B).2.1)) (Φ.jets.symm K) =
      Φ.values.symm (N'.line (.const ℝ (N'.term.limitTerm B.2.1)) K) := by
  obtain ⟨B, rfl⟩ := Φ.critical.surjective B
  rw [Φ.critical.symm_apply_apply]
  exact apply_symm_eq (a := Φ.jets.toEquiv) (b := Φ.values.toEquiv) (Φ.line_critical B) K

private theorem conjugateJets_symm (g : N'.bundle.gaugeGroup)
    (K : N'.bundle.cylinder.imaginaryForms.jets) :
    N.conjugateJets (Φ.gauge.symm g) (Φ.jets.symm K) = Φ.jets.symm (N'.conjugateJets g K) := by
  obtain ⟨g, rfl⟩ := Φ.gauge.surjective g
  rw [Φ.gauge.symm_apply_apply]
  exact apply_symm_eq (a := Φ.jets.toEquiv) (b := Φ.jets.toEquiv) (Φ.conjugateJets_jets g) K

private theorem conjugateLp_symm (g : N'.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N'.frame.cylinder.volume) :
    N.conjugateLp (Φ.gauge.symm g) (Φ.values.symm f) = Φ.values.symm (N'.conjugateLp g f) := by
  obtain ⟨g, rfl⟩ := Φ.gauge.surjective g
  rw [Φ.gauge.symm_apply_apply]
  exact apply_symm_eq (a := Φ.values.toEquiv) (b := Φ.values.toEquiv) (Φ.conjugateLp_values g) f

private theorem sliceEquiv_symm (f : Lp (ImaginaryForm 4) 2 N'.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame (Φ.values.symm f)) =ᵐ[volume]
      fun t => Φ.pairs.symm (N'.bundle.imaginaryPairs.sliceEquiv (toPairs N'.frame f) t) :=
  ae_eq_symm (e := Φ.values.toEquiv) (φ := Φ.pairs.toEquiv)
    (s := fun f => N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f))
    (s' := fun f => N'.bundle.imaginaryPairs.sliceEquiv (toPairs N'.frame f))
    Φ.sliceEquiv_values f

/-- The inverse isomorphism. -/
def symm : N'.Isomorphism N where
  jets := Φ.jets.symm
  values := Φ.values.symm
  pairs := Φ.pairs.symm
  critical := Φ.critical.symm
  gauge := Φ.gauge.symm
  jetValue_jets := apply_symm_eq (a := Φ.jets.toEquiv) (b := Φ.values.toEquiv) Φ.jetValue_jets
  sliceEquiv_values := Φ.sliceEquiv_symm
  isCarried_cuts ε hε a r := (Φ.isCarried_cuts ε hε a r).symm
  reference := Φ.reference.swap
  line_reference := apply_symm_eq (a := Φ.jets.toEquiv) (b := Φ.values.toEquiv) Φ.line_reference
  line_critical := Φ.line_symm
  critical_smul g B := by
    obtain ⟨B, rfl⟩ := Φ.critical.surjective B
    obtain ⟨g, rfl⟩ := Φ.gauge.surjective g
    rw [← Φ.critical_smul, Φ.critical.symm_apply_apply, Φ.critical.symm_apply_apply,
      Φ.gauge.symm_apply_apply]
  conjugateJets_jets := Φ.conjugateJets_symm
  conjugateLp_values := Φ.conjugateLp_symm

/-- Functions with values in the pairs which correspond. -/
private theorem ae_eq_of_terms {α C C' : Type*} [MeasurableSpace α] {μ : Measure α} {φ : C → C'}
    {s r : α → C} {s' r' q' : α → C'} {b : α → C → C} {b' : α → C' → C'}
    (hb : ∀ t x, b' t (φ x) = φ (b t x)) (hs : s' =ᵐ[μ] fun t => φ (s t))
    (hr : r =ᵐ[μ] fun t => b t (s t)) (hr' : r' =ᵐ[μ] fun t => b' t (s' t))
    (hq : q' =ᵐ[μ] fun t => φ (r t)) : r' =ᵐ[μ] q' := by
  filter_upwards [hs, hr, hr', hq] with t h1 h2 h3 h4
  rw [h3, h1, hb, h4, h2]

private theorem ae_eq_of_eq {α L C : Type*} [MeasurableSpace α] {μ : Measure α} {s : L → α → C}
    {r : α → C} {g g' : L} (h : g = g') (hr : s g' =ᵐ[μ] r) : s g =ᵐ[μ] r := h ▸ hr

private theorem coeFn_valueTerm (β : ℝ →ᵇ N.ZeroTerm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame (N.valueTerm β f)) =ᵐ[volume]
      fun t => β t (N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f) t) := by
  have h1 : toPairs N.frame (N.valueTerm β f) =
    N.bundle.imaginaryPairs.sliceTerm β (toPairs N.frame f) := (toPairs N.frame).apply_symm_apply _
  exact ae_eq_of_eq (s := fun g => N.bundle.imaginaryPairs.sliceEquiv g) h1
    (N.bundle.imaginaryPairs.coeFn_sliceEquiv_sliceTerm β _)

private theorem valueTerm_values {β : ℝ →ᵇ N.ZeroTerm} {β' : ℝ →ᵇ N'.ZeroTerm}
    (hβ : ∀ t x, β' t (Φ.pairs x) = Φ.pairs (β t x)) (f) :
    N'.valueTerm β' (Φ.values f) = Φ.values (N.valueTerm β f) :=
  (toPairs N'.frame).injective (N'.bundle.imaginaryPairs.sliceEquiv.injective (Lp.ext
    (ae_eq_of_terms hβ (Φ.sliceEquiv_values f) (coeFn_valueTerm β f) (coeFn_valueTerm β' _)
      (Φ.sliceEquiv_values _))))

/-- The terms which correspond. -/
def term : N.ZeroTerm → N'.ZeroTerm :=
  carryTerm Φ.pairs.toContinuousLinearEquiv Φ.reference

/-- **The operators over the cylinder correspond** if their terms do. -/
theorem line_jets {β : ℝ →ᵇ N.ZeroTerm} {β' : ℝ →ᵇ N'.ZeroTerm} (h : ∀ t, β' t = Φ.term (β t))
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N'.line β' (Φ.jets K) = Φ.values (N.line β K) := by
  have h1 (f) : N'.valueTerm (β' - .const ℝ Φ.reference.2) (Φ.values f) =
      Φ.values (N.valueTerm (β - .const ℝ Φ.reference.1) f) := by
    exact Φ.valueTerm_values (fun t x => sub_apply_of_eq_carryTerm (h t) x) f
  exact apply_eq_of_terms (l := N.line) (l' := N'.line) line_add line_add Φ.jetValue_jets
    Φ.line_reference h1 K

private theorem exists_lipschitzWith_term : ∃ C, LipschitzWith C Φ.term :=
  exists_lipschitzWith_carryTerm _ _

/-- **The operators over the cylinder with given limits** correspond if the limits do. -/
theorem comp_comp_mem_lines {ε : ℝ} {β₀ β₁ : N.ZeroTerm}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β₀ β₁) :
    Φ.values.toContinuousLinearMap ∘L K ∘L Φ.jets.symm.toContinuousLinearMap ∈
      N'.lines ε (Φ.term β₀) (Φ.term β₁) := by
  obtain ⟨C, hC⟩ := Φ.exists_lipschitzWith_term
  obtain ⟨b, h1, h2, rfl⟩ := hK
  have h3 (t : ℝ) : b.comp Φ.term hC t = Φ.term (b t) := rfl
  refine ⟨_, tendsto_of_forall_eq hC.continuous h3 h1, tendsto_of_forall_eq hC.continuous h3 h2,
    ContinuousLinearMap.ext fun K => ?_⟩
  exact (Φ.line_jets h3 _).symm.trans (congrArg _ (Φ.jets.apply_symm_apply K))

/-- The term is determined by the operators. -/
theorem term_eq {β : N.ZeroTerm} {β' : N'.ZeroTerm}
    (h : ∀ K, N'.line (.const ℝ β') (Φ.jets K) = Φ.values (N.line (.const ℝ β) K)) :
    Φ.term β = β' :=
  injective_line_const (ContinuousLinearMap.ext fun K => by
    obtain ⟨K, rfl⟩ := Φ.jets.surjective K
    exact (Φ.line_jets (β := .const ℝ β) (β' := .const ℝ (Φ.term β)) (fun _ => rfl) K).trans
      (h K).symm)

end Isomorphism

end SliceDatum

end FurtherProofs.Orbifold
