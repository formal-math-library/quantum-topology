/-
Isomorphisms of forms carry signs of the operators over the cylinders along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedNormal
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Isomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelSystems

/-!
# Signs which are carried along

An isomorphism of the forms over the cylinders over two closed three-orbifolds carries the signs in
normal form along, when it commutes with the complex structures of two unit one-forms.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.Carries`: the complex structures correspond.
* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.Carries.label`: the limits which correspond.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.Carries.areNormalSigns`: **signs in normal
  form** are carried along.
-/

open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsMultiple IsNormalLine carried
  complexSigns corner_carried hull isInvertible_carried)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum.Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N N' : SliceDatum I} (Φ : N.Isomorphism N') {v : N.UnitForm} {v' : N'.UnitForm}

/-- The complex structures correspond. -/
def Carries (v : N.UnitForm) (v' : N'.UnitForm) : Prop :=
  ∀ f, Φ.values (v.lpStructure f) = v'.lpStructure (Φ.values f)

variable {Φ} (h : Φ.Carries v v')
include h

theorem Carries.jets (K : N.bundle.cylinder.imaginaryForms.jets) :
    Φ.jets (v.jetStructure K) = v'.jetStructure (Φ.jets K) :=
  N'.bundle.cylinder.imaginaryForms.injective_jetValue <| (Φ.jetValue_jets _).trans <|
    (congrArg Φ.values (v.jetValue_jetStructure K)).trans <| (h _).trans <|
      (congrArg v'.lpStructure (Φ.jetValue_jets K).symm).trans (v'.jetValue_jetStructure _).symm

/-- The terms of complex linear operators correspond. -/
private theorem isComplex_term {β : N.ZeroTerm} (hβ : (N.line (.const ℝ β)).IsInvertible ∧
      N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)) :
    (N'.line (.const ℝ (Φ.term β))).IsInvertible ∧
      N'.line (.const ℝ (Φ.term β)) ∘L v'.jetStructure =
        v'.lpStructure ∘L N'.line (.const ℝ (Φ.term β)) := by
  have h0 (K) : N'.line (.const ℝ (Φ.term β)) (Φ.jets K) = Φ.values (N.line (.const ℝ β) K) :=
    Φ.line_jets (fun _ => rfl) K
  have h1 : N'.line (.const ℝ (Φ.term β)) = Φ.values.toContinuousLinearMap ∘L
      N.line (.const ℝ β) ∘L Φ.jets.symm.toContinuousLinearMap := ContinuousLinearMap.ext fun K =>
    (congrArg _ (Φ.jets.apply_symm_apply K).symm).trans (h0 _)
  refine ⟨h1 ▸ .comp ⟨_, rfl⟩ (hβ.1.comp ⟨_, rfl⟩), ContinuousLinearMap.ext fun K => ?_⟩
  obtain ⟨K, rfl⟩ := Φ.jets.surjective K
  exact (congrArg (N'.line (.const ℝ (Φ.term β))) (h.jets K).symm).trans <|
    (h0 _).trans <| (congrArg Φ.values (DFunLike.congr_fun hβ.2 K)).trans <|
      (h _).trans (congrArg v'.lpStructure (h0 K).symm)

/-- **The limits which correspond.** -/
def Carries.label : Label v → Label v' :=
  Sum.map Φ.critical fun C => ⟨Φ.term C.1, isComplex_term h C.2⟩

theorem Carries.term_label (s : Label v) : (h.label s).term = Φ.term s.term := by
  rcases s with B | C
  · exact (Φ.term_eq (Φ.line_critical B)).symm
  · rfl

omit h in
private theorem term_conjugateTerm (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) :
    Φ.term (conjugateTerm g β) = conjugateTerm (Φ.gauge g) (Φ.term β) :=
  Φ.term_eq fun K => by
    obtain ⟨K, rfl⟩ := (N.conjugateJets g).surjective K
    have h1 : N.line (.const ℝ (conjugateTerm g β)) (N.conjugateJets g K) =
        N.conjugateLp g (N.line (.const ℝ β) K) :=
      line_conjugateJets g (fun _ => carriesTerm_conjugateTerm g β) K
    have h2 : N'.line (.const ℝ (conjugateTerm (Φ.gauge g) (Φ.term β)))
        (N'.conjugateJets (Φ.gauge g) (Φ.jets K)) =
          N'.conjugateLp (Φ.gauge g) (N'.line (.const ℝ (Φ.term β)) (Φ.jets K)) :=
      line_conjugateJets (Φ.gauge g) (fun _ => carriesTerm_conjugateTerm _ _) _
    have h3 : N'.line (.const ℝ (Φ.term β)) (Φ.jets K) = Φ.values (N.line (.const ℝ β) K) :=
      Φ.line_jets (fun _ => rfl) K
    rw [← Φ.conjugateJets_jets, h1, ← Φ.conjugateLp_values, ← h3]
    exact h2

/-- Gauge transformations of limits which correspond. -/
theorem Carries.label_smul (g : N.bundle.gaugeGroup) (s : Label v) :
    h.label (g • s) = Φ.gauge g • h.label s := by
  rcases s with B | C
  · exact congrArg Sum.inl (Φ.critical_smul g B)
  · exact congrArg Sum.inr (Subtype.ext (term_conjugateTerm g C.1))

/-- **The operators over the cylinder** with limits which correspond. -/
theorem Carries.comp_comp_mem_lines {ε : ℝ} {s t : Label v}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε s.term t.term) :
    Φ.values.toContinuousLinearMap ∘L K ∘L Φ.jets.symm.toContinuousLinearMap ∈
      N'.lines ε (h.label s).term (h.label t).term := by
  rw [h.term_label, h.term_label]
  exact Φ.comp_comp_mem_lines hK

/-- The signs of complex linear operators correspond. -/
private theorem isMultiple_complexSigns (C C' : ComplexTerm v) :
    IsMultiple 1 (N.lines (-1) C.1 C'.1) (complexSigns v.jetStructure v.lpStructure)
      ((complexSigns v'.jetStructure v'.lpStructure).carried Φ.jets.symm Φ.values.symm) :=
  InstantonKnot.isMultiple_complexSigns v.jetStructure_comp_self
    (ContinuousLinearMap.ext v.valueTerm_valueTerm) h.jets h
      fun _ hT => isAlmostComplex_of_mem_lines (by norm_num) hT

variable {σ : Label v' → Label v' → BorderFunction N'.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N'.frame.cylinder.volume)} (hN' : N'.term.IsRegular)
include hN'

/-- **Signs in normal form** are carried back. -/
theorem Carries.isNormalLine (h0 : (-1 : ℝ) * -1 = 1) (hσ : IsNormalLine atTop
      (fun a : Ioi (0 : ℝ) => N'.cuts (-1) h0 a)
      (fun s t : Label v' => N'.lines (-1) s.term t.term) N'.conjugateJets N'.conjugateLp
      (range .inr) (fun _ _ => complexSigns v'.jetStructure v'.lpStructure) σ) :
    IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h0 a)
      (fun s t : Label v => N.lines (-1) s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure)
      fun s t => (σ (h.label s) (h.label t)).carried Φ.jets.symm Φ.values.symm := by
  refine hσ.carried (fun s t => (isGlueing_lines h0 (Label.isInvertible_line hN') 0 s s t).second)
    (fun i j => Φ.isCarried_cuts (-1) h0 i j) (fun s t _ => h.comp_comp_mem_lines) h.label_smul
      Φ.conjugateJets_jets Φ.conjugateLp_values ?_ ?_
  · rintro _ ⟨C, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨C, rfl⟩ _ ⟨C', rfl⟩
    exact isMultiple_complexSigns h C C'

omit hN' in
private theorem mem_hull {ε : ℝ} {s t : Label v} {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ hull (N.lines ε s.term t.term)) :
    Φ.values.toContinuousLinearMap ∘L K ∘L Φ.jets.symm.toContinuousLinearMap ∈
      hull (N'.lines ε (h.label s).term (h.label t).term) := by
  obtain ⟨K₀, hK₀, h1⟩ := hK
  refine ⟨_, h.comp_comp_mem_lines hK₀, ?_⟩
  have h2 := PropertyP.comp_mem_approximable Φ.values.toContinuousLinearMap
    (PropertyP.mem_approximable_comp h1 Φ.jets.symm.toContinuousLinearMap)
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at h2

/-- **Degrees and signs** in normal form are carried back. -/
theorem Carries.areNormalSigns {d : Label v' → ZMod 2} (hσ : AreNormalSigns d σ) :
    AreNormalSigns (fun s : Label v => d (h.label s))
      fun s t => (σ (h.label s) (h.label t)).carried Φ.jets.symm Φ.values.symm where
  isNormalLine h0 := h.isNormalLine hN' h0 (hσ.isNormalLine h0)
  orients s t := by
    have h1 := (hσ.orients (h.label s) (h.label t)).carried (a := Φ.jets.symm)
      (b := Φ.values.symm) (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN') 0
        (h.label s) (h.label s) (h.label t)).second.hull
    exact ⟨fun hS hS' => h1.mul_eq_sign (mem_hull h hS) (mem_hull h hS')⟩
  hasParity s t p q S hS i := hσ.hasParity (h.label s) (h.label t) (S := carried Φ.jets Φ.values S)
    (by rw [corner_carried]; exact h.comp_comp_mem_lines hS) (isInvertible_carried i)
  degree_eq C C' := hσ.degree_eq _ _

end FurtherProofs.Orbifold.SliceDatum.Isomorphism
