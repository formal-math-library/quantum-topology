/-
Signs which belong to a two-form over a bordism with a small weight.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeOperators

/-!
# Signs of a two-form with a small weight

The signs of the operators over a four-orbifold with one incoming and one outgoing end which belong
to a self-dual two-form are continued to the operators with a small weight.  There they are the
signs relative to the framings of the limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.exists_areSmallSigns`
-/

open scoped Manifold
open Filter Function MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type*} [Fintype κ] {l : Filter ι} {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D : E →L[ℝ] F}

/-- The signs `ρ` continue the signs `σ` to the weights from zero to `δ`. -/
private def AreContinued (δ : ℝ) (𝒟 : ℝ → Set (E →L[ℝ] F)) (σ : BorderFunction E F)
    (ρ : ℝ → BorderFunction E F) : Prop :=
  (∃ D, OrientsMoving D (fun z : Icc 0 δ => 𝒟 z) fun z => ρ z) ∧ IsMultiple 1 (𝒟 0) σ (ρ 0)

/-- Signs which multiply without a weight multiply with a weight. -/
private theorem AreContinued.multiplies {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E]
    [CompleteSpace F] [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
    [l.NeBot] {δ : ℝ} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : ℝ → Set (E →L[ℝ] F)}
    {𝒟₁ : ℝ → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : ℝ → Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
    {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {ρ : ℝ → BorderFunction E F}
    {ρ₁ : ℝ → BorderFunction E₁ F₁} {ρ₂ : ℝ → BorderFunction E₂ F₂} (h : AreContinued δ 𝒟 σ ρ)
    (h₁ : AreContinued δ 𝒟₁ σ₁ ρ₁) (h₂ : AreContinued δ 𝒟₂ σ₂ ρ₂)
    (hP : ∀ z ∈ Icc 0 δ, IsGlueing l P (𝒟 z) (𝒟₁ z) (𝒟₂ z))
    (hσ : Multiplies l P 1 (𝒟 0) σ (𝒟₁ 0) σ₁ (𝒟₂ 0) σ₂) {z : ℝ} (hz : z ∈ Icc 0 δ) :
    Multiplies l P 1 (𝒟 z) (ρ z) (𝒟₁ z) (ρ₁ z) (𝒟₂ z) (ρ₂ z) := by
  have h0 : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 (hz.1.trans hz.2)
  have : PreconnectedSpace (Icc 0 δ) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨⟨D, hD⟩, e⟩ := h
  obtain ⟨⟨D₁, hD₁⟩, e₁⟩ := h₁
  obtain ⟨⟨D₂, hD₂⟩, e₂⟩ := h₂
  have h3 := (hP 0 h0).multiplies_of_isMultiple hσ e e₁ e₂ (one_mul 1) (one_mul 1)
  rw [one_mul, one_mul, one_mul] at h3
  exact hD.multiplies hD₁ hD₂ (fun z => hP z z.2) (z₀ := ⟨0, h0⟩) h3 ⟨z, hz⟩

private theorem areContinued_const [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
    (h : IsOperatorClass 𝒟) {σ τ : BorderFunction E F} (hσ : Orients 𝒟 σ) (hτ : IsMultiple 1 𝒟 σ τ)
    (δ : ℝ) : AreContinued δ (fun _ => 𝒟) σ fun _ => τ :=
  ⟨⟨fun _ => 0, (hσ.of_isMultiple hτ (one_mul 1)).orientsMoving ⟨continuous_const, fun _ => h,
    fun hT _ => by simpa⟩⟩, hτ⟩

private theorem isSplitting_smul {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ι → Pieces E F E' F'} {T : ι → E →L[ℝ] F}
    {S : E' →L[ℝ] F'} (h : IsSplitting l P T S) (c : ℝ) :
    IsSplitting l P (fun i => c • T i) (c • S) := fun ε hε => by
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [h (ε / (|c| + 1)) (by positivity)] with i h1
  have h2 (r : ℝ) (hr : 0 ≤ r) : |c| * (ε / (|c| + 1) * r) ≤ ε * r := by
    have h3 : |c| * (ε / (|c| + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hc]
      nlinarith [abs_nonneg c]
    nlinarith
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left (h1.comm_cut u) (abs_nonneg c)
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub] at h3
    simpa using h3.trans (h2 _ (norm_nonneg u))
  · have h3 := mul_le_mul_of_nonneg_left (h1.comm_glue v) (abs_nonneg c)
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub] at h3
    simpa using h3.trans (h2 _ (norm_nonneg v))

/-- Operators whose limits move along lines. -/
private theorem exists_isMoving_endClass {S : Set ℝ} {z₀ z₁ : S} (h₁ : (z₁ : ℝ) ≠ z₀)
    {K C : ∀ k, E₀ k →L[ℝ] F₀ k}
    (h : ∀ z : S, IsOperatorClass (endClass l P D fun k => K k - (z : ℝ) • C k)) :
    ∃ D', IsMoving D' fun z : S => endClass l P D fun k => K k - (z : ℝ) • C k := by
  obtain ⟨p₀, q₀, R₀, hR₀, -⟩ := (h z₀).exists_isInvertible
  obtain ⟨p₁, q₁, R₁, hR₁, -⟩ := (h z₁).exists_isInvertible
  refine ⟨fun z => ((z : ℝ) / (z₁ - z₀)) • (corner R₁ - corner R₀), by fun_prop, h,
    fun {z T} hT z' => ?_⟩
  rw [← sub_smul, ← sub_div]
  set c := ((z' : ℝ) - z) / (z₁ - z₀)
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hT.1, hR₀.1, hR₁.1] with a h1 h2 h3
    have h4 := add_mem h1 (Submodule.smul_mem _ c (sub_mem h3 h2))
    convert h4 using 1
    ext u
    simp
    abel_nf
  · have h1 := (hT.2 k).add (isSplitting_smul ((hR₁.2 k).sub (hR₀.2 k)) c)
    convert h1 using 1
    refine ContinuousLinearMap.ext fun v => Prod.ext (by simp) ?_
    change K k v.2 - (z' : ℝ) • C k v.2 = K k v.2 - (z : ℝ) • C k v.2 +
      c • (K k v.2 - (z₁ : ℝ) • C k v.2 - (K k v.2 - (z₀ : ℝ) • C k v.2))
    have h2 : (z' : ℝ) = z + c * (z₁ - z₀) := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 h₁), add_sub_cancel]
    rw [h2]
    module

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (AreContinued BorderFunction ImaginaryForm IsGlueing IsMoving IsMultiple
  IsOperatorClass Multiplies OrientsMoving areContinued_const complexSigns endSigns_neg_one
  endSigns_one)
open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)
open SliceDatum (AreContinuedSigns ComplexTerm Label endTerm)

set_option maxSynthPendingDepth 3

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {v : ∀ k, (N k).UnitForm} {x : ∀ k, Label (v k)} {δ : ℝ}

/-- The operators move with the weight, also if some limits do not move. -/
private theorem exists_isMoving_weightedTerm (hδ : 0 < δ)
    (h : ∀ z ∈ Icc 0 δ, ∀ k, ((N k).line (.const ℝ ((x k).weightedTerm z))).IsInvertible) :
    ∃ D, IsMoving D fun z : Icc 0 δ => W.operators fun k => (x k).weightedTerm z := by
  have h1 (z : ℝ) (k : κ) : (N k).line (.const ℝ ((x k).weightedTerm z)) =
      (N k).line (.const ℝ (x k).term) - z •
        (x k).elim (fun _ => (N k).bundle.cylinder.imaginaryForms.jetValue) fun _ => 0 := by
    rcases x k with B | C
    · exact SliceDatum.line_sub_smul _ z
    · exact (sub_eq_self.2 (smul_zero z)).symm
  have h2 (z : Icc 0 δ) := W.isOperatorClass_operators (h z z.2)
  unfold operators at h2 ⊢
  simp only [h1] at h2 ⊢
  exact InstantonKnot.exists_isMoving_endClass (z₀ := ⟨0, left_mem_Icc.2 hδ.le⟩)
    (z₁ := ⟨δ, right_mem_Icc.2 hδ.le⟩) hδ.ne' h2

variable [DecidableEq κ] {W} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm}
  {σ : (∀ k, Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- Signs which belong to a two-form are continued to small weights. -/
private theorem AreFormSigns.exists_areContinued (hσ : W.AreFormSigns D r w σ) (hδ : 0 < δ)
    (x : ∀ k, Label (D k).unitForm)
    (h : ∀ z ∈ Icc 0 δ, ∀ k, ((N k).line (.const ℝ ((x k).weightedTerm z))).IsInvertible) :
    ∃ ρ, AreContinued δ (fun z => W.operators fun k => (x k).weightedTerm z) (σ x 1) ρ := by
  obtain ⟨D', hD'⟩ := exists_isMoving_weightedTerm W hδ h
  have h1 := (hσ.areLabelSigns.orientsMoving x).orients 1
  rw [labelClass_one] at h1
  obtain ⟨ρ, h2, h3⟩ := hD'.exists_orientsMoving_of_convex (convex_Icc 0 δ)
    (z₀ := ⟨0, left_mem_Icc.2 hδ.le⟩) (σ₀ := σ x 1) (by simpa only [Label.weightedTerm_zero])
  exact ⟨ρ, ⟨D', h2⟩, h3⟩

omit [DecidableEq κ] in
/-- There is no further factor if the end is an incoming end or all limits have the degree zero. -/
private theorem labelSign_eq_one {d : ∀ k, Label (v k) → ZMod 2} {k : κ} (t : Label (v k))
    (h : ε k = 1 → ∀ j, d j (x j) = 0) : labelSign ε (fun _ => 0) d 0 x k t = 1 := by
  unfold labelSign InstantonKnot.endSign
  split_ifs with hk
  · simp [h hk]
  · simp

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {D₁ : N₁.NormalSigns} {D₀ : N₀.NormalSigns}

/-- The limits at the two ends. -/
private abbrev ends (s₁ : Label D₁.unitForm) (s₀ : Label D₀.unitForm) :
    ∀ k, Label (bothSigns (fun _ : Fin 1 => D₁) (fun _ : Fin 1 => D₀) k).unitForm :=
  bothLabels (fun _ => s₁) fun _ => s₀

variable (W) in
/-- The operators with the limits `s₁` and `s₀` and the weight `z`. -/
private abbrev weightedClass (s₁ : Label D₁.unitForm) (s₀ : Label D₀.unitForm) (z : ℝ) :
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  Cobordism.operators W (s₁.weightedTerm z) (s₀.weightedTerm z)

/-- The operators over the cylinder with the limits `s` and `t` and the weight `z`. -/
private abbrev weightedLines (N : SliceDatum (𝓡 3)) {v : N.UnitForm} (s t : Label v) (z : ℝ) :
    Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.lines (-1) (s.weightedTerm z) (t.weightedTerm z)

private theorem update_inl (s₁ t : Label D₁.unitForm) (s₀ : Label D₀.unitForm) :
    update (ends s₁ s₀) (.inl 0) t = ends t s₀ := by
  funext k
  rcases k with k | k
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem update_inr (s₁ : Label D₁.unitForm) (s₀ t : Label D₀.unitForm) :
    update (ends s₁ s₀) (.inr 0) t = ends s₁ t := by
  funext k
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..

private theorem operators_ends (s₁ : Label D₁.unitForm) (s₀ : Label D₀.unitForm) (z : ℝ) :
    Ends.operators W (fun k => (ends s₁ s₀ k).weightedTerm z) = weightedClass W s₁ s₀ z :=
  congrArg (Ends.operators W) (funext fun k => by rcases k with k | k <;> rfl)

private theorem labelClass_ends (s₁ : Label D₁.unitForm) (s₀ : Label D₀.unitForm) :
    Ends.labelClass W (ends s₁ s₀) 1 = weightedClass W s₁ s₀ 0 := by
  rw [labelClass_one, ← operators_ends]
  simp only [Label.weightedTerm_zero]

/-- Critical connections and complex linear limits are regular. -/
private theorem isInvertible_weightedTerm {N : SliceDatum (𝓡 3)} {D : N.NormalSigns}
    (hN : N.term.IsRegular) {δ : ℝ} {ς} (hς : AreContinuedSigns D.signs δ ς) {z : ℝ}
    (hz : z ∈ Icc 0 δ) (s : Label D.unitForm) :
    (N.line (.const ℝ (s.weightedTerm z))).IsInvertible := by
  rcases s with B | C
  · exact hς.isInvertible_line hN hz B
  · exact C.2.1

variable {w : F.TwoForm}
  {σ : (∀ k, Label (bothSigns (fun _ : Fin 1 => D₁) (fun _ : Fin 1 => D₀) k).unitForm) →
    T.Metric → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hσ : Ends.AreFormSigns W (bothSigns (fun _ : Fin 1 => D₁) fun _ : Fin 1 => D₀) (fun _ => 0) w σ)

include hσ in
/-- The signs for two complex linear limits are continued. -/
private theorem AreFormSigns.areContinued_complexSigns (C₁ : ComplexTerm D₁.unitForm)
    (C₀ : ComplexTerm D₀.unitForm) (h : IsOperatorClass (Cobordism.operators W C₁.1 C₀.1)) (δ : ℝ) :
    AreContinued δ (weightedClass W (.inr C₁ : Label D₁.unitForm) (.inr C₀ : Label D₀.unitForm))
      (σ (ends (.inr C₁) (.inr C₀)) 1) fun _ => complexSigns w.jetStructure w.lpStructure := by
  let C : ∀ k, ComplexTerm (bothSigns (fun _ : Fin 1 => D₁) (fun _ : Fin 1 => D₀) k).unitForm
    | .inl _ => C₁
    | .inr _ => C₀
  have e : (fun k => .inr (C k)) = ends (.inr C₁) (.inr C₀) := funext fun k => by
    rcases k with k | k <;> rfl
  have h1 := (hσ.areLabelSigns.orientsMoving (ends (.inr C₁) (.inr C₀))).orients 1
  have h2 := hσ.isMultiple_complexSigns C
  rw [e] at h2
  rw [labelClass_ends] at h1 h2
  exact areContinued_const h h1 h2 δ

section Weighted

variable {δ : ℝ} (h₁ : ∀ z ∈ Icc 0 δ, ∀ s : Label D₁.unitForm,
    (N₁.line (.const ℝ (s.weightedTerm z))).IsInvertible)
  (h₀ : ∀ z ∈ Icc 0 δ, ∀ s : Label D₀.unitForm,
    (N₀.line (.const ℝ (s.weightedTerm z))).IsInvertible)
include h₁ h₀

private theorem isInvertible_ends {z : ℝ} (hz : z ∈ Icc 0 δ) :
    ∀ k (s : Label (bothSigns (fun _ : Fin 1 => D₁) (fun _ : Fin 1 => D₀) k).unitForm),
      ((Sum.elim (fun _ => N₁) (fun _ => N₀) k).line (.const ℝ (s.weightedTerm z))).IsInvertible
  | .inl _ => h₁ z hz
  | .inr _ => h₀ z hz

private theorem isGlueing_inl (s₁ t : Label D₁.unitForm) (s₀ : Label D₀.unitForm) {z : ℝ}
    (hz : z ∈ Icc 0 δ) : IsGlueing atTop (W.pieces (.inl 0)) (weightedClass W t s₀ z)
      (weightedClass W s₁ s₀ z) (weightedLines N₁ s₁ t z) := by
  have h := (Ends.hasEnds_operators W (isInvertible_ends h₁ h₀ hz)).isGlueing (ends s₁ s₀)
    (.inl 0) t
  rw [update_inl, operators_ends, operators_ends] at h
  exact h

private theorem isGlueing_inr (s₁ : Label D₁.unitForm) (s₀ t : Label D₀.unitForm) {z : ℝ}
    (hz : z ∈ Icc 0 δ) : IsGlueing atTop (W.pieces (.inr 0)) (weightedClass W s₁ t z)
      (weightedClass W s₁ s₀ z) (weightedLines N₀ t s₀ z) := by
  have h := (Ends.hasEnds_operators W (isInvertible_ends h₁ h₀ hz)).isGlueing (ends s₁ s₀)
    (.inr 0) t
  have e : weightedLines N₀ t s₀ z = N₀.lines 1 (s₀.weightedTerm z) (t.weightedTerm z) :=
    SliceDatum.lines_neg
  rw [update_inr, operators_ends, operators_ends] at h
  rw [e]
  exact h

include hσ

/-- Signs which belong to a two-form are continued. -/
private theorem AreFormSigns.exists_areContinued_ends (hδ : 0 < δ) (s₁ : Label D₁.unitForm)
    (s₀ : Label D₀.unitForm) :
    ∃ ρ, AreContinued δ (weightedClass W s₁ s₀) (σ (ends s₁ s₀) 1) ρ := by
  have h := hσ.exists_areContinued hδ (ends s₁ s₀) fun z hz k => isInvertible_ends h₁ h₀ hz k _
  simp only [operators_ends] at h
  exact h

variable {γ ρ : F.WeightSigns} {z : ℝ} (hz : z ∈ Icc 0 δ)
include hz

/-- The incoming end is changed. -/
private theorem AreFormSigns.multiplies_inl {s₁ t : Label D₁.unitForm} {s₀ : Label D₀.unitForm}
    (hγ : AreContinued δ (weightedClass W t s₀) (σ (ends t s₀) 1) γ)
    (hρ : AreContinued δ (weightedClass W s₁ s₀) (σ (ends s₁ s₀) 1) ρ) {τ : N₁.WeightSigns}
    (hτ : AreContinued δ (weightedLines N₁ s₁ t) (D₁.signs s₁ t) τ) :
    Multiplies atTop (W.pieces (.inl 0)) 1 (weightedClass W t s₀ z) (γ z)
      (weightedClass W s₁ s₀ z) (ρ z) (weightedLines N₁ s₁ t z) (τ z) := by
  refine hγ.multiplies hρ hτ (fun z => isGlueing_inl h₁ h₀ s₁ t s₀) ?_ hz
  obtain ⟨χ, τ, rfl, rfl, h⟩ : ∃ χ τ, χ = 1 ∧ τ = D₁.signs s₁ t ∧
      Multiplies atTop (W.pieces (.inl 0)) χ (Ends.labelClass W (update (ends s₁ s₀) (.inl 0) t) 1)
        (σ (update (ends s₁ s₀) (.inl 0) t) 1) (Ends.labelClass W (ends s₁ s₀) 1)
        (σ (ends s₁ s₀) 1) (N₁.lines (-1) s₁.term t.term) τ := by
    refine ⟨_, _, ?_, ?_, hσ.areLabelSigns.multiplies (ends s₁ s₀) (.inl 0) t 1⟩
    · exact labelSign_eq_one _ fun h => by norm_num at h
    · exact endSigns_neg_one ..
  rwa [update_inl, labelClass_ends, labelClass_ends, ← s₁.weightedTerm_zero,
    ← t.weightedTerm_zero] at h

/-- The outgoing end is changed, if both limits have the degree zero. -/
private theorem AreFormSigns.multiplies_inr {s₁ : Label D₁.unitForm} {s₀ t : Label D₀.unitForm}
    (h₁' : D₁.degree s₁ = 0) (h₀' : D₀.degree s₀ = 0)
    (hγ : AreContinued δ (weightedClass W s₁ t) (σ (ends s₁ t) 1) γ)
    (hρ : AreContinued δ (weightedClass W s₁ s₀) (σ (ends s₁ s₀) 1) ρ) {τ : N₀.WeightSigns}
    (hτ : AreContinued δ (weightedLines N₀ t s₀) (D₀.signs t s₀) τ) :
    Multiplies atTop (W.pieces (.inr 0)) 1 (weightedClass W s₁ t z) (γ z)
      (weightedClass W s₁ s₀ z) (ρ z) (weightedLines N₀ t s₀ z) (τ z) := by
  refine hγ.multiplies hρ hτ (fun z => isGlueing_inr h₁ h₀ s₁ s₀ t) ?_ hz
  obtain ⟨χ, τ, rfl, rfl, h⟩ : ∃ χ τ, χ = 1 ∧ τ = D₀.signs t s₀ ∧
      Multiplies atTop (W.pieces (.inr 0)) χ (Ends.labelClass W (update (ends s₁ s₀) (.inr 0) t) 1)
        (σ (update (ends s₁ s₀) (.inr 0) t) 1) (Ends.labelClass W (ends s₁ s₀) 1)
        (σ (ends s₁ s₀) 1) (N₀.lines 1 s₀.term t.term) τ := by
    refine ⟨_, _, ?_, ?_, hσ.areLabelSigns.multiplies (ends s₁ s₀) (.inr 0) t 1⟩
    · exact labelSign_eq_one _ fun _ => Sum.rec (fun _ => h₁') fun _ => h₀'
    · exact endSigns_one ..
  rwa [update_inr, labelClass_ends, labelClass_ends, ← SliceDatum.lines_neg, ← s₀.weightedTerm_zero,
    ← t.weightedTerm_zero] at h

/-- The signs for a small weight are relative signs. -/
private theorem AreFormSigns.areRelativeSigns {s₁ t₁ : Label D₁.unitForm}
    {s₀ t₀ : Label D₀.unitForm} (h₁' : D₁.degree t₁ = 0) (h₀' : D₀.degree t₀ = 0)
    (hγ : AreContinued δ (weightedClass W t₁ s₀) (σ (ends t₁ s₀) 1) γ)
    (hρ : AreContinued δ (weightedClass W s₁ s₀) (σ (ends s₁ s₀) 1) ρ)
    (hw : AreContinued δ (weightedClass W t₁ t₀) (σ (ends t₁ t₀) 1)
      fun _ => complexSigns w.jetStructure w.lpStructure)
    {τ₁ : N₁.WeightSigns} (hτ₁ : AreContinued δ (weightedLines N₁ s₁ t₁) (D₁.signs s₁ t₁) τ₁)
    {τ₀ : N₀.WeightSigns} (hτ₀ : AreContinued δ (weightedLines N₀ s₀ t₀) (D₀.signs s₀ t₀) τ₀)
    {ς₁ ς₀} (hς₁ : IsMultiple 1 (weightedLines N₁ s₁ t₁ z) (τ₁ z) ς₁)
    (hς₀ : IsMultiple 1 (weightedLines N₀ s₀ t₀ z) (τ₀ z) ς₀) :
    Cobordism.AreRelativeSigns W w (s₁.weightedTerm z) (t₁.weightedTerm z) (s₀.weightedTerm z)
      (t₀.weightedTerm z) ς₁ ς₀ (ρ z) := by
  have m₁ := (isGlueing_inl (W := W) h₁ h₀ s₁ t₁ s₀ hz).multiplies_of_isMultiple
    (hσ.multiplies_inl h₁ h₀ hz hγ hρ hτ₁) (.refl _ _) (.refl _ _) hς₁ (one_mul 1) (one_mul 1)
  have m₀ := (isGlueing_inr (W := W) h₁ h₀ t₁ t₀ s₀ hz).multiplies_of_isMultiple
    (hσ.multiplies_inr h₁ h₀ hz h₁' h₀' hγ hw hτ₀) (.refl _ _) (.refl _ _) hς₀ (one_mul 1)
    (one_mul 1)
  have e : weightedLines N₀ s₀ t₀ z = N₀.lines 1 (t₀.weightedTerm z) (s₀.weightedTerm z) :=
    SliceDatum.lines_neg
  rw [one_mul, one_mul, one_mul] at m₁ m₀
  rw [e] at m₀
  obtain ⟨⟨D, hD⟩, -⟩ := hρ
  obtain ⟨⟨D', hD'⟩, -⟩ := hγ
  exact ⟨hD.orients ⟨z, hz⟩, γ z, hD'.orients ⟨z, hz⟩, m₁, m₀⟩

end Weighted

/-- The signs for a complex linear limit are continued. -/
private theorem exists_areContinued_inr {N : SliceDatum (𝓡 3)} {D : N.NormalSigns} {δ : ℝ} {ς}
    (hς : AreContinuedSigns D.signs δ ς) {z : ℝ} (hz : z ∈ Ioc 0 δ)
    (X : {B // N.term.IsCritical B}) :
    ∃ (C : ComplexTerm D.unitForm) (τ : N.WeightSigns), C.1 = endTerm D.unitForm z (.inr X) ∧
      AreContinued δ (weightedLines N (.inl X) (.inr C)) (D.signs (.inl X) (.inr C)) τ ∧
      IsMultiple 1 (weightedLines N (.inl X : Label D.unitForm) (.inr C) z) (τ z)
        (ς z (.inl X) (.inr X)) := by
  obtain ⟨τ, h1, h2, h3⟩ := hς.exists_orientsMoving hz X (C := ⟨endTerm D.unitForm z (.inr X),
    hς.areEndSigns.isInvertible hz _, SliceDatum.line_endTerm_comp_jetStructure z X⟩) rfl
  exact ⟨_, τ, rfl, ⟨h1, h2⟩, h3⟩

section Final

variable (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular) {δ : ℝ} {ς₁ ς₀}
  (hς₁ : AreContinuedSigns D₁.signs δ ς₁) (hς₀ : AreContinuedSigns D₀.signs δ ς₀)
  (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B})
  {ρ : F.WeightSigns} (hρ : AreContinued δ (weightedClass W (.inl X₁ : Label D₁.unitForm)
    (.inl X₀ : Label D₀.unitForm)) (σ (ends (.inl X₁) (.inl X₀)) 1) ρ)
include hσ hN₁ hN₀ hς₁ hς₀ hρ

private theorem AreFormSigns.areRelativeSigns_inl {z : ℝ} (hz : z ∈ Ioc 0 δ) :
    Cobordism.AreRelativeSigns W w (Label.weightedTerm z (.inl X₁ : Label D₁.unitForm))
      (endTerm D₁.unitForm z (.inr X₁)) (Label.weightedTerm z (.inl X₀ : Label D₀.unitForm))
      (endTerm D₀.unitForm z (.inr X₀)) (ς₁ z (.inl X₁) (.inr X₁)) (ς₀ z (.inl X₀) (.inr X₀))
      (ρ z) := by
  obtain ⟨C₁, τ₁, e₁, h1, h2⟩ := exists_areContinued_inr hς₁ hz X₁
  obtain ⟨C₀, τ₀, e₀, k1, k2⟩ := exists_areContinued_inr hς₀ hz X₀
  have h₁ := fun y hy => isInvertible_weightedTerm hN₁ hς₁ (z := y) hy
  have h₀ := fun y hy => isInvertible_weightedTerm hN₀ hς₀ (z := y) hy
  obtain ⟨γ, hγ⟩ := hσ.exists_areContinued_ends h₁ h₀ hς₁.pos (.inr C₁) (.inl X₀)
  have hz' := Ioc_subset_Icc_self hz
  have h3 := (isGlueing_inr (W := W) h₁ h₀ (.inr C₁) (.inr C₀) (.inl X₀) hz').first
  rw [← e₁, ← e₀]
  exact hσ.areRelativeSigns h₁ h₀ hz' (D₁.degree_inr C₁) (D₀.degree_inr C₀) hγ hρ
    (hσ.areContinued_complexSigns C₁ C₀ h3 δ) h1 k1 h2 k2

private theorem AreFormSigns.areSmallSigns :
    Cobordism.AreSmallSigns W w D₁.unitForm D₀.unitForm (N₁.term.limitTerm X₁.2.1)
      (N₀.term.limitTerm X₀.2.1) (fun ε => ς₁ ε (.inl X₁) (.inr X₁))
      (fun ε => ς₀ ε (.inl X₀) (.inr X₀)) ρ := by
  obtain ⟨D, hD⟩ := hρ.1
  have h1 := hD.comap (f := fun ε : Ioc 0 δ => (⟨ε, Ioc_subset_Icc_self ε.2⟩ : Icc 0 δ))
    (by fun_prop)
  exact ⟨δ, hς₁.pos, fun ε => hσ.areRelativeSigns_inl hN₁ hN₀ hς₁ hς₀ X₁ X₀ hρ, _, h1⟩

end Final

include hσ

/-- **Signs which belong to a two-form** are relative signs for all small weights. -/
theorem AreFormSigns.exists_areSmallSigns (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    {ε₁ ε₀ : ℝ} {ς₁ ς₀} (hς₁ : AreContinuedSigns D₁.signs ε₁ ς₁)
    (hς₀ : AreContinuedSigns D₀.signs ε₀ ς₀) (X₁ : {B // N₁.term.IsCritical B})
    (X₀ : {B // N₀.term.IsCritical B}) :
    ∃ δ : F.WeightSigns, Cobordism.AreSmallSigns W w D₁.unitForm D₀.unitForm
        (N₁.term.limitTerm X₁.2.1) (N₀.term.limitTerm X₀.2.1) (fun ε => ς₁ ε (.inl X₁) (.inr X₁))
        (fun ε => ς₀ ε (.inl X₀) (.inr X₀)) δ ∧
      (∃ ε₂ > 0, ∃ D, OrientsMoving D (fun ε : Icc (0 : ℝ) ε₂ =>
        Cobordism.operators W (N₁.term.limitTerm X₁.2.1 - (ε : ℝ) • .id ℝ _)
          (N₀.term.limitTerm X₀.2.1 - (ε : ℝ) • .id ℝ _)) fun ε => δ ε) ∧
      IsMultiple 1 (Cobordism.operators W (N₁.term.limitTerm X₁.2.1) (N₀.term.limitTerm X₀.2.1))
        (σ (bothLabels (fun _ => .inl X₁) fun _ => .inl X₀) 1) (δ 0) := by
  have hε := lt_min hς₁.pos hς₀.pos
  have h1 := hς₁.mono hε (min_le_left _ _)
  have h0 := hς₀.mono hε (min_le_right _ _)
  have e : weightedClass W (.inl X₁ : Label D₁.unitForm) (.inl X₀ : Label D₀.unitForm) 0 =
      Cobordism.operators W (N₁.term.limitTerm X₁.2.1) (N₀.term.limitTerm X₀.2.1) :=
    congrArg₂ (Cobordism.operators W) (Label.weightedTerm_zero _) (Label.weightedTerm_zero _)
  exact (hσ.exists_areContinued_ends (fun _ => isInvertible_weightedTerm hN₁ h1)
    (fun _ => isInvertible_weightedTerm hN₀ h0) hε (.inl X₁) (.inl X₀)).imp fun ρ hρ =>
      ⟨hσ.areSmallSigns hN₁ hN₀ h1 h0 X₁ X₀ hρ, ⟨_, hε, hρ.1⟩, e ▸ hρ.2⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
