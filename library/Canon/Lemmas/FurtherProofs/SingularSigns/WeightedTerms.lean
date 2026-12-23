/-
Signs of the operators over the cylinder of an orbifold as the weight changes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Terms with a weight

## Main results

* `FurtherProofs.Orbifold.SliceDatum.WeightSigns`: signs of operators over the cylinder, for each
  weight.
* `FurtherProofs.Orbifold.exists_forall_mem_Ioc`: what holds for small weights holds below one
  weight.
* `FurtherProofs.Orbifold.exists_orientsMoving_mono`: signs for fewer parameters.
* `FurtherProofs.Orbifold.continuous_sub_const`: terms depend continuously on the weight.
* `FurtherProofs.Orbifold.SliceDatum.weightedTerm`: a term of order zero with the weight `ε`.
* `FurtherProofs.Orbifold.SliceDatum.weightedPath`: a path of terms with the weight `ε`.
* `FurtherProofs.Orbifold.SliceDatum.weightedLines`: the operators over the cylinder with given
  limits and the weight `ε`.
* `FurtherProofs.Orbifold.SliceDatum.tendsto_weightedPath`: the limits of a path of terms with a
  weight.
* `FurtherProofs.Orbifold.SliceDatum.orientsMoving_line`: the signs of the operators along a path
  of terms do not jump as the weight changes.
-/

open scoped Manifold Quaternion RealInnerProductSpace BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMoving IsOperatorClass OrientsMoving)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {G : Gram}

variable (N) in
/-- Signs of operators over the cylinder, for each weight. -/
abbrev SliceDatum.WeightSigns : Type _ := ℝ → BorderFunction N.bundle.cylinder.imaginaryForms.jets
  (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)

/-- What holds for small weights holds below one weight. -/
theorem exists_forall_mem_Ioc {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, p ε := mem_nhdsGT_iff_exists_Ioc_subset.1 h

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Signs for fewer parameters. -/
theorem exists_orientsMoving_mono {Z : Type*} [TopologicalSpace Z]
    {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F} {s t : Set Z} (hst : s ⊆ t)
    (h : ∃ D, OrientsMoving D (fun z : t => 𝒟 z) fun z => σ z) :
    ∃ D, OrientsMoving D (fun z : s => 𝒟 z) fun z => σ z :=
  h.elim fun _ h => ⟨_, h.comap (continuous_inclusion hst)⟩

/-- Limits of terms with a weight, for the other direction of time. -/
private theorem tendsto_neg_one_mul {X : Type*} [TopologicalSpace X] {c : ℝ → X} {x : X} :
    (Tendsto c atTop (𝓝 x) → Tendsto (fun t => c (-1 * t)) atBot (𝓝 x)) ∧
      (Tendsto c atBot (𝓝 x) → Tendsto (fun t => c (-1 * t)) atTop (𝓝 x)) := by
  simp only [neg_one_mul]
  exact ⟨fun h => h.comp tendsto_neg_atBot_atTop, fun h => h.comp tendsto_neg_atTop_atBot⟩

/-- Terms depend continuously on the weight. -/
theorem continuous_sub_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ →ᵇ X) (x : X) : Continuous fun ε : ℝ => c - .const ℝ (ε • x) :=
  continuous_const.sub (continuous_id.smul (continuous_const
    (y := BoundedContinuousFunction.const ℝ x)))

/-- Operators with a term of order zero move along with this term. -/
private theorem isMoving_of_add {Z X G : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : X → E →L[ℝ] F} {v : X → G →L[ℝ] F}
    {j : E →L[ℝ] G} (hv : Continuous v) (hl : ∀ b b', l (b + b') = l b + v b' ∘L j) {c : Z → X}
    (hc : Continuous c) {p q : Z → X → Prop} (hp : ∀ z z' b, p z b → p z' (b + (c z' - c z)))
    (hq : ∀ z z' b, q z b → q z' (b + (c z' - c z)))
    (h : ∀ z, IsOperatorClass {K | ∃ b, p z b ∧ q z b ∧ K = l b}) :
    IsMoving (fun z => l (c z)) fun z => {K | ∃ b, p z b ∧ q z b ∧ K = l b} where
  continuous := by
    have h1 (b : X) : l b = l 0 + v b ∘L j := by rw [← hl, zero_add]
    simp only [fun z => h1 (c z)]
    exact continuous_const.add ((hv.comp hc).clm_comp continuous_const)
  isOperatorClass := h
  add_mem := by
    rintro z _ ⟨b, hb, hb', rfl⟩ z'
    refine ⟨_, hp z z' b hb, hq z z' b hb', ?_⟩
    have h1 := hl (c z) (c z' - c z)
    rw [add_sub_cancel] at h1
    rw [h1, hl, add_sub_cancel_left]

end Abstract

namespace SliceDatum

variable {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns}

variable (N) in
/-- A term of order zero with the weight `ε`. -/
def weightedTerm (c : N.ZeroTerm) (ε : ℝ) : N.ZeroTerm := c - ε • .id ℝ _

variable (N) in
/-- A path of terms with the weight `ε`. -/
def weightedPath (c : ℝ →ᵇ N.ZeroTerm) (ε : ℝ) : ℝ →ᵇ N.ZeroTerm :=
  c - .const ℝ (ε • .id ℝ _)

variable (N) in
/-- The operators over the cylinder with given limits and the weight `ε`. -/
def weightedLines (c₀ c₁ : N.ZeroTerm) (ε : ℝ) :
    Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.lines (-1) (N.weightedTerm c₁ ε) (N.weightedTerm c₀ ε)

/-- The limits of a path of terms with a weight. -/
theorem tendsto_weightedPath {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) (ε : ℝ) :
    Tendsto (fun t => N.weightedPath c ε (-1 * t)) atBot (𝓝 (N.weightedTerm c₁ ε)) ∧
      Tendsto (fun t => N.weightedPath c ε (-1 * t)) atTop (𝓝 (N.weightedTerm c₀ ε)) :=
  ⟨tendsto_neg_one_mul.1 (h₁.sub tendsto_const_nhds),
    tendsto_neg_one_mul.2 (h₀.sub tendsto_const_nhds)⟩

/-- The operators with a weight move with the weight. -/
private theorem isMoving_line {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) {s : Set ℝ}
    (h : ∀ ε : s, IsOperatorClass (N.weightedLines c₀ c₁ ε)) :
    IsMoving (fun ε : s => N.line (N.weightedPath c ε)) fun ε => N.weightedLines c₀ c₁ ε := by
  refine isMoving_of_add (l := N.line) (c := fun ε : s => N.weightedPath c ε)
    (p := fun ε b => Tendsto (fun t => b (-1 * t)) atBot (𝓝 (N.weightedTerm c₁ ε)))
    (q := fun ε b => Tendsto (fun t => b (-1 * t)) atTop (𝓝 (N.weightedTerm c₀ ε)))
    continuous_valueTerm line_add ((continuous_sub_const c _).comp continuous_subtype_val) ?_ ?_ h
  · intro ε ε' b hb
    have h2 := hb.add ((tendsto_weightedPath h₀ h₁ ε').1.sub (tendsto_weightedPath h₀ h₁ ε).1)
    rwa [add_sub_cancel] at h2
  · intro ε ε' b hb
    have h2 := hb.add ((tendsto_weightedPath h₀ h₁ ε').2.sub (tendsto_weightedPath h₀ h₁ ε).2)
    rwa [add_sub_cancel] at h2

/-- **The signs of the operators along a path of terms** do not jump as the weight changes. -/
theorem orientsMoving_line {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) {s : Set ℝ} {D} (hσ : OrientsMoving D
      (fun ε : s => N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _) (c₀ - (ε : ℝ) • .id ℝ _)) fun ε => σ ε) :
    OrientsMoving (fun ε : s => N.line (c - .const ℝ ((ε : ℝ) • .id ℝ _)))
      (fun ε : s => N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _) (c₀ - (ε : ℝ) • .id ℝ _)) fun ε => σ ε :=
  hσ.of_isMoving (isMoving_line h₀ h₁ hσ.isOperatorClass)

end SliceDatum

end FurtherProofs.Orbifold
