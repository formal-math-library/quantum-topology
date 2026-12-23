/-
Paths which are moved in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# Paths which are moved in time

* `FurtherProofs.InstantonKnot.LooksLike`: maps which look from given times like a given one.
* `FurtherProofs.InstantonKnot.IsFar`: sections which cannot be seen from far away.
* `FurtherProofs.InstantonKnot.IsLocallySmall`: the paths `h i` tend to zero for the size `ν`,
  uniformly on bounded intervals.
* `FurtherProofs.InstantonKnot.ArePaths`: the sections in `U` are by `Φ` paths of vectors, which
  are moved in time by `τ`.
* `FurtherProofs.InstantonKnot.AreLocalForms`: the forms in `Q₀` are linear and depend on a
  section at one time.
-/

open Set Filter Topology Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {X S E F E₁ F₁ E₂ F₂ ι : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {U U₁ U₂ : Submodule ℝ X}

/-- The paths `h i` tend to zero for the size `ν`, uniformly on bounded intervals. -/
def IsLocallySmall (ν : Seminorm ℝ S) (l : Filter ι) (h : ι → ℝ → S) : Prop :=
  ∀ R, Tendsto (fun z : ι × ℝ => ν (h z.1 z.2)) (l ×ˢ 𝓟 (Icc (-R) R)) (𝓝 0)

/-- The sections in `U` are by `Φ` paths of vectors, which are moved in time by `τ`. -/
structure ArePaths (τ : ℝ → X → X) (Φ : U →ₗ[ℝ] ℝ → S) (ν : Seminorm ℝ S) : Prop where
  injective : Function.Injective Φ
  exists_move (c : ℝ) (w : U) : ∃ v : U, v = τ c w ∧ ∀ t, Φ v t = Φ w (t - c)
  continuous_size (w : U) : Continuous fun t => ν (Φ w t)

/-- The forms in `Q₀` are linear and depend on a section at one time. -/
def AreLocalForms (Φ : U →ₗ[ℝ] ℝ → S) (ν : Seminorm ℝ S) (Q₀ : Set (X → ℝ)) : Prop :=
  ∀ q ∈ Q₀, (IsLinearMap ℝ fun u : U => q u) ∧ ∃ t C, ∀ u : U, |q u| ≤ C * ν (Φ u t)

/-- From the times `c i` and with the factors `r i`, the maps `D i` look on the sections in `U₁`
like `D₁`: solutions converge for the size `ν` if their norms and the right hand sides do. -/
def LooksLike (Φ : U →ₗ[ℝ] ℝ → S) (ν : Seminorm ℝ S) (l : Filter ι) (D : ι → X → X) (c r : ι → ℝ)
    (U₁ : Submodule ℝ X) (D₁ : X → X) : Prop :=
  ∀ w w₁ : U, (w : X) ∈ U₁ → D₁ w = w₁ → ∀ u g : ι → U, (∀ᶠ i in l, D i (u i) = g i) →
    IsLocallySmall (normSeminorm ℝ S) l (fun i t => r i • Φ (u i) (t + c i) - Φ w t) →
    IsLocallySmall ν l (fun i t => r i • Φ (g i) (t + c i) - Φ w₁ t) → ∀ t,
      Tendsto (fun i => ν (r i • Φ (u i) (t + c i) - Φ w t)) l (𝓝 0)

/-- The sections in `U₁` tend to zero if they are seen from the times `c i`, with the factors
`r i`. -/
def IsFar (Φ : U →ₗ[ℝ] ℝ → S) (ν : Seminorm ℝ S) (l : Filter ι) (U₁ : Submodule ℝ X)
    (c r : ι → ℝ) : Prop :=
  ∀ w : U, (w : X) ∈ U₁ → IsLocallySmall ν l fun i t => r i • Φ w (t + c i)

namespace IsLocallySmall

variable {ν : Seminorm ℝ S} {l : Filter ι} {h h' : ι → ℝ → S}

theorem eventually_le (hh : IsLocallySmall ν l h) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, ν (h i t) ≤ ε :=
  eventually_prod_principal_iff.1 (((tendsto_order.1 (hh R)).2 ε hε).mono fun _ => le_of_lt)

end IsLocallySmall

end FurtherProofs.InstantonKnot
