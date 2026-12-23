/-
Continuous families of frames of a bundle.
-/
import Canon.Lemmas.Bordism.Torus.FrameHomotopy

/-!
# Families of frames

A structure on a parallelised manifold is a continuous family of frames of the bundle `E` over the
manifold.  Here are such families over a space, their composition with maps and with linear maps,
and their homotopies.

## Main definitions

* `FurtherTheorems.TorusFrames.Framing F E P W`: frames of `E` with model `W` over a space `P`.
* `FurtherTheorems.TorusFrames.Framing.pull`: composition with a map and with linear maps.
* `FurtherTheorems.TorusFrames.Framing.Homotopic`: homotopic families.

## Main results

* `FurtherTheorems.TorusFrames.Framing.homotopic_pull`: a path of linear maps gives a homotopy.
* `FurtherTheorems.TorusFrames.Framing.exists_total_eq`: two frames over one point differ by a linear
  map.
-/

noncomputable section

open Bundle Set Function HigherBord
open scoped unitInterval

namespace FurtherTheorems.TorusFrames

variable {X : Type} [TopologicalSpace X] (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A continuous family of frames of `E` with model `W` over a space `P`. -/
structure Framing (P : Type) [TopologicalSpace P] (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℝ W] where
  /-- The points over which the frames lie. -/
  base : P → X
  continuous_base : Continuous base
  /-- The frames. -/
  frame : ∀ p, W ≃ₗ[ℝ] E (base p)
  continuous_frame : Continuous fun q : P × W => TotalSpace.mk' F (base q.1) (frame q.1 q.2)

namespace Framing

variable {F E} {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map to the total space of the bundle. -/
def total (ℓ : Framing F E P W) (p : P) (w : W) : TotalSpace F E :=
  TotalSpace.mk' F (ℓ.base p) (ℓ.frame p w)

theorem continuous_total (ℓ : Framing F E P W) {f : Q → P} (hf : Continuous f) {g : Q → W}
    (hg : Continuous g) : Continuous fun q => ℓ.total (f q) (g q) :=
  ℓ.continuous_frame.comp (hf.prodMk hg)

/-- Two families with the same map to the total space are equal. -/
theorem ext {ℓ ℓ' : Framing F E P W} (h : ∀ p w, ℓ.total p w = ℓ'.total p w) : ℓ = ℓ' := by
  obtain ⟨b, hb, f, hf⟩ := ℓ
  obtain ⟨b', hb', f', hf'⟩ := ℓ'
  obtain rfl : b = b' := funext fun p => congrArg TotalSpace.proj (h p 0)
  obtain rfl : f = f' := funext fun p => LinearEquiv.ext fun w =>
    eq_of_heq (TotalSpace.mk.inj (h p w)).2
  rfl

/-- The frames at one time of a family over a product with an interval. -/
def slice (H : Framing F E (P × I) W) (s : I) : Framing F E P W where
  base p := H.base (p, s)
  continuous_base := H.continuous_base.comp (continuous_id.prodMk continuous_const)
  frame p := H.frame (p, s)
  continuous_frame :=
    H.continuous_total (continuous_fst.prodMk continuous_const) continuous_snd

/-- The ends of a homotopy of families. -/
def Homotopic (ℓ ℓ' : Framing F E P W) : Prop :=
  ∃ H : Framing F E (P × I) W, H.slice 0 = ℓ ∧ H.slice 1 = ℓ'

variable [FiniteDimensional ℝ W]

/-- The frames composed with a map of the parameters and with injective linear maps. -/
def pull (ℓ : Framing F E P W) {f : Q → P} (hf : Continuous f) {A : Q → W →L[ℝ] W}
    (hA : Continuous A) (hi : ∀ q, Injective (A q)) : Framing F E Q W where
  base q := ℓ.base (f q)
  continuous_base := ℓ.continuous_base.comp hf
  frame q := (LinearEquiv.ofInjectiveEndo (A q : W →ₗ[ℝ] W) (hi q)).trans (ℓ.frame (f q))
  continuous_frame := ℓ.continuous_frame.comp
    ((hf.comp continuous_fst).prodMk ((hA.comp continuous_fst).clm_apply continuous_snd))

/-- **A path of linear maps gives a homotopy.** -/
theorem homotopic_pull (ℓ : Framing F E P W) {f : Q → P} (hf : Continuous f)
    {A : Q × I → W →L[ℝ] W} (hA : Continuous A) (hi : ∀ q, Injective (A q))
    {ℓ₀ ℓ₁ : Framing F E Q W} (h₀ : ∀ q w, ℓ₀.total q w = ℓ.total (f q) (A (q, 0) w))
    (h₁ : ∀ q w, ℓ₁.total q w = ℓ.total (f q) (A (q, 1) w)) : ℓ₀.Homotopic ℓ₁ :=
  ⟨ℓ.pull (hf.comp continuous_fst) hA hi, ext fun p w => (h₀ p w).symm,
    ext fun p w => (h₁ p w).symm⟩

/-- Two frames over equal points differ by a linear map. -/
theorem exists_total_eq (ℓ : Framing F E P W) (ℓ' : Framing F E Q W) {p : P} {q : Q}
    (h : ℓ.base p = ℓ'.base q) :
    ∃ A : W →L[ℝ] W, A.det ≠ 0 ∧ ∀ w, ℓ.total p w = ℓ'.total q (A w) := by
  obtain ⟨m, hm⟩ : ∃ m : W ≃ₗ[ℝ] E (ℓ'.base q), ∀ w, ℓ.total p w = TotalSpace.mk' F _ (m w) := by
    rw [← h]
    exact ⟨ℓ.frame p, fun _ => rfl⟩
  let A : W ≃ₗ[ℝ] W := m.trans (ℓ'.frame q).symm
  exact ⟨(A : W →ₗ[ℝ] W).toContinuousLinearMap, A.isUnit_det'.ne_zero, fun w =>
    (hm w).trans (congrArg (TotalSpace.mk' F _) ((ℓ'.frame q).apply_symm_apply _).symm)⟩

end Framing

end FurtherTheorems.TorusFrames
