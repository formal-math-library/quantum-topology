import Canon.Lemmas.FurtherNotions.FermionTwist.Signs
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Separation.Hausdorff

/-!
# Descent of functions that are constant up to signs

Functions that are constant up to signs can be given on parts that cover a space.

## Main results

* `FurtherNotions.SignSystem.existsUnique_pull_of_bijective`: functions on two pieces that agree where
  the pieces meet are pullbacks of a unique function.
* `FurtherNotions.SignSystem.bijective_pull`: the pullback along a bijective map is bijective.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions.SignSystem

variable {X X₁ X₂ S S' : Type*} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]
  {τ : SignSystem X} {τ₁ : SignSystem X₁} {τ₂ : SignSystem X₂} {p : X → S} {p₁ : X₁ → S'}
  {p₂ : X₂ → S'} {f : S' → S} {φ₁ : X₁ → X} {φ₂ : X₂ → X} {σ₁ : X₁ → ℤˣ} {σ₂ : X₂ → ℤˣ}
  {E : Type*} [AddCommGroup E] [Module ℝ E] {t : S'}

/-- If the pullback of a function is constant up to signs, then so is the function, on the images of
near points. -/
theorem IsMap.eventually_eq (h₁ : IsMap τ₁ τ φ₁ σ₁) {v : X → E} {a : τ₁.spinors p₁ E t}
    (hv : ∀ x, σ₁ x.1 • v (φ₁ x.1) = a.1 x) (x : {x // p₁ x = t}) :
    ∀ᶠ y in 𝓝 x, v (φ₁ y.1) = τ.sign (φ₁ x.1) (φ₁ y.1) • v (φ₁ x.1) := by
  filter_upwards [a.2 x, continuous_subtype_val.continuousAt.eventually (h₁.2 x.1)] with y h h'
  rw [← hv, ← hv, smul_smul, ← h', ← smul_smul] at h
  exact smul_left_cancel _ h

variable [T2Space X] [CompactSpace {x // p₁ x = t}] [CompactSpace {x // p₂ x = t}]
  (h₁ : IsMap τ₁ τ φ₁ σ₁) (h₂ : IsMap τ₂ τ φ₂ σ₂) (hp₁ : ∀ x, p (φ₁ x) = f (p₁ x))
  (hp₂ : ∀ x, p (φ₂ x) = f (p₂ x))

/-- If two maps cover a fibre, then functions that are constant up to signs are pullbacks of one
such function as soon as they are those of some function. -/
theorem existsUnique_pull (a₁ : τ₁.spinors p₁ E t) (a₂ : τ₂.spinors p₂ E t)
    (h : ∀ y, p y = f t → (∃ x : {x // p₁ x = t}, φ₁ x.1 = y) ∨ ∃ x : {x // p₂ x = t}, φ₂ x.1 = y)
    (hv : ∀ y, p y = f t → ∃ v : E, (∀ x, φ₁ x.1 = y → σ₁ x.1 • a₁.1 x = v) ∧
      ∀ x, φ₂ x.1 = y → σ₂ x.1 • a₂.1 x = v) :
    ∃! b : τ.spinors p E (f t), h₂.pull hp₂ t b = a₂ ∧ h₁.pull hp₁ t b = a₁ := by
  choose! v hv using hv
  let i₁ (x : {x // p₁ x = t}) : {y // p y = f t} := ⟨φ₁ x.1, (hp₁ x.1).trans (congrArg f x.2)⟩
  let i₂ (x : {x // p₂ x = t}) : {y // p y = f t} := ⟨φ₂ x.1, (hp₂ x.1).trans (congrArg f x.2)⟩
  have hv₁ (x : {x // p₁ x = t}) : σ₁ x.1 • v (φ₁ x.1) = a₁.1 x := by
    rw [← (hv _ (i₁ x).2).1 x rfl, smul_smul, Int.units_mul_self, one_smul]
  have hv₂ (x : {x // p₂ x = t}) : σ₂ x.1 • v (φ₂ x.1) = a₂.1 x := by
    rw [← (hv _ (i₂ x).2).2 x rfl, smul_smul, Int.units_mul_self, one_smul]
  have hi₁ : IsClosedMap i₁ := ((h₁.1.comp continuous_subtype_val).subtype_mk _).isClosedMap
  have hi₂ : IsClosedMap i₂ := ((h₂.1.comp continuous_subtype_val).subtype_mk _).isClosedMap
  refine ⟨⟨fun y => v y.1, fun y => ?_⟩, ⟨Subtype.ext (funext hv₂), Subtype.ext (funext hv₁)⟩,
    fun b hb => Subtype.ext (funext fun y => ?_)⟩
  · filter_upwards [hi₁.eventually_nhds_fiber y (p := fun x => v (φ₁ x.1) =
        τ.sign y.1 (φ₁ x.1) • v y.1) (by rintro x rfl; exact h₁.eventually_eq hv₁ x),
      hi₂.eventually_nhds_fiber y (p := fun x => v (φ₂ x.1) =
        τ.sign y.1 (φ₂ x.1) • v y.1) (by rintro x rfl; exact h₂.eventually_eq hv₂ x)] with z k₁ k₂
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h z.1 z.2
    · obtain rfl : i₁ x = z := Subtype.ext hx
      exact k₁ x rfl
    · obtain rfl : i₂ x = z := Subtype.ext hx
      exact k₂ x rfl
  · obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h y.1 y.2
    · obtain rfl : i₁ x = y := Subtype.ext hx
      exact smul_left_cancel (σ₁ x.1) ((congrFun (congrArg Subtype.val hb.2) x).trans (hv₁ x).symm)
    · obtain rfl : i₂ x = y := Subtype.ext hx
      exact smul_left_cancel (σ₂ x.1) ((congrFun (congrArg Subtype.val hb.1) x).trans (hv₂ x).symm)

/-- Functions on two pieces of a space that are constant up to signs and agree where the pieces meet
are pullbacks of a unique function. -/
theorem existsUnique_pull_of_bijective (hf : Function.Injective f) {D : Set X₁}
    (h : Function.Bijective (Sum.elim (fun x : D => φ₁ x.1) φ₂)) (a₁ : τ₁.spinors p₁ E t)
    (a₂ : τ₂.spinors p₂ E t) (hD : ∀ x, x.1 ∉ D → ∃ y, φ₂ y.1 = φ₁ x.1 ∧
      σ₂ y.1 • a₂.1 y = σ₁ x.1 • a₁.1 x) :
    ∃! b : τ.spinors p E (f t), h₂.pull hp₂ t b = a₂ ∧ h₁.pull hp₁ t b = a₁ := by
  refine existsUnique_pull h₁ h₂ hp₁ hp₂ a₁ a₂ (fun y hy => ?_) fun y hy => ?_ <;>
    obtain ⟨x | x, rfl⟩ := h.2 y
  · exact .inl ⟨⟨x, hf ((hp₁ x).symm.trans hy)⟩, rfl⟩
  · exact .inr ⟨⟨x, hf ((hp₂ x).symm.trans hy)⟩, rfl⟩
  · refine ⟨σ₁ x.1 • a₁.1 ⟨x.1, hf ((hp₁ x).symm.trans hy)⟩, fun z hz => ?_, fun z hz =>
      (Sum.inr_ne_inl (h.1 (a₁ := .inr z.1) (a₂ := .inl x) hz)).elim⟩
    by_cases hzD : z.1 ∈ D
    · cases Sum.inl.inj (h.1 (a₁ := .inl ⟨z.1, hzD⟩) (a₂ := .inl x) hz)
      rfl
    · obtain ⟨w, hw, -⟩ := hD z hzD
      exact (Sum.inr_ne_inl (h.1 (a₁ := .inr w.1) (a₂ := .inl x) (hw.trans hz))).elim
  · refine ⟨σ₂ x • a₂.1 ⟨x, hf ((hp₂ x).symm.trans hy)⟩, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨w, hw, e⟩ := hD z fun hzD =>
        Sum.inl_ne_inr (h.1 (a₁ := .inl ⟨z.1, hzD⟩) (a₂ := .inr x) hz)
      cases Sum.inr.inj (h.1 (a₁ := .inr w.1) (a₂ := .inr x) (hw.trans hz))
      exact e.symm
    · cases Sum.inr.inj (h.1 (a₁ := .inr z.1) (a₂ := .inr x) hz)
      rfl

theorem existsUnique_pull_of_union (hf : Function.Injective f)
    (h : Function.Bijective (Sum.elim φ₂ φ₁)) (a₁ : τ₁.spinors p₁ E t) (a₂ : τ₂.spinors p₂ E t) :
    ∃! b : τ.spinors p E (f t), h₂.pull hp₂ t b = a₂ ∧ h₁.pull hp₁ t b = a₁ := by
  refine existsUnique_pull_of_bijective h₁ h₂ hp₁ hp₂ hf (D := univ) ?_ a₁ a₂ fun x hx =>
    (hx trivial).elim
  exact (congrArg Function.Bijective (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp
    (h.comp (((Equiv.Set.univ X₁).sumCongr (.refl X₂)).trans (.sumComm _ _)).bijective)

theorem bijective_pull (h : BijOn φ₁ {x | p₁ x = t} {y | p y = f t}) :
    Function.Bijective (h₁.pull (E := E) hp₁ t) := by
  refine (Function.bijective_iff_existsUnique _).2 fun a => ?_
  refine (existsUnique_congr fun b => and_self_iff).1 (existsUnique_pull h₁ h₁ hp₁ hp₁ a a
    (fun y hy => .inl (Subtype.exists.2 ?_)) fun y hy => ?_)
  · obtain ⟨x, hx, e⟩ := h.surjOn hy
    exact ⟨x, hx, e⟩
  · obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    have k (z : {x // p₁ x = t}) (hz : φ₁ z.1 = φ₁ x) : σ₁ z.1 • a.1 z = σ₁ x • a.1 ⟨x, hx⟩ := by
      cases h.injOn z.2 hx hz
      rfl
    exact ⟨_, k, k⟩

end FurtherNotions.SignSystem

end
