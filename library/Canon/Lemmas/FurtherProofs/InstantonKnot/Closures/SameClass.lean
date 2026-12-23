/-
Homotopic maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# Homotopic maps to the circle

Two maps to the circle have the same class on a set if they differ there by the exponential of a
function.  This is an equivalence relation, and the members of a continuous family on a compact
space have one class.

## Main results

* `InstantonKnot.SameClassOn.of_continuous`: continuous families.
-/

open Set Filter Topology

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set Y} {θ η ζ : Y → ℂ}

namespace SameClassOn

theorem refl (s : Set Y) (θ : Y → ℂ) : SameClassOn s θ θ :=
  ⟨0, continuousOn_const, fun y _ => by simp⟩

theorem symm (h : SameClassOn s θ η) : SameClassOn s η θ := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨-f, hf.neg, fun y hy => ?_⟩
  rw [h y hy, mul_assoc, ← Complex.exp_add]
  simp

theorem trans (h : SameClassOn s θ η) (h' : SameClassOn s η ζ) : SameClassOn s θ ζ := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  refine ⟨f + f', hf.add hf', fun y hy => ?_⟩
  rw [h' y hy, h y hy, mul_assoc, ← Complex.exp_add]
  simp [add_mul]

theorem mono {t : Set Y} (h : SameClassOn s θ η) (ht : t ⊆ s) : SameClassOn t θ η := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf.mono ht, fun y hy => h y (ht hy)⟩

theorem comp {t : Set X} (h : SameClassOn s θ η) {g : X → Y} (hg : ContinuousOn g t)
    (ht : MapsTo g t s) : SameClassOn t (θ ∘ g) (η ∘ g) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f ∘ g, hf.comp hg ht, fun y hy => h _ (ht hy)⟩

theorem congr {θ' η' : Y → ℂ} (h : SameClassOn s θ η) (hθ : EqOn θ θ' s) (hη : EqOn η η' s) :
    SameClassOn s θ' η' := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun y hy => by rw [← hη hy, ← hθ hy, h y hy]⟩

/-- Turning a map does not change its class. -/
theorem const_mul {z : ℂ} (hz : ‖z‖ = 1) (s : Set Y) (θ : Y → ℂ) :
    SameClassOn s θ fun y => z * θ y := by
  refine ⟨fun _ => Complex.arg z, continuousOn_const, fun y _ => ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  rw [h, mul_comm]

/-- The members of a continuous family of maps from a compact space to the circle have one class. -/
theorem of_continuous [PreconnectedSpace X] [CompactSpace Y] {F : X → Y → ℂ}
    (hF : Continuous fun p : X × Y => F p.1 p.2) (h1 : ∀ x y, ‖F x y‖ = 1) (x x' : X) :
    SameClassOn univ (F x) (F x') := by
  have hsymm : Std.Symm fun x x' => SameClassOn univ (F x) (F x') := ⟨fun _ _ h => h.symm⟩
  refine PreconnectedSpace.induction₂ (fun x x' => SameClassOn univ (F x) (F x')) (fun x => ?_)
    ⟨fun _ _ _ h h' => h.trans h'⟩ x x'
  have h0 (x') : Continuous fun y => F x' y * (starRingEnd ℂ) (F x y) :=
    (hF.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_conj.comp (hF.comp (continuous_const.prodMk continuous_id)))
  have h2 : ∀ᶠ x' in 𝓝 x, ∀ y ∈ (univ : Set Y), 0 < (F x' y * (starRingEnd ℂ) (F x y)).re := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine ContinuousAt.eventually_lt continuousAt_const (Complex.continuous_re.comp
      (hF.mul (Complex.continuous_conj.comp
        (hF.comp (continuous_const.prodMk continuous_snd))))).continuousAt ?_
    show 0 < (F x y * (starRingEnd ℂ) (F x y)).re
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  filter_upwards [h2] with x' hx'
  refine ⟨fun y => Complex.arg (F x' y * (starRingEnd ℂ) (F x y)), fun y hy => ?_, fun y _ => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => F x' y * (starRingEnd ℂ) (F x y))
      (Complex.continuousAt_arg (Or.inl (hx' y hy))) (h0 x').continuousAt).continuousWithinAt
  · have h3 := Complex.norm_mul_exp_arg_mul_I (F x' y * (starRingEnd ℂ) (F x y))
    rw [norm_mul, RCLike.norm_conj, h1, h1, mul_one, Complex.ofReal_one, one_mul] at h3
    rw [h3, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num

/-- Composites with homotopic maps have one class. -/
theorem of_homotopic [CompactSpace X] {f g : C(X, Y)} (h : f.Homotopic g) (hθ : Continuous θ)
    (h1 : ∀ y, ‖θ y‖ = 1) : SameClassOn univ (θ ∘ f) (θ ∘ g) := by
  obtain ⟨H⟩ := h
  exact (of_continuous (F := fun t x => θ (H (t, x))) (hθ.comp H.continuous) (fun _ _ => h1 _)
    0 1).congr (fun x _ => congrArg θ (H.map_zero_left x)) fun x _ => congrArg θ (H.map_one_left x)

end SameClassOn

end FurtherProofs.InstantonKnot
