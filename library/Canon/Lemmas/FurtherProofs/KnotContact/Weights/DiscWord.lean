/-
The word of a disc is the word of large half discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Substitution
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Unique

/-!
# The word of a disc

A disc with given classes carries on large half discs the word of these classes and of the letters
of its punctures.  A half disc has one word, so any other way to read a large half disc gives this
word.

## Main result

* `KnotContact.LinkCoordinates.HasClasses.arcWord_eq`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

variable {W : Type} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W}

/-- Punctures may be renamed. -/
theorem IsReading.reindex {ι ι' : Type*} {C : ℝ → (Fin 3 → ℝ) → Prop} {x : ι → ℝ}
    {left right : ι → Fin 3 → ℝ} {letter : ι → W} {a b : ℝ} {F : ℝ → (Fin 3 → ℝ) → W}
    (h : IsReading κ C x left right letter a b F) (σ : ι' ≃ ι) :
    IsReading κ C (fun i => x (σ i)) (fun i => left (σ i)) (fun i => right (σ i))
      (fun i => letter (σ i)) a b F where
  exists_mem t ht hx := h.exists_mem t ht (σ.forall_congr_right.1 hx)
  turn t ht hx := h.turn t ht (σ.forall_congr_right.1 hx)
  arc t ht hx := h.arc t ht (σ.forall_congr_right.1 hx)
  puncture i := h.puncture (σ i)

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The word of a half disc does not depend on the names of the punctures. -/
theorem Carries.reindex {ι ι' : Type*} {u : ℂ → Phase} {x : ι → ℝ} {e : ι → S.FramedChord}
    {letter : ι → W} {m r : ℝ} {c : S.FramedChord} {w : W} (h : S.Carries κ u x e letter m r c w)
    (σ : ι' ≃ ι) :
    S.Carries κ u (fun i => x (σ i)) (fun i => e (σ i)) (fun i => letter (σ i)) m r c w := by
  obtain ⟨G, F, hG, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨G, F, hG, fun z hz hr hx => h₁ z hz hr (σ.forall_congr_right.1 hx), h₂, fun i => h₃ (σ i),
    h₄.reindex σ, h₅⟩

/-- **The word on large half discs** is that of the disc. -/
theorem HasClasses.arcWord_eq {u : ℂ → Phase} {l : ℕ} {y : Fin l → ℝ} {f : Fin l → S.FramedChord}
    {c : S.FramedChord} {B : Fin (l + 1) → Fin 3 → ℤ} (hy : StrictMono y)
    (hu : S.IsFramedDisc u y f c) (hB : S.HasClasses u y f c B) {ι : Type} (σ : Fin l ≃ ι)
    {x : ι → ℝ} {e : ι → S.FramedChord} (hx : ∀ j, x (σ j) = y j) (he : ∀ j, e (σ j) = f j)
    (hκ : ∀ (n : ℤ) (w : W), Commute (κ (Multiplicative.ofAdd ![0, 0, n])) w)
    (hp : (∀ n : ℤ, κ (Multiplicative.ofAdd ![0, 0, n]) = 1) ∨
      ∀ t : ℝ, (∀ j, t ≠ y j) → (u t).1 ≠ p) {letter : ι → W} {w : W}
    (h : ∃ᶠ ρ in atTop, S.Carries κ u x e letter 0 ρ c w) :
    arcWord κ B (fun j => letter (σ j)) = w := by
  obtain rfl := funext hx
  obtain rfl := funext he
  obtain ⟨ρ, h₁, h₂, h₃⟩ := (h.and_eventually
    ((hB.eventually_carries hy hu κ _).and (eventually_ge_atTop 0))).exists
  exact h₂.eq h₃ hu hκ hp (h₁.reindex σ)

end LinkCoordinates

end KnotContact
