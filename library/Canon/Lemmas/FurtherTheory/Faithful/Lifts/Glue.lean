/-
Gluing of local isomorphisms of circle bundles over a map of the base.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.FlatSection
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.FreeCircle

/-!
# Gluing of local isomorphisms of circle bundles

## Main results

* `FurtherTheory.Faithful.exists_glued_lift`: over a compact space whose flat circle bundles are
  trivial, local isomorphisms of two circle bundles over a map of the base that differ by locally
  constant rotations can be glued.
-/

open Set Filter Topology

namespace FurtherTheory.Faithful

variable {T T' M : Type*} [MulAction Circle T] [MulAction Circle T'] [TopologicalSpace M]
  {π : T → M} {π' : T' → M} {φ : M → M}

/-- Two elements of the circle that take a point to the same point are equal. -/
theorem circle_eq_of_smul_eq (hf : ∀ (c : Circle) (p : T), c • p = p → c = 1) {c c' : Circle}
    {p : T} (h : c • p = c' • p) : c = c' :=
  (inv_mul_eq_one.1 (hf (c'⁻¹ * c) p (by rw [mul_smul, h, inv_smul_smul]))).symm

/-- **Gluing of local isomorphisms.**  Over a compact space whose flat circle bundles are trivial,
local isomorphisms of two circle bundles over a map of the base that differ by locally constant
rotations agree near every point up to such a rotation with one isomorphism. -/
theorem exists_glued_lift [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    (hM : IsFlatAcyclic Circle (univ : Set M)) (hs : Function.Surjective π)
    (hs' : Function.Surjective π') (hp : ∀ p q, π p = π q ↔ ∃ c : Circle, c • p = q)
    (hp' : ∀ p q, π' p = π' q ↔ ∃ c : Circle, c • p = q)
    (hf : ∀ (c : Circle) (p : T), c • p = p → c = 1)
    (hf' : ∀ (c : Circle) (p : T'), c • p = p → c = 1) {O : M → Set M} (hO : ∀ m, IsOpen (O m))
    (hmO : ∀ m, m ∈ O m) {Ψ : M → T → T'}
    (hΨ : ∀ m (c : Circle) p, π p ∈ O m → Ψ m (c • p) = c • Ψ m p)
    (hΨπ : ∀ m p, π p ∈ O m → π' (Ψ m p) = φ (π p))
    (hΨΨ : ∀ m m', ∀ x ∈ O m ∩ O m', ∃ k : Circle, ∀ᶠ y in 𝓝 x, ∀ p, π p = y →
      Ψ m p = k • Ψ m' p) :
    ∃ Φ : T → T', (∀ (c : Circle) p, Φ (c • p) = c • Φ p) ∧ (∀ p, π' (Φ p) = φ (π p)) ∧
      ∀ m, ∃ k : Circle, ∀ᶠ y in 𝓝 m, ∀ p, π p = y → Φ p = k • Ψ m p := by
  choose s hs using hs
  choose s' hs' using hs'
  have hsmul : ∀ (c : Circle) p, π (c • p) = π p := fun c p => ((hp p _).2 ⟨c, rfl⟩).symm
  have hsmul' : ∀ (c : Circle) p, π' (c • p) = π' p := fun c p => ((hp' p _).2 ⟨c, rfl⟩).symm
  let β : M → M → Circle := fun m x => circlePhase (s' (φ x)) (Ψ m (s x))
  have hβ : ∀ m, ∀ x ∈ O m, β m x • s' (φ x) = Ψ m (s x) := fun m x hx =>
    circlePhase_smul ((hp' _ _).1 (by rw [hs', hΨπ m _ (by rwa [hs]), hs]))
  obtain ⟨b, hb⟩ := exists_flatSection hM hO hmO (β := β) fun m m' x hx => by
    obtain ⟨k, hk⟩ := hΨΨ m m' x hx
    have key : ∀ᶠ y in 𝓝 x, β m y / β m' y = k := by
      filter_upwards [hk, (hO m).mem_nhds hx.1, (hO m').mem_nhds hx.2] with y hy h1 h2
      rw [div_eq_iff_eq_mul]
      exact circle_eq_of_smul_eq hf' (p := s' (φ y))
        (by rw [hβ m y h1, mul_smul, hβ m' y h2, hy _ (hs y)])
    filter_upwards [key] with y hy
    rw [hy, key.self_of_nhds]
  have hphase : ∀ p, circlePhase (s (π p)) p • s (π p) = p := fun p =>
    circlePhase_smul ((hp _ _).1 (hs _))
  refine ⟨fun p => (circlePhase (s (π p)) p * b (π p)) • s' (φ (π p)), fun c p => ?_, fun p => ?_,
    fun m => ⟨b m / β m m, ?_⟩⟩
  · have h1 : circlePhase (s (π p)) (c • p) = c * circlePhase (s (π p)) p :=
      circle_eq_of_smul_eq hf (p := s (π p)) (by
        have h2 := hphase (c • p)
        rw [hsmul] at h2
        rw [h2, mul_smul, hphase])
    simp only [hsmul, h1, mul_assoc, mul_smul]
  · simp only [hsmul', hs']
  · filter_upwards [hb m m (hmO m), (hO m).mem_nhds (hmO m)] with y hy hym p hpy
    subst hpy
    have h1 : b (π p) = b m / β m m * β m (π p) := div_eq_iff_eq_mul.1 hy
    show (circlePhase (s (π p)) p * b (π p)) • s' (φ (π p)) = _
    rw [h1, ← mul_assoc, mul_smul, hβ m _ hym, mul_comm (circlePhase _ _), mul_smul,
      ← hΨ m _ _ (by rwa [hs]), hphase]

end FurtherTheory.Faithful
