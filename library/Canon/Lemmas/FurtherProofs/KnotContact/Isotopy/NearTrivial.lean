/-
Cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily

/-!
# Cobordisms near the trivial one

Two sequences of data with one limit are joined by cobordisms that tend to the trivial cobordism of
the limit.  As the covectors may be small or large where a disc lies, the structures have to
converge at all scales.

## Main definitions

* `KnotContact.TendstoAtScales A J`: convergence at all scales.
* `KnotContact.IsNearTrivial C R J₀`: cobordisms that tend to the trivial one.
* `KnotContact.ChordsTendsto c e`: chords that converge, by name.
* `KnotContact.Cobordism.Disc.IsStrip D a b`: strips between a chord above and one below.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

/-- The fields `A n` converge to `J` at all scales: also when the covectors are multiplied by any
positive numbers. -/
def TendstoAtScales (A : ℕ → Phase → Phase →L[ℝ] Phase) (J : Phase → Phase →L[ℝ] Phase) : Prop :=
  ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoSmoothlyOn univ punctured
    (fun n x => (fibreScaling (s n)⁻¹).comp
      ((A n (scaleFibre (s n) x)).comp (fibreScaling (s n)))) J

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}

/-- Cobordisms that tend to the trivial cobordism of `J₀`.  Their structures are those of the ends
up to covectors of length `2` and from covectors of length `3` on. -/
structure IsNearTrivial (C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)) (R : ℝ)
    (J₀ : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- The diffeomorphisms tend to the identity. -/
  tendsto_map : TendstoSmoothlyOn univ univ (fun n => ⇑(C n).map) id
  /-- The structures tend to `J₀`. -/
  tendsto_acs : TendstoAtScales (fun n => (C n).acs) J₀
  /-- The lower end is large. -/
  lower : ∀ n, ∀ x : Phase, x.2 ≠ 0 → ‖x.2‖ ≤ 2 → (C n).acs x = J n x
  /-- The upper end is large. -/
  upper : ∀ n, ∀ x : Phase, 3 ≤ ‖x.2‖ → (C n).acs x = pullBack (cotangentLift (C n).map) (J' n) x
  /-- The upper end begins at length `4`. -/
  ratio_eq : ∀ n, (C n).ratio = 4
  /-- Far away nothing changes. -/
  far : ∀ n, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → (C n).map x.1 = x.1 ∧
    ∀ v : Phase, (C n).acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))

/-- The chords of `K n`, `p n` are the chords `e n a`, which have names `a` and converge to the chords
`c a` of `K₀`, `p₀`.  They go between the same components, and those near nondegenerate chords have
the same degrees. -/
structure ChordsTendsto {K₀ : SpaceKnot} {p₀ : Space} {X : Type*} (c : X → LinkChord K₀ p₀)
    (e : ∀ n, X ≃ LinkChord (K n) (p n)) : Prop where
  /-- The points where they begin converge. -/
  start : ∀ a, Tendsto (fun n => (e n a).start) atTop (𝓝 (c a).start)
  /-- The lengths converge. -/
  length : ∀ a, Tendsto (fun n => (e n a).length) atTop (𝓝 (c a).length)
  /-- The degrees of nondegenerate chords agree. -/
  degree_eq : ∀ n a, (c a).IsNondegenerate → (e n a).degree = (c a).degree
  /-- Chords of the torus correspond. -/
  isPure_iff : ∀ n a, (e n a).IsPure ↔ (c a).IsPure
  /-- Chords to the torus from the fibre correspond. -/
  isToKnot_iff : ∀ n a, (e n a).IsToKnot ↔ (c a).IsToKnot
  /-- Chords from the torus to the fibre correspond. -/
  isFromKnot_iff : ∀ n a, (e n a).IsFromKnot ↔ (c a).IsFromKnot

/-- A disc of a cobordism with the chord `a` at infinity and one letter, the chord `b`. -/
def Cobordism.Disc.IsStrip {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
    {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc) (a : LinkChord K₁ p₁) (b : LinkChord K₀ p₀) :
    Prop :=
  D.top = a ∧ D.arity = 1 ∧ ∀ i, D.chord i = .inl b

end KnotContact

end
