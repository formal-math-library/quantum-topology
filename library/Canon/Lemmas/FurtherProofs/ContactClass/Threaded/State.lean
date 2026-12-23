/-
Compact sets that are threaded through an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Unfolded

/-!
# Threaded sets

Let `Γ` be a knot or a graph near one page of an open book, on which the angle is `± exp (i φ)` for
a small phase `φ`.  Up to an isotopy the part with the sign `-` consists of a *root*, where the
phase is zero, and of *chords*: arcs with a constant phase and both ends on the binding, which the
set crosses there.  The part with the sign `+` is not folded by the page turn.  Half twists along
the chords make the sign `+` everywhere off the root.

The framing of `Γ` is remembered by a field that moves `Γ` forward: off the binding it turns the
pages faster than the phase changes, and where `Γ` crosses the binding it runs along the binding.

## Main definitions

* `ContactClass.IsAcross π f x`: near the point `x` of the binding, `f` is a complex coordinate
  across the binding.
* `ContactClass.IsBindingVector o π x y`: the vector `y` is positive along the binding.
* `ContactClass.IsChord B π φ Γ c τ`: the curve `c` is a chord of phase `τ`.
* `ContactClass.IsThreaded B π v Γ T φ S c τ`: the set `Γ` is threaded with the root `T` and the
  chords `c k`.
* `ContactClass.IsForward o B π Γ φ N`: the field `N` moves the set `Γ` forward.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The complex function `f` has a regular zero at `x`, and near `x` it has the angle `π`. -/
structure IsAcross (π f : M → ℂ) (x : M) : Prop where
  /-- The function is smooth. -/
  contMDiffAt : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f x
  /-- The function vanishes. -/
  eq_zero : f x = 0
  /-- The zero is regular. -/
  surjective : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x)
  /-- The function has the given angle. -/
  eventually_eq : ∀ᶠ y in 𝓝 x, f y = ‖f y‖ * π y

/-- The vector `y` at the point `x` of the binding is tangent to the binding, and positive: with two
vectors across the binding that turn forward it makes a positive triple. -/
def IsBindingVector [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (π : M → ℂ) (x : M)
    (y : TangentSpace (𝓡 3) x) : Prop :=
  ∃ f, IsAcross π f x ∧ (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x y) = 0 ∧
    ∃ z w : TangentSpace (𝓡 3) x, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x z) = 1 ∧
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x w) = Complex.I ∧ IsPositiveTriple o x y z w

/-- The curve `c` on the unit interval is a *chord* of `Γ`: an embedded arc of the page of angle
`-exp (i τ)` with both ends on the binding, near which the phase is `τ` and `Γ` is the curve itself.
At its ends it crosses the binding into the positive part. -/
structure IsChord (B : Set M) (π : M → ℂ) (φ : M → ℝ) (Γ : Set M) (c : ℝ → M) (τ : ℝ) : Prop where
  /-- The chord is immersed. -/
  mfderiv_ne_zero : ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s ≠ 0
  /-- The chord is embedded. -/
  injOn : InjOn c (Icc 0 1)
  /-- The chord begins on the binding. -/
  apply_zero_mem : c 0 ∈ B
  /-- The chord ends on the binding. -/
  apply_one_mem : c 1 ∈ B
  /-- The chord lies in a page. -/
  page : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∉ B ∧ π (c s) = -Complex.exp (τ * Complex.I)
  /-- The ends are transverse to the binding. -/
  transverse : ∀ s : ℝ, s = 0 ∨ s = 1 → ∃ f, IsAcross π f (c s) ∧
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s (1 : ℝ))) ≠ 0
  /-- The phase is constant near the chord. -/
  phase_eq : ∀ᶠ x in 𝓝ˢ (c '' Icc 0 1), φ x = τ
  /-- The chord belongs to the set. -/
  subset : c '' Icc 0 1 ⊆ Γ
  /-- Near the chord the set is a smooth curve, which is positive beyond the ends. -/
  exists_nhds : ∃ η > 0, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (Ioo (-η) (1 + η)) ∧
    (∀ s ∈ Ioo (-η) 0 ∪ Ioo 1 (1 + η), c s ∈ positivePart B π φ Γ) ∧
    ∀ ε > 0, ∀ᶠ x in 𝓝ˢ (c '' Icc 0 1), x ∈ Γ → x ∈ c '' Ioo (-ε) (1 + ε)

/-- The compact set `Γ` is *threaded* through the open book with binding `B` and angle `π`, with the
phase `φ`, the root `T` and the chords `c k` of phases `τ k`, where `k` runs through `S`. -/
structure IsThreaded (B : Set M) (π : M → ℂ) (v : (x : M) → TangentSpace (𝓡 3) x) (Γ T : Set M)
    (φ : M → ℝ) {ι : Type*} (S : Finset ι) (c : ι → ℝ → M) (τ : ι → ℝ) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact Γ
  /-- The phase is smooth. -/
  contMDiffAt_phase : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ x
  /-- The phase is small. -/
  abs_phase_lt : ∀ x ∈ Γ, |φ x| < 1 / 2
  /-- The page turn keeps the phase. -/
  mfderiv_phase : ∀ x ∈ Γ, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (v x)) = 0
  /-- The positive part is not folded. -/
  isUnfolded : IsUnfolded v (positivePart B π φ Γ)
  /-- The chords are chords. -/
  isChord : ∀ k ∈ S, IsChord B π φ Γ (c k) (τ k)
  /-- The chords are disjoint. -/
  disjoint : (S : Set ι).PairwiseDisjoint fun k => c k '' Icc 0 1
  /-- The root is closed. -/
  isClosed_root : IsClosed T
  /-- The root belongs to the set. -/
  root_subset : T ⊆ Γ
  /-- The root has the phase zero. -/
  phase_root : ∀ᶠ x in 𝓝ˢ T, φ x = 0
  /-- The root lies in a page. -/
  root_page : ∀ x ∈ T, x ∈ B ∨ π x = -1
  /-- The root misses the chords. -/
  disjoint_root : ∀ k ∈ S, Disjoint (c k '' Icc 0 1) T
  /-- Everything else is positive. -/
  cover : ∀ x ∈ Γ, x ∈ T ∨ x ∈ positivePart B π φ Γ ∨ ∃ k ∈ S, x ∈ c k '' Icc 0 1

/-- Off the binding the angle of a threaded set is that of the phase or the opposite one. -/
theorem IsThreaded.eq_or_eq_neg {B : Set M} {π : M → ℂ} {v : (x : M) → TangentSpace (𝓡 3) x}
    {Γ T : Set M} {φ : M → ℝ} {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}
    (h : IsThreaded B π v Γ T φ S c τ) {x : M} (hx : x ∈ Γ) (hxB : x ∉ B) :
    π x = Complex.exp (φ x * Complex.I) ∨ π x = -Complex.exp (φ x * Complex.I) := by
  rcases h.cover x hx with h1 | h1 | ⟨k, hk, h1⟩
  · refine Or.inr ?_
    rw [(h.root_page x h1).resolve_left hxB, h.phase_root.self_of_nhdsSet x h1]
    simp
  · exact Or.inl h1.2.2
  · have hck := h.isChord k hk
    rw [hck.phase_eq.self_of_nhdsSet x h1]
    obtain ⟨s, hs, rfl⟩ := h1
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact absurd hck.apply_zero_mem hxB
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact absurd hck.apply_one_mem hxB
    · exact Or.inr (hck.page s ⟨hs0, hs1⟩).2

/-- The smooth field `N` moves the set `Γ` *forward*: off the binding the angle grows faster than
the phase, and at the points of `Γ` on the binding the field is positive along the binding. -/
structure IsForward [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (B : Set M)
    (π : M → ℂ) (Γ : Set M) (φ : M → ℝ) (N : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)
  /-- The angle grows faster than the phase. -/
  phase_lt : ∀ x ∈ Γ, x ∉ B → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (N x)) <
    (starRingEnd ℂ (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (N x))).im
  /-- On the binding the field is positive. -/
  isBindingVector : ∀ x ∈ Γ, x ∈ B → IsBindingVector o π x (N x)

end FurtherProofs.ContactClass
