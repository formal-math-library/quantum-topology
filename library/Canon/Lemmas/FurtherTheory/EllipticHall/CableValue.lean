/-
The iterated cablings are given by the representation and the ray maps.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists

/-!
# The value of an iterated cabling

There is at most one representation of Schiffmann and Vasserot for given parameters, so an iterated
cabling is composed of the maps `f ↦ ρ (ι_x f) 1` of any representation `ρ` and any ray maps `ι_x`.

## Main results

* `FurtherTheory.eq_of_isMacdonaldRepresentation`: two representations are equal.
* `FurtherTheory.isCableValue_iff`: the value of an iterated cabling.
* `FurtherTheory.existsUnique_isCableValue`: there is exactly one.
-/

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra SkeinStructure

variable {K : Type*} [Field K] {q t : K}
  {ρ ρ' : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- Two representations with the same parameters are equal. -/
theorem eq_of_isMacdonaldRepresentation (h : IsMacdonaldRepresentation q t ρ)
    (h' : IsMacdonaldRepresentation q t ρ') : ρ = ρ' := by
  obtain ⟨_, hqt⟩ := h.independent
  exact (existsUnique_isMacdonaldRepresentation hqt).unique h h'

/-- Ray maps may be chosen for all vectors of the half plane. -/
theorem exists_isRayMap (h : IsMacdonaldRepresentation q t ρ) (c : ℕ → K) :
    ∃ φ : Index → MvPolynomial ℕ K →ₐ[K] nonnegative q t,
      ∀ x : Index, 0 ≤ (x : ℤ × ℤ).1 → IsRayMap c x (φ x) := by
  obtain ⟨_, -⟩ := h.independent
  have key : ∀ x : Index, ∃ φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t,
      0 ≤ (x : ℤ × ℤ).1 → IsRayMap c x φ := fun x => by
    by_cases hx : 0 ≤ (x : ℤ × ℤ).1
    · obtain ⟨φ, hφ, -⟩ := existsUnique_isRayMap h.not_root c x hx
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨(Algebra.ofId K _).comp (MvPolynomial.aeval 0), fun h => absurd h hx⟩
  exact ⟨fun x => (key x).choose, fun x => (key x).choose_spec⟩

/-- An iterated cabling is composed of the maps `f ↦ ρ (ι_x f) 1` of any representation `ρ` and any
ray maps `ι_x`. -/
theorem isCableValue_iff (h : IsMacdonaldRepresentation q t ρ) {xs : List Index}
    (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1)
    {φ : Index → MvPolynomial ℕ K →ₐ[K] nonnegative q t}
    (hφ : ∀ x ∈ xs, IsRayMap (fun k => q⁻¹ ^ k - 1) x (φ x)) {f g : MvPolynomial ℕ K} :
    IsCableValue q t xs f g ↔ g = xs.foldr (fun x G => ρ (φ x G) 1) f := by
  obtain ⟨_, -⟩ := h.independent
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.1 hxs
    obtain ⟨hφx, hφ⟩ := List.forall_mem_cons.1 hφ
    refine ⟨?_, fun hg => ⟨hx.1, hx.2, ρ, φ x, _, h, hφx, (ih hxs hφ).2 rfl, hg⟩⟩
    rintro ⟨-, -, ρ', ι, G, hρ', hι, hG, rfl⟩
    rw [eq_of_isMacdonaldRepresentation hρ' h, (ih hxs hφ).1 hG,
      (existsUnique_isRayMap h.not_root _ x hx.1.le).unique hι hφx]
    rfl

/-- An iterated cabling along primitive vectors has exactly one value. -/
theorem existsUnique_isCableValue (h : IsMacdonaldRepresentation q t ρ) {xs : List Index}
    (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1) (f : MvPolynomial ℕ K) :
    ∃! g, IsCableValue q t xs f g := by
  obtain ⟨φ, hφ⟩ := exists_isRayMap h fun k => q⁻¹ ^ k - 1
  simp only [isCableValue_iff h hxs fun x hx => hφ x (hxs x hx).1.le, existsUnique_eq]

end FurtherTheory
