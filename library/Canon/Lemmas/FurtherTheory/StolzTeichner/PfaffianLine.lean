import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedFock
import Canon.Lemmas.FurtherTheory.StolzTeichner.FermionVacuum

/-!
# The Pfaffian line

In a fermionic twist the family of a closed surface over the point is a line, dual to the top
exterior power of the harmonic spinors: it is free on the vacuum that belongs to a basis of these.
Isometries act on it by the inverse of their determinant on the harmonic spinors.

## Main results

* `FurtherTheory.Fermion.relates_iff`: the forms that maps of bordisms relate.
* `FurtherTheory.Fermion.exists_isFreeOn`: the line of a closed surface.
* `FurtherTheory.Fermion.map_eq_smul`: the action of isometries.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

section Maps

variable {S' S : CSManifold.{u}} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S} {B' : Bordism Y₀' Y₁'}
  {B : Bordism Y₀ Y₁}

/-- Two closed spinors are equal if they are pullbacks of the same function along a germ. -/
theorem Bordism.eq_of_isPullback {φ : Germ B'.core B.core} {b : B.surface.total.functions ⊤}
    {a a' : B'.closedSpinors} (h : φ.IsPullback b a.1) (h' : φ.IsPullback b a'.1) : a = a' := by
  obtain ⟨W, hW, _, hB, e⟩ := h.exists_restrict_eq h'
  refine Subtype.ext (eq_of_locally_eq fun y _ => ?_)
  by_cases hy : y ∈ B'.core
  · exact ⟨W, hW, hB hy, e⟩
  · exact ⟨⟨B'.coreᶜ, B'.isClosed_core.isOpen_compl⟩, le_top, hy,
      (a.2.2 _ disjoint_compl_left).trans (a'.2.2 _ disjoint_compl_left).symm⟩

/-- If a map of bordisms pulls closed spinors back by the linear map `p`, then it relates a form to
those of which it is the composite with `p`. -/
theorem Fermion.relates_iff {f : Hom S' S} {φ : Bordism.Map f B' B}
    {p : B.closedSpinors →ₗ[ℂ] B'.closedSpinors} (hp : ∀ a, φ.onSurface.IsPullback a.1 (p a).1)
    {k : ℕ} {d : B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ} {d' : B'.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ} :
    Fermion.Relates φ d d' ↔ d = d'.compLinearMap p := by
  refine ⟨fun h => AlternatingMap.ext fun a => h a _ fun i => hp (a i), ?_⟩
  rintro rfl a a' h
  exact congrArg d' (funext fun i => Bordism.eq_of_isPullback (hp (a i)) (h i))

/-- If a map of a bordism to itself multiplies the closed spinors by `c`, then it divides the forms
on them by the power of `c`. -/
theorem Fermion.relates_iff_smul (φ : Bordism.Map (.id S) B B) {c : ℂ}
    (h : ∀ a ∈ B.closedSpinors, φ.onSurface.IsPullback a (c • a)) {k : ℕ}
    {d d' : B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ} : Fermion.Relates φ d d' ↔ d = c ^ k • d' := by
  refine (relates_iff (p := c • .id) fun a => h a a.2).trans (iff_of_eq (congrArg (d = ·) ?_))
  exact AlternatingMap.ext fun a => (d'.map_smul_univ (fun _ => c) a).trans (by simp)

end Maps

variable {S : CSManifold.{u}} {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (hS : S.IsPoint)
  {A₀ A₁ : Collar.OverPoint S} (B : Bordism.Over A₀ A₁) (F : Fermion T)
  [h₀ : IsEmpty A₀.1.core.space] [h₁ : IsEmpty A₁.1.core.space]

/-- The family of a closed surface over the point is free on the vacuum that belongs to a basis of
the closed spinors. -/
theorem Fermion.isFreeOn_vacuum {k : ℕ} (b : Basis (Fin k) ℂ B.closedSpinors)
    (hk : finrank ℂ B.closedSpinors = k) :
    (T.obj B).IsFreeOn (F.vacuum hS B k hk b.det) :=
  (F.isFockModule_vacuum hS hk).isFreeOn b

include F hS in
/-- The family of a closed surface over the point is a line, whose degree is the dimension of the
space of closed spinors. -/
theorem Fermion.exists_isFreeOn [Module.Finite ℂ B.closedSpinors] {k : ℕ}
    (hk : finrank ℂ B.closedSpinors = k) :
    ∃ e : (T.obj B).sections ⊤, (T.obj B).IsFreeOn e ∧ (T.obj B).HasDegree e k :=
  ⟨_, F.isFreeOn_vacuum hS B (finBasisOfFinrankEq ℂ _ hk) hk,
    ((F.isFockModule_vacuum hS hk).2.2.2.2.1 _).1⟩

include F hS in
/-- If a map of a closed surface to itself multiplies the closed spinors by `c`, then it multiplies
its line by the inverse of `c` for each dimension. -/
theorem Fermion.map_eq_smul [Module.Finite ℂ B.closedSpinors] (φ : Map (.id S) B B) {c : ℂ}
    (hc : c ≠ 0) (h : ∀ a ∈ B.closedSpinors, φ.onSurface.IsPullback a (c • a))
    (x : (T.obj B).sections ⊤) :
    (T.map φ).app ⊤ x = (c⁻¹ ^ finrank ℂ B.closedSpinors) • x := by
  let b := finBasis ℂ B.closedSpinors
  have h₁ := F.map_vacuum hS hS φ _ rfl rfl _ b.det ((Fermion.relates_iff_smul φ.toMap h).2 rfl)
  rw [map_smul] at h₁
  rw [inv_pow]
  exact (F.isFreeOn_vacuum hS B b rfl).app_eq_inv_smul (pow_ne_zero _ hc) h₁ x

end FurtherTheory

end
