/-
The universal property of the colimit of the cables of a framed link.
-/
import Canon.Models.FurtherNotions.ParallelBraids
import Canon.FurtherNotions.CableClass

/-!
# Maps out of the colimit of the cables

A linear map on the homologies of the cables of a framed link comes from a linear map on their
colimit if and only if it is invariant under braids of equally directed parallels and under annuli
with `N - 1` dots, and vanishes on the images of annuli with fewer dots; then it comes from exactly
one.

## Main results

* `FurtherNotions.cableColimit.existsUnique_iff`: this universal property.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric Lasagna

namespace FurtherNotions.cableColimit

variable {R : Type} [CommRing R] {N m : ℕ} {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {J : Finset (Fin m)} {α : Fin m → ℤ}

/-- **The universal property of the colimit of the cables.**  Let `f` be a linear map on the direct
sum of the homologies of the cables at the class `α`.  There is exactly one linear map on the
colimit that takes the class of each `v` to the value of `f` on `v` if and only if

* `f` takes the same value on `v` and on its image under the cobordism of every braid of equally
  directed parallels,
* `f` takes the same value on `v` and on its image under every annulus with `N - 1` dots that is born
  along a component with a handle,
* `f` vanishes on the images of `v` under these annuli with fewer dots. -/
theorem existsUnique_iff {M : Type*} [AddCommGroup M] [Module R M] (f : Sum K.1 T J α →ₗ[R] M) :
    (∃! φ : (⨁ p, cableColimit K T J α p) →ₗ[R] M, ∀ (k : Index J α) d v,
        φ (mk K T k.1 k.2.1 k.2.2 d v) = f (of K.1 T k d v)) ↔
      (∀ (k : Index J α) b E, IsParallelAction.KeepsSides b → E.IsBraid T b → ∀ d v,
        f (of K.1 T k (E.surface.degree N fun _ => d) (K.1.evaluate E (fun _ => d) fun _ => v)) =
          f (of K.1 T k d v)) ∧
      ∀ (k : Index J α) {i} (hi : i ∉ J) E, E.IsDottedAnnulus T i →
        (∀ x, K.1.IsDot x → ∀ {d} v, f (annulus K.1 k hi E x v) = f (of K.1 T k d v)) ∧
          ∀ {j : ℤ} (x : K.1.space roundUnknot (0, j)), j < (N : ℤ) - 1 →
            ∀ {d} (v : K.1.space (cable T k.1) d), f (annulus K.1 k hi E x v) = 0 := by
  have hint := isInternal_part K.1 T J α
  have hmk (k : Index J α) d v : DirectSum.coeLinearMap (part K.1 T J α)
      (mk K T k.1 k.2.1 k.2.2 d v) = Submodule.Quotient.mk (of K.1 T k d v) :=
    DirectSum.coeLinearMap_of (part K.1 T J α) _ _
  let c : Sum K.1 T J α →ₗ[R] ⨁ p, cableColimit K T J α p :=
    DirectSum.toModule R _ _ fun q => mk K T q.1.1 q.1.2.1 q.1.2.2 q.2
  have hc (k : Index J α) d v : c (of K.1 T k d v) = mk K T k.1 k.2.1 k.2.2 d v :=
    DirectSum.toModule_lof R (M := fun q : Index J α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2)
      (k, d) v
  have hcoe (y : Sum K.1 T J α) :
      DirectSum.coeLinearMap (part K.1 T J α) (c y) = Submodule.Quotient.mk y :=
    LinearMap.congr_fun (f := DirectSum.coeLinearMap (part K.1 T J α) ∘ₗ c)
      (g := Submodule.mkQ _) (DirectSum.linearMap_ext R fun ⟨k, d⟩ => LinearMap.ext fun v =>
        (congrArg _ (hc k d v)).trans (hmk k d v)) y
  have hrel (r : Sum K.1 T J α) (hr : r ∈ relators K.1 T J α) : c r = 0 :=
    hint.injective ((hcoe r).trans (((Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span hr)).trans (map_zero (DirectSum.coeAddMonoidHom _)).symm))
  have hφ (φ : (⨁ p, cableColimit K T J α p) →ₗ[R] M) : (∀ (k : Index J α) d v,
      φ (mk K T k.1 k.2.1 k.2.2 d v) = f (of K.1 T k d v)) ↔ φ ∘ₗ c = f := by
    refine ⟨fun h => DirectSum.linearMap_ext R fun ⟨k, d⟩ => LinearMap.ext fun v =>
      (congrArg φ (hc k d v)).trans (h k d v), fun h k d v => ?_⟩
    rw [← h, LinearMap.comp_apply, hc]
  constructor
  · rintro ⟨φ, h, -⟩
    obtain rfl := (hφ φ).1 h
    refine ⟨fun k b E hb hE d v => ?_, fun k i hi E hE => ⟨fun x hx d v => ?_, fun x hj d v => ?_⟩⟩
    · exact (congrArg φ (sub_eq_zero.1 ((map_sub c _ _).symm.trans (hrel _
        (Or.inl ⟨k, b, E, d, v, hb, hE, rfl⟩))))).symm
    · exact (congrArg φ (sub_eq_zero.1 ((map_sub c _ _).symm.trans (hrel _
        (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inl ⟨x, hx, rfl⟩⟩))))).symm
    · exact (congrArg φ (hrel _ (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inr ⟨_, x, hj, rfl⟩⟩))).trans
        (map_zero φ)
  · rintro ⟨h₁, h₂⟩
    have hf : Submodule.span R (relators K.1 T J α) ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro r (⟨k, b, E, d, v, hb, hE, rfl⟩ |
        ⟨k, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
      · exact (map_sub f _ _).trans (sub_eq_zero.2 (h₁ k b E hb hE d v).symm)
      · exact (map_sub f _ _).trans (sub_eq_zero.2 ((h₂ k hi E hE).1 x hx v).symm)
      · exact (h₂ k hi E hE).2 x hj v
    refine ⟨Submodule.liftQ _ f hf ∘ₗ DirectSum.coeLinearMap (part K.1 T J α), (hφ _).2
      (LinearMap.ext fun y => congrArg (Submodule.liftQ _ f hf) (hcoe y)), fun φ h => ?_⟩
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (DirectSum.coeLinearMap (part K.1 T J α) z)
    obtain rfl : c y = z := hint.injective ((hcoe y).trans hy)
    exact (LinearMap.congr_fun ((hφ φ).1 h) y).trans
      (congrArg (Submodule.liftQ _ f hf) (hcoe y)).symm

end FurtherNotions.cableColimit
