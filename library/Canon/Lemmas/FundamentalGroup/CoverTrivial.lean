/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Homomorphisms that are trivial on the two sets of an open cover

Let a space be the union of two open path-connected subsets `U` and `V` whose intersection
need not be connected, and let `χ` be a homomorphism from its fundamental group at a point `w` of
`U ∩ V` to a commutative group. If `χ` is trivial on the loops inside `U`, on the loops inside `V`
and, for every point `x` of `U ∩ V`, on one loop that runs from `w` to `x` inside `U` and back
inside `V`, then `χ` is trivial.

## Main results

* `FundamentalGroup.monoidHom_eq_one_of_isOpen_union`: the triviality criterion.
-/

open Set unitInterval Topology

namespace FundamentalGroup

open VanKampen

variable {X : Type*} [TopologicalSpace X]

/-- The inverse of a class of paths followed by the class and then by another class is that
class. -/
private theorem symm_trans_trans {a b c : X} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) : γ.symm.trans (γ.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The class of the loop obtained from a path by joining its end points to the base point. -/
private theorem mk_conjLoop {w : X} (η : ∀ x : X, Path w x) {a b : X} (p : Path a b) :
    Path.Homotopic.Quotient.mk (conjLoop η p) =
      (Path.Homotopic.Quotient.mk (η a)).trans ((Path.Homotopic.Quotient.mk p).trans
        (Path.Homotopic.Quotient.mk (η b)).symm) := by
  rw [conjLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

/-- **The Seifert-van Kampen theorem, triviality form, for a cover whose overlap need not be
connected.**  Let the space `X` be the union of two open path-connected subsets `U` and `V`, let
`w` be a point of `U ∩ V`, and let `χ` be a homomorphism from the fundamental group of `X` at `w`
to a commutative group. If `χ` is trivial on the loops at `w` inside `U`, on the loops at `w`
inside `V` and, for every point `x` of `U ∩ V`, on one loop that runs from `w` to `x` inside `U`
and back inside `V`, then `χ` is trivial. -/
theorem monoidHom_eq_one_of_isOpen_union {X : Type*} [TopologicalSpace X] {A : Type*}
    [CommGroup A] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU0 : IsPathConnected U) (hV0 : IsPathConnected V) {w : X} (hwU : w ∈ U) (hwV : w ∈ V)
    (χ : FundamentalGroup X w →* A)
    (hχU : ∀ ℓ : Path w w, (∀ t, ℓ t ∈ U) → χ (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1)
    (hχV : ∀ ℓ : Path w w, (∀ t, ℓ t ∈ V) → χ (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1)
    (hχ : ∀ x ∈ U ∩ V, ∃ p p' : Path w x, (∀ t, p t ∈ U) ∧ (∀ t, p' t ∈ V) ∧
      χ (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm))) = 1) :
    χ = 1 := by
  -- paths from the base point inside `U` and inside `V`, which differ by loops in the kernel
  have hex : ∀ x : X, ∃ p p' : Path w x, (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p' t ∈ V) ∧
      χ (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm))) = 1 := by
    intro x
    have hself : ∀ p : Path w x,
        χ (fromPath (Path.Homotopic.Quotient.mk (p.trans p.symm))) = 1 := by
      intro p
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm]
      exact map_one χ
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · obtain ⟨p, p', hp, hp', h⟩ := hχ x ⟨hxU, hxV⟩
        exact ⟨p, p', fun _ => hp, fun _ => hp', h⟩
      · have hj : JoinedIn U w x := hU0.joinedIn w hwU x hxU
        exact ⟨hj.somePath, hj.somePath, fun _ t => hj.somePath_mem t, fun h => absurd h hxV,
          hself _⟩
    · have hxV : x ∈ V := by
        have : x ∈ U ∪ V := by rw [hUV]; trivial
        exact this.resolve_left hxU
      have hj : JoinedIn V w x := hV0.joinedIn w hwV x hxV
      exact ⟨hj.somePath, hj.somePath, fun h => absurd h hxU, fun _ t => hj.somePath_mem t,
        hself _⟩
  choose η η' hηU hη'V hηη' using hex
  -- the function on paths induced by `χ`
  let Ψ : ∀ a b : X, Path a b → A := fun a b p =>
    χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η p)))
  have hΨ2 : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q := by
    intro a b c p q
    change χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η (p.trans q)))) =
      χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η p))) *
        χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η q)))
    rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
    exact congrArg (fun c => χ c)
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _))
  have hΨ3 : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q := by
    intro a b p q hpq
    exact congrArg (fun c => χ (fromPath c))
      (Path.Homotopic.Quotient.eq.2
        ((Path.Homotopic.refl _).hcomp (hpq.hcomp (Path.Homotopic.refl _))))
  have hΨ1 : ∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) →
      Ψ _ _ p = (fun (_ _ : X) (_ : Path _ _) => (1 : A)) a b p := by
    intro a b p hp
    rcases hp with hp | hp
    · exact hχU _ (conjLoop_mem (fun x hx => hηU x hx) hp)
    · have ha : a ∈ V := by simpa using hp 0
      have hb : b ∈ V := by simpa using hp 1
      have hL : χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η' p))) = 1 :=
        hχV _ (conjLoop_mem (fun x hx => hη'V x hx) hp)
      have hb' : χ (fromPath (Path.Homotopic.Quotient.mk ((η' b).trans (η b).symm))) = 1 := by
        have e : fromPath (Path.Homotopic.Quotient.mk ((η' b).trans (η b).symm)) *
            fromPath (Path.Homotopic.Quotient.mk ((η b).trans (η' b).symm)) = 1 := by
          rw [FundamentalGroup.mul_def, FundamentalGroup.one_def]
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]
          rw [symm_trans_trans, Path.Homotopic.Quotient.trans_symm]
        have e' := congrArg χ e
        rwa [map_mul, hηη' b, mul_one, map_one] at e'
      have key : fromPath (Path.Homotopic.Quotient.mk (conjLoop η p)) =
          fromPath (Path.Homotopic.Quotient.mk ((η' b).trans (η b).symm)) *
            fromPath (Path.Homotopic.Quotient.mk (conjLoop η' p)) *
              fromPath (Path.Homotopic.Quotient.mk ((η a).trans (η' a).symm)) := by
        rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, mk_conjLoop, mk_conjLoop]
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
        rw [symm_trans_trans, symm_trans_trans]
      change χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η p))) = 1
      rw [key, map_mul, map_mul, hb', hL, hηη' a, mul_one, mul_one]
  have key := fun (l : Path w w) =>
    extension_unique hU hV hUV hΨ2 hΨ3 (Φ := fun (_ _ : X) (_ : Path _ _) => (1 : A))
      (fun _ _ => (mul_one 1).symm) (fun _ _ _ => rfl) hΨ1 l
  refine MonoidHom.ext fun c => ?_
  induction c using Quotient.inductionOn with | _ l =>
  change χ (fromPath (Path.Homotopic.Quotient.mk l)) = 1
  have e : fromPath (Path.Homotopic.Quotient.mk (conjLoop η l)) =
      (fromPath (Path.Homotopic.Quotient.mk (η w)))⁻¹ *
        fromPath (Path.Homotopic.Quotient.mk l) *
          fromPath (Path.Homotopic.Quotient.mk (η w)) := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      mk_conjLoop]
  have e' := key l
  change χ (fromPath (Path.Homotopic.Quotient.mk (conjLoop η l))) = 1 at e'
  rw [e, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left] at e'
  exact e'

end FundamentalGroup
