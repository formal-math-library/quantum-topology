/-
The matrix of a surface with one saddle is an edge matrix of a cube of circles.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceLocality
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# Surfaces with one saddle

A surface that has one saddle and is otherwise a product merges two circles or splits one, so its
matrix consists of the structure constants of the multiplication or of the comultiplication of
`ℤ[X]/(X²)`.

The same holds for every field theory whose matrix is a product over the components.

## Main results

* `KhovanovArc.prod_factor_eq_edgeCoeff`: the matrix of a surface with one saddle in such a theory.
* `KhovanovArc.surfaceCoeff_eq_edgeCoeff`: the matrix for `ℤ[X]/(X²)`.
-/

open Function KhovanovB.CubeCommutes

namespace KhovanovArc

section Surface

variable {X A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
  {f : X → A} {g : X → B} {π : X → K} {p q : X} {ι : A → K} {ο : B → K}

/-- The factors of a surface with one saddle, with the circles before it on the finer side.  Let a
component of genus `g` with `m` marked circles have the factor `φ g m`, which is one for a sphere
with one mark and zero for a sphere with none or two.  Then exactly one of the two circles of every
other component is marked, and the component of the saddle has its factor. -/
theorem prod_factor_refines [Fintype X] [DecidableEq A] {φ : ℕ → ℕ → ℤ} (hφ0 : φ 0 0 = 0)
    (hφ1 : φ 0 1 = 1) (hφ2 : φ 0 2 = 0) (h : Refines f g p q)
    (hf : Surjective f) (hg : Surjective g) (hπs : Surjective π)
    (hπ : ∀ x y, π x = π y ↔ g x = g y) (hι : ∀ x, ι (f x) = π x) (hο : ∀ x, ο (g x) = π x)
    (v : A → Bool) (w : B → Bool) :
    ∏ k, φ ((2 + (if π p = k then 1 else 0) -
          ((Finset.univ.filter fun a => ι a = k).card +
            (Finset.univ.filter fun b => ο b = k).card)) / 2)
        ((Finset.univ.filter fun a => ι a = k ∧ v a = true).card +
          (Finset.univ.filter fun b => ο b = k ∧ w b = true).card) =
      if ∀ z, f z ≠ f p → f z ≠ f q → v (f z) ≠ w (g z) then
        φ 0 ((v (f p)).toNat + (v (f q)).toNat + (w (g p)).toNat) else 0 := by
  classical
  have hB : ∀ x b, ο b = π x ↔ b = g x := fun x b => by
    obtain ⟨y, rfl⟩ := hg b
    rw [hο, hπ]
  have hfst : ∀ x, g x ≠ g p → ∀ a, ι a = π x ↔ a = f x := fun x hx a => by
    obtain ⟨y, rfl⟩ := hf a
    rw [hι, hπ, h.2.2]
    refine or_iff_left fun h' => hx ?_
    exact (h.coarse_eq_iff x).2 h'.2
  have hp : (Finset.univ.filter fun a => ι a = π p) = {f p, f q} := by
    ext a
    obtain ⟨y, rfl⟩ := hf a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hι, hπ, h.coarse_eq_iff]
  -- the component of the saddle
  have hsaddle : φ ((2 + (if π p = π p then 1 else 0) -
        ((Finset.univ.filter fun a => ι a = π p).card +
          (Finset.univ.filter fun b => ο b = π p).card)) / 2)
      ((Finset.univ.filter fun a => ι a = π p ∧ v a = true).card +
        (Finset.univ.filter fun b => ο b = π p ∧ w b = true).card) =
      φ 0 ((v (f p)).toNat + (v (f q)).toNat + (w (g p)).toNat) := by
    obtain ⟨hb1, hb2⟩ := card_filter_unique (hB p) w true
    have hv : (Finset.univ.filter fun a => ι a = π p ∧ v a = true).card =
        (v (f p)).toNat + (v (f q)).toNat := by
      rw [← Finset.filter_filter, hp, Finset.card_filter, Finset.sum_pair h.1]
      cases v (f p) <;> cases v (f q) <;> rfl
    rw [hv, hp, Finset.card_pair h.1, hb1, hb2, if_pos rfl]
    cases v (f p) <;> cases v (f q) <;> cases w (g p) <;> rfl
  -- the other components
  have hother : ∀ k ∈ Finset.univ.erase (π p),
      φ ((2 + (if π p = k then 1 else 0) -
          ((Finset.univ.filter fun a => ι a = k).card +
            (Finset.univ.filter fun b => ο b = k).card)) / 2)
        ((Finset.univ.filter fun a => ι a = k ∧ v a = true).card +
          (Finset.univ.filter fun b => ο b = k ∧ w b = true).card) =
      if ∀ z, π z = k → v (f z) ≠ w (g z) then 1 else 0 := by
    intro k hk
    obtain ⟨x, rfl⟩ := hπs k
    have hne : π x ≠ π p := Finset.ne_of_mem_erase hk
    have hgx : g x ≠ g p := fun e => hne ((hπ x p).2 e)
    obtain ⟨ha1, ha2⟩ := card_filter_unique (hfst x hgx) v true
    obtain ⟨hb1, hb2⟩ := card_filter_unique (hB x) w true
    rw [ha1, ha2, hb1, hb2, if_neg (Ne.symm hne)]
    have hall : (∀ z, π z = π x → v (f z) ≠ w (g z)) ↔ v (f x) ≠ w (g x) := by
      refine ⟨fun h' => h' x rfl, fun h' z hz => ?_⟩
      rwa [(hfst x hgx (f z)).1 ((hι z).trans hz), (hB x (g z)).1 ((hο z).trans hz)]
    rw [if_congr hall rfl rfl]
    cases v (f x) <;> cases w (g x)
    exacts [hφ0, hφ1, hφ1, hφ2]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π p)), hsaddle, Finset.prod_congr rfl hother,
    Finset.prod_boole]
  have hiff : (∀ k ∈ Finset.univ.erase (π p), ∀ z, π z = k → v (f z) ≠ w (g z)) ↔
      ∀ z, f z ≠ f p → f z ≠ f q → v (f z) ≠ w (g z) := by
    constructor
    · intro h' z hzp hzq
      refine h' (π z) (Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩) z rfl
      rcases (h.coarse_eq_iff z).1 ((hπ z p).1 e) with e' | e'
      · exact hzp e'
      · exact hzq e'
    · intro h' k hk z hz
      subst hz
      have hne : g z ≠ g p := fun e => Finset.ne_of_mem_erase hk ((hπ z p).2 e)
      exact h' z (fun e => hne ((h.coarse_eq_iff z).2 (Or.inl e)))
        fun e => hne ((h.coarse_eq_iff z).2 (Or.inr e))
  simp only [hiff, mul_ite, mul_one, mul_zero]

/-- **The matrix of a surface with one saddle** in a field theory for which a component of genus `g`
with `m` marked circles has the factor `φ g m`.  If `g` differs from `f` by merging or splitting at
`p` and `q`, the components between them, with one saddle in the component of `p`, have the matrix
of the multiplication or of the comultiplication that `φ` gives. -/
theorem prod_factor_eq_edgeCoeff [Fintype X] [DecidableEq A] [DecidableEq B] {φ : ℕ → ℕ → ℤ}
    (hφ0 : φ 0 0 = 0) (hφ1 : φ 0 1 = 1) (hφ2 : φ 0 2 = 0)
    (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g) (hπs : Surjective π)
    (hπ : ∀ x y, π x = π y ↔ Relation.EqvGen (fun u v => f u = f v ∨ g u = g v) x y)
    (hι : ∀ x, ι (f x) = π x) (hο : ∀ x, ο (g x) = π x) (ℓ : A → Bool) (ℓ' : B → Bool) :
    ∏ k, φ (genusOfSaddles ι ο (fun k => if π p = k then 1 else 0) k)
        ((Finset.univ.filter fun a => ι a = k ∧ ℓ a = true).card +
          (Finset.univ.filter fun b => ο b = k ∧ ℓ' b = false).card) =
      edgeCoeff f g p q (fun a b c => φ 0 (a.toNat + b.toNat + (!c).toNat))
        (fun a b c => φ 0 ((!b).toNat + (!c).toNat + a.toNat)) ℓ ℓ' := by
  rcases h with h | h
  · have hπg : ∀ x y, π x = π y ↔ g x = g y := fun x y => by
      rw [hπ]
      refine ⟨fun e => ?_, fun e => .rel _ _ (Or.inr e)⟩
      induction e with
      | rel u v e => exact e.elim h.of_fine_eq id
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    unfold genusOfSaddles edgeCoeff
    simp only [← Bool.not_eq_true']
    rw [prod_factor_refines hφ0 hφ1 hφ2 h hf hg hπs hπg hι hο ℓ fun b => !ℓ' b, if_neg h.1]
    have hc : (∀ z, f z ≠ f p → f z ≠ f q → ℓ (f z) ≠ !ℓ' (g z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) :=
      forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => by
        cases ℓ (f z) <;> cases ℓ' (g z) <;> simp
    simp only [hc]
  · have hπf : ∀ x y, π x = π y ↔ f x = f y := fun x y => by
      rw [hπ]
      refine ⟨fun e => ?_, fun e => .rel _ _ (Or.inl e)⟩
      induction e with
      | rel u v e => exact e.elim id h.of_fine_eq
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hswap : ∏ k, φ (genusOfSaddles ι ο (fun k => if π p = k then 1 else 0) k)
        ((Finset.univ.filter fun a => ι a = k ∧ ℓ a = true).card +
          (Finset.univ.filter fun b => ο b = k ∧ ℓ' b = false).card) =
        ∏ k, φ ((2 + (if π p = k then 1 else 0) -
            ((Finset.univ.filter fun b => ο b = k).card +
              (Finset.univ.filter fun a => ι a = k).card)) / 2)
          ((Finset.univ.filter fun b => ο b = k ∧ (!ℓ' b) = true).card +
            (Finset.univ.filter fun a => ι a = k ∧ ℓ a = true).card) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [genusOfSaddles, Bool.not_eq_true']
      exact congrArg₂ φ (congrArg (fun t => (2 + _ - t) / 2) (Nat.add_comm _ _))
        (Nat.add_comm _ _)
    rw [hswap, prod_factor_refines hφ0 hφ1 hφ2 h hg hf hπs hπf hο hι (fun b => !ℓ' b) ℓ]
    unfold edgeCoeff
    rw [if_pos h.2.1]
    have hc : (∀ z, g z ≠ g p → g z ≠ g q → (!ℓ' (g z)) ≠ ℓ (f z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) := by
      refine forall_congr' fun z => ?_
      rw [← h.2.1, ← and_imp, ← not_or, ← h.coarse_eq_iff]
      refine ⟨fun h' e _ => ?_, fun h' e => ?_⟩
      · have := h' e
        revert this
        cases ℓ (f z) <;> cases ℓ' (g z) <;> simp
      · rw [h' e e]
        cases ℓ (f z) <;> simp
    simp only [hc]

/-- **A surface with one saddle.**  If `g` differs from `f` by merging or splitting at `p` and
`q`, the components between them, with one saddle in the component of `p`, have the matrix of
the multiplication or of the comultiplication of `ℤ[X]/(X²)`. -/
theorem surfaceCoeff_eq_edgeCoeff [Fintype X] [DecidableEq A] [DecidableEq B]
    (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g) (hπs : Surjective π)
    (hπ : ∀ x y, π x = π y ↔ Relation.EqvGen (fun u v => f u = f v ∨ g u = g v) x y)
    (hι : ∀ x, ι (f x) = π x) (hο : ∀ x, ο (g x) = π x) (ℓ : A → Bool) (ℓ' : B → Bool) :
    surfaceCoeff ι ο (genusOfSaddles ι ο fun k => if π p = k then 1 else 0) ℓ ℓ' =
      edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' := by
  have hm : mulCoeff = fun a b c => pieceValue 0 (a.toNat + b.toNat + (!c).toNat) := by
    funext a b c
    revert a b c
    decide
  have hΔ : comulCoeff = fun a b c => pieceValue 0 ((!b).toNat + (!c).toNat + a.toNat) := by
    funext a b c
    revert a b c
    decide
  rw [hm, hΔ]
  exact prod_factor_eq_edgeCoeff rfl rfl rfl h hf hg hπs hπ hι hο ℓ ℓ'

end Surface

end KhovanovArc
