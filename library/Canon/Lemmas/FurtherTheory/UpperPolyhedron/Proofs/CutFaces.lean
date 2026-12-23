/-
The faces of the upper polyhedron of a fully cut system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Primed
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Sphere

/-!
# The faces of the upper polyhedron under cuts

A cut of the white faces joins two faces of the upper polyhedron or splits one.  If the faces on the
surface above are as many as a sphere has room for, no cut splits one: then these faces are the
cycles of the walk round the upper polyhedron, and the polyhedron is connected.

## Main definitions

* `FurtherTheory.IsWalkCut`: a cut of a white face.

## Main results

* `FurtherTheory.exists_setoid_of_cuts`: what the cuts join.
* `FurtherTheory.setoid_eq_of_cuts`: the faces of the upper polyhedron.
-/

open Equiv Equiv.Perm Relation CombinatorialMapB
open SkeinStructure.Guts

namespace FurtherTheory

variable {S γ : Type*} [DecidableEq S] {σ₀ σ τ ρ : Perm S} {lo : S → γ}

/-- A cut of a white face of the walk `σ` between two edges at one circle. -/
def IsWalkCut (lo : S → γ) (σ σ' : Perm S) : Prop :=
  ∃ p q, p ≠ q ∧ σ.SameCycle p q ∧ lo p = lo q ∧ σ' = swap p q * σ

variable [Finite S]

/-- Cuts keep a system primed. -/
theorem isPrimed_of_cuts (h₀ : IsPrimed σ₀ σ₀ τ lo) (h : ReflTransGen (IsWalkCut lo) σ₀ σ) :
    IsPrimed σ₀ σ τ lo := by
  induction h with
  | refl => exact h₀
  | tail _ hcut ih =>
    obtain ⟨p, q, hne, hpq, hlo, rfl⟩ := hcut
    exact (ih.swap hne hpq hlo).1

/-- A relation between the two points of a split that holds on the new cycles, circle by circle,
holds on the old ones. -/
theorem rel_of_split (h : IsPrimed σ₀ σ τ lo) {p q : S} (hne : p ≠ q) (hpq : σ.SameCycle p q)
    (hlo : lo p = lo q) {R : Setoid S} (hR : R p q)
    (hR' : ∀ x y, (swap p q * σ).SameCycle x y → lo x = lo y → R x y) {x y : S}
    (hxy : σ.SameCycle x y) (hl : lo x = lo y) : R x y := by
  obtain ⟨h', hn⟩ := h.swap hne hpq hlo
  set σ' := swap p q * σ
  -- a point on the vertex of `p` is on its cycle
  have key : ∀ u v w, σ.SameCycle u v → (σ' * τ).SameCycle u p → (σ' * τ).SameCycle v q →
      w = p ∨ w = q → σ.SameCycle w u := by
    intro u v w huv hu hv hw
    suffices hp : σ.SameCycle p u by
      rcases hw with rfl | rfl
      exacts [hp, hpq.symm.trans hp]
    by_contra hp
    have e : σ'.SameCycle u v := sameCycle_swap_mul_of_not hpq hp huv
    have e' : pieces σ' τ u v := (le_sup_left : SameCycle.setoid σ' ≤ _) e
    exact hn ((pieces σ' τ).trans' ((pieces σ' τ).symm' (h'.vertices.le hu).2)
      ((pieces σ' τ).trans' e' (h'.vertices.le hv).2))
  have hrel : ∀ u w, σ.SameCycle w u → (σ' * τ).SameCycle u w → R u w := fun u w hwu huw =>
    hR' u w (h'.faces.ge ⟨(h.faces.le hwu.symm).1, (h'.vertices.le huw).2⟩) (h'.vertices.le huw).1
  have hv : (σ * τ).SameCycle x y := h.vertices.ge ⟨hl, (le_sup_left : _ ≤ pieces σ τ) hxy⟩
  rcases sameCycle_of_swap_mul (p := p) (q := q) _ le_rfl hv with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [← mul_assoc] at e
    exact hR' x y (h'.faces.ge ⟨(h.faces.le hxy).1, (h'.vertices.le e).2⟩) hl
  · rw [← mul_assoc] at e₁ e₂
    exact R.trans' (hrel x p (key x y p hxy e₁ e₂ (Or.inl rfl)) e₁) (R.trans' hR
      (R.symm' (hrel y q ((key x y q hxy e₁ e₂ (Or.inr rfl)).trans hxy) e₂)))
  · rw [← mul_assoc] at e₁ e₂
    exact R.trans' (hrel x q ((key y x q hxy.symm e₂ e₁ (Or.inr rfl)).trans hxy.symm) e₁)
      (R.trans' (R.symm' hR) (R.symm' (hrel y p (key y x p hxy.symm e₂ e₁ (Or.inl rfl)) e₂)))

/-- Joining two points to one class lowers the number of classes by one at most. -/
theorem card_quotient_le_sup_swap (M : Setoid S) (p q : S) :
    Nat.card (Quotient M) ≤ Nat.card (Quotient (M ⊔ SameCycle.setoid (swap p q))) + 1 := by
  have h₁ := Setoid.card_quotient_add_le_inf_add_sup M (SameCycle.setoid (swap p q))
  have h₂ : Nat.card (Quotient (M ⊓ SameCycle.setoid (swap p q))) ≤ Nat.card S :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have h₃ : Nat.card S ≤ Nat.card (Quotient (SameCycle.setoid (swap p q))) + 1 := by
    rw [← card_cycles_one (α := S)]
    by_cases hpq : p = q
    · rw [hpq, swap_self]
      exact Nat.le_succ _
    · rw [← card_cycles_swap_mul_of_not_sameCycle (1 : Perm S) (x := p) (y := q), mul_one]
      exact fun ⟨k, hk⟩ => hpq (by simpa using hk)
  omega

/-- **The faces of the upper polyhedron under cuts.**  Cuts of a primed system join the cycles of
`σ * ρ`, at most one pair at each cut, and so do the classes of any relation that holds on the first
cycles of `σ * ρ` and on the first cycles of `σ`, circle by circle. -/
theorem exists_setoid_of_cuts {C : Setoid S} (h₀ : IsPrimed σ₀ σ₀ τ lo)
    (hC : ∀ R : Setoid S, SameCycle.setoid (σ₀ * ρ) ≤ R →
      (∀ x y, σ₀.SameCycle x y → lo x = lo y → R x y) → C ≤ R)
    (h : ReflTransGen (IsWalkCut lo) σ₀ σ) :
    ∃ M : Setoid S, SameCycle.setoid (σ * ρ) ≤ M ∧
      (∀ R : Setoid S, M ≤ R → (∀ x y, σ.SameCycle x y → lo x = lo y → R x y) → C ≤ R) ∧
      Nat.card (Quotient (SameCycle.setoid (σ₀ * ρ))) + Nat.card (Quotient (SameCycle.setoid σ₀)) ≤
        Nat.card (Quotient M) + Nat.card (Quotient (SameCycle.setoid σ)) ∧
      (Nat.card (Quotient (SameCycle.setoid (σ₀ * ρ))) +
          Nat.card (Quotient (SameCycle.setoid σ₀)) =
        Nat.card (Quotient M) + Nat.card (Quotient (SameCycle.setoid σ)) →
        Nat.card (Quotient (SameCycle.setoid (σ * ρ))) ≤ Nat.card (Quotient M)) := by
  induction h with
  | refl => exact ⟨_, le_rfl, hC, le_rfl, fun _ => le_rfl⟩
  | tail h hcut ih =>
    have hσ := isPrimed_of_cuts h₀ h
    obtain ⟨M, h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨p, q, hne, hpq, hlo, rfl⟩ := hcut
    have hM := card_quotient_le_sup_swap M p q
    have hF := card_cycles_swap_mul_of_sameCycle _ hpq hne
    refine ⟨M ⊔ SameCycle.setoid (swap p q), ?_, fun R hMR hR => ?_, by omega, fun he => ?_⟩
    · rw [mul_assoc]
      exact (sameCycle_setoid_mul_le _ _).trans (sup_comm (SameCycle.setoid (swap p q)) M ▸
        sup_le_sup_left h₁ _)
    · exact h₂ R (le_sup_left.trans hMR) fun x y hxy hl => rel_of_split hσ hne hpq hlo
        (hMR ((le_sup_right : SameCycle.setoid (swap p q) ≤ M ⊔ _) ⟨1, by simp⟩)) hR hxy hl
    · have hno : ¬M p q := fun h => by
        have : M ⊔ SameCycle.setoid (swap p q) = M := sup_eq_left.2
          (sameCycle_setoid_le_of_step _ _ fun x => by
            rw [swap_apply_def]
            split_ifs with e e'
            exacts [e ▸ h, e' ▸ M.symm' h, M.refl' x])
        rw [this] at he
        omega
      have hj := card_cycles_swap_mul_of_not_sameCycle _ fun e => hno (h₁ e)
      rw [← mul_assoc] at hj
      have := h₄ (by omega)
      omega

/-- **The faces of the upper polyhedron of a fully cut system.**  If a relation that the cuts do not
leave has no more classes than a sphere has room for, it has as many, its classes are the cycles of
`σ * ρ`, and the polyhedron is connected. -/
theorem setoid_eq_of_cuts [Nonempty S] {C : Setoid S} (h₀ : IsPrimed σ₀ σ₀ τ lo)
    (hC : ∀ R : Setoid S, SameCycle.setoid (σ₀ * ρ) ≤ R →
      (∀ x y, σ₀.SameCycle x y → lo x = lo y → R x y) → C ≤ R)
    (h : ReflTransGen (IsWalkCut lo) σ₀ σ)
    (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b) (hg : IsGenusZero σ₀ ρ)
    (hle : SameCycle.setoid (σ * ρ) ≤ C)
    (hcard : Nat.card (Quotient C) + Nat.card (Quotient (SameCycle.setoid σ)) +
      Nat.card (Quotient (SameCycle.setoid ρ)) ≤ Nat.card S + 2) :
    C = SameCycle.setoid (σ * ρ) ∧ SameCycle.setoid σ ⊔ SameCycle.setoid ρ = ⊤ ∧
      Nat.card (Quotient C) + Nat.card (Quotient (SameCycle.setoid σ)) +
        Nat.card (Quotient (SameCycle.setoid ρ)) = Nat.card S + 2 := by
  obtain ⟨M, h₁, h₂, h₃, h₄⟩ := exists_setoid_of_cuts h₀ hC h
  have hg' : IsGenusZero σ ρ := by
    clear h₀ h₁ h₂ h₃ h₄ hinj hle hcard
    induction h with
    | refl => exact hg
    | tail _ hcut ih =>
      obtain ⟨p, q, -, hpq, -, rfl⟩ := hcut
      exact ih.swap_mul hpq
  have hCM : C ≤ M := h₂ M le_rfl fun x y hxy hl => hinj x y hxy hl ▸ M.refl' x
  have hMC := Setoid.card_quotient_le_of_le hCM
  rw [isGenusZero_iff] at hg hg'
  have hpos : 0 < Nat.card (Quotient (SameCycle.setoid σ₀ ⊔ SameCycle.setoid ρ)) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (Classical.arbitrary S)⟩, inferInstance⟩
  have hM : SameCycle.setoid (σ * ρ) = M := Setoid.eq_of_le_of_card_le h₁ (h₄ (by omega))
  have hCeq : C = SameCycle.setoid (σ * ρ) := le_antisymm (hM ▸ hCM) hle
  rw [← hCeq] at hg'
  have hpos' : 0 < Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid ρ)) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (Classical.arbitrary S)⟩, inferInstance⟩
  have hone : Nat.card (Quotient (SameCycle.setoid σ ⊔ SameCycle.setoid ρ)) ≤ 1 := by omega
  have := Finite.card_le_one_iff_subsingleton.1 hone
  exact ⟨hCeq, eq_top_iff.2 fun x y _ => Quotient.exact (Subsingleton.elim _ _), by omega⟩

end FurtherTheory
