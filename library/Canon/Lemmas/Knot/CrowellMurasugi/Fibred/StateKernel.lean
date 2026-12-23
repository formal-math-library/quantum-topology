/-
The kernel of the degree for an alternating diagram whose Seifert circles form a tree.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Crowell
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.KernelFG

/-!
# The degree kernel of an alternating state with a tree of Seifert circles

For a flat alternating state whose graph of Seifert circles has no cycle, balanced labels of the
edges in a group, equal along upper strands and generating, make the kernel of every homomorphism
to the integers that is `1` on all labels finitely generated
(`Knot.CrowellMurasugi.fg_ker_of_isAcyclic`).
-/

open Relation

namespace Knot.CrowellMurasugi

variable {X : Type*} [DecidableEq X] [Fintype X] {σ : Equiv.Perm (X × Bool)} {o : X → Bool}

/-- The Seifert circles of a flat, connected, alternating state form a tree as soon as their
graph has no cycle. -/
theorem isCircleTree_cycleEnd (halt : IsAlternatingState σ o) (hflat : IsFlat σ)
    (hconn : ∀ v w, EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w)
    (hacyclic : (circleGraph fun v : X × Bool => cycleEnd σ v.1 v.2).IsAcyclic) :
    IsCircleTree σ o fun v => cycleEnd σ v.1 v.2 := by
  refine ⟨fun x b => ?_, fun v w hvw => ?_, cycleEnd_ne halt, fun x y h1 h2 => ?_,
    fun x y h1 _ => ?_, hacyclic⟩
  · simpa [succ_univ_apply] using cycleEnd_succ (σ := σ) (x, b)
  · obtain ⟨n, hn⟩ :=
      (Quotient.exact hvw : (succ σ Finset.univ).SameCycle v w).exists_nat_pow_eq
    rw [← show ((succ σ Finset.univ) ^ n) v = w from hn]
    clear hn hvw
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail ?_
      rw [pow_succ', Equiv.Perm.mul_apply, succ_univ_apply]
  · exact (isCircleSystem halt hflat hconn).cut (cycleEnd σ x true) x y rfl h2.symm (by rw [h1])
  · obtain ⟨n, hn⟩ :=
      (Quotient.exact h1 : (succ σ Finset.univ).SameCycle (x, false) (y, false)).exists_nat_pow_eq
    have key : ∀ m : ℕ, (((succ σ Finset.univ) ^ m) (x, false)).2 =
        o (((succ σ Finset.univ) ^ m) (x, false)).1 ↔ false = o x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, upper_succ_univ_iff halt, ih]
    have := key n
    rw [hn] at this
    revert this
    cases o x <;> cases o y <;> simp

/-- **A tree of Seifert circles makes the kernel of the degree finitely generated.** -/
theorem fg_ker_of_isAcyclic {G : Type*} [Group G] (halt : IsAlternatingState σ o)
    (hflat : IsFlat σ) (hconn : ∀ v w, EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w)
    (hacyclic : (circleGraph fun v : X × Bool => cycleEnd σ v.1 v.2).IsAcyclic)
    (g : X × Bool → G) (hover : ∀ x, g (σ (x, o x)) = g (x, o x))
    (hvertex : ∀ x, g (x, false) * g (x, true) = g (σ (x, true)) * g (σ (x, false)))
    (hgen : Subgroup.closure (Set.range g) = ⊤) (φ : G →* Multiplicative ℤ)
    (hφ : ∀ v, φ (g v) = Multiplicative.ofAdd 1) : φ.ker.FG := by
  obtain ⟨W, S, N, E, h⟩ := exists_isPotential hflat g hvertex
  exact (isCircleTree_cycleEnd halt hflat hconn hacyclic).fg_ker h hover hconn hgen φ hφ

end Knot.CrowellMurasugi
