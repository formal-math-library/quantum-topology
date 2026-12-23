/-
Ribbon complexes and ribbon graphs with half-twisted edges.
-/
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Ribbon
import Canon.Published3.Combinatorics.TwistedRibbonGraph
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Ribbon complexes and ribbon graphs

The proof of the flyping theorem cuts a surface along arcs into oriented polygons, whose sides are
glued in pairs, each pair untwisted or with a half twist (`Canon.Flyping.Ribbon`).  The polygons are
the vertices of a ribbon graph with half-twisted edges, and their sides are its half-edges.

## Main results

* `Published3.Links.Ribbon.Describes`: the ribbon graph of a ribbon complex.
* `Published3.Links.Ribbon.agreement`: every ribbon complex has a ribbon graph, and every ribbon
  graph is that of exactly one ribbon complex, once its half-edges are named by the edge and one of
  its two ends.
* `Published3.Links.Ribbon.exists_naming`: the half-edges can be named in this way.
* `Published3.Links.Ribbon.switch_agreement`: turning over polygons is local switching.
-/

open Published3.Combinatorics

namespace Published3.Links.Ribbon

variable {A V : Type} [Finite A] [Finite V]

/-- The ribbon graph `G` describes the ribbon complex `R`: the half-edges are the sides of the
polygons, in the same cyclic order, the two sides of an arc are the ends of one edge, and this edge
is half-twisted when the arc is. -/
structure Describes (G : TwistedRibbonGraph V (A × Bool)) (R : Canon.Flyping.Ribbon A) : Prop where
  /-- The two sides of an arc are the ends of one edge. -/
  flip : ∀ h, G.flip h = (h.1, !h.2)
  /-- The sides follow each other round a polygon as the half-edges do at a vertex. -/
  next : G.next = R.next
  /-- The half-twisted arcs are the half-twisted edges. -/
  twisted : ∀ h, G.twisted h = R.twist h.1

/-- **Ribbon complexes.**  Every ribbon complex is described by a ribbon graph with half-twisted
edges.  Conversely, if the ends of every edge of a ribbon graph are named `(a, false)` and
`(a, true)`, then the ribbon graph describes exactly one ribbon complex. -/
theorem agreement :
    (∀ R : Canon.Flyping.Ribbon A, ∃ (V : Type) (_ : Finite V)
      (G : TwistedRibbonGraph V (A × Bool)), Describes G R) ∧
    ∀ G : TwistedRibbonGraph V (A × Bool), (∀ h, G.flip h = (h.1, !h.2)) → ∃! R, Describes G R := by
  constructor
  · intro R
    exact ⟨Quotient (Equiv.Perm.SameCycle.setoid R.next), inferInstance,
      { vert := Quotient.mk _
        flip := fun h => (h.1, !h.2)
        flip_flip := fun h => by simp
        flip_ne := fun h e => by simpa using congrArg Prod.snd e
        next := R.next
        vert_next := fun h => Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ h))
        exists_pow_next_eq := fun h h' e =>
          (Equiv.Perm.SameCycle.exists_pow_eq' (Quotient.exact e)).imp fun _ => And.right
        twisted := fun h => R.twist h.1
        twisted_flip := fun h => rfl }, fun _ => rfl, rfl, fun _ => rfl⟩
  · intro G hG
    have h : ∀ h, G.twisted h = G.twisted (h.1, false) := by
      rintro ⟨a, b⟩
      cases b
      · rfl
      · rw [← G.twisted_flip, hG]
        rfl
    refine ⟨⟨G.next, fun a => G.twisted (a, false)⟩, ⟨hG, rfl, h⟩, fun R hR => ?_⟩
    obtain ⟨n, t⟩ := R
    obtain rfl : G.next = n := hR.next
    exact congrArg _ (funext fun a => (hR.twisted (a, false)).symm)

/-- The ends of the edges of a ribbon graph can be named `(a, false)` and `(a, true)`. -/
theorem exists_naming {H : Type} [Finite H] (G : TwistedRibbonGraph V H) :
    ∃ (A : Type) (_ : Finite A) (e : H ≃ A × Bool), ∀ h, e (G.flip h) = ((e h).1, !(e h).2) := by
  classical
  let s : Setoid H := ⟨fun h h' => h' = h ∨ h' = G.flip h, fun h => Or.inl rfl,
    fun {h h'} e => by
      rcases e with rfl | rfl
      exacts [Or.inl rfl, Or.inr (G.flip_flip _).symm],
    fun {h h' h''} e e' => by
      rcases e with rfl | rfl <;> rcases e' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (G.flip_flip _)]⟩
  have hout : ∀ h : H, h = (Quotient.mk s h).out ∨ h = G.flip (Quotient.mk s h).out := fun h =>
    Quotient.mk_out (s := s) h
  have hflip : ∀ h : H, Quotient.mk s (G.flip h) = Quotient.mk s h := fun h =>
    Quotient.sound (s := s) (Or.inr (G.flip_flip h).symm)
  let e : H ≃ Quotient s × Bool :=
    { toFun := fun h => (Quotient.mk s h, decide (h ≠ (Quotient.mk s h).out))
      invFun := fun p => if p.2 then G.flip p.1.out else p.1.out
      left_inv := fun h => by
        by_cases h' : h = (Quotient.mk s h).out
        · simp [← h']
        · simp [h', (((hout h).resolve_left h')).symm]
      right_inv := fun p => by
        obtain ⟨a, b⟩ := p
        cases b
        · simp
        · simp [hflip, G.flip_ne] }
  refine ⟨Quotient s, inferInstance, e, fun h => Prod.ext (hflip h) ?_⟩
  show decide (G.flip h ≠ (Quotient.mk s (G.flip h)).out) = !decide (h ≠ (Quotient.mk s h).out)
  rw [hflip]
  rcases hout h with h' | h'
  · simp [← h', G.flip_ne]
  · have : G.flip h = (Quotient.mk s h).out := by
      conv_lhs => rw [h', G.flip_flip]
    have h2 : h ≠ (Quotient.mk s h).out := fun h3 => G.flip_ne h (this.trans h3.symm)
    simp [this, h2]

/-- **Turning over polygons.**  A choice of polygons of a ribbon complex is a choice of vertices of
its ribbon graph, and turning over these polygons is local switching at these vertices. -/
theorem switch_agreement {G : TwistedRibbonGraph V (A × Bool)} {R : Canon.Flyping.Ribbon A}
    (h : Describes G R) {g : A × Bool → Bool} (hg : Canon.Flyping.IsSide R.next g) :
    ∃ S : V → Bool, (∀ x, g x = S (G.vert x)) ∧ Describes (G.switch S) (R.switch g hg) := by
  have hpow : ∀ (n : ℕ) x, g ((G.next ^ n) x) = g x := by
    intro n
    induction n with
    | zero => exact fun x => rfl
    | succ n ih => exact fun x => by rw [pow_succ', Equiv.Perm.mul_apply, h.next, hg, ← h.next, ih]
  have hfac : g.FactorsThrough G.vert := fun x y hxy => by
    obtain ⟨n, rfl⟩ := G.exists_pow_next_eq x y hxy
    exact (hpow n x).symm
  obtain ⟨S, hS⟩ : ∃ S : V → Bool, ∀ x, g x = S (G.vert x) :=
    ⟨Function.extend G.vert g fun _ => false, fun x => (hfac.extend_apply _ x).symm⟩
  refine ⟨S, hS, h.flip, Equiv.ext fun x => ?_, fun x => ?_⟩
  · show (if S (G.vert x) then G.next.symm x else G.next x) =
      if g x then R.next.symm x else R.next x
    rw [hS, h.next]
  · obtain ⟨a, b⟩ := x
    show xor (G.twisted (a, b)) (xor (S (G.vert (a, b))) (S (G.vert (G.flip (a, b))))) =
      xor (R.twist a) (xor (g (a, false)) (g (a, true)))
    rw [← hS, ← hS, h.flip, h.twisted]
    cases b
    · rfl
    · rw [Bool.xor_comm (g (a, true))]
      rfl

end Published3.Links.Ribbon
