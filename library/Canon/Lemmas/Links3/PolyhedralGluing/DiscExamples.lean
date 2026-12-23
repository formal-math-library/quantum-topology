import Canon.Lemmas.Links3.PolyhedralGluing.Decide
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.Theta
import Canon.Published3.CombinatorialMap.Tetrahedron

/-!
# Some polyhedra with discs in them

* `Published3.PolyhedralGluing.tetrahedron`: a tetrahedron.
* `Published3.PolyhedralGluing.cushion n`: a ball whose sphere is cut by an equator with `n` edges.
* `Published3.PolyhedralGluing.wave`: a disc in a cushion whose boundary winds along the equator.
* `Published3.PolyhedralGluing.folded`: the ball with three faces, two of which are glued.
* `Published3.PolyhedralGluing.foldedDisc`: the disc in it that is bounded by the equator.
-/

namespace Published3.PolyhedralGluing

/-- A tetrahedron. Its sides are the edges with a direction. -/
def tetrahedron : PolyhedralGluing (⊤ : SimpleGraph (Fin 4)).Dart where
  next := CombinatorialMap.tetrahedron.rot⁻¹ * CombinatorialMap.tetrahedron.flip
  flip := CombinatorialMap.tetrahedron.flip
  glue := 1
  flip_flip := CombinatorialMap.tetrahedron.flip_flip
  flip_ne := CombinatorialMap.tetrahedron.flip_ne
  glue_glue _ := rfl
  next_glue_next _ h := (h rfl).elim
  not_sameCycle_glue _ h := (h rfl).elim

/-- A ball whose sphere is cut by an equator with `n` edges into an upper and a lower face. -/
def cushion (n : ℕ) [NeZero n] : PolyhedralGluing (ZMod n × Bool) where
  next := (lens n 0).next
  flip := (lens n 0).flip
  glue := 1
  flip_flip := (lens n 0).flip_flip
  flip_ne := (lens n 0).flip_ne
  glue_glue _ := rfl
  next_glue_next _ h := (h rfl).elim
  not_sameCycle_glue _ h := (h rfl).elim

/-- The other side that the arc of `wave` at a side meets. -/
def waveSide (d : ZMod 4 × Bool) : ZMod 4 × Bool :=
  (if (d.1 = 0 ∨ d.1 = 2) ↔ d.2 = true then d.1 + 1 else d.1 - 1, d.2)

/-- A disc whose boundary crosses each of the four edges of a cushion once, and runs twice through
the upper and twice through the lower face. -/
def wave : (cushion 4).DiscSystem where
  count _ := 1
  arc p := ⟨waveSide p.1, 0⟩
  count_flip _ := rfl
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc p := by
    have key : ∀ d e : ZMod 4 × Bool, e.2 = d.2 → ∃ n : Fin 4, ((cushion 4).next ^ n.1) d = e := by
      decide
    obtain ⟨n, hn⟩ := key p.1 (waveSide p.1) rfl
    exact ⟨n.1, by simpa using hn⟩
  passes_arc p q := by
    have h : Nat.card (Place fun _ : ZMod 4 × Bool => 1) ≤ 16 := by simp [Nat.card_eq_fintype_card]
    rw [passes_iff_passesIn _ h, passes_iff_passesIn _ h]
    revert p q
    decide +kernel

/-- The gluing of two of the three faces of `Theta.ball` by folding along their common edge. -/
def foldedGlue : Equiv.Perm (ZMod 3 × Bool) :=
  Equiv.swap (0, true) (2, false) * Equiv.swap (1, false) (1, true)

/-- The ball with three faces between two poles, two of which are glued. -/
def folded : PolyhedralGluing (ZMod 3 × Bool) where
  next := Theta.ball.next
  flip := Theta.ball.flip
  glue := foldedGlue
  flip_flip := Theta.ball.flip_flip
  flip_ne := Theta.ball.flip_ne
  glue_glue := by decide
  next_glue_next := by decide
  not_sameCycle_glue d h h' := by
    have h₁ : ∀ d, Theta.ball.next (Theta.ball.next d) = d := by decide
    have h₂ : ∀ d, foldedGlue d ≠ d → foldedGlue d ≠ Theta.ball.next d := by decide
    obtain ⟨n, hn⟩ := h'.exists_nat_pow_eq
    have key : (Theta.ball.next ^ n) d = d ∨ (Theta.ball.next ^ n) d = Theta.ball.next d := by
      clear hn
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih <;> rw [ih]
        · exact Or.inr rfl
        · exact Or.inl (h₁ d)
    exact key.elim (fun e => h (hn.symm.trans e)) fun e => h₂ d h (hn.symm.trans e)

/-- The disc in the folded ball that is bounded by the equator. -/
def foldedDisc : folded.DiscSystem where
  count _ := 1
  arc := Theta.disc.arc
  count_flip _ := rfl
  arc_arc := Theta.disc.arc_arc
  arc_ne := Theta.disc.arc_ne
  sameCycle_arc := Theta.disc.sameCycle_arc
  passes_arc := Theta.disc.passes_arc

end Published3.PolyhedralGluing
