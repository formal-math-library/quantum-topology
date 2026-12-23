import Canon.Topology.Knot.KhovanovRozansky.MOY
import Mathlib.Tactic.FinCases

/-!
# The digon graph

The closed MOY graph with two vertices `t`, `u`, a wide edge labelled `2` from `t` to `u` and two
thin edges labelled `1` from `u` back to `t`, for `sl_n` with `n ≥ 3`, and the four variables of
the ring of the vertex `t`: two on the wide edge, which leaves `t`, and one on each thin edge,
which enter `t`. It serves as an example in tests.
-/

namespace MOYGraph

/-- The number of classes of a relation, counted through a function constant on the classes and a
choice of one member for each value. -/
theorem natCard_quot_eq {α β : Type} (r : α → α → Prop) (f : α → β) (s : β → α)
    (hr : ∀ a b, r a b → f a = f b) (hs : ∀ b, f (s b) = b)
    (hrep : ∀ a, Quot.mk r a = Quot.mk r (s (f a))) : Nat.card (Quot r) = Nat.card β :=
  Nat.card_congr
    { toFun := Quot.lift f hr
      invFun := fun b => Quot.mk r (s b)
      left_inv := fun q => Quot.inductionOn q fun a => (hrep a).symm
      right_inv := hs }

/-- The rotation of the darts of the digon graph, with the wide edge `0` from `t` to `u` and the
thin edges `1`, `2` from `u` to `t`: counterclockwise at `t` and clockwise at `u`. -/
def digonRot : Equiv.Perm (Fin 3 × Bool) :=
  ⟨fun d => cond d.2 (![(2, false), (2, true), (0, false)] d.1)
      (![(1, true), (0, true), (1, false)] d.1),
    fun d => cond d.2 (![(1, false), (0, false), (1, true)] d.1)
      (![(2, true), (2, false), (0, true)] d.1),
    by intro x; revert x; decide, by intro x; revert x; decide⟩

/-- The rotation `digonRot` has three faces. -/
theorem natCard_faces_digonRot :
    Nat.card (Quot fun a b : Fin 3 × Bool => b = digonRot (a.1, !a.2)) = 3 := by
  rw [natCard_quot_eq _ (fun a : Fin 3 × Bool => cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1))
    ![(0, false), (0, true), (1, false)] (by rintro a b rfl; revert a; decide) (by decide)
    (fun a => by
      have h : a = ![(0, false), (0, true), (1, false)]
            (cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1)) ∨
          ![(0, false), (0, true), (1, false)] (cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1)) =
            digonRot (a.1, !a.2) := by
        revert a
        decide
      rcases h with h | h
      · exact congrArg _ h
      · exact Quot.sound h)]
  simp

/-- The rotation `digonRot` has one connected component. -/
theorem natCard_components_digonRot :
    Nat.card (Quot fun a b : Fin 3 × Bool => b = digonRot a ∨ b = (a.1, !a.2)) = 1 := by
  rw [natCard_quot_eq _ (fun _ : Fin 3 × Bool => ()) (fun _ => (0, false)) (fun _ _ _ => rfl)
    (fun _ => rfl)
    (fun a => by
      have h : ∃ b : Fin 3 × Bool,
          (b = (0, false) ∨ b = digonRot (0, false) ∨ b = (0, true)) ∧
            (a = b ∨ a = digonRot b ∨ a = (b.1, !b.2)) := by
        revert a
        decide
      obtain ⟨b, hb, hab⟩ := h
      have h1 : Quot.mk (fun a b : Fin 3 × Bool => b = digonRot a ∨ b = (a.1, !a.2)) b =
          Quot.mk _ (0, false) := by
        rcases hb with rfl | hb
        · rfl
        · exact Eq.symm (Quot.sound (r := fun a b : Fin 3 × Bool =>
            b = digonRot a ∨ b = (a.1, !a.2)) hb)
      have h2 : Quot.mk (fun a b : Fin 3 × Bool => b = digonRot a ∨ b = (a.1, !a.2)) a =
          Quot.mk _ b := by
        rcases hab with rfl | hab
        · rfl
        · exact Eq.symm (Quot.sound (r := fun a b : Fin 3 × Bool =>
            b = digonRot a ∨ b = (a.1, !a.2)) hab)
      exact h2.trans h1)]
  simp

/-- The digon graph for `sl_n`, `n ≥ 3`: two vertices `t = 0` and `u = 1`, a wide edge labelled
`2` from `t` to `u` and two thin edges labelled `1` from `u` to `t`. -/
abbrev digon (n : ℕ) (hn : 3 ≤ n) : MOYGraph n where
  V := Fin 2
  E := Fin 3
  O := Empty
  src := ![0, 1, 1]
  tgt := ![1, 0, 0]
  label := ![2, 1, 1]
  loopLabel := Empty.elim
  rot := digonRot
  label_mem e := by fin_cases e <;> simp <;> omega
  loopLabel_mem o := o.elim
  trivalent := by decide
  flow v := Dvd.intro 0 (by rw [mul_zero]; revert v; decide)
  rot_end := by decide
  rot_cycle := by decide
  planar := by
    rw [natCard_faces_digonRot, natCard_components_digonRot]
    simp

/-- The four variables of the ring of the vertex `t` of the digon graph for `sl₄`: the two
variables of the wide edge, which leaves `t`, then the variable of each of the two thin edges,
which enter `t`. -/
def digonVar :
    Fin 4 ≃ Σ d : (digon 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2),
      Fin ((digon 4 (Nat.le_succ 3)).label d.1.1) where
  toFun := ![⟨⟨((0 : Fin 3), false), rfl⟩, ⟨0, Nat.zero_lt_two⟩⟩,
    ⟨⟨((0 : Fin 3), false), rfl⟩, ⟨1, Nat.one_lt_two⟩⟩,
    ⟨⟨((1 : Fin 3), true), rfl⟩, ⟨0, Nat.zero_lt_one⟩⟩,
    ⟨⟨((2 : Fin 3), true), rfl⟩, ⟨0, Nat.zero_lt_one⟩⟩]
  invFun x := (![![0, 1], ![2, 2], ![3, 3]] : Fin 3 → Fin 2 → Fin 4) x.1.1.1 (Fin.ofNat 2 x.2.1)
  left_inv := by decide
  right_inv := by decide

end MOYGraph
