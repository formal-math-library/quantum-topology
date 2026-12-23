/-
Signs of the crossings at Lee's positions of the moves.
-/
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Khovanov.Kink
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle

/-!
# Signs at Lee's positions

The local writhes at the three configurations: the crossing of a curl whose `0`-smoothing splits
off a circle is positive; at a bigon with sides running in the same direction the crossing of the
under dart is negative and that of the over dart positive; at a triangle with the negative
crossing on the two under corners the two other crossings have the same sign.

## Main results

* `Diagram.PD.sign_eq_one_of_resolve_eq_addLoop`, `Diagram.PD.sign_of_parallel_bigon`,
  `Diagram.PD.sign_eq_sign_of_triangle`.
-/

namespace Diagram.PD

variable {D : PD}

/-- The crossing of a curl whose `0`-smoothing is the `1`-smoothing with a circle is positive. -/
theorem sign_eq_one_of_resolve_eq_addLoop {a : D.Crossing}
    (h : D.resolve a false = (D.resolve a true).addLoop) (o : D.Orientation) :
    D.sign o a = 1 := by
  by_contra hs
  have hst : D.seifertResolution o a = true := by
    simp only [seifertResolution]
    unfold sign at hs ⊢
    split_ifs at hs ⊢ with h1
    · exact absurd rfl hs
    · rfl
  set s := Function.update (D.seifertResolution o) a false with hsdef
  have ht : D.seifertResolution o = Function.update s a true := by
    funext k
    by_cases hk : k = a
    · subst hk
      rw [Function.update_self, hst]
    · rw [Function.update_of_ne hk, hsdef, Function.update_of_ne hk]
  exact D.isPlanar.dartCircle_seifertResolution_ne o a
    (KhovanovB.kink_merge h D.isPlanar (s := s) (by simp [hsdef]) ht).2.1

/-- At a bigon with `a` on the over strand whose sides run in the same direction, the crossing of
`a` is positive and that of `b` negative. -/
theorem sign_of_parallel_bigon (o : D.Orientation) {a b : D.Dart}
    (hab : D.edge (a.1, a.2 + 1) = b) (hba : D.edge (b.1, b.2 + 1) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hpar : o.out a ≠ o.out b) :
    D.sign o b.1 = -1 ∧ D.sign o a.1 = 1 := by
  have hb : D.sign o b.1 = -1 := by
    have h2 : o.out (b.1, b.2 + 1) = !o.out a := by
      have := o.out_edge (b.1, b.2 + 1)
      rw [hba] at this
      rw [this, Bool.not_not]
    rw [D.sign_eq_ite o b.1 b.2, h2, D.isOver_rot b.1 b.2]
    have hob' : D.isOver (b.1, b.2) = false := hob
    rw [hob']
    have hpar' : o.out a ≠ o.out (b.1, b.2) := hpar
    revert hpar'
    cases o.out a <;> cases o.out (b.1, b.2) <;> simp
  refine ⟨hb, ?_⟩
  have := D.sign_add_sign_of_bigon o a b hab hba (by rw [hoa, hob]; exact Bool.noConfusion)
  omega

/-- At a triangle with `x` on the over strand, `y` and `z` on under strands and the crossing `c`
of `y` or of `z` negative, the two crossings other than `c` have the same sign. -/
theorem sign_eq_sign_of_triangle (o : D.Orientation) {a b c : D.Crossing} {x y z : D.Dart}
    (hxy : D.edge (D.rot x) = y) (hyz : D.edge (D.rot y) = z) (hzx : D.edge (D.rot z) = x)
    (hb : x.1 = b) (hac : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hox : D.isOver x = true)
    (hoy : D.isOver y = false) (hoz : D.isOver z = false) (hc : D.sign o c = -1) :
    D.sign o a = D.sign o b := by
  have key : ∀ u v : D.Dart, D.edge (D.rot u) = v → D.sign o u.1 =
      if (o.out u == !o.out v) != !D.isOver u then 1 else -1 := by
    intro u v huv
    have h1 : o.out (u.1, u.2 + 1) = !o.out v := by
      have := o.out_edge (D.rot u)
      rw [huv] at this
      rw [this, Bool.not_not]
      rfl
    rw [D.sign_eq_ite o u.1 u.2, h1, D.isOver_rot u.1 u.2]
  have kx := key x y hxy
  have ky := key y z hyz
  have kz := key z x hzx
  rw [hox] at kx
  rw [hoy] at ky
  rw [hoz] at kz
  subst hb
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [kx, ky]
    rw [kz] at hc
    revert hc
    cases o.out x <;> cases o.out y <;> cases o.out z <;> simp
  · rw [kx, kz]
    rw [ky] at hc
    revert hc
    cases o.out x <;> cases o.out y <;> cases o.out z <;> simp

end Diagram.PD
