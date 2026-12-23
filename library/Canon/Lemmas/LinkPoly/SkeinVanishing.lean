/-
A function on oriented diagrams with the homogeneous relations of the HOMFLY-PT polynomial
vanishes on the planar codes.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.OrientedMoves
import Mathlib.Algebra.Ring.Units

/-!
# Functions with the homogeneous HOMFLY-PT relations vanish

Let `Q` be a function on oriented diagrams, with values in a commutative ring, that takes the
same value on two planar codes which differ by a relabelling or by one oriented Reidemeister
move, and that satisfies the skein relation `a Q(L₊) - a⁻¹ Q(L₋) = z Q(L₀)` for a unit `a` and a
regular element `z`.  If `Q` vanishes on the round circle, then it vanishes on every planar code
other than the empty one.  The difference of two functions with the relations of the HOMFLY-PT
polynomial is such a function, so this is the uniqueness of the HOMFLY-PT polynomial.

The proof is an induction on the number of crossings.  On the codes without crossings the
relation at the crossing of a curl gives `z Q(U ⊔ O) = (a - a⁻¹) Q(U)`, which determines the
values by induction on the number of circles.  On the planar codes with `n > 0` crossings the
induction principle `Diagram.PD.IsPlanar.shadow_induction` applies: the skein relation compares
a code with the code in which one crossing is changed, up to the value of a code with fewer
crossings; a code with a curl, or with a face with two sides whose strands lie one above the
other, is obtained by a first or second Reidemeister move from a planar code with fewer
crossings; and a code with a triangle whose strands lie in three layers is related by a third
Reidemeister move to the code with a strand moved across the triangle.  All these moves are
moves of oriented diagrams, for every orientation.

## Main results

* `Diagram.PD.Erases.exists_isOrientedMove_curl`, `Diagram.PD.Erases.exists_isOrientedMove_bigon`:
  erasing a curl or a face with two sides is a move of oriented diagrams (the triangle is
  `Diagram.PD.exists_isOrientedMove_flipTriangle`).
* `LinkPoly.mul_unlink_succ_of_skein`: the relation between the values on the diagrams of
  circles without crossings.
* `LinkPoly.eq_zero_of_isPlanar_of_skein`: a function with the homogeneous relations vanishes on
  the planar codes other than the empty one.
-/

namespace Diagram.PD

/-- Erasing a curl of an oriented diagram is a first Reidemeister move of one of the oriented
forms. -/
theorem Erases.exists_isOrientedMove_curl {D' D : PD} {d : D'.Dart} (hd : D'.edge d = D'.rot d)
    (he : D'.Erases [d.1] D) (o' : D'.Orientation) :
    ∃ (o : D.Orientation) (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      IsOrientedMove τ ⟨D, o⟩ ⟨D', o'⟩ := by
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
  exact ⟨o, .inl (o'.out d, D'.isOver (if o'.out d then d else D'.rot d)), d, hd, rfl, rfl, ho⟩

/-- Erasing the two crossings of a face with two sides of an oriented diagram, one strand of
which passes over the other, is a second Reidemeister move of one of the oriented forms. -/
theorem Erases.exists_isOrientedMove_bigon {D' D : PD} {a b : D'.Dart} (hab : a.1 ≠ b.1)
    (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a) (ha : D'.isOver a = true)
    (hb : D'.isOver b = false) (he : D'.Erases [a.1, b.1] D) (o' : D'.Orientation) :
    ∃ (o : D.Orientation) (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      IsOrientedMove τ ⟨D, o⟩ ⟨D', o'⟩ := by
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
  exact ⟨o, .inr (.inl (decide (o'.out a ≠ o'.out b),
    decide (D'.sign o' (if o'.out a then a.1 else b.1) = 1))),
    ⟨a, b, hab, h1, h2, ha, hb, by simp, by simp, ho⟩, sameGenus D D'⟩

end Diagram.PD

namespace LinkPoly

open Diagram KauffmanWitness

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Q : (Σ D : PD, D.Orientation) → R}

/-- A function `Q` on oriented diagrams that is invariant under relabellings and oriented
Reidemeister moves of planar codes and satisfies the skein relation
`a Q(L₊) - a⁻¹ Q(L₋) = z Q(L₀)` satisfies `z Q(U ⊔ O) = (a - a⁻¹) Q(U)` for every diagram `U` of
circles without crossings, at least one, and the diagram `U ⊔ O` with one circle more: this is
the skein relation at the crossing of a curl on one of the circles. -/
theorem mul_unlink_succ_of_skein
    (hinv : ∀ D D' : Σ D : PD, D.Orientation, D.1.IsPlanar → D'.1.IsPlanar →
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedMove τ D D') → Q D = Q D')
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, Dp.1.IsPlanar → PD.IsSkeinTriple Dp Dm D0 →
      (a : R) * Q Dp - ((a⁻¹ : Rˣ) : R) * Q Dm = z * Q D0)
    (k : ℕ) {D D' : PD} (o : D.Orientation) (o' : D'.Orientation)
    (h0 : D.numCrossings = 0) (hl : D.loops = k + 2) (h0' : D'.numCrossings = 0)
    (hl' : D'.loops = k + 1) :
    z * Q ⟨D, o⟩ = (a - (a⁻¹ : Rˣ)) * Q ⟨D', o'⟩ := by
  -- without crossings the value depends only on the number of circles
  have hflat : ∀ {E E' : PD} (p : E.Orientation) (p' : E'.Orientation), E.numCrossings = 0 →
      E'.numCrossings = 0 → E.loops = E'.loops → Q ⟨E, p⟩ = Q ⟨E', p'⟩ :=
    fun {E E'} p p' hE hE' hEl => hinv ⟨E, p⟩ ⟨E', p'⟩ (PD.isPlanar_of_numCrossings_eq_zero E hE)
      (PD.isPlanar_of_numCrossings_eq_zero E' hE')
      (Or.inl (PD.isoCarrying_of_numCrossings_eq_zero E E' hE hE' hEl _ _))
  have hK := isPlanar_kinkLoops k
  -- the curl with `k` more circles, with the directions for which its crossing is positive
  obtain ⟨oK, hoK⟩ : ∃ oK : (kinkLoops k).Orientation, oK.out = kinkOrientation.out :=
    ⟨⟨kinkOrientation.out, kinkOrientation.out_edge, kinkOrientation.out_opp, fun _ => false⟩,
      rfl⟩
  have hsign : (kinkLoops k).sign oK (0 : Fin 1) = 1 := by
    have key : kink.sign kinkOrientation (0 : Fin 1) = 1 := by decide
    unfold PD.sign at key ⊢
    rw [hoK]
    exact key
  have hstate : (kinkLoops k).orientedState oK (0 : Fin 1) = false := by
    have key : kink.orientedState kinkOrientation (0 : Fin 1) = false := by decide
    unfold PD.orientedState at key ⊢
    rw [hoK]
    exact key
  obtain ⟨oZ, hoZ⟩ := (kinkLoops k).exists_isInduced oK (0 : Fin 1)
  have hs := hskein _ _ _ hK.1
    ((kinkLoops k).isSkeinTriple_of_pos oK (0 : Fin 1) _ hsign rfl oZ hoZ)
  -- the two diagrams with a curl
  obtain ⟨d, hd, -, he⟩ := addsCurl_unlink_kinkLoops k
  obtain ⟨o₁, τ₁, hτ₁⟩ := he.exists_isOrientedMove_curl hd oK
  obtain ⟨d', hd', -, he'⟩ := addsCurl_unlink_kinkLoops_crossingChange k
  obtain ⟨o₂, τ₂, hτ₂⟩ := he'.exists_isOrientedMove_curl hd' (oK.crossingChange (0 : Fin 1))
  have e1 := hinv ⟨unlink (k + 1), o₁⟩ ⟨kinkLoops k, oK⟩ (isPlanar_unlink (k + 1)) hK.1
    (Or.inr ⟨τ₁, hτ₁⟩)
  have e2 := hinv ⟨unlink (k + 1), o₂⟩
    ⟨(kinkLoops k).crossingChange (0 : Fin 1), oK.crossingChange (0 : Fin 1)⟩
    (isPlanar_unlink (k + 1)) hK.2 (Or.inr ⟨τ₂, hτ₂⟩)
  have e3 : Q ⟨unlink (k + 1), o₁⟩ = Q ⟨D', o'⟩ := hflat o₁ o' rfl h0' hl'.symm
  have e4 : Q ⟨unlink (k + 1), o₂⟩ = Q ⟨D', o'⟩ := hflat o₂ o' rfl h0' hl'.symm
  have e5 : Q ⟨(kinkLoops k).resolve (0 : Fin 1) ((kinkLoops k).orientedState oK (0 : Fin 1)),
      oZ⟩ = Q ⟨D, o⟩ := by
    refine hflat oZ o rfl h0 ?_
    rw [hstate, hl]
    exact (resolve_kinkLoops k).2.1
  rw [e5, ← e1, ← e2, e3, e4] at hs
  linear_combination -hs

/-- A function on oriented diagrams that is invariant under relabellings and oriented
Reidemeister moves of planar codes, satisfies the skein relation with `z` regular and vanishes
on the round circle vanishes on the diagrams of circles without crossings. -/
theorem eq_zero_unlink_of_skein (hz : IsLeftRegular z)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation, D.1.IsPlanar → D'.1.IsPlanar →
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedMove τ D D') → Q D = Q D')
    (hunknot : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → Q D = 0)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, Dp.1.IsPlanar → PD.IsSkeinTriple Dp Dm D0 →
      (a : R) * Q Dp - ((a⁻¹ : Rˣ) : R) * Q Dm = z * Q D0)
    (k : ℕ) (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0) (hl : D.loops = k + 1) :
    Q ⟨D, o⟩ = 0 := by
  induction k generalizing D with
  | zero => exact hunknot ⟨D, o⟩ h0 hl
  | succ k ih =>
    have o₁ : (unlink (k + 1)).Orientation :=
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
    refine hz ?_
    change z * Q ⟨D, o⟩ = z * 0
    rw [mul_unlink_succ_of_skein hinv hskein k o o₁ h0 hl rfl rfl, ih (unlink (k + 1)) o₁ rfl rfl,
      mul_zero, mul_zero]

/-- A function on oriented diagrams that satisfies the skein relation, and vanishes on every
planar diagram with fewer crossings and on the diagram with one crossing changed, vanishes on
the diagram. -/
theorem eq_zero_of_crossingChange_of_skein
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, Dp.1.IsPlanar → PD.IsSkeinTriple Dp Dm D0 →
      (a : R) * Q Dp - ((a⁻¹ : Rˣ) : R) * Q Dm = z * Q D0)
    {D : PD} (c : D.Crossing) (hD : D.IsPlanar)
    (h0 : ∀ (D₀ : PD) (o₀ : D₀.Orientation), D₀.IsPlanar → D₀.numCrossings < D.numCrossings →
      0 < D₀.numCrossings + D₀.loops → Q ⟨D₀, o₀⟩ = 0)
    (hc : ∀ o' : (D.crossingChange c).Orientation, Q ⟨D.crossingChange c, o'⟩ = 0)
    (o : D.Orientation) : Q ⟨D, o⟩ = 0 := by
  have hDc := (D.crossingChange_isPlanar_iff c).2 hD
  have hlt : D.numCrossings - 1 < D.numCrossings := by have := c.2; omega
  rcases D.sign_eq_one_or o c with hs | hs
  · obtain ⟨o', ho'⟩ := D.exists_isInduced o c
    have ht := D.isSkeinTriple_of_pos o c _ hs rfl o' ho'
    have e := hskein _ _ _ hD ht
    rw [hc, h0 _ o' (hD.resolve c _) hlt (D.resolve_pos c _)] at e
    simp only [mul_zero, sub_zero] at e
    exact a.isUnit.mul_left_cancel (e.trans (mul_zero _).symm)
  · obtain ⟨o', ho'⟩ := (D.crossingChange c).exists_isInduced (o.crossingChange c) c
    have ht := D.isSkeinTriple_of_neg o c _ hs rfl o' ho'
    have e := hskein _ _ _ hDc ht
    rw [hc, h0 _ o' (hDc.resolve c _) hlt ((D.crossingChange c).resolve_pos c _)] at e
    simp only [mul_zero, zero_sub, neg_eq_zero] at e
    exact (a⁻¹).isUnit.mul_left_cancel (e.trans (mul_zero _).symm)

/-- **A function with the homogeneous relations of the HOMFLY-PT polynomial vanishes.**  A
function on oriented diagrams that is invariant under relabellings and oriented Reidemeister
moves of planar codes, satisfies the skein relation `a Q(L₊) - a⁻¹ Q(L₋) = z Q(L₀)` with `z`
regular and vanishes on the round circle vanishes on every planar diagram other than the empty
one. -/
theorem eq_zero_of_isPlanar_of_skein (hz : IsLeftRegular z)
    (hinv : ∀ D D' : Σ D : PD, D.Orientation, D.1.IsPlanar → D'.1.IsPlanar →
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedMove τ D D') → Q D = Q D')
    (hunknot : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → Q D = 0)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, Dp.1.IsPlanar → PD.IsSkeinTriple Dp Dm D0 →
      (a : R) * Q Dp - ((a⁻¹ : Rˣ) : R) * Q Dm = z * Q D0)
    (D : PD) (o : D.Orientation) (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    Q ⟨D, o⟩ = 0 := by
  suffices H : ∀ (n : ℕ) (D : PD), D.numCrossings = n → D.IsPlanar →
      0 < D.numCrossings + D.loops → ∀ o : D.Orientation, Q ⟨D, o⟩ = 0 from
    H _ D rfl hD hne o
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hne
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hn
    obtain ⟨k, hk⟩ : ∃ k, D.loops = k + 1 := ⟨D.loops - 1, by omega⟩
    exact fun o => eq_zero_unlink_of_skein hz hinv hunknot hskein k D o hn hk
  · refine PD.IsPlanar.shadow_induction
      (E := fun D => ∀ o : D.Orientation, Q ⟨D, o⟩ = 0) (n := n) ?_ ?_ ?_ ?_ D hD hn hpos
    · intro D c hD hn hE
      exact eq_zero_of_crossingChange_of_skein hskein c hD
        (fun D₀ o₀ hD₀ hlt hp => ih _ (hn ▸ hlt) D₀ rfl hD₀ hp o₀) hE
    · intro D d hD hn hd o
      obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_curl hd
      have hlt := he.numCrossings_lt List.mem_cons_self
      obtain ⟨o₀, τ, hτ⟩ := he.exists_isOrientedMove_curl hd o
      obtain ⟨f, r, hv⟩ := he
      have hp := hv.pos (List.nodup_singleton _) (Or.inl (by omega))
      rw [← hinv _ _ hD₀ hD (Or.inr ⟨τ, hτ⟩)]
      exact ih _ (by omega) D₀ rfl hD₀ (by omega) o₀
    · intro D x y hD hn hxy h1 h2 hov o
      -- name the corners so that the upper strand runs along the side that ends at the first
      have key : ∀ x y : D.Dart, x.1 ≠ y.1 → D.edge (D.rot x) = y → D.edge (D.rot y) = x →
          D.isOver x = true → D.isOver y = false → Q ⟨D, o⟩ = 0 := by
        intro x y hxy h1 h2 hx hy
        obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_bigon hxy h1 h2
        have hlt := he.numCrossings_lt List.mem_cons_self
        obtain ⟨o₀, τ, hτ⟩ := he.exists_isOrientedMove_bigon hxy h1 h2 hx hy o
        obtain ⟨f, r, hv⟩ := he
        have hp := hv.pos
          (List.nodup_cons.2 ⟨fun hm => hxy (List.mem_singleton.1 hm), List.nodup_singleton _⟩)
          (Or.inl (by omega))
        rw [← hinv _ _ hD₀ hD (Or.inr ⟨τ, hτ⟩)]
        exact ih _ (by omega) D₀ rfl hD₀ (by omega) o₀
      cases hx : D.isOver x
      · refine key y x (Ne.symm hxy) h2 h1 ?_ hx
        rw [hx] at hov
        cases hy : D.isOver y
        · exact absurd hy.symm hov
        · rfl
      · refine key x y hxy h1 h2 hx ?_
        rw [hx] at hov
        cases hy : D.isOver y
        · rfl
        · exact absurd hy.symm hov
    · intro D x y w hD hn hxy hyw hxw h1 h2 h3 hl hE o
      obtain ⟨o', τ, hτ⟩ := PD.exists_isOrientedMove_flipTriangle hxy hyw hxw h1 h2 h3 hl o
      have hD' := hD.flipTriangle hxy hyw hxw h1 h2 h3
      rw [hinv ⟨D, o⟩ ⟨D.flipTriangle x y w, o'⟩ hD hD' (Or.inr ⟨τ, hτ⟩)]
      exact hE o'

end LinkPoly
