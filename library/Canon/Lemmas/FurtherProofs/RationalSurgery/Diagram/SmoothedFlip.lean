/-
A triangle of a link diagram survives the smoothing of a crossing away from it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# A triangle survives a smoothing elsewhere

Moving a strand across a triangle of a diagram (`Diagram.PD.flipTriangle`) carries the arcs along
by the exchange of passages `Diagram.PD.trianglePerm`, which only moves darts at the three
corners.  Smoothing a crossing away from the triangle only cuts pairs of darts at that crossing.
So the two operations commute: the triangle is still a triangle of the smoothed diagram, and
moving the strand across it gives the smoothing of the diagram with the strand moved.

The commutation is proved for the arcs carried along by any permutation of the darts that fixes
the darts at the smoothed crossing (`Diagram.PD.conjEdge`).

## Main results

* `Diagram.detach_conj`: cutting a pair out of a pairing commutes with a relabelling that fixes
  the two points of the pair.
* `LinkPoly.Descent.resolveEdge_conjEdge`, `LinkPoly.Descent.resolveLoops_conjEdge`: the arcs and
  the closed circles of a smoothing of a diagram with its arcs carried along by a permutation.
* `LinkPoly.Descent.isoCarrying_conjEdge_smoothed`: carrying the arcs along and smoothing
  commute.
* `LinkPoly.Descent.triangle_smoothed`: a triangle survives the oriented smoothing of a crossing
  away from it, and the move across the triangle commutes with the smoothing.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

/-- Cutting a pair out of a pairing commutes with a relabelling of the points that fixes the two
points of the pair. -/
theorem detach_conj {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (e : α → α) {p q : α}
    (hp : τ p = p) (hq : τ q = q) :
    detach (fun d => τ (e (τ.symm d))) p q = fun d => τ (detach e p q (τ.symm d)) := by
  have hq' : τ.symm q = q := by rw [Equiv.symm_apply_eq, hq]
  have hp' : τ.symm p = p := by rw [Equiv.symm_apply_eq, hp]
  funext d
  unfold detach
  simp only [hq']
  have h1 : τ.symm (Equiv.swap p (τ (e q)) d) = Equiv.swap p (e q) (τ.symm d) := by
    rw [← τ.symm.injective.swap_apply, hp', Equiv.symm_apply_apply]
  rw [h1, ← τ.injective.swap_apply, hp]

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.LinkPoly

namespace Descent

open _root_.Diagram FurtherProofs.RationalSurgery.Diagram PD

section Conj

variable {D : PD} (ρ : Equiv.Perm D.Dart) {y : D.Crossing}

/-- The arcs of a smoothing of the diagram with its arcs carried along by a permutation of the
darts that keeps the diagram on the sphere and fixes the darts at the smoothed crossing: they are
the arcs of the smoothing of the diagram, carried along by the permutation. -/
theorem resolveEdge_conjEdge (hp : D.ConjPlanar ρ) (hy : ∀ d : D.Dart, d.1 = y → ρ d = d)
    (s : Bool) (d : D.Dart) :
    (D.conjEdge ρ).resolveEdge y s d = ρ (D.resolveEdge y s (ρ.symm d)) := by
  have hsm : ∀ i : ZMod 4, ρ (D.smooth (fun _ => s) (y, i)) = D.smooth (fun _ => s) (y, i) :=
    fun i => hy _ (by unfold smooth; split_ifs <;> rfl)
  have h1 := congrFun (resolveEdge_eq_detach (D.conjEdge ρ) y s) d
  have h2 := congrFun (resolveEdge_eq_detach D y s) (ρ.symm d)
  rw [h2]
  refine h1.trans ?_
  have he : (D.conjEdge ρ).edge = fun d => ρ (D.edge (ρ.symm d)) := funext (D.conjEdge_edge hp)
  rw [he]
  show detach (detach (fun d => ρ (D.edge (ρ.symm d))) (y, 0) (D.smooth (fun _ => s) (y, 0)))
    (y, 2) (D.smooth (fun _ => s) (y, 2)) d = _
  rw [detach_conj _ _ (hy (y, 0) rfl) (hsm 0), detach_conj _ _ (hy (y, 2) rfl) (hsm 2)]

/-- Carrying the arcs along by a permutation of the darts that keeps the diagram on the sphere and
fixes the darts at a crossing does not change the number of circles that the smoothing of this
crossing closes up. -/
theorem resolveLoops_conjEdge (hp : D.ConjPlanar ρ) (hy : ∀ d : D.Dart, d.1 = y → ρ d = d)
    (s : Bool) : (D.conjEdge ρ).resolveLoops y s = D.resolveLoops y s := by
  have he' : (D.conjEdge ρ).edge = fun d => ρ (D.edge (ρ.symm d)) := funext (D.conjEdge_edge hp)
  have hfix' : ∀ i : ZMod 4, ρ.symm (y, i) = (y, i) := fun i => by
    rw [Equiv.symm_apply_eq, hy (y, i) rfl]
  have hsm : ∀ i : ZMod 4, ρ (D.smooth (fun _ => s) (y, i)) = D.smooth (fun _ => s) (y, i) :=
    fun i => hy _ (by unfold smooth; split_ifs <;> rfl)
  have key : ∀ (z : D.Dart) (i : ZMod 4), ρ z = D.smooth (fun _ => s) (y, i) ↔
      z = D.smooth (fun _ => s) (y, i) := fun z i => by
    constructor
    · intro h
      exact ρ.injective (h.trans (hsm i).symm)
    · rintro rfl
      exact hsm i
  rw [resolveLoops_eq_detach D y s]
  refine (resolveLoops_eq_detach (D.conjEdge ρ) y s).trans ?_
  rw [he']
  show (if ρ (D.edge (ρ.symm (y, 0))) = D.smooth (fun _ => s) (y, 0) then 1 else 0) +
    (if detach (fun d => ρ (D.edge (ρ.symm d))) (y, 0) (D.smooth (fun _ => s) (y, 0)) (y, 2) =
      D.smooth (fun _ => s) (y, 2) then 1 else 0) = _
  rw [detach_conj _ _ (hy (y, 0) rfl) (hsm 0)]
  simp only [hfix', key]

/-- Carrying the arcs along by a permutation of the darts and smoothing a crossing whose darts
the permutation fixes give the same arcs in either order, when the permutation keeps the diagram
on the sphere and the permutation that it induces on the smoothed diagram keeps that one on the
sphere. -/
theorem edge_conjEdge_resolve (hp : D.ConjPlanar ρ) (hy : ∀ d : D.Dart, d.1 = y → ρ d = d)
    {s : Bool} (ρ' : Equiv.Perm (D.resolve y s).Dart) (hp' : (D.resolve y s).ConjPlanar ρ')
    (hρ' : ∀ z, D.resolveDart y s (ρ' z) = ρ (D.resolveDart y s z)) (x : (D.resolve y s).Dart) :
    ((D.resolve y s).conjEdge ρ').edge x = ((D.conjEdge ρ).resolve y s).edge x := by
  have hρ'' : ∀ z, D.resolveDart y s (ρ'.symm z) = ρ.symm (D.resolveDart y s z) := fun z => by
    rw [Equiv.eq_symm_apply, ← hρ', Equiv.apply_symm_apply]
  apply D.resolveDart_injective y s
  have h1 : D.resolveDart y s (((D.resolve y s).conjEdge ρ').edge x) =
      ρ (D.resolveEdge y s (ρ.symm (D.resolveDart y s x))) := by
    rw [(D.resolve y s).conjEdge_edge hp', hρ', D.resolveDart_edge y s, hρ'']
  have h2 := (D.conjEdge ρ).resolveDart_edge y s x
  have h3 := resolveEdge_conjEdge ρ hp hy s (D.resolveDart y s x)
  exact h1.trans (h2.trans h3).symm

/-- Carrying the arcs of an oriented diagram along by a permutation of the darts that keeps the
directions and fixes the darts at a crossing commutes with the oriented smoothing of this
crossing, when the permutation and the one that it induces on the smoothed diagram keep the
diagrams on the sphere: the two results differ by a relabelling that carries the directions. -/
theorem isoCarrying_conjEdge_smoothed (hp : D.ConjPlanar ρ) (o : D.Orientation)
    (hρ : ∀ d, o.out (ρ d) = o.out d) (hy : ∀ d : D.Dart, d.1 = y → ρ d = d)
    (ρ' : Equiv.Perm (smoothed ⟨D, o⟩ y).1.Dart) (hp' : (smoothed ⟨D, o⟩ y).1.ConjPlanar ρ')
    (hρ' : ∀ z, D.resolveDart y (D.orientedState o y) (ρ' z) =
      ρ (D.resolveDart y (D.orientedState o y) z)) :
    IsoCarrying ((smoothed ⟨D, o⟩ y).1.conjEdge ρ') (smoothed ⟨D.conjEdge ρ, o.conjEdge ρ hρ⟩ y).1
      (smoothed ⟨D, o⟩ y).2.out (smoothed ⟨D.conjEdge ρ, o.conjEdge ρ hρ⟩ y).2.out := by
  refine ⟨?_, Equiv.refl (Fin (D.numCrossings - 1)), fun _ => 0, ?_, ?_, ?_⟩
  · show D.loops + D.resolveLoops y (D.orientedState o y) =
      D.loops + (D.conjEdge ρ).resolveLoops y (D.orientedState o y)
    rw [resolveLoops_conjEdge ρ hp hy]
  · intro x i
    simp only [add_zero]
    exact (edge_conjEdge_resolve ρ hp hy ρ' hp' hρ' (x, i)).symm
  · intro x i
    simp only [add_zero]
    rfl
  · intro x i
    simp only [add_zero]
    exact ((isInduced_smoothed ⟨D.conjEdge ρ, o.conjEdge ρ hρ⟩ y).1 (x, i)).trans
      ((isInduced_smoothed ⟨D, o⟩ y).1 (x, i)).symm

end Conj

section Triangle

variable {D : PD} {a b c : D.Dart} {y : D.Crossing}

/-- The exchange of passages at a triangle fixes the darts at the other crossings. -/
theorem trianglePerm_apply_of_fst_ne (hya : y ≠ a.1) (hyb : y ≠ b.1) (hyc : y ≠ c.1) {d : D.Dart}
    (hd : d.1 = y) : D.trianglePerm a b c d = d := by
  have h : ∀ x : D.Dart, (x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1) → d ≠ x := by
    rintro x hx rfl
    rcases hx with hx | hx | hx
    · exact hya (hd.symm.trans hx)
    · exact hyb (hd.symm.trans hx)
    · exact hyc (hd.symm.trans hx)
  unfold trianglePerm
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (h (D.opp (D.rot c)) (Or.inr (Or.inr rfl))) (h a (Or.inl rfl)),
    Equiv.swap_apply_of_ne_of_ne (h (D.rot c) (Or.inr (Or.inr rfl))) (h (D.opp a) (Or.inl rfl)),
    Equiv.swap_apply_of_ne_of_ne (h (D.opp (D.rot b)) (Or.inr (Or.inl rfl)))
      (h c (Or.inr (Or.inr rfl))),
    Equiv.swap_apply_of_ne_of_ne (h (D.rot b) (Or.inr (Or.inl rfl)))
      (h (D.opp c) (Or.inr (Or.inr rfl))),
    Equiv.swap_apply_of_ne_of_ne (h (D.opp (D.rot a)) (Or.inl rfl)) (h b (Or.inr (Or.inl rfl))),
    Equiv.swap_apply_of_ne_of_ne (h (D.rot a) (Or.inl rfl)) (h (D.opp b) (Or.inr (Or.inl rfl)))]

/-- A map of darts that is injective and commutes with the rotation about the crossings and with
the passage across them carries the exchange of passages at a triangle to the exchange of
passages at the image triangle. -/
theorem apply_trianglePerm {D' : PD} {g : D.Dart → D'.Dart} (hg : Function.Injective g)
    (hrot : ∀ d, g (D.rot d) = D'.rot (g d)) (hopp : ∀ d, g (D.opp d) = D'.opp (g d))
    (a b c z : D.Dart) :
    g (D.trianglePerm a b c z) = D'.trianglePerm (g a) (g b) (g c) (g z) := by
  unfold trianglePerm
  simp only [Equiv.Perm.mul_apply, ← hrot, ← hopp, hg.swap_apply]

variable {s : Bool}

/-- The exchange of passages at a triangle of the diagram smoothed at a crossing away from the
triangle is the exchange of passages at the triangle of the diagram. -/
theorem resolveDart_trianglePerm {a' b' c' : (D.resolve y s).Dart}
    (ha' : D.resolveDart y s a' = a) (hb' : D.resolveDart y s b' = b)
    (hc' : D.resolveDart y s c' = c) (z : (D.resolve y s).Dart) :
    D.resolveDart y s ((D.resolve y s).trianglePerm a' b' c' z) =
      D.trianglePerm a b c (D.resolveDart y s z) := by
  rw [apply_trianglePerm (D.resolveDart_injective y s) (fun _ => rfl) (fun _ => rfl), ha', hb',
    hc']

/-- A side of a triangle away from the smoothed crossing is a side in the smoothed diagram. -/
theorem edge_rot_resolve {p q : D.Dart} {p' q' : (D.resolve y s).Dart}
    (hp : D.resolveDart y s p' = p) (hq : D.resolveDart y s q' = q) (hyp : y ≠ p.1)
    (hyq : y ≠ q.1) (hpq : D.edge (D.rot p) = q) :
    (D.resolve y s).edge ((D.resolve y s).rot p') = q' := by
  apply D.resolveDart_injective y s
  have h1 : D.resolveDart y s ((D.resolve y s).rot p') = D.rot p := by
    rw [← hp]
    rfl
  rw [D.resolveDart_edge y s, h1, hq,
    D.resolveEdge_of_ne y s (D.rot p) (Ne.symm hyp) (by rw [hpq]; exact Ne.symm hyq), hpq]

end Triangle

/-- **A triangle survives a smoothing elsewhere.**  Let `a`, `b`, `c` be the corners of a
triangle of the oriented diagram `X` and `y` a crossing away from the triangle.  The darts of the
diagram smoothed at `y` that come from `a`, `b`, `c` are the corners of a triangle, with the same
labels, and moving the strand across it gives, up to a relabelling that carries the directions,
the smoothing at `y` of the diagram `X` with the strand moved across the triangle. -/
theorem triangle_smoothed {X : Σ D : PD, D.Orientation} {a b c : X.1.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a)
    (y : X.1.Crossing) (hya : y ≠ a.1) (hyb : y ≠ b.1) (hyc : y ≠ c.1) :
    ∃ (a' b' c' : (smoothed X y).1.Dart)
      (h₁' : (smoothed X y).1.edge ((smoothed X y).1.rot a') = b')
      (h₂' : (smoothed X y).1.edge ((smoothed X y).1.rot b') = c')
      (h₃' : (smoothed X y).1.edge ((smoothed X y).1.rot c') = a'),
      a'.1 ≠ b'.1 ∧ b'.1 ≠ c'.1 ∧ a'.1 ≠ c'.1 ∧
      (smoothed X y).1.isOver a' = X.1.isOver a ∧ (smoothed X y).1.isOver b' = X.1.isOver b ∧
      (smoothed X y).1.isOver c' = X.1.isOver c ∧
      IsoCarrying (flipped (smoothed X y) h₁' h₂' h₃').1 (smoothed (flipped X h₁ h₂ h₃) y).1
        (flipped (smoothed X y) h₁' h₂' h₃').2.out (smoothed (flipped X h₁ h₂ h₃) y).2.out := by
  obtain ⟨D, o⟩ := X
  dsimp only at a b c hab hbc hac h₁ h₂ h₃ y hya hyb hyc ⊢
  have ha' : D.resolveDart y (D.orientedState o y) (unskip y a.1 (Ne.symm hya), a.2) = a :=
    Prod.ext (skip_unskip y a.1 (Ne.symm hya)) rfl
  have hb' : D.resolveDart y (D.orientedState o y) (unskip y b.1 (Ne.symm hyb), b.2) = b :=
    Prod.ext (skip_unskip y b.1 (Ne.symm hyb)) rfl
  have hc' : D.resolveDart y (D.orientedState o y) (unskip y c.1 (Ne.symm hyc), c.2) = c :=
    Prod.ext (skip_unskip y c.1 (Ne.symm hyc)) rfl
  have hne : ∀ (p q : D.Dart) (p' q' : (D.resolve y (D.orientedState o y)).Dart),
      D.resolveDart y (D.orientedState o y) p' = p → D.resolveDart y (D.orientedState o y) q' = q →
      p.1 ≠ q.1 → p'.1 ≠ q'.1 := by
    intro p q p' q' hp hq hpq h
    apply hpq
    rw [← hp, ← hq]
    show skip y p'.1 = skip y q'.1
    rw [h]
  exact ⟨(unskip y a.1 (Ne.symm hya), a.2), (unskip y b.1 (Ne.symm hyb), b.2),
    (unskip y c.1 (Ne.symm hyc), c.2), edge_rot_resolve ha' hb' hya hyb h₁,
    edge_rot_resolve hb' hc' hyb hyc h₂, edge_rot_resolve hc' ha' hyc hya h₃,
    hne _ _ _ _ ha' hb' hab, hne _ _ _ _ hb' hc' hbc, hne _ _ _ _ ha' hc' hac,
    congrArg D.isOver ha', congrArg D.isOver hb', congrArg D.isOver hc',
    isoCarrying_conjEdge_smoothed (D.trianglePerm a b c)
      (conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃) o (o.out_trianglePerm h₁ h₂ h₃)
      (fun _ hd => trianglePerm_apply_of_fst_ne hya hyb hyc hd)
      ((D.resolve y (D.orientedState o y)).trianglePerm _ _ _)
      (conjPlanar_trianglePerm (hne _ _ _ _ ha' hb' hab) (hne _ _ _ _ hb' hc' hbc)
        (hne _ _ _ _ ha' hc' hac) (edge_rot_resolve ha' hb' hya hyb h₁)
        (edge_rot_resolve hb' hc' hyb hyc h₂) (edge_rot_resolve hc' ha' hyc hya h₃))
      (resolveDart_trianglePerm ha' hb' hc')⟩

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
