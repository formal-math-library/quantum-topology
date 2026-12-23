import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Canon.Lemmas.Diagram.Component
import Canon.LinkPoly.MultiBracket

/-!
# The cables of a relabelled diagram

Two codes of a link diagram that differ by a relabelling (`Diagram.PD.Iso`) have cables that
differ by a relabelling: in the coordinates `Diagram.PD.cableEquiv` of the darts of the cable with
`k` copies of every component, the arcs, the two smoothings and the over strands are given by
the arcs, the two smoothings and the over strands of the diagram, which a relabelling respects.
Hence the Kauffman state sums of the cables agree, and so do the Kauffman multi-brackets of two
codes of a knot diagram.

* `Diagram.PD.iso_of_dartEquiv`: a bijection of the darts of two codes that respects arcs, the
  rotation about the crossings and over strands is a relabelling.
* `Diagram.PD.Iso.cable_const`: the cables of two codes that differ by a relabelling differ by a
  relabelling.
* `LinkPoly.bracketAt_cable_eq_of_iso`, `LinkPoly.multiBracketAt_eq_of_iso`: the state sums of
  the cables, and the multi-brackets of knot diagrams, do not depend on the labelling.
-/

namespace StateCircles

namespace Cable

variable {H H' : Type*}

/-- A map of darts that respects the arcs, the two smoothings and the side bits of two diagrams
recorded by darts respects the arcs of their cables. -/
theorem edge_map (f : H → H') {α a b : H → H} {t : H → Bool} {α' a' b' : H' → H'}
    {t' : H' → Bool} (hα : ∀ d, α' (f d) = f (α d)) (ha : ∀ d, a' (f d) = f (a d))
    (hb : ∀ d, b' (f d) = f (b d)) (ht : ∀ d, t' (f d) = t d) (m : ℕ)
    (x : H × Fin m × Fin m) :
    edge α' a' b' t' m (f x.1, x.2) = (f (edge α a b t m x).1, (edge α a b t m x).2) := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
    have e2 : edge α' a' b' t' m (f d, r, s) = (α' (f d), flip α' t' m (f d) r, s) := dif_pos hs
    rw [e1, e2, hα]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change flip α' t' m (f d) r = flip α t m d r
    unfold flip
    rw [hα, ht, ht]
  · have e1 : edge α a b t m (d, r, s) =
        (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    have e2 : edge α' a' b' t' m (f d, r, s) =
        (a' (b' (f d)), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1, e2, hb, ha]

end Cable

end StateCircles

namespace Diagram

namespace PD

/-- The rotation about a crossing is the smoothing that turns from the dart to the next one
counterclockwise. -/
theorem rot_eq_smooth (E : PD) (x : E.Dart) : E.rot x = E.smooth (fun _ => E.isOver x) x :=
  (if_pos rfl).symm

/-- **A bijection of darts that respects the structure is a relabelling.**  If a bijection
between the darts of two codes with the same number of components without crossings commutes
with the rotation about the crossings and with the arcs, and carries over strands to over
strands, the two codes differ by a relabelling. -/
theorem iso_of_dartEquiv {E E' : PD} (Φ : E.Dart ≃ E'.Dart) (hl : E.loops = E'.loops)
    (hrot : ∀ x, Φ (E.rot x) = E'.rot (Φ x)) (hedge : ∀ x, Φ (E.edge x) = E'.edge (Φ x))
    (hover : ∀ x, E'.isOver (Φ x) = E.isOver x) : E.Iso E' := by
  -- a bijection commuting with the rotation is determined by the images of the darts `0`
  have key : ∀ {F F' : PD} (Ψ : F.Dart ≃ F'.Dart), (∀ x, Ψ (F.rot x) = F'.rot (Ψ x)) →
      ∀ (c : F.Crossing) (i : ZMod 4), Ψ (c, i) = ((Ψ (c, 0)).1, i + (Ψ (c, 0)).2) := by
    intro F F' Ψ hΨ c i
    have hn : ∀ n : ℕ,
        Ψ (c, (n : ZMod 4)) = ((Ψ (c, 0)).1, (n : ZMod 4) + (Ψ (c, 0)).2) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, zero_add]
      | succ n ih =>
        have e : ((c, ((n + 1 : ℕ) : ZMod 4)) : F.Dart) = F.rot (c, (n : ZMod 4)) :=
          Prod.ext rfl (Nat.cast_succ n)
        rw [e, hΨ, ih]
        exact Prod.ext rfl (by change _ + _ + 1 = _; rw [Nat.cast_succ]; ring)
    have h := hn i.val
    rwa [ZMod.natCast_zmod_val] at h
  have hrot' : ∀ y, Φ.symm (E'.rot y) = E.rot (Φ.symm y) := by
    intro y
    rw [Equiv.symm_apply_eq, hrot, Equiv.apply_symm_apply]
  have k1 := key Φ hrot
  have k2 := key Φ.symm hrot'
  let e : E.Crossing ≃ E'.Crossing :=
    { toFun := fun c => (Φ (c, 0)).1
      invFun := fun c' => (Φ.symm (c', 0)).1
      left_inv := fun c => by
        have h := k1 c (-(Φ (c, 0)).2)
        rw [neg_add_cancel] at h
        change (Φ.symm ((Φ (c, 0)).1, 0)).1 = c
        rw [← h, Equiv.symm_apply_apply]
      right_inv := fun c' => by
        have h := k2 c' (-(Φ.symm (c', 0)).2)
        rw [neg_add_cancel] at h
        change (Φ ((Φ.symm (c', 0)).1, 0)).1 = c'
        rw [← h, Equiv.apply_symm_apply] }
  have he : ∀ x : E.Dart, Φ x = (e x.1, x.2 + (Φ (x.1, 0)).2) := fun x => k1 x.1 x.2
  refine ⟨hl, e, fun c => (Φ (c, 0)).2, fun c i => ?_, fun c i => ?_⟩
  · rw [← he (c, i), ← hedge]
    exact he _
  · rw [← he (c, i)]
    exact hover _

/-- **The cables of a relabelled diagram.**  If two codes differ by a relabelling, so do their
cables with `k` copies of every component. -/
theorem Iso.cable_const {D D' : PD} (h : D.Iso D') (k : ℕ) :
    (D.cable fun _ => k).Iso (D'.cable fun _ => k) := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  let Φ : (D.cable fun _ => k).Dart ≃ (D'.cable fun _ => k).Dart :=
    (D.cableEquiv k).trans
      ((Equiv.prodCongr h.dartEquiv (Equiv.refl (Fin k × Fin k))).trans (D'.cableEquiv k).symm)
  have hΦ : ∀ x, D'.cableEquiv k (Φ x) =
      (h.dartEquiv (D.cableEquiv k x).1, (D.cableEquiv k x).2) :=
    fun x => Equiv.apply_symm_apply _ _
  have hsm : ∀ (β : Bool) (d : D.Dart),
      D'.smooth (fun _ => β) (h.dartEquiv d) = h.dartEquiv (D.smooth (fun _ => β) d) :=
    fun β d => h.smooth_dartEquiv (fun _ => β) d
  have hfalse : ∀ x, Φ ((D.cable fun _ => k).smooth (fun _ => false) x) =
      (D'.cable fun _ => k).smooth (fun _ => false) (Φ x) := by
    intro x
    apply (D'.cableEquiv k).injective
    rw [hΦ, cableEquiv_smooth_false, cableEquiv_smooth_false, hΦ]
    exact Prod.ext (hsm false _).symm rfl
  have htrue : ∀ x, Φ ((D.cable fun _ => k).smooth (fun _ => true) x) =
      (D'.cable fun _ => k).smooth (fun _ => true) (Φ x) := by
    intro x
    apply (D'.cableEquiv k).injective
    rw [hΦ, cableEquiv_smooth_true, cableEquiv_smooth_true, hΦ]
    exact Prod.ext (hsm true _).symm rfl
  have hover : ∀ x, (D'.cable fun _ => k).isOver (Φ x) = (D.cable fun _ => k).isOver x := by
    intro x
    rw [cableEquiv_isOver, cableEquiv_isOver, hΦ]
    exact h.isOver_dartEquiv _
  refine iso_of_dartEquiv Φ ?_ (fun x => ?_) (fun x => ?_) hover
  · rw [loops_cable_const, loops_cable_const, h.loops_eq]
  · rw [rot_eq_smooth, rot_eq_smooth, hover]
    cases (D.cable fun _ => k).isOver x
    · exact hfalse x
    · exact htrue x
  · apply (D'.cableEquiv k).injective
    rw [hΦ, cableEquiv_edge, cableEquiv_edge, hΦ]
    exact (StateCircles.Cable.edge_map h.dartEquiv h.edge_dartEquiv (hsm false) (hsm true)
      (fun d => congrArg (!·) (h.isOver_dartEquiv d)) k (D.cableEquiv k x)).symm

end PD

end Diagram

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The Kauffman state sum of the cable with `k` copies of every component is unchanged by a
relabelling of the diagram. -/
theorem bracketAt_cable_eq_of_iso (A : Rˣ) {D D' : PD} (h : D.Iso D') (k : ℕ) :
    bracketAt A (D.cable fun _ => k) = bracketAt A (D'.cable fun _ => k) := by
  obtain ⟨e, r, h'⟩ := (PD.iso_iff _ _).1 (h.cable_const k)
  exact bracketAt_eq_of_isIsoVia A h'

/-- The Kauffman multi-bracket of a knot diagram with a polynomial `p` is unchanged by a
relabelling of the diagram. -/
theorem multiBracketAt_eq_of_iso (A : Rˣ) {D D' : PD} (h : D.Iso D') (h1 : D.numComponentsB = 1)
    (p : Polynomial R) :
    multiBracketAt A D (fun _ => p) = multiBracketAt A D' (fun _ => p) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 (D.card_component.trans h1)
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.1
    (D'.card_component.trans (h.numComponents_eq.symm.trans h1))
  let _ : Unique D.Component := ⟨⟨i₀⟩, hi₀⟩
  let _ : Unique D'.Component := ⟨⟨j₀⟩, hj₀⟩
  unfold multiBracketAt
  rw [sum_piFinset_prod_coeff_mul_of_unique (fun _ => p) fun m => bracketAt A (D.cable m),
    sum_piFinset_prod_coeff_mul_of_unique (fun _ => p) fun m => bracketAt A (D'.cable m)]
  exact Finset.sum_congr rfl fun j _ => by rw [bracketAt_cable_eq_of_iso A h j]

end LinkPoly
