import Canon.Bridge.Proofs.Montesinos.Triangle
import Canon.Lemmas.Diagram.SmoothedFlip
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Links2.Proofs.Diagram.Erasure

/-!
# The slide of a triangle

The third Reidemeister move slides a strand across the crossing of two others. In the proofs it is
the relation `Canon.UnorientedDiagram.IsSlideOf` between codes with numbered crossings, officially
the relation `Diagram.PD.IsOmega3` between diagrams. The two agree up to the names of the slots and
crossings of the second code.

## Main results

* `Published2.Links.Diagram.trianglePerm_ofUnoriented`: the exchange of the passages at a triangle
  is the same permutation of the slots.
* `Published2.Links.Diagram.isOmega3_iff`: the third move relates two codes exactly when the second
  is, up to an isomorphism, a slide of the first.
* `Published2.Links.Diagram.isOmega3_iff_isReidemeisterThree`: the same without the names of the
  corners.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)

variable {D D' : UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The exchange of the passages at a triangle is the same permutation in both parts of the library. -/
theorem trianglePerm_ofUnoriented {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (s t u : Fin 4) :
    (ofUnoriented D hD).trianglePerm ((a, s + 3) : Fin D.numCrossings × Fin 4)
      ((b, t) : Fin D.numCrossings × Fin 4) ((c, u) : Fin D.numCrossings × Fin 4) =
        D.triangleSlide a b c s t u := by
  have h1 : ∀ {x y : Fin D.numCrossings}, x ≠ y → ∀ i j : Fin 4, (x, i) ≠ (y, j) :=
    fun h i j e => h (congrArg Prod.fst e)
  have h2 : ∀ (x : Fin D.numCrossings) {i j : Fin 4}, i ≠ j → (x, i) ≠ (x, j) :=
    fun x i j h e => h (congrArg Prod.snd e)
  have k : ∀ i : Fin 4, i ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 3 + 1 = i ∧
      i + 3 + 2 = i + 1 ∧ i + 1 + 2 = i + 3 := by decide
  have e1 : (ofUnoriented D hD).trianglePerm ((a, s + 3) : Fin D.numCrossings × Fin 4)
      ((b, t) : Fin D.numCrossings × Fin 4) ((c, u) : Fin D.numCrossings × Fin 4) =
      Equiv.swap (a, s + 3 + 1) (b, t + 2) * Equiv.swap (a, s + 3 + 1 + 2) (b, t) *
        Equiv.swap (b, t + 1) (c, u + 2) * Equiv.swap (b, t + 1 + 2) (c, u) *
        Equiv.swap (c, u + 1) (a, s + 3 + 2) * Equiv.swap (c, u + 1 + 2) (a, s + 3) := rfl
  have c1 := commute_swap_swap (h2 a (k s).1) (h1 hab s t) (h1 hab.symm (t + 2) (s + 2))
    (h2 b (k t).1.symm)
  have c2 := commute_swap_swap (h2 b (k t).2.1) (h1 hbc (t + 1) u) (h1 hbc.symm (u + 2) (t + 3))
    (h2 c (k u).1.symm)
  have c3 := commute_swap_swap (h2 c (k u).2.1) (h1 hca (u + 1) (s + 3))
    (h1 hca.symm (s + 1) (u + 3)) (h2 a (k s).2.1)
  rw [e1, (k s).2.2.1, (k s).2.2.2.1, (k t).2.2.2.2, (k u).2.2.2.2, UnorientedDiagram.triangleSlide,
    c1.eq, mul_assoc (_ * _) (Equiv.swap (b, t + 1) _), c2.eq, mul_assoc (_ * _), c3.eq]

/-- The arcs after the slide of a triangle, in both parts of the library. -/
theorem flipEdge_ofUnoriented {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) :
    (ofUnoriented D hD).flipEdge ((a, s + 3) : Fin D.numCrossings × Fin 4)
      ((b, t) : Fin D.numCrossings × Fin 4) ((c, u) : Fin D.numCrossings × Fin 4)
        (D.triangleSlide a b c s t u x) = D.triangleSlide a b c s t u (D.edge x) := by
  have h := trianglePerm_ofUnoriented hD hab hbc hca s t u
  exact (congrArg (fun T : Equiv.Perm (Fin D.numCrossings × Fin 4) =>
    T (D.edge (T.symm (D.triangleSlide a b c s t u x)))) h).trans
      (congrArg (fun y => D.triangleSlide a b c s t u (D.edge y)) (Equiv.symm_apply_apply _ x))

/-- A triangle whose first corner lies on the under strand and whose second corner lies on the over
strand is slid in the second code, the slots of which are named anew. -/
theorem exists_isSlideOf {a b c : (ofUnoriented D hD).Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : (ofUnoriented D hD).edge ((ofUnoriented D hD).rot a) = b)
    (h₂ : (ofUnoriented D hD).edge ((ofUnoriented D hD).rot b) = c)
    (h₃ : (ofUnoriented D hD).edge ((ofUnoriented D hD).rot c) = a)
    (ha : (ofUnoriented D hD).isOver a = false) (hb : (ofUnoriented D hD).isOver b = true)
    (hf : (ofUnoriented D hD).FlipsAt a b c (ofUnoriented D' hD')) :
    ∃ D₁ : UnorientedDiagram, D₁.IsIso D' ∧ D₁.numFreeCircles = D.numFreeCircles ∧
      ∃ a b c s t u e, D.IsSlideOf a b c s t u D₁ e := by
  obtain ⟨hl, e, r, he, ho⟩ := hf
  have hr : ∀ c, r c = 0 ∨ r c = 2 := fun c => by
    have h1 := ho c 1
    rw [isOver_ofUnoriented, isOver_ofUnoriented] at h1
    have key : ∀ s : ZMod 4, decide (1 + s = 1 ∨ 1 + s = 3) =
      decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) → s = 0 ∨ s = 2 := by decide
    exact key _ h1
  let r' : Fin D.numCrossings → Fin 4 := r
  let e' : Fin D.numCrossings ≃ Fin D'.numCrossings := e
  let k : Fin D'.numCrossings → Fin 4 := fun y => r' (e'.symm y)
  have hk : ∀ x, k (e' x) = r' x := fun x => congrArg r' (e'.symm_apply_apply x)
  refine ⟨D'.rotate k, (isIso_rotate_of_even D' fun y => hr (e.symm y)).symm, hl.symm, ?_⟩
  obtain ⟨a, i⟩ := a
  obtain ⟨b, t⟩ := b
  obtain ⟨c, u⟩ := c
  have h4 : ∀ j : ZMod 4, j = j + 1 + 3 ∧ j + 3 + 1 = j := by decide
  obtain ⟨s, rfl⟩ : ∃ s : ZMod 4, i = s + 3 := ⟨i + 1, (h4 i).1⟩
  have k₁ : (ofUnoriented D hD).edge (a, s) = (b, t) := by rw [← h₁, rot, (h4 s).2]
  have hodd : ∀ i : ZMod 4, decide (i = 1 ∨ i = 3) = true → (i : Fin 4).val % 2 = 1 := by decide
  have hodd' : ∀ i : ZMod 4, decide (i + 3 = 1 ∨ i + 3 = 3) = false → (i : Fin 4).val % 2 = 1 := by
    decide
  refine ⟨a, b, c, s, t, u, e', ⟨hab, hbc, Ne.symm hac, k₁, h₂, h₃,
    hodd' s ((isOver_ofUnoriented D hD _).symm.trans ha),
    hodd t ((isOver_ofUnoriented D hD _).symm.trans hb)⟩, fun x => ?_⟩
  have hz := flipEdge_ofUnoriented hD hab hbc (Ne.symm hac) s t u x
  have hy := he (D.triangleSlide a b c s t u x).1 (D.triangleSlide a b c s t u x).2
  generalize D.triangleSlide a b c s t u x = y at hz hy ⊢
  generalize D.triangleSlide a b c s t u (D.edge x) = z at hz ⊢
  have hy' : D'.edge (e' y.1, y.2 + r' y.1) = (e' z.1, z.2 + r' z.1) :=
    hy.trans (congrArg (fun w : (ofUnoriented D hD).Dart =>
      ((e w.1, w.2 + r w.1) : (ofUnoriented D' hD').Dart)) hz)
  have h6 : (D'.rotate k).edge (e' y.1, y.2) = ((D'.edge (e' y.1, y.2 + k (e' y.1))).1,
      (D'.edge (e' y.1, y.2 + k (e' y.1))).2 - k (D'.edge (e' y.1, y.2 + k (e' y.1))).1) := rfl
  rw [hk, hy', hk, add_sub_cancel_right] at h6
  exact h6.symm

/-- The slide of a triangle relates the labelled codes by the flip of a triangle. -/
theorem flipsTriangle_of_isSlideOf {a b c : Fin D.numCrossings} {s t u : Fin 4}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : D.IsSlideOf a b c s t u D' e)
    (hl : D'.numFreeCircles = D.numFreeCircles) :
    (ofUnoriented D hD).FlipsTriangle (ofUnoriented D' hD') := by
  obtain ⟨⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hm⟩ := h
  have h4 : ∀ j : ZMod 4, j + 3 + 1 = j := by decide
  refine ⟨((a, s + 3) : Fin D.numCrossings × Fin 4), ((b, t) : Fin D.numCrossings × Fin 4),
    ((c, u) : Fin D.numCrossings × Fin 4), hab, hbc, Ne.symm hca, ?_, h₂, h₃, fun h => ?_,
    hl.symm, e, fun _ => 0, fun x i => ?_, fun x i => ?_⟩
  · exact (congrArg (fun j : Fin 4 => D.edge (a, j)) (h4 s)).trans h₁
  · have key : ∀ s t : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
      decide (s + 3 = 1 ∨ s + 3 = 3) ≠ decide (t = 1 ∨ t = 3) := by decide
    exact key s t hs ht ((isOver_ofUnoriented D hD _).symm.trans
      (h.1.trans (isOver_ofUnoriented D hD _)))
  · obtain ⟨y, hy⟩ := (D.triangleSlide a b c s t u).surjective (x, i)
    have h5 := flipEdge_ofUnoriented hD hab hbc hca s t u y
    have h6 := hm y
    rw [hy] at h5 h6
    generalize D.triangleSlide a b c s t u (D.edge y) = z at h5 h6
    rw [add_zero]
    refine h6.symm.trans (Eq.trans ?_ (congrArg (fun w : (ofUnoriented D hD).Dart =>
      ((e w.1, w.2 + 0) : (ofUnoriented D' hD').Dart)) h5.symm))
    exact Prod.ext rfl (add_zero (M := ZMod 4) z.2).symm
  · rw [add_zero, isOver_ofUnoriented, isOver_ofUnoriented]

/-- A triangle may be flipped in any relabelling of a code. -/
theorem FlipsTriangle.comp_isIsoVia {P P₁ Q Q₁ : PD} (h : P.FlipsTriangle Q)
    {e : P.Crossing ≃ P₁.Crossing} {q : P.Crossing → ZMod 4} (he : P.IsIsoVia P₁ e q)
    {e' : Q.Crossing ≃ Q₁.Crossing} {q' : Q.Crossing → ZMod 4} (he' : Q.IsIsoVia Q₁ e' q') :
    P₁.FlipsTriangle Q₁ := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hl, hloops, e₀, r₀, hedge, hover⟩ := h
  have hne : ∀ {x y : P.Dart}, x.1 ≠ y.1 → (he.dartEquiv x).1 ≠ (he.dartEquiv y).1 :=
    fun h => e.injective.ne h
  have hflip : ∀ d, P₁.flipEdge (he.dartEquiv a) (he.dartEquiv b) (he.dartEquiv c)
      (he.dartEquiv d) = he.dartEquiv (P.flipEdge a b c d) := fun d => by
    have hT := LinkPoly.Descent.apply_trianglePerm he.dartEquiv.injective
      (fun d => (he.rot_dartEquiv d).symm) (fun d => (he.opp_dartEquiv d).symm) a b c
    have hT' : (P₁.trianglePerm (he.dartEquiv a) (he.dartEquiv b) (he.dartEquiv c)).symm
        (he.dartEquiv d) = he.dartEquiv ((P.trianglePerm a b c).symm d) := by
      rw [Equiv.symm_apply_eq, ← hT, Equiv.apply_symm_apply]
    rw [flipEdge, hT', he.edge_dartEquiv, ← hT, flipEdge]
  refine ⟨he.dartEquiv a, he.dartEquiv b, he.dartEquiv c, hne hab, hne hbc, hne hac, ?_, ?_, ?_,
    ?_, (he.loops_eq.symm.trans hloops).trans he'.loops_eq, e.symm.trans (e₀.trans e'),
    fun y => r₀ (e.symm y) + q' (e₀ (e.symm y)) - q (e.symm y), fun y j => ?_, fun y j => ?_⟩
  · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₁]
  · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₂]
  · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₃]
  · simpa only [he.isOver_dartEquiv] using hl
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨i, rfl⟩ : ∃ i, j = i + q x := ⟨j - q x, (sub_add_cancel j _).symm⟩
    have h5 := hflip (x, i)
    have h6 := he'.edge_dartEquiv (e₀ x, i + r₀ x)
    rw [hedge] at h6
    generalize P.flipEdge a b c (x, i) = w at h5 h6
    simp only [IsIsoVia.dartEquiv_apply] at h5 h6
    simp only [IsIsoVia.dartEquiv_apply, h5, Equiv.trans_apply, e.symm_apply_apply]
    rw [show i + q x + (r₀ x + q' (e₀ x) - q x) = i + r₀ x + q' (e₀ x) by ring, h6]
    exact Prod.ext rfl (by ring)
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨i, rfl⟩ : ∃ i, j = i + q x := ⟨j - q x, (sub_add_cancel j _).symm⟩
    have h5 := he.isOver_dartEquiv (x, i)
    have h6 := he'.isOver_dartEquiv (e₀ x, i + r₀ x)
    simp only [IsIsoVia.dartEquiv_apply] at h5 h6
    simp only [h5, Equiv.trans_apply, e.symm_apply_apply]
    rw [show i + q x + (r₀ x + q' (e₀ x) - q x) = i + r₀ x + q' (e₀ x) by ring, h6, hover]

/-- **The third move.** The labelled codes of two planar codes differ by a third Reidemeister move
exactly when the second code is, up to an isomorphism, a slide of a triangle of the first. -/
theorem isOmega3_iff :
    (ofUnoriented D hD).IsOmega3 (ofUnoriented D' hD') ↔
      ∃ D₁ : UnorientedDiagram, D₁.IsIso D' ∧ D₁.numFreeCircles = D.numFreeCircles ∧
        ∃ a b c s t u e, D.IsSlideOf a b c s t u D₁ e := by
  have key : ∀ {D D' : UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar),
      (ofUnoriented D hD).FlipsTriangle (ofUnoriented D' hD') →
        ∃ D₁ : UnorientedDiagram, D₁.IsIso D' ∧ D₁.numFreeCircles = D.numFreeCircles ∧
          ∃ a b c s t u e, D.IsSlideOf a b c s t u D₁ e := by
    rintro D D' hD hD' ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hl, hf⟩
    have hrot : ∀ {a b c : (ofUnoriented D hD).Dart}, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
        (ofUnoriented D hD).FlipsAt a b c (ofUnoriented D' hD') →
          (ofUnoriented D hD).FlipsAt b c a (ofUnoriented D' hD') := by
      intro a b c hab hbc hac h
      have hfl : (ofUnoriented D hD).flipEdge b c a = (ofUnoriented D hD).flipEdge a b c :=
        funext fun d => by rw [flipEdge, flipEdge, trianglePerm_rotate _ hab hbc hac]
      rw [FlipsAt, hfl]
      exact h
    have hcases : ∀ x y z : Bool, ¬ (x = y ∧ y = z) →
        (x = false ∧ y = true) ∨ (y = false ∧ z = true) ∨ (z = false ∧ x = true) := by decide
    rcases hcases _ _ _ hl with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
    · exact exists_isSlideOf hD hD' hab hbc hac h₁ h₂ h₃ ha hb hf
    · exact exists_isSlideOf hD hD' hbc hac.symm hab.symm h₂ h₃ h₁ hb hc (hrot hab hbc hac hf)
    · exact exists_isSlideOf hD hD' hac.symm hab hbc.symm h₃ h₁ h₂ hc ha
        (hrot hbc hac.symm hab.symm (hrot hab hbc hac hf))
  constructor
  · rintro (h | h)
    · exact key hD hD' h
    · obtain ⟨D₁, hi, hl, a, b, c, s, t, u, e, h⟩ := key hD' hD h
      have hD₁ := hi.isPlanar_iff.2 hD
      have h1 := flipsTriangle_of_isSlideOf hD₁ hD' h.reverse hl.symm
      obtain ⟨e₁, q₁, he₁⟩ := (iso_iff _ _).1 (hi.iso_ofUnoriented hD₁ hD)
      obtain ⟨e₂, q₂, he₂⟩ := (iso_iff _ _).1 (Iso.refl (ofUnoriented D' hD'))
      exact key hD hD' (FlipsTriangle.comp_isIsoVia h1 he₁ he₂)
  · rintro ⟨D₁, hi, hl, a, b, c, s, t, u, e, h⟩
    have hD₁ := hi.isPlanar_iff.2 hD'
    obtain ⟨e₁, q₁, he₁⟩ := (iso_iff _ _).1 (Iso.refl (ofUnoriented D hD))
    obtain ⟨e₂, q₂, he₂⟩ := (iso_iff _ _).1 (hi.iso_ofUnoriented hD₁ hD')
    exact Or.inl (FlipsTriangle.comp_isIsoVia (flipsTriangle_of_isSlideOf hD hD₁ h hl) he₁ he₂)

/-- The same for the relation `Canon.UnorientedDiagram.IsReidemeisterThree`, which hides the places
of the triangle. -/
theorem isOmega3_iff_isReidemeisterThree :
    (ofUnoriented D hD).IsOmega3 (ofUnoriented D' hD') ↔
      ∃ D₁ : UnorientedDiagram, D₁.IsIso D' ∧ D.IsReidemeisterThree D₁ :=
  isOmega3_iff hD hD'

end Published2.Links.Diagram
