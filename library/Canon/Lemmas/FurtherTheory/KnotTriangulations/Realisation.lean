/-
The space glued from a closed ordered triangulation.
-/
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Gluing
import Canon.Lemmas.FurtherTheory.MarkedGluing.Comparison

/-!
# The space of a closed ordered triangulation

A closed ordered triangulation with numbered tetrahedra is glued to a triangulation by glued
tetrahedra: a face is the side with the smaller number in its pair, and its gluing map keeps the
order of the vertices.  So a table with the gluings of an ordered triangulation gives glued pairs.

## Main definitions

* `FurtherTheory.TriangulationSigns.realisation`: the triangulation by glued tetrahedra.
* `FurtherTheory.TriangulationSigns.IsTable`: a table with the gluings of an ordered triangulation.

## Main results

* `FurtherTheory.TriangulationSigns.isGluedPair_image`: the glued pair of a table.
-/

noncomputable section

open TuraevViro QuantumTeichmuller

namespace FurtherTheory.TriangulationSigns

variable {X : OrderedTriangulation} {n : ℕ} (ν : X.Tet ≃ Fin n)

/-- The number of a side of a tetrahedron. -/
def sideNumber (s : X.Tet × Fin 4) : Fin (n * 4) :=
  finProdFinEquiv (ν s.1, s.2)

/-- The sides with the smaller number in their pair. -/
abbrev FirstSide : Type :=
  {s : X.Tet × Fin 4 // sideNumber ν s < sideNumber ν (X.partner s)}

/-- The two sides of a face. -/
def sideEquiv (hX : X.IsClosed) : FirstSide ν × Bool ≃ X.Tet × Fin 4 :=
  Equiv.ofBijective (fun p => bif p.2 then X.partner p.1.1 else p.1.1) <| by
    have hinj : Function.Injective (sideNumber ν) := fun s s' h => by
      have h' := finProdFinEquiv.injective h
      rw [Prod.mk.injEq] at h'
      exact Prod.ext (ν.injective h'.1) h'.2
    constructor
    · rintro ⟨⟨s, hs⟩, a⟩ ⟨⟨s', hs'⟩, b⟩ h
      cases a <;> cases b
      · obtain rfl : s = s' := h
        rfl
      · obtain rfl : s = X.partner s' := h
        rw [X.partner_involutive] at hs
        exact absurd (hs.trans hs') (lt_irrefl _)
      · obtain rfl : X.partner s = s' := h
        rw [X.partner_involutive] at hs'
        exact absurd (hs.trans hs') (lt_irrefl _)
      · obtain rfl : s = s' := X.partner_involutive.injective h
        rfl
    · intro s
      rcases lt_trichotomy (sideNumber ν s) (sideNumber ν (X.partner s)) with h | h | h
      · exact ⟨(⟨s, h⟩, false), rfl⟩
      · exact absurd (hinj h).symm (hX s)
      · exact ⟨(⟨X.partner s, by rwa [X.partner_involutive]⟩, true), X.partner_involutive s⟩

/-- The map of the corners of the first side of a face that keeps the order of the vertices. -/
def facePerm (f : FirstSide ν) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' f.1.2).trans (finSuccEquiv' (X.partner f.1).2).symm

/-- The gluing of a face takes the opposite corner to the opposite corner. -/
theorem facePerm_self (f : FirstSide ν) : facePerm ν f f.1.2 = (X.partner f.1).2 := by
  rw [facePerm, Equiv.trans_apply, finSuccEquiv'_at, finSuccEquiv'_symm_none]

/-- The gluing of a face keeps the order of the vertices. -/
theorem facePerm_succAbove (f : FirstSide ν) (k : Fin 3) :
    facePerm ν f (f.1.2.succAbove k) = (X.partner f.1).2.succAbove k := by
  rw [facePerm, Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

section Realisation

variable (hX : X.IsClosed) {M : Type*} [TopologicalSpace M]
  (θ : GluedSpace (sideEquiv ν hX) (facePerm ν) (fun _ _ => False) ≃ₜ M)

/-- The triangulation by glued tetrahedra of a space onto which the tetrahedra are glued. -/
def realisation : GluedTetrahedra M where
  Tet := X.Tet
  Face := FirstSide ν
  fintypeFace := Fintype.ofFinite _
  side := sideEquiv ν hX
  perm := facePerm ν
  perm_apex := facePerm_self ν
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := θ

/-- The gluing is that of the ordered triangulation. -/
theorem hasGluing_realisation : HasGluing X (realisation ν hX θ) (Equiv.refl _) :=
  fun f => ⟨rfl, facePerm_succAbove ν f⟩

/-- One gluing step on the corners of the tetrahedra. -/
def CornerStep (X : OrderedTriangulation) (x y : X.Tet × Fin 4) : Prop :=
  ∃ (i : Fin 4) (j : Fin 3), x.2 = i.succAbove j ∧
    y = ((X.partner (x.1, i)).1, (X.partner (x.1, i)).2.succAbove j)

/-- If the gluings join any two corners of the tetrahedra, there is one vertex. -/
theorem card_vertex_realisation [Nonempty X.Tet]
    (h : ∀ x y : X.Tet × Fin 4, Relation.EqvGen (CornerStep X) x y) :
    Nat.card (realisation ν hX θ).Vertex = 1 := by
  let v : X.Tet × Fin 4 → (realisation ν hX θ).Vertex := fun x => Quot.mk _ ⟨x, not_false⟩
  -- a gluing step from the first side of a face
  have hstep : ∀ (f : FirstSide ν) (j : Fin 3),
      v (f.1.1, f.1.2.succAbove j) = v ((X.partner f.1).1, (X.partner f.1).2.succAbove j) :=
    fun f j => Quot.sound
      ⟨f, rfl, f.1.2.succAbove_ne j, Prod.ext rfl (facePerm_succAbove ν f j).symm⟩
  have hv : ∀ x y, v x = v y := fun x y => by
    induction h x y with
    | rel x y hxy =>
      obtain ⟨i, j, hx, rfl⟩ := hxy
      obtain ⟨t, c⟩ := x
      obtain rfl : c = i.succAbove j := hx
      obtain ⟨⟨⟨f, hlt⟩, b⟩, hf⟩ := (sideEquiv ν hX).surjective (t, i)
      cases b
      · obtain rfl : f = (t, i) := hf
        exact hstep ⟨(t, i), hlt⟩ j
      · obtain rfl : f = X.partner (t, i) := by
          rw [← show X.partner f = (t, i) from hf, X.partner_involutive]
        have := hstep ⟨_, hlt⟩ j
        rw [X.partner_involutive] at this
        exact this.symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [Nat.card_eq_one_iff_unique]
  obtain ⟨t⟩ := ‹Nonempty X.Tet›
  refine ⟨⟨fun a b => ?_⟩, ⟨v (t, 0)⟩⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep b
  exact hv x y

end Realisation

/-- The table `G` has the gluings of the ordered triangulation `X`, whose tetrahedra are numbered by
`ν`. -/
def IsTable (G : MarkedGluing n) : Prop :=
  ∀ t i, G.next (ν t) i = ν (X.partner (t, i)).1 ∧ G.perm (ν t) i i = (X.partner (t, i)).2 ∧
    ∀ k, G.perm (ν t) i (i.succAbove k) = (X.partner (t, i)).2.succAbove k

variable {ν} {G : MarkedGluing n}

/-- The table has the gluings of the triangulation by glued tetrahedra. -/
theorem IsTable.isModel (hG : IsTable ν G) (hX : X.IsClosed) :
    G.IsModel (sideEquiv ν hX) (facePerm ν) ν := by
  have hperm : ∀ (f : FirstSide ν) c, G.perm (ν f.1.1) f.1.2 c = facePerm ν f c := fun f c => by
    rcases Fin.eq_self_or_eq_succAbove f.1.2 c with rfl | ⟨k, rfl⟩
    · exact (hG _ _).2.1.trans (facePerm_self ν f).symm
    · exact ((hG _ _).2.2 k).trans (facePerm_succAbove ν f k).symm
  have hperm' : ∀ (f : FirstSide ν) c,
      G.perm (ν (X.partner f.1).1) (X.partner f.1).2 c = (facePerm ν f).symm c := fun f c => by
    rw [Equiv.eq_symm_apply]
    have h := hG (X.partner f.1).1 (X.partner f.1).2
    rw [Prod.mk.eta, X.partner_involutive] at h
    rcases Fin.eq_self_or_eq_succAbove (X.partner f.1).2 c with hc | ⟨k, hc⟩
    · rw [hc, h.2.1, facePerm_self]
    · rw [hc, h.2.2, facePerm_succAbove]
  intro f s
  cases s
  · exact ⟨(hG _ _).1, hperm f⟩
  · refine ⟨(hG _ _).1.trans ?_, hperm' f⟩
    show ν (X.partner (X.partner f.1)).1 = ν f.1.1
    rw [X.partner_involutive]

/-- **The glued pair of a table.** Let a table have the gluings of a closed ordered triangulation
`X` with one vertex, its marked edges being those that form the edge `e` of `X`.  Then every space
homeomorphic to that of the table is glued from `X`, with the image of the union of the marked edges
as the edge `e`. -/
theorem isGluedPair_image (hX : X.IsClosed) [Nonempty X.Tet]
    (h : ∀ x y : X.Tet × Fin 4, Relation.EqvGen (CornerStep X) x y) (hG : IsTable ν G) {e : X.Edge}
    (he : ∀ t a b, G.mark (ν t) a b = true ↔ ∃ s : TetEdge, s.1 = {a, b} ∧ X.edge t s = e)
    {M : Type*} [TopologicalSpace M] (ψ : G.Space ≃ₜ M) :
    IsGluedPair X (ψ '' G.markedSet) e := by
  let θ := (hG.isModel hX).homeomorph (facePerm_self ν)
  refine ⟨realisation ν hX (θ.trans ψ), Equiv.refl _, hasGluing_realisation ν hX _,
    fun _ _ => not_false, card_vertex_realisation ν hX _ h, ?_⟩
  ext p
  constructor
  · rintro ⟨t, s, x, hs, hx, rfl⟩
    obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 s.2
    refine ⟨_, ⟨ν t, ⟨x.1, x.2.1⟩, a, b, (he t a b).2 ⟨s, hab, hs⟩, fun c hca hcb => hx c ?_, rfl⟩,
      rfl⟩
    rw [hab]
    simp [hca, hcb]
  · rintro ⟨_, ⟨t, x, a, b, hab, hx, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := ν.surjective t
    obtain ⟨s, hs, hst⟩ := (he t a b).1 hab
    refine ⟨t, s, ⟨x.1, x.2, fun _ h => h.elim⟩, hst, fun c hc => hx c ?_ ?_, rfl⟩ <;>
      rintro rfl <;> exact hc (by simp [hs])

end FurtherTheory.TriangulationSigns

end
