/-
The genus of the facets of a closed foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSurfaces

/-!
# The genus of a facet

A facet of a closed foam has as many boundary circles as there are annuli in it along the singular
curves, and its Euler characteristic, its genus `g` and the number `b` of its boundary circles are
related by `χ = 2 - 2 g - b`.

## Main results

* `KhovanovFoam.IsLabelling.two_mul_one_sub_genus`: this relation for the facets of the underlying
  pre-foam.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

namespace IsLabelling

variable {l : Fin T → Fin 3} (hl : IsLabelling vertex l)
include hl

/-- The three sides at a singular edge are told by their labels. -/
theorem turn_spec {s : Fin T × Fin 3} (hs : IsBinding vertex s) (i : Fin 3) :
    edge vertex (turn vertex s i) = edge vertex s ∧ l (turn vertex s i).1 = l s.1 + 2 * i := by
  classical
  have hex : ∃ p : (Fin T × Fin 3) × (Fin T × Fin 3), IsTurn vertex s p.1 p.2 := by
    obtain ⟨s', s'', h⟩ := hl.exists_turn s hs
    exact ⟨(s', s''), h⟩
  have hsp := hex.choose_spec
  have h1 := hl.turn_eq _ _ _ hs hsp
  rw [turn, dif_pos hex]
  fin_cases i
  · exact ⟨rfl, (add_zero _).symm⟩
  · exact ⟨hsp.1, h1.1⟩
  · exact ⟨hsp.2.1, h1.2⟩

/-- The labels of the facets at a singular curve. -/
theorem exists_turn_eq {s s' : Fin T × Fin 3} (hs : IsBinding vertex s)
    (he : edge vertex s' = edge vertex s) : ∃ i, turn vertex s i = s' := by
  refine ⟨2 * (l s'.1 - l s.1), ?_⟩
  obtain ⟨h1, h2⟩ := hl.turn_spec hs (2 * (l s'.1 - l s.1))
  refine hl.isColouring.eq_of_isBinding (h1.trans he.symm) ((isBinding_congr he).2 hs) ?_
  rw [h2]
  generalize l s'.1 = a
  generalize l s.1 = b
  revert a b
  decide

/-- The singular curve of a side along the edge of a given one. -/
theorem mk_turn (C : SingularCurve vertex) (i : Fin 3)
    (hb : IsBinding vertex (turn vertex C.out.1 i)) :
    (Quot.mk _ ⟨turn vertex C.out.1 i, hb⟩ : SingularCurve vertex) = C := by
  conv_rhs => rw [← Quot.out_eq C]
  refine Quot.sound ⟨tail vertex C.out.1, ?_, Sym2.mem_mk_left _ _⟩
  rw [(hl.turn_spec C.out.2 i).1]
  exact Sym2.mem_mk_left _ _

variable (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
include h hc

/-- A facet at a singular curve is one of the three annuli there. -/
theorem existsUnique_annulus_eq (s : {s // IsBinding vertex s}) {s' : Fin T × Fin 3}
    (he : edge vertex s' = edge vertex s.1) :
    ∃! i, annulus vertex (Quot.mk _ s) i = facetOf vertex s'.1 := by
  have hout : (Quot.mk _ s : SingularCurve vertex) =
      Quot.mk _ (Quot.mk _ s : SingularCurve vertex).out := (Quot.out_eq _).symm
  obtain ⟨r, hr, hf⟩ := h.exists_facetOf_eq hc hout he
  obtain ⟨i, rfl⟩ := hl.exists_turn_eq (Quot.mk _ s : SingularCurve vertex).out.2 hr
  refine ⟨i, hf, fun j hj => ?_⟩
  have h1 := hl.isColouring.eq_of_facetOf_eq (hj.trans hf.symm)
  rw [(hl.turn_spec (Quot.mk _ s : SingularCurve vertex).out.2 j).2,
    (hl.turn_spec (Quot.mk _ s : SingularCurve vertex).out.2 i).2] at h1
  have key : ∀ a i j : Fin 3, a + 2 * j = a + 2 * i → j = i := by decide
  exact key _ _ _ h1

omit hl in
/-- Boundary sides of a facet along the same singular curve lie on the same boundary circle. -/
theorem boundary_eq {f : Facet vertex}
    (x y : {x // IsBoundarySide (fun t : facetTriangles vertex f => vertex t) x})
    (hxy : (Quot.mk _ ⟨((x.1.1 : Fin T), x.1.2), (h.isBoundarySide_iff hc _).1 x.2⟩ :
      SingularCurve vertex) =
      Quot.mk _ ⟨((y.1.1 : Fin T), y.1.2), (h.isBoundarySide_iff hc _).1 y.2⟩) :
    Quot.mk (BoundarySidesMeet fun t : facetTriangles vertex f => vertex t) x = Quot.mk _ y := by
  have key : ∀ a b : {s // IsBinding vertex s}, Relation.EqvGen (SingularMeet vertex) a b →
      ∀ x y : {x // IsBoundarySide (fun t : facetTriangles vertex f => vertex t) x},
        edge vertex ((x.1.1 : Fin T), x.1.2) = edge vertex a.1 →
        edge vertex ((y.1.1 : Fin T), y.1.2) = edge vertex b.1 →
        Quot.mk (BoundarySidesMeet fun t : facetTriangles vertex f => vertex t) x =
          Quot.mk _ y := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro x y hx hy
      obtain ⟨v, hv, hv'⟩ := hab
      rw [← hx, edge, Sym2.mem_iff] at hv
      rw [← hy, edge, Sym2.mem_iff] at hv'
      exact Quot.sound ⟨v, hv, hv'⟩
    | refl a =>
      intro x y hx hy
      refine Quot.sound ⟨tail vertex ((x.1.1 : Fin T), x.1.2), .inl rfl, ?_⟩
      have : tail vertex ((x.1.1 : Fin T), x.1.2) ∈ edge vertex ((y.1.1 : Fin T), y.1.2) := by
        rw [hy, ← hx, edge]
        exact Sym2.mem_mk_left _ _
      rw [edge, Sym2.mem_iff] at this
      exact this
    | symm a b _ ih => exact fun x y hx hy => (ih y x hy hx).symm
    | trans a b c hab _ ih1 ih2 =>
      intro x y hx hy
      obtain ⟨r, hr, hf⟩ := h.exists_facetOf_eq hc (Quot.eqvGen_sound hab) hx
      have hrf : r.1 ∈ facetTriangles vertex f :=
        IsComplex.mem_facetTriangles.2 (hf.trans (IsComplex.mem_facetTriangles.1 x.1.1.2))
      have hrb : IsBoundarySide (fun t : facetTriangles vertex f => vertex t) (⟨r.1, hrf⟩, r.2) :=
        (h.isBoundarySide_iff hc _).2 ((isBinding_congr hr).2 b.2)
      exact (ih1 x ⟨_, hrb⟩ hx hr).trans (ih2 ⟨_, hrb⟩ y hr hy)
  exact key _ _ (Quot.eqvGen_exact hxy) x y rfl rfl

/-- A facet has as many boundary circles as there are annuli in it along the singular curves. -/
theorem card_boundary (f : Facet vertex) :
    Nat.card (Quot (BoundarySidesMeet fun t : facetTriangles vertex f => vertex t)) =
      Nat.card {x : SingularCurve vertex × Fin 3 // annulus vertex x.1 x.2 = f} := by
  have hmem : ∀ x : {x : SingularCurve vertex × Fin 3 // annulus vertex x.1 x.2 = f},
      (turn vertex x.1.1.out.1 x.1.2).1 ∈ facetTriangles vertex f := fun x =>
    IsComplex.mem_facetTriangles.2 x.2
  have hbd : ∀ x, IsBoundarySide (fun t : facetTriangles vertex f => vertex t)
      (⟨_, hmem x⟩, (turn vertex x.1.1.out.1 x.1.2).2) := fun x =>
    (h.isBoundarySide_iff hc _).2 ((isBinding_congr (hl.turn_spec x.1.1.out.2 _).1).2 x.1.1.out.2)
  have hcurve : ∀ x y : {x // IsBoundarySide (fun t : facetTriangles vertex f => vertex t) x},
      Quot.mk (BoundarySidesMeet fun t : facetTriangles vertex f => vertex t) x = Quot.mk _ y →
      (Quot.mk _ ⟨((x.1.1 : Fin T), x.1.2), (h.isBoundarySide_iff hc _).1 x.2⟩ :
        SingularCurve vertex) =
        Quot.mk _ ⟨((y.1.1 : Fin T), y.1.2), (h.isBoundarySide_iff hc _).1 y.2⟩ := by
    intro x y hxy
    have := congrArg (Quot.lift (fun x : {x // IsBoundarySide
      (fun t : facetTriangles vertex f => vertex t) x} => (Quot.mk _ ⟨((x.1.1 : Fin T), x.1.2),
        (h.isBoundarySide_iff hc _).1 x.2⟩ : SingularCurve vertex)) fun a b hab => ?_) hxy
    · exact this
    · obtain ⟨v, hv, hv'⟩ := hab
      exact Quot.sound ⟨v, Sym2.mem_iff.2 hv, Sym2.mem_iff.2 hv'⟩
  symm
  refine Nat.card_eq_of_bijective (fun x => Quot.mk _ ⟨_, hbd x⟩) ⟨fun x y hxy => ?_, fun c => ?_⟩
  · have h1 : x.1.1 = y.1.1 := by
      have := hcurve _ _ hxy
      rwa [hl.mk_turn, hl.mk_turn] at this
    obtain ⟨i, -, hi⟩ := hl.existsUnique_annulus_eq h hc x.1.1.out
      (s' := turn vertex x.1.1.out.1 x.1.2) (hl.turn_spec x.1.1.out.2 _).1
    rw [Quot.out_eq] at hi
    have h2 : annulus vertex x.1.1 y.1.2 = f := by rw [h1]; exact y.2
    exact Subtype.ext (Prod.ext h1 ((hi _ rfl).trans (hi _ (h2.trans x.2.symm)).symm))
  · obtain ⟨y, rfl⟩ := Quot.exists_rep c
    obtain ⟨i, hi, -⟩ := hl.existsUnique_annulus_eq h hc
      ⟨((y.1.1 : Fin T), y.1.2), (h.isBoundarySide_iff hc _).1 y.2⟩ rfl
    refine ⟨⟨(_, i), hi.trans (IsComplex.mem_facetTriangles.1 y.1.1.2)⟩, boundary_eq h hc _ _ ?_⟩
    exact hl.mk_turn _ _ _

omit hl h hc in
/-- The Euler characteristic of a set of triangles in terms of the surface that they make up. -/
theorem eulerChar_eq (A : Finset (Fin T)) : eulerChar vertex A =
    (Nat.card (Set.range fun x : A × Fin 3 => vertex x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : A × Fin 3 => s(vertex x.1 x.2, vertex x.1 (x.2 + 1))) +
        Nat.card A := by
  classical
  have key : ∀ {β : Type} [DecidableEq β] (g : Fin T × Fin 3 → β),
      ((A ×ˢ Finset.univ).image g).card =
        Nat.card (Set.range fun x : A × Fin 3 => g ((x.1 : Fin T), x.2)) := by
    intro β _ g
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.setCongr ?_)
    ext b
    simp
  rw [eulerChar, key, key, Nat.card_eq_finsetCard]
  rfl

/-- The Euler characteristic of a facet is `2 - 2 g - b`. -/
theorem two_mul_one_sub_genus (dots : Fin T → ℕ) (f : Facet vertex) :
    2 * (1 - (((preFoam vertex dots).genus f : ℕ) : ℤ)) =
      eulerChar vertex (facetTriangles vertex f) +
        Nat.card {x : SingularCurve vertex × Fin 3 // annulus vertex x.1 x.2 = f} := by
  have hs := h.isTriangleSurface hc hl.isColouring f
  have h1 := hs.even_euler_add_boundary
  have h2 := hs.euler_le_two_mul_components
  rw [hl.card_boundary h hc f] at h1 h2
  have h3 : Nat.card (Quot (TrianglesMeet fun t : facetTriangles vertex f => vertex t)) ≤ 1 := by
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Quot.induction_on₂ a b fun s t => ?_⟩
    have key : ∀ s t : Fin T, Relation.EqvGen (RegularAdj vertex) s t →
        ∀ (hs : s ∈ facetTriangles vertex f) (ht : t ∈ facetTriangles vertex f),
          Quot.mk (TrianglesMeet fun t : facetTriangles vertex f => vertex t) ⟨s, hs⟩ =
            Quot.mk _ ⟨t, ht⟩ := by
      intro s t hst
      induction hst with
      | rel a b hab =>
        intro ha hb
        obtain ⟨-, k, k', he, -⟩ := hab
        have : vertex a k ∈ edge vertex (b, k') := he ▸ Sym2.mem_mk_left _ _
        rw [edge, Sym2.mem_iff] at this
        exact Quot.sound (this.elim (fun e => ⟨k, k', e⟩) fun e => ⟨k, k' + 1, e⟩)
      | refl a => exact fun _ _ => rfl
      | symm a b _ ih => exact fun ha hb => (ih hb ha).symm
      | trans a b c hab _ ih1 ih2 =>
        intro ha hc'
        have hb : b ∈ facetTriangles vertex f := IsComplex.mem_facetTriangles.2
          ((Quot.eqvGen_sound hab).symm.trans (IsComplex.mem_facetTriangles.1 ha))
        exact (ih1 ha hb).trans (ih2 hb hc')
    exact key s t (Quot.eqvGen_exact ((IsComplex.mem_facetTriangles.1 s.2).trans
      (IsComplex.mem_facetTriangles.1 t.2).symm)) s.2 t.2
  rw [← eulerChar_eq] at h1 h2
  obtain ⟨m, hm⟩ := h1
  simp only
  omega

end IsLabelling

end KhovanovFoam
