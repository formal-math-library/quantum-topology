/-
The facets of thickness one and two of a foam, oriented as in Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Selection

/-!
# The thin facets of a `gl₃` foam

In a foam whose facets have thickness at most three, the facets of thickness one, and those of
thickness two turned round, are a foam without thicknesses: along a binding of thicknesses `1`,
`1`, `2` the boundaries of all three facets run in the same direction, and along one of thicknesses
`1`, `2`, `3` the two facets that remain are oriented coherently.

## Main definitions

* `GlFoam.Foam.thinSign`: the orientation of the facets of thickness one and two.
* `GlFoam.Foam.thinVertex`: the triangles of these facets, so oriented.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α]

namespace Foam

variable (F : Foam α)

/-- The sign with which a triangle is taken: `1` for thickness one, `-1` for thickness two, and
`0`, that is, not at all, for greater thickness. -/
def thinSign (t : Fin F.numTriangles) : ℤ :=
  if F.thickness (F.facet t) = 1 then 1 else if F.thickness (F.facet t) = 2 then -1 else 0

/-- The triangles of thickness one and two, numbered by `e`; those of thickness two are turned
round. -/
def thinVertex {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0}) (t : Fin T) (k : Fin 3) : α :=
  IsUnitCycle.orientedVertex F F.thinSign (e t) k

variable {F}

/-- The sign is the same across a regular edge. -/
theorem thinSign_of_regular {s s' : F.Side} (h : Triangulation.IsRegular F.vertex s)
    (he : edge F.vertex s' = edge F.vertex s) : F.thinSign s'.1 = F.thinSign s.1 := by
  unfold thinSign
  rw [facet_eq_of_regular h he]

/-- The signs at a binding when the thicknesses are at most three. -/
theorem thinSign_of_thick (h3 : ∀ f, F.thickness f ≤ 3) {s : F.Side}
    (hs : IsThick F.vertex F.prev s) :
    (F.thinSign s.1 = -1 ∧ F.thinSign (F.prev s).1 = 1 ∧ F.thinSign (F.prev (F.prev s)).1 = 1) ∨
      F.thinSign s.1 = 0 ∧
        ((F.thinSign (F.prev s).1 = 1 ∧ F.thinSign (F.prev (F.prev s)).1 = -1) ∨
          (F.thinSign (F.prev s).1 = -1 ∧ F.thinSign (F.prev (F.prev s)).1 = 1)) := by
  have h := F.flow s hs
  have h0 := h3 (F.facet s.1)
  have h1 := F.thickness_pos (F.facet (F.prev s).1)
  have h2 := F.thickness_pos (F.facet (F.prev (F.prev s)).1)
  change F.thickness (F.facet s.1) =
    F.thickness (F.facet (F.prev s).1) + F.thickness (F.facet (F.prev (F.prev s)).1) at h
  unfold thinSign
  split_ifs <;> omega

section Sides

variable {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0})

/-- The side of the foam of a side of the thin triangles. -/
def thinSide (s : Fin T × Fin 3) : F.Side :=
  IsUnitCycle.underlyingSide F F.thinSign (e s.1, s.2)

theorem thinSide_injective : Function.Injective (thinSide e) := fun s s' h => by
  have := IsUnitCycle.underlyingSide_injective h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

theorem thinSign_thinSide (s : Fin T × Fin 3) : F.thinSign (thinSide e s).1 ≠ 0 :=
  (e s.1).2

theorem exists_thinSide {s : F.Side} (hs : F.thinSign s.1 ≠ 0) : ∃ x, thinSide e x = s := by
  obtain ⟨x, -, hx⟩ := IsUnitCycle.exists_underlyingSide (w := F.thinSign) hs
  exact ⟨(e.symm x.1, x.2), by rw [thinSide, Equiv.apply_symm_apply]; exact hx⟩

/-- The ends of a side of the thin triangles. -/
theorem ends_thinVertex (s : Fin T × Fin 3) :
    tail (F.thinVertex e) s = F.dirTail F.thinSign (thinSide e s) ∧
      head (F.thinVertex e) s = F.dirHead F.thinSign (thinSide e s) :=
  Prod.ext_iff.1 (IsUnitCycle.triSide_orientedVertex (F := F) (w := F.thinSign) (e s.1, s.2))

theorem edge_thinVertex (s : Fin T × Fin 3) :
    edge (F.thinVertex e) s = edge F.vertex (thinSide e s) := by
  obtain ⟨h1, h2⟩ := ends_thinVertex e s
  rw [edge_eq_dir F.thinSign, ← h1, ← h2]
  rfl

/-- The sides of the thin triangles along an edge are those of the foam that are not of thickness
three. -/
theorem card_sidesAlong_thinVertex (s : Fin T × Fin 3) :
    (sidesAlong (F.thinVertex e) s).card =
      ((sidesAlong F.vertex (thinSide e s)).filter fun u => F.thinSign u.1 ≠ 0).card := by
  rw [← Finset.card_image_of_injective _ (thinSide_injective e)]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, mem_sidesAlong]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [sidesAlong, edge_thinVertex] using hx, thinSign_thinSide e x⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := exists_thinSide e h2
    exact ⟨x, by simpa [sidesAlong, edge_thinVertex] using h1, rfl⟩

/-- Along an edge of the thin triangles there is one side, on the boundary of the foam, or there
are two, running in opposite directions, or three, running in the same direction. -/
theorem thinVertex_cases (h3 : ∀ f, F.thickness f ≤ 3) (s : Fin T × Fin 3) :
    (IsBoundary F.vertex (thinSide e s) ∧ IsBoundary (F.thinVertex e) s) ∨
      (¬ IsBoundary F.vertex (thinSide e s) ∧ Triangulation.IsRegular (F.thinVertex e) s ∧
        ∀ s', s' ≠ s → edge (F.thinVertex e) s' = edge (F.thinVertex e) s →
          tail (F.thinVertex e) s' = head (F.thinVertex e) s) ∨
      (∃ d, IsThick F.vertex F.prev d ∧ F.thinSign d.1 = -1 ∧
          edge F.vertex d = edge F.vertex (thinSide e s)) ∧
        IsBinding (F.thinVertex e) s ∧
        ∀ s', edge (F.thinVertex e) s' = edge (F.thinVertex e) s →
          tail (F.thinVertex e) s' = tail (F.thinVertex e) s := by
  have hs := thinSign_thinSide e s
  have hpos : 0 < (sidesAlong F.vertex (thinSide e s)).card :=
    Finset.card_pos.2 ⟨_, mem_sidesAlong_self _⟩
  have hle := F.sides_le (thinSide e s)
  unfold Triangulation.IsRegular IsBinding IsBoundary
  rw [card_sidesAlong_thinVertex]
  rcases (by omega : (sidesAlong F.vertex (thinSide e s)).card = 1 ∨
      (sidesAlong F.vertex (thinSide e s)).card = 2 ∨
        (sidesAlong F.vertex (thinSide e s)).card = 3) with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
    have hmem := mem_sidesAlong_self (thinSide e s)
    rw [hx, Finset.mem_singleton] at hmem
    rw [hx, ← hmem, Finset.filter_singleton, if_pos hs, Finset.card_singleton]
  · obtain ⟨u, hne, h1, h2, hall⟩ := exists_opposite h
    have hu : F.thinSign u.1 = F.thinSign (thinSide e s).1 :=
      thinSign_of_regular h (mem_sidesAlong.1 (by rw [hall]; simp))
    refine Or.inr (Or.inl ⟨by omega, ?_, fun s' hs' he => ?_⟩)
    · rw [Finset.filter_true_of_mem, h]
      intro x hx
      rw [hall] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs
      · exact hu ▸ hs
    · rw [edge_thinVertex, edge_thinVertex, ← mem_sidesAlong, hall] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      obtain rfl := he.resolve_left fun h' => hs' (thinSide_injective e h')
      rw [(ends_thinVertex e s').1, (ends_thinVertex e s).2]
      simp only [dirTail, dirHead, hu, h1, h2]
  · obtain ⟨d, ⟨hd, hde⟩, -⟩ := existsUnique_thick h
    obtain ⟨n1, n2, n3, hall⟩ := sidesAlong_of_binding hd.1
    obtain ⟨a1, a2, b1, b2⟩ := ends_of_thick hd
    have hmem : ∀ u : F.Side, edge F.vertex u = edge F.vertex (thinSide e s) →
        u = d ∨ u = F.prev d ∨ u = F.prev (F.prev d) := fun u hu => by
      have := mem_sidesAlong.2 (hu.trans hde.symm)
      rw [hall] at this
      simpa using this
    have hcard : (sidesAlong F.vertex (thinSide e s)) = {d, F.prev d, F.prev (F.prev d)} :=
      (sidesAlong_congr hde).symm.trans hall
    rcases thinSign_of_thick h3 hd with ⟨w0, w1, w2⟩ | ⟨w0, h12⟩
    · refine Or.inr (Or.inr ⟨⟨d, hd, w0, hde⟩, ?_, fun s' he => ?_⟩)
      · rw [Finset.filter_true_of_mem, h]
        intro x hx
        rw [hcard] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · rw [edge_thinVertex, edge_thinVertex] at he
        rw [(ends_thinVertex e s').1, (ends_thinVertex e s).1]
        rcases hmem _ he with h' | h' | h' <;> rcases hmem _ rfl with h'' | h'' | h'' <;>
          simp [dirTail, h', h'', w0, w1, w2, a1, b1]
    · refine Or.inr (Or.inl ⟨by omega, ?_, fun s' hs' he => ?_⟩)
      · rw [hcard, Finset.filter_insert, if_neg (by omega), Finset.filter_true_of_mem,
          Finset.card_pair n3.symm]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      · rw [edge_thinVertex, edge_thinVertex] at he
        have hne : thinSide e s' ≠ thinSide e s := fun h' => hs' (thinSide_injective e h')
        have hs'0 := thinSign_thinSide e s'
        rw [(ends_thinVertex e s').1, (ends_thinVertex e s).2]
        rcases hmem _ he with h' | h' | h' <;> rcases hmem _ rfl with h'' | h'' | h'' <;>
          rw [h'] at hs'0 hne ⊢ <;> rw [h''] at hs hne ⊢ <;>
          first
            | exact absurd rfl hne
            | exact absurd w0 hs
            | exact absurd w0 hs'0
            | (rcases h12 with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;>
                simp [dirTail, dirHead, w1, w2, a1, a2, b1, b2])

end Sides

end Foam

end GlFoam
