import Canon.Lemmas.LinkPoly.FoamEvaluation.SurfaceEuler

/-!
# Part of a triangle surface

If some triangles of a triangle surface are selected so that at every vertex at most one edge of
the boundary of the selection starts and at most one ends, the selection is a triangle surface
with boundary. In particular its Euler characteristic has the parity of the number of its
boundary circles, as needed for the part of a coloured foam whose colours contain two pigments.

* `IsTriangleSurface.restrict`: the selection is a triangle surface.
* `IsTriangleSurface.euler_emod_two_restrict`: its Euler characteristic modulo two.
-/

namespace LinkPoly.FoamEvaluation

variable {T V : Type*} {p : T → Fin 3 → V}

/-- Corners in one class of adjacency are at one vertex. -/
theorem start_eq_of_eqvGen_cornerAdj {x e : T × Fin 3}
    (hxe : Relation.EqvGen (CornerAdj p) x e) : p e.1 e.2 = p x.1 x.2 := by
  induction hxe with
  | rel u v huv => exact huv.1.symm
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih1 ih2 => exact ih2.trans ih1

namespace IsTriangleSurface

/-- A set of triangles of a triangle surface, with at most one boundary edge in and one out at
each vertex, is a triangle surface. -/
theorem restrict [Finite T] (h : IsTriangleSurface p) (A : Set T)
    (hout : ∀ x y : A × Fin 3, IsBoundarySide (fun t : A => p t) x →
      IsBoundarySide (fun t : A => p t) y →
      (triSide (fun t : A => p t) x).1 = (triSide (fun t : A => p t) y).1 → x = y)
    (hin : ∀ x y : A × Fin 3, IsBoundarySide (fun t : A => p t) x →
      IsBoundarySide (fun t : A => p t) y →
      (triSide (fun t : A => p t) x).2 = (triSide (fun t : A => p t) y).2 → x = y) :
    IsTriangleSurface (fun t : A => p t) := by
  classical
  let q : A → Fin 3 → V := fun t => p t
  have sinj : Function.Injective (triSide q) := fun x y hxy => by
    have h1 := h.side_injective (a₁ := ((x.1 : T), x.2)) (a₂ := ((y.1 : T), y.2)) hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1 :)) (congrArg Prod.snd h1 :)
  refine ⟨fun x => h.side_ne ((x.1 : T), x.2), sinj, hout, hin, fun a b hab => ?_⟩
  show Relation.EqvGen (CornerAdj q) a b
  -- the corner past the outgoing edge of a corner, when that edge is not on the boundary
  have hnext : ∀ x : A × Fin 3, ¬IsBoundarySide q x → ∃ y : A × Fin 3,
      q y.1 y.2 = q x.1 x.2 ∧ q y.1 (y.2 + 2) = q x.1 (x.2 + 1) := by
    intro x hx
    obtain ⟨z, hz⟩ : ∃ z, triSide q z = (triSide q x).swap := by
      simpa [IsBoundarySide] using hx
    simp only [triSide, Prod.swap_prod_mk, Prod.mk.injEq] at hz
    exact ⟨(z.1, z.2 + 1), hz.2, by
      simpa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl] using hz.1⟩
  -- a corner is determined by either of its edges at the vertex
  have uniqIn : ∀ x y : T × Fin 3, p x.1 x.2 = p y.1 y.2 →
      p x.1 (x.2 + 2) = p y.1 (y.2 + 2) → x = y := by
    intro x y h1 h2
    have h3 : ((x.1, x.2 + 2) : T × Fin 3) = (y.1, y.2 + 2) := h.side_injective (by
      simp [triSide, h1, h2, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl])
    simp only [Prod.mk.injEq, add_left_inj] at h3
    exact Prod.ext h3.1 h3.2
  have full : ∀ a : A × Fin 3,
      (∀ e, Relation.EqvGen (CornerAdj q) a e → ¬IsBoundarySide q e) →
      ∀ y : T × Fin 3, p y.1 y.2 = q a.1 a.2 →
        ∃ e, Relation.EqvGen (CornerAdj q) a e ∧ ((e.1 : T), e.2) = y := by
    intro a hno
    let C := {e : A × Fin 3 // Relation.EqvGen (CornerAdj q) a e}
    have hC : ∀ x : C, ∃ y : C, q y.1.1 y.1.2 = q x.1.1 x.1.2 ∧
        q y.1.1 (y.1.2 + 2) = q x.1.1 (x.1.2 + 1) := by
      intro x
      obtain ⟨y, hy1, hy2⟩ := hnext x.1 (hno x.1 x.2)
      exact ⟨⟨y, x.2.trans _ _ _ (.rel _ _ ⟨hy1.symm, Or.inr (Or.inl hy2.symm)⟩)⟩, hy1, hy2⟩
    choose f hf1 hf2 using hC
    have finj : Function.Injective f := fun x y hxy => by
      apply Subtype.ext
      apply sinj
      exact Prod.ext (by rw [triSide, triSide, ← hf1 x, ← hf1 y, hxy])
        (by rw [triSide, triSide, ← hf2 x, ← hf2 y, hxy])
    have fsurj := Finite.injective_iff_surjective.1 finj
    -- the class is closed under adjacency of corners in the whole surface
    have closed : ∀ u v : T × Fin 3, CornerAdj p u v →
        ((∃ x : C, ((x.1.1 : T), x.1.2) = u) ↔ ∃ x : C, ((x.1.1 : T), x.1.2) = v) := by
      have key : ∀ u v : T × Fin 3, CornerAdj p u v → (∃ x : C, ((x.1.1 : T), x.1.2) = u) →
          ∃ x : C, ((x.1.1 : T), x.1.2) = v := by
        rintro u v ⟨he, hadj⟩ ⟨x, rfl⟩
        rcases hadj with h1 | h1 | h1 | h1
        · exact ⟨x, h.side_injective (Prod.ext he h1)⟩
        · exact ⟨f x, uniqIn _ _ ((hf1 x).trans he) ((hf2 x).trans h1)⟩
        · obtain ⟨z, rfl⟩ := fsurj x
          exact ⟨z, h.side_injective (Prod.ext ((hf1 z).symm.trans he)
            ((hf2 z).symm.trans h1))⟩
        · exact ⟨x, uniqIn _ _ he h1⟩
      intro u v huv
      refine ⟨key u v huv, key v u ⟨huv.1.symm, ?_⟩⟩
      rcases huv.2 with h1 | h1 | h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr (Or.inl h1.symm))
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr (Or.inr h1.symm))
    intro y hy
    have iff : ∀ {u v}, Relation.EqvGen (CornerAdj p) u v →
        ((∃ x : C, ((x.1.1 : T), x.1.2) = u) ↔ ∃ x : C, ((x.1.1 : T), x.1.2) = v) := by
      intro u v huv
      induction huv with
      | rel u v huv => exact closed u v huv
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
    obtain ⟨x, hx⟩ := (iff (h.link_connected ((a.1 : T), a.2) y hy.symm)).1
      ⟨⟨a, .refl a⟩, rfl⟩
    exact ⟨x.1, x.2, hx⟩
  by_cases hA : ∃ e, Relation.EqvGen (CornerAdj q) a e ∧ IsBoundarySide q e
  · obtain ⟨e, hae, he⟩ := hA
    by_cases hB : ∃ e', Relation.EqvGen (CornerAdj q) b e' ∧ IsBoundarySide q e'
    · obtain ⟨e', hbe, he'⟩ := hB
      have : e = e' := hout e e' he he' ((start_eq_of_eqvGen_cornerAdj hae).trans
        (hab.trans (start_eq_of_eqvGen_cornerAdj hbe).symm))
      subst this
      exact hae.trans _ _ _ (hbe.symm _ _)
    · push Not at hB
      obtain ⟨z, hz, hza⟩ := full b hB ((a.1 : T), a.2) hab
      obtain rfl : z = a :=
        Prod.ext (Subtype.ext (congrArg Prod.fst hza :)) (congrArg Prod.snd hza :)
      exact hz.symm _ _
  · push Not at hA
    obtain ⟨z, hz, hzb⟩ := full a hA ((b.1 : T), b.2) hab.symm
    obtain rfl : z = b :=
      Prod.ext (Subtype.ext (congrArg Prod.fst hzb :)) (congrArg Prod.snd hzb :)
    exact hz

/-- The Euler characteristic of such a selection is congruent modulo two to the number of its
boundary circles. -/
theorem euler_emod_two_restrict [Finite T] (h : IsTriangleSurface p) (A : Set T)
    (hout : ∀ x y : A × Fin 3, IsBoundarySide (fun t : A => p t) x →
      IsBoundarySide (fun t : A => p t) y →
      (triSide (fun t : A => p t) x).1 = (triSide (fun t : A => p t) y).1 → x = y)
    (hin : ∀ x y : A × Fin 3, IsBoundarySide (fun t : A => p t) x →
      IsBoundarySide (fun t : A => p t) y →
      (triSide (fun t : A => p t) x).2 = (triSide (fun t : A => p t) y).2 → x = y) :
    ((Nat.card (Set.range fun x : A × Fin 3 => p x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : A × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) +
      Nat.card A) % 2 = (Nat.card (Quot (BoundarySidesMeet fun t : A => p t)) : ℤ) % 2 := by
  obtain ⟨k, hk⟩ := (h.restrict A hout hin).even_euler_add_boundary
  omega

end IsTriangleSurface

end LinkPoly.FoamEvaluation
