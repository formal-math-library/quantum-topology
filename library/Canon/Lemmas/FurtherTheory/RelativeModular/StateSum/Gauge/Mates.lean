/-
The two sides of a face of a complex of tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality

/-!
# Glued sides

The mate of a side is the other side of its face. The matching is odd and is the only one that
keeps the vertices; in particular no tetrahedron is glued to itself.

## Main definitions and results

* `SpineCalculus.TetComplex.mate`, `SpineCalculus.TetComplex.exists_gluing`.
* `SpineCalculus.TetComplex.mate_fst_ne`: no tetrahedron is glued to itself.
* `SpineCalculus.TetComplex.Colouring.cornerDegree`: degrees between the corners of a tetrahedron.
-/

namespace SpineCalculus

namespace TetComplex

variable (K : TetComplex)

/-- The other side of the face of a side. -/
def mate (x : K.Tet × Fin 4) : K.Tet × Fin 4 :=
  K.side ((K.side.symm x).1, !(K.side.symm x).2)

/-- The mate of the mate is the side itself. -/
@[simp]
theorem mate_mate (x : K.Tet × Fin 4) : K.mate (K.mate x) = x := by
  simp [mate]

/-- A side differs from its mate. -/
theorem mate_ne (x : K.Tet × Fin 4) : K.mate x ≠ x := fun h => by
  have := congrArg (fun y => (K.side.symm y).2) h
  simp [mate] at this

/-- Mates are in one face. -/
theorem faceOf_mate (x : K.Tet × Fin 4) :
    K.faceOf (K.mate x).1 (K.mate x).2 = K.faceOf x.1 x.2 := by
  simp [faceOf, mate]

/-- A side in the face of another one is that side or its mate. -/
theorem eq_or_eq_mate {x y : K.Tet × Fin 4} (h : K.faceOf y.1 y.2 = K.faceOf x.1 x.2) :
    y = x ∨ y = K.mate x := by
  obtain ⟨⟨f, i⟩, rfl⟩ := K.side.surjective x
  obtain ⟨⟨g, j⟩, rfl⟩ := K.side.surjective y
  rw [K.faceOf_side, K.faceOf_side] at h
  obtain rfl : g = f := h
  cases i <;> cases j <;> simp [mate]

/-- The matching of a side with its mate: odd, keeping vertices and edges. -/
theorem exists_gluing (x : K.Tet × Fin 4) : ∃ ρ : Equiv.Perm (Fin 4),
    Equiv.Perm.sign ρ = -1 ∧ ρ x.2 = (K.mate x).2 ∧ ∀ b, b ≠ x.2 →
      K.vertex (K.mate x).1 (ρ b) = K.vertex x.1 b ∧
        ∀ a, a ≠ x.2 → a ≠ b → K.edge (K.mate x).1 (ρ a) (ρ b) = K.edge x.1 a b := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := K.side.surjective x
  · refine ⟨K.perm f, K.sign_perm f, by simpa [mate] using K.perm_apex f, fun b hb => ⟨?_, ?_⟩⟩
    · simpa [mate] using K.vertex_perm f b hb
    · exact fun a ha hab => by simpa [mate] using K.edge_perm f a b hab ha hb
  · refine ⟨(K.perm f).symm, by rw [Equiv.Perm.sign_symm, K.sign_perm f],
      by simp [mate, ← K.perm_apex f], fun b hb => ?_⟩
    have hne : ∀ b, b ≠ (K.side (f, true)).2 → (K.perm f).symm b ≠ (K.side (f, false)).2 :=
      fun b hb h => hb (by rw [← K.perm_apex f, ← h, Equiv.apply_symm_apply])
    refine ⟨?_, fun a ha hab => ?_⟩
    · simpa [mate] using (K.vertex_perm f _ (hne b hb)).symm
    · simpa [mate] using
        (K.edge_perm f _ _ ((K.perm f).symm.injective.ne hab) (hne a ha) (hne b hb)).symm

/-- A matching that keeps the vertices is the only one. -/
theorem gluing_unique {x y : K.Tet × Fin 4} {ρ σ : Equiv.Perm (Fin 4)} (hρ : ρ x.2 = y.2)
    (hσ : σ x.2 = y.2) (hρv : ∀ b, b ≠ x.2 → K.vertex y.1 (ρ b) = K.vertex x.1 b)
    (hσv : ∀ b, b ≠ x.2 → K.vertex y.1 (σ b) = K.vertex x.1 b) : ρ = σ :=
  Equiv.ext fun b => if hb : b = x.2 then by rw [hb, hρ, hσ]
    else K.vertex_injective _ ((hρv b hb).trans (hσv b hb).symm)

/-- No tetrahedron is glued to itself. -/
theorem mate_fst_ne (x : K.Tet × Fin 4) : (K.mate x).1 ≠ x.1 := by
  intro h
  obtain ⟨ρ, hs, hx, hρ⟩ := K.exists_gluing x
  have hfix : ∀ b, b ≠ x.2 → ρ b = b := fun b hb => K.vertex_injective x.1 (h ▸ (hρ b hb).1)
  have hone : ρ = 1 := Equiv.ext fun b => by
    by_cases hb : b = x.2
    · subst hb
      by_contra hne
      exact hne (ρ.injective (hfix _ hne))
    · exact hfix b hb
  rw [hone, map_one] at hs
  exact absurd hs (by decide)

/-- The matching of a side with its mate. -/
noncomputable def gluing (x : K.Tet × Fin 4) : Equiv.Perm (Fin 4) :=
  (K.exists_gluing x).choose

/-- The matching is odd. -/
theorem sign_gluing (x : K.Tet × Fin 4) : Equiv.Perm.sign (K.gluing x) = -1 :=
  (K.exists_gluing x).choose_spec.1

/-- The matching carries the opposite vertex to the opposite vertex. -/
theorem gluing_apex (x : K.Tet × Fin 4) : K.gluing x x.2 = (K.mate x).2 :=
  (K.exists_gluing x).choose_spec.2.1

/-- The matching keeps vertices and edges. -/
theorem vertex_gluing (x : K.Tet × Fin 4) : ∀ b, b ≠ x.2 →
    K.vertex (K.mate x).1 (K.gluing x b) = K.vertex x.1 b ∧
      ∀ a, a ≠ x.2 → a ≠ b →
        K.edge (K.mate x).1 (K.gluing x a) (K.gluing x b) = K.edge x.1 a b :=
  (K.exists_gluing x).choose_spec.2.2

/-- The matchings in the two directions are inverse. -/
theorem gluing_mate_mul (x : K.Tet × Fin 4) : K.gluing (K.mate x) * K.gluing x = 1 := by
  refine K.gluing_unique (x := x) (y := x) ?_ rfl (fun b hb => ?_) fun b _ => rfl
  · rw [Equiv.Perm.mul_apply, K.gluing_apex, K.gluing_apex, K.mate_mate]
  · have hb' : K.gluing x b ≠ (K.mate x).2 := fun h =>
      hb ((K.gluing x).injective (h.trans (K.gluing_apex x).symm))
    have h := (K.vertex_gluing (K.mate x) _ hb').1
    rw [K.mate_mate] at h
    exact h.trans (K.vertex_gluing x b hb).1

variable {K} {G : Type*} [AddCommGroup G]

/-- The degree from a corner of a tetrahedron to another, zero from a corner to itself. -/
def Colouring.cornerDegree (Φ : K.Colouring G) (t : K.Tet) (a b : Fin 4) : G :=
  if a = b then 0 else Φ.value (K.edge t a b) (K.vertex t a)

/-- Degrees between corners add up. -/
theorem Colouring.cornerDegree_add (Φ : K.Colouring G) (t : K.Tet) (a b c : Fin 4) :
    Φ.cornerDegree t a c = Φ.cornerDegree t a b + Φ.cornerDegree t b c := by
  unfold cornerDegree
  by_cases hab : a = b
  · subst hab; simp
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl, if_neg hab, if_neg hbc, K.edge_symm t a b,
      Φ.value_neg _ _ _ (K.ends_edge t a b hab), add_neg_cancel]
  rw [if_neg hac, if_neg hab, if_neg hbc, Φ.value_add t a b c hab hbc hac]

end TetComplex

end SpineCalculus
