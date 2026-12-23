/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Grassmannian.TruncatedFunctor
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.SimplexBoundary

/-!
# The points of the realisation

In the realisation of a truncated semi-simplicial variety every point lies inside one simplex, in
one way.

## Main result

* `Module.Grassmannian.SmoothTruncation.existsUnique_mk_eq`: the points of the realisation.
-/

open Set

namespace Module.Grassmannian

open FurtherNotions.WeightFiltration

universe u

section Faces

variable {r : ℕ} {X : Fin r → Type u}
  (d : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) → X ⟨p + 1, hp⟩ → X ⟨p, Nat.lt_of_succ_lt hp⟩)

/-- The gluing of a face of a simplex to the simplex of the face. -/
def FaceGlue (u v : Σ p : Fin r, X p × stdSimplex ℝ (Fin (p.1 + 1))) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)) (x : X ⟨p + 1, hp⟩) (t : stdSimplex ℝ (Fin (p + 1))),
    u = ⟨⟨p + 1, hp⟩, x, stdSimplex.map i.succAbove t⟩ ∧
      v = ⟨⟨p, Nat.lt_of_succ_lt hp⟩, d p hp i x, t⟩

/-- The point `u` of the simplices is glued to `v` by one composite of face maps. -/
def LiesOver (u v : Σ p : Fin r, X p × stdSimplex ℝ (Fin (p.1 + 1))) : Prop :=
  ∃ θ : Fin (v.1 + 1) → Fin (u.1 + 1), StrictMono θ ∧ stdSimplex.map θ v.2.2 = u.2.2 ∧
    FaceAction d u.1 v.1 θ u.2.1 v.2.1

variable {d}

/-- A point on a face of a simplex is glued to the point of the simplex that a composite of face
maps takes that face to. -/
theorem mk_eq_of_faceAction {p q : Fin r} {θ : Fin (q + 1) → Fin (p + 1)} {x : X p} {y : X q}
    (h : FaceAction d p q θ x y) (t : stdSimplex ℝ (Fin (q.1 + 1))) :
    Quot.mk (FaceGlue d) ⟨p, x, stdSimplex.map θ t⟩ = Quot.mk (FaceGlue d) ⟨q, y, t⟩ := by
  induction h with
  | refl p x => rw [stdSimplex.map_id_apply]
  | face p hp i q θ x y _ ih =>
    refine Eq.trans (Quot.sound ⟨p, hp, i, x, stdSimplex.map θ t, ?_, rfl⟩) (ih t)
    rw [stdSimplex.map_comp_apply]

/-- Every point of the simplices lies over an inner point of a simplex. -/
theorem exists_liesOver (p : ℕ) : ∀ (hp : p < r) (x : X ⟨p, hp⟩) (t : stdSimplex ℝ (Fin (p + 1))),
    ∃ v, (∀ k, 0 < v.2.2 k) ∧ LiesOver d ⟨⟨p, hp⟩, x, t⟩ v := by
  have hpos (p : ℕ) (hp : p < r) (x : X ⟨p, hp⟩) (t : stdSimplex ℝ (Fin (p + 1)))
      (ht : ∀ k, t k ≠ 0) : ∃ v, (∀ k, 0 < v.2.2 k) ∧ LiesOver d ⟨⟨p, hp⟩, x, t⟩ v :=
    ⟨⟨⟨p, hp⟩, x, t⟩, fun k => (stdSimplex.zero_le t k).lt_of_ne' (ht k), id, strictMono_id,
      stdSimplex.map_id_apply t, .refl _ x⟩
  induction p with
  | zero =>
    intro hp x t
    refine hpos 0 hp x t fun k hk => one_ne_zero (α := ℝ) ?_
    rw [← stdSimplex.sum_eq_one t]
    exact Finset.sum_eq_zero fun j _ => Subsingleton.elim (α := Fin 1) k j ▸ hk
  | succ p ih =>
    intro hp x t
    by_cases h : ∃ k, t k = 0
    · obtain ⟨i, hi⟩ := h
      obtain ⟨t', rfl⟩ := exists_simplexMap_succAbove hi
      obtain ⟨v, hv, θ, hθ, ht, h⟩ := ih (Nat.lt_of_succ_lt hp) (d p hp i x) t'
      refine ⟨v, hv, i.succAbove ∘ θ, (Fin.strictMono_succAbove i).comp hθ, ?_,
        .face p hp i v.1 θ x v.2.1 h⟩
      exact (stdSimplex.map_comp_apply θ i.succAbove v.2.2).symm.trans (congrArg _ ht)
    · exact hpos _ hp x t fun k hk => h ⟨k, hk⟩

/-- An inner point of a simplex that lies over another one is that point. -/
theorem LiesOver.eq {u v : Σ p : Fin r, X p × stdSimplex ℝ (Fin (p.1 + 1))} (h : LiesOver d u v)
    (hu : ∀ k, 0 < u.2.2 k) : v = u := by
  obtain ⟨p, x, t⟩ := u
  obtain ⟨q, y, s⟩ := v
  obtain ⟨θ, hθ, ht, h⟩ := h
  dsimp only at θ hθ ht h hu
  have hsurj : Function.Surjective θ := fun i => by
    by_contra! hi
    exact (hu i).ne' <| (congrArg (fun s : stdSimplex ℝ (Fin (p.1 + 1)) => s i) ht).symm.trans
      (simplexMap_apply_of_ne hi s)
  obtain rfl : q = p := Fin.ext <| by
    simpa using Fintype.card_of_bijective ⟨hθ.injective, hsurj⟩
  obtain rfl := eq_id_of_strictMono hθ
  rw [stdSimplex.map_id_apply] at ht
  rw [h.eq, ht]

variable (hd : ∀ (p : ℕ) (hp : p + 2 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
  d p (Nat.lt_of_succ_lt hp) i (d (p + 1) hp j.succ x) =
    d p (Nat.lt_of_succ_lt hp) j (d (p + 1) hp i.castSucc x))

include hd

/-- Glued points lie over the same inner points. -/
theorem liesOver_iff_of_faceGlue {u u' v : Σ p : Fin r, X p × stdSimplex ℝ (Fin (p.1 + 1))}
    (h : FaceGlue d u u') (hv : ∀ k, 0 < v.2.2 k) : LiesOver d u v ↔ LiesOver d u' v := by
  obtain ⟨p, hp, i, x, t, rfl, rfl⟩ := h
  constructor
  · rintro ⟨θ, hθ, ht, h⟩
    have hi : ∀ k, θ k ≠ i := fun k hk => (hv k).ne' <| by
      have h1 := simplexMap_apply hθ.injective v.2.2 k
      rw [← h1, hk]
      exact (congrArg (fun s : stdSimplex ℝ (Fin (p + 2)) => s i) ht).trans
        (simplexMap_apply_of_ne (fun k => Fin.succAbove_ne i k) t)
    obtain ⟨θ', hθ', rfl⟩ := exists_succAbove_comp_eq hθ hi
    obtain ⟨f, -, hf⟩ := exists_faceAction (d := d) (fun _ _ _ => True) (fun _ => trivial)
      (fun _ _ _ _ _ _ => trivial) p (Nat.lt_of_succ_lt hp) v.1 θ' hθ'
    refine ⟨θ', hθ', simplexMap_injective Fin.succAbove_right_injective (f := i.succAbove) ?_, ?_⟩
    · exact (stdSimplex.map_comp_apply θ' i.succAbove v.2.2).trans ht
    · rw [FaceAction.unique hd (p + 1) hp v.1 _ x _ _ hθ h (.face p hp i v.1 θ' x _ (hf _))]
      exact hf _
  · rintro ⟨θ, hθ, ht, h⟩
    refine ⟨i.succAbove ∘ θ, (Fin.strictMono_succAbove i).comp hθ, ?_,
      .face p hp i v.1 θ x v.2.1 h⟩
    exact (stdSimplex.map_comp_apply θ i.succAbove v.2.2).symm.trans (congrArg _ ht)

/-- **The points of the realisation.**  Every point comes from exactly one inner point of a
simplex. -/
theorem existsUnique_faceGlue_mk_eq (y : Quot (FaceGlue d)) :
    ∃! v : Σ p : Fin r, X p × stdSimplex ℝ (Fin (p.1 + 1)),
      (∀ k, 0 < v.2.2 k) ∧ Quot.mk (FaceGlue d) v = y := by
  obtain ⟨⟨p, x, t⟩, rfl⟩ := Quot.mk_surjective y
  obtain ⟨v, hv, θ, hθ, ht, h⟩ := exists_liesOver (d := d) p.1 p.2 x t
  have hmk : Quot.mk (FaceGlue d) v = Quot.mk (FaceGlue d) ⟨p, x, t⟩ :=
    (mk_eq_of_faceAction h v.2.2).symm.trans <| by rw [ht]
  refine ⟨v, ⟨hv, hmk⟩, fun v' ⟨hv', h'⟩ => ?_⟩
  have key : ∀ u u', Relation.EqvGen (FaceGlue d) u u' → (LiesOver d u v' ↔ LiesOver d u' v') :=
    fun u u' h => by
      induction h with
      | rel u u' h => exact liesOver_iff_of_faceGlue hd h hv'
      | refl u => rfl
      | symm u u' _ ih => exact ih.symm
      | trans u u' u'' _ _ ih ih' => exact ih.trans ih'
  exact ((key _ _ (Quot.eqvGen_exact (h'.trans hmk.symm))).1
    ⟨id, strictMono_id, stdSimplex.map_id_apply _, .refl _ _⟩).eq hv

end Faces

namespace SmoothTruncation

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {r : ℕ}

/-- **The points of the realisation.**  Every point of the realisation of a truncated
semi-simplicial variety lies inside the simplex of exactly one point of one level, at exactly one
place. -/
theorem existsUnique_mk_eq (D : SmoothTruncation Z r) (y : D.Realisation) :
    ∃! v : Σ p : Fin r, (D.obj p).points × stdSimplex ℝ (Fin (p.1 + 1)),
      (∀ k, 0 < v.2.2 k) ∧ Quot.mk D.Glue v = y :=
  existsUnique_faceGlue_mk_eq (X := fun p => (D.obj p).points) D.face_face y

end SmoothTruncation

end Module.Grassmannian
