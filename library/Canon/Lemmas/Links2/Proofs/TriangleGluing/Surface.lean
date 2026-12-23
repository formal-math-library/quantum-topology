/-
Gluings of triangles and ideal triangulations of surfaces.
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ExchangeRules
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip

/-!
# Gluings of triangles and ideal triangulations of surfaces

The gluing data `Canon.TriangleGluing` of the proofs are the sides of the faces of the official
ideal triangulations: every ideal triangulation of a surface has gluing data, and gluing data of
finitely many triangles are those of an ideal triangulation of the glued surface.  Under this
correspondence the corners between two edges and the diagonal exchanges of the proofs are the
official ones.

## Main definitions

* `Published2.Links.TriangleGluing.ofSurface`: the gluing data of an ideal triangulation.
* `Published2.Links.TriangleGluing.toSurface`: the ideal triangulation of the glued surface.

## Main statements

* `Published2.Links.TriangleGluing.cornerCount_eq`: the numbers of corners agree.
* `Published2.Links.TriangleGluing.flipStep_iff`: the diagonal exchanges agree.
-/

noncomputable section

open Filter

namespace Published2.Links.TriangleGluing

/-- The gluing data of an official ideal triangulation of a surface: the edge on each side of each
face. -/
def ofSurface {S : Type*} [TopologicalSpace S] {F E : Type*}
    (T : Surface.IdealTriangulation S F E) : Canon.TriangleGluing E F where
  side := T.side
  ncard_incidences e := by
    have := T.finite_faces
    obtain ⟨f, k, hk⟩ := T.side_surjective e
    by_cases h : ∃ q : F × Fin 3, T.side q.1 q.2 = e ∧ q ≠ (f, k)
    · obtain ⟨q, hq, hne⟩ := h
      refine .inr (Set.ncard_eq_two.2 ⟨q, (f, k), hne, Set.ext fun r => ⟨fun hr => ?_, ?_⟩⟩)
      · rcases T.side_le_two r q (f, k) (hr.trans hq.symm) (hq.trans hk.symm) with h | h | h
        exacts [.inl h, absurd h hne, .inr h]
      · rintro (rfl | rfl)
        exacts [hq, hk]
    · push Not at h
      exact .inl (Set.ncard_eq_one.2 ⟨(f, k), Set.ext fun r => ⟨h r, fun hr => hr ▸ hk⟩⟩)

/-- The official ideal triangulation of the surface glued from finitely many triangles by given
gluing data. -/
def toSurface {F E : Type*} [Finite F] (G : Canon.TriangleGluing E F) :
    Surface.IdealTriangulation (Surface.IdealRealization G.side) F E where
  side := G.side
  finite_faces := inferInstance
  side_surjective e := by
    have h : {p : F × Fin 3 | G.side p.1 p.2 = e}.ncard ≠ 0 := by
      rcases G.ncard_incidences e with h | h <;> omega
    obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h
    exact ⟨p.1, p.2, hp⟩
  side_le_two p q r hpq hqr := by
    by_contra! h
    have h3 : ({p, q, r} : Set (F × Fin 3)).ncard = 3 := Set.ncard_eq_three.2
      ⟨p, q, r, h.1, h.2.2, h.2.1, rfl⟩
    have hle : ({p, q, r} : Set (F × Fin 3)).ncard ≤
        {x : F × Fin 3 | G.side x.1 x.2 = G.side r.1 r.2}.ncard := by
      refine Set.ncard_le_ncard ?_
      rintro _ (rfl | rfl | rfl)
      exacts [hpq.trans hqr, hqr, rfl]
    rcases G.ncard_incidences (G.side r.1 r.2) with h | h <;> omega
  toHomeomorph := Homeomorph.refl _

/-- Gluing data of finitely many triangles are the gluing data of the ideal triangulation of the
glued surface. -/
theorem ofSurface_toSurface {F E : Type*} [Finite F] (G : Canon.TriangleGluing E F) :
    ofSurface (toSurface G) = G :=
  rfl

section CornerCount

variable {S : Type*} [TopologicalSpace S] {Γ : Type*} {C : Type*} [Group Γ] [CircularOrder C]
  [MulAction Γ C] {X : Type*} [TopologicalSpace X] [MulAction Γ X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {E F : Type*}

/-- **The numbers of corners agree**: if an official ideal triangulation on a Farey set is the lift
of the triangles of gluing data, then it has as many corners between two edges, the first coming
first anticlockwise, as the gluing data. -/
theorem cornerCount_eq {T : FareySet.IdealTriangulation Γ p cusp E} {G : Canon.TriangleGluing E F}
    (h : T.IsLiftOfSide G.side) (i j : E) : T.cornerCount i j = G.cornerCount i j := by
  rw [h.cornerCount_eq, Canon.TriangleGluing.cornerCount]
  refine Set.ncard_congr (fun c _ => (c.1, c.2 + 2)) ?_ ?_ ?_
  · rintro ⟨f, k⟩ ⟨hi, hj⟩
    refine ⟨?_, hj⟩
    rwa [show k + 2 + 1 = k by rw [add_assoc]; exact add_zero k]
  · rintro ⟨f, k⟩ ⟨f', k'⟩ - - h
    simpa using h
  · rintro ⟨f, k⟩ ⟨hi, hj⟩
    refine ⟨(f, k + 1), ⟨hi, ?_⟩, ?_⟩
    · rwa [show k + 1 + 2 = k by rw [add_assoc]; exact add_zero k]
    · rw [show k + 1 + 2 = k by rw [add_assoc]; exact add_zero k]

/-- Every official ideal triangulation on a Farey set is the lift of the triangles of some gluing
data. -/
theorem exists_isLiftOfSide (T : FareySet.IdealTriangulation Γ p cusp E) :
    ∃ (n : ℕ) (G : Canon.TriangleGluing E (Fin n)), T.IsLiftOfSide G.side := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  exact ⟨n, ofSurface T₀, π, h1, h2, h3, h4⟩

/-- The triangles of gluing data of finitely many triangles, glued to a connected surface, lift to
an official ideal triangulation on a Farey set. -/
theorem exists_fareySet [Finite F] (G : Canon.TriangleGluing E F)
    [ConnectedSpace (Surface.IdealRealization G.side)] :
    ∃ (Γ C X : Type) (_ : Group Γ) (_ : CircularOrder C) (_ : MulAction Γ C)
      (_ : TopologicalSpace X) (_ : MulAction Γ X) (_ : SimplyConnectedSpace X)
      (p : X → Surface.IdealRealization G.side) (cusp : C → Filter X)
      (T : FareySet.IdealTriangulation Γ p cusp E), T.IsLiftOfSide G.side := by
  obtain ⟨Γ, C, X, _, _, _, _, _, _, p, cusp, T, -, -, -, h, -⟩ :=
    FareySet.IdealTriangulation.exists_isLiftOfSide_hasFaceLifts (toSurface G)
  exact ⟨Γ, C, X, _, _, _, _, _, _, p, cusp, T, h⟩

end CornerCount

section Exchange

open Canon Surface

/-- The sides of a face, read from a given side, are a rotation of the sides. -/
theorem isRotation_from {α : Type*} (s : Fin 3 → α) (k : Fin 3) :
    IsRotation s ![s (k + 1), s (k + 2), s k] := by
  refine ⟨2 - k, fun n => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by abel⟩
  rw [show k + m + (2 - k) = m + 2 by abel]
  fin_cases m
  · exact congrArg s (add_zero k)
  · rfl
  · rfl

/-- A rotation may be undone. -/
theorem isRotation_symm {α : Type*} {s t : Fin 3 → α} (h : IsRotation s t) : IsRotation t s := by
  obtain ⟨d, hd⟩ := h
  exact ⟨-d, fun n => by rw [hd, neg_add_cancel_right]⟩

/-- The side of a face that is a rotation of a triple and lies on its last entry. -/
theorem exists_of_isRotation {α : Type*} {s : Fin 3 → α} {x y z : α}
    (h : IsRotation s ![x, y, z]) : ∃ k, s k = z ∧ s (k + 1) = x ∧ s (k + 2) = y := by
  obtain ⟨d, hd⟩ := h
  refine ⟨2 - d, ?_, ?_, ?_⟩
  · rw [hd, sub_add_cancel]; rfl
  · rw [hd, show 2 - d + 1 + d = 2 + 1 by abel]; rfl
  · rw [hd, show 2 - d + 2 + d = 2 + 2 by abel]; rfl

variable {E F F' : Type*} [DecidableEq F]

/-- **The diagonal exchanges of gluing data agree**: gluing data `G'` come from `G` by exchanging
the edge `i` exactly when, up to renaming the faces and numbering their sides from another side,
they are the official diagonal exchange of `G` in the square of two different faces along `i`. -/
theorem isFlip_iff {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i : E} :
    G.IsFlip G' i ↔ ∃ (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (π : F ≃ F'), f₁ ≠ f₂ ∧
      G.side f₁ k₁ = i ∧ G.side f₂ k₂ = i ∧
      ∀ f, IsRotation (G'.side (π f)) (flipSide G.side f₁ k₁ f₂ k₂ f) := by
  constructor
  · rintro ⟨j, k, l, m, f₁, f₂, π, hne, h₁, h₂, h₁', h₂', hf⟩
    obtain ⟨k₁, r₁, r₂, r₃⟩ := exists_of_isRotation h₁
    obtain ⟨k₂, s₁, s₂, s₃⟩ := exists_of_isRotation h₂
    refine ⟨f₁, k₁, f₂, k₂, (Equiv.swap f₁ f₂).trans π, hne, r₁, s₁, fun f => ?_⟩
    rw [Equiv.trans_apply]
    rcases eq_or_ne f f₁ with rfl | hf₁
    · rw [Equiv.swap_apply_left]
      have := isRotation_from (flipSide G.side f k₁ f₂ k₂ f) k₁
      rw [flipSide_fst _ _ _ _ _ hne, flipSide_fst_add_one _ _ _ _ _ hne,
        flipSide_fst_add_two _ _ _ _ _ hne, r₁, r₃, s₂] at this
      exact h₂'.trans (isRotation_symm this)
    rcases eq_or_ne f f₂ with rfl | hf₂
    · rw [Equiv.swap_apply_right]
      have := isRotation_from (flipSide G.side f₁ k₁ f k₂ f) k₂
      rw [flipSide_snd _ _ _ _ _ hne, flipSide_snd_add_one _ _ _ _ _ hne,
        flipSide_snd_add_two _ _ _ _ _ hne, s₁, s₃, r₂] at this
      exact h₁'.trans (isRotation_symm this)
    · rw [Equiv.swap_apply_of_ne_of_ne hf₁ hf₂,
        funext (flipSide_of_ne G.side f₁ k₁ f₂ k₂ hf₁ hf₂)]
      exact hf f hf₁ hf₂
  · rintro ⟨f₁, k₁, f₂, k₂, π, hne, rfl, hi, hf⟩
    refine ⟨G.side f₂ (k₂ + 1), G.side f₁ (k₁ + 2), G.side f₁ (k₁ + 1), G.side f₂ (k₂ + 2), f₁, f₂,
      (Equiv.swap f₁ f₂).trans π, hne, isRotation_from _ k₁, hi ▸ isRotation_from _ k₂, ?_, ?_,
      fun f hf₁ hf₂ => ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      have := isRotation_from (flipSide G.side f₁ k₁ f₂ k₂ f₂) k₂
      rw [flipSide_snd _ _ _ _ _ hne, flipSide_snd_add_one _ _ _ _ _ hne,
        flipSide_snd_add_two _ _ _ _ _ hne, hi] at this
      exact (hf f₂).trans this
    · rw [Equiv.trans_apply, Equiv.swap_apply_right]
      have := isRotation_from (flipSide G.side f₁ k₁ f₂ k₂ f₁) k₁
      rw [flipSide_fst _ _ _ _ _ hne, flipSide_fst_add_one _ _ _ _ _ hne,
        flipSide_fst_add_two _ _ _ _ _ hne] at this
      exact (hf f₁).trans this
    · have := hf f
      rw [funext (flipSide_of_ne G.side f₁ k₁ f₂ k₂ hf₁ hf₂)] at this
      rwa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hf₁ hf₂]

variable {S : Type*} [TopologicalSpace S]

/-- **The diagonal exchanges agree**: the steps of the proofs, from the gluing data of an ideal
triangulation `T` of a surface by exchanging an edge of `M`, lead exactly to the gluing data of the
ideal triangulations that are official diagonal exchanges of `T` at an edge of `M` between two
different faces, up to renaming the faces and numbering their sides from another side. -/
theorem flipStep_iff (T : Surface.IdealTriangulation S F E) (M : Set E)
    (G' : TriangleGluing E F) :
    TriangleGluing.FlipStep M (ofSurface T) G' ↔
      ∃ (T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3),
        f₁ ≠ f₂ ∧ T.side f₁ k₁ ∈ M ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧
          ∃ π : F ≃ F, ∀ f, IsRotation (G'.side (π f)) ((ofSurface T').side f) := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨f₁, k₁, f₂, k₂, π, hne, rfl, h₂, hf⟩ := isFlip_iff.1 h
    exact ⟨T.diagonalExchange hne h₂.symm, f₁, k₁, f₂, k₂, hne, hi,
      T.isDiagonalExchange_diagonalExchange hne h₂.symm, π, hf⟩
  · rintro ⟨T', f₁, k₁, f₂, k₂, hne, hi, h, π, hf⟩
    refine ⟨_, hi, isFlip_iff.2 ⟨f₁, k₁, f₂, k₂, π, hne, rfl, h.2.1.symm, fun f => ?_⟩⟩
    have := hf f
    rwa [show (ofSurface T').side = _ from h.2.2.1] at this

end Exchange

end Published2.Links.TriangleGluing

end
