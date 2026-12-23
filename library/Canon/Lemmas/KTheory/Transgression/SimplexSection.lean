/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexBoundary

/-!
# Compatible lifts of simplices

Let a topological group `F` act on a space `E` simply transitively along the fibres of a map to `B`
through which simplices lift.  If maps of the boundaries of simplices to `F` extend to the simplices
up to some dimension, the simplices of `B` up to that dimension have lifts compatible with faces.

## Main definitions

* `Supplements.FillsBoundary`: maps of the boundary of a simplex extend.
* `Supplements.IsSimplexTorsor`: the simply transitive action.
* `Supplements.SimplexSection`: compatible lifts.

## Main results

* `Supplements.IsSimplexTorsor.nonempty_simplexSection`: the existence of compatible lifts.
-/

open Topology

noncomputable section

namespace Supplements

/-- The maps of the boundary of the standard simplex of dimension `k + 1` to `F` extend to the
simplex. -/
def FillsBoundary (F : Type*) [TopologicalSpace F] (k : ℕ) : Prop :=
  ∀ f : C(SimplexBoundary (k + 1), F),
    ∃ g : C(stdSimplex ℝ (Fin (k + 2)), F), g.comp (boundaryInclusion (k + 1)) = f

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The group `F` acts simply transitively along the fibres of `p`, with continuous differences,
and simplices lift along `p`. -/
structure IsSimplexTorsor (F : Type*) [Group F] [TopologicalSpace F] [MulAction F E]
    (p : C(E, B)) : Prop where
  /-- The group preserves the fibres. -/
  proj_smul : ∀ (g : F) (e : E), p (g • e) = p e
  /-- The action is free. -/
  free : ∀ (g : F) (e : E), g • e = e → g = 1
  /-- Points of a fibre differ by an element of the group, continuously. -/
  exists_difference : ∃ d : C({q : E × E // p q.1 = p q.2}, F), ∀ q, d q • q.1.1 = q.1.2
  /-- Simplices lift. -/
  exists_lift : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), B)),
    ∃ τ : C(stdSimplex ℝ (Fin (n + 1)), E), p.comp τ = σ

/-- Lifts along `p` of the simplices of dimension at most `n`, compatible with faces and constant
for constant simplices. -/
structure SimplexSection (p : C(E, B)) (n : ℕ) where
  /-- The lifts of points. -/
  point : B → E
  /-- The lifts. -/
  lift : ∀ k, C(stdSimplex ℝ (Fin (k + 1)), B) → C(stdSimplex ℝ (Fin (k + 1)), E)
  /-- They are lifts. -/
  comp_lift : ∀ k ≤ n, ∀ σ, p.comp (lift k σ) = σ
  /-- They are compatible with faces. -/
  lift_face : ∀ k < n, ∀ (σ : C(stdSimplex ℝ (Fin (k + 2)), B)) (i : Fin (k + 2)),
    (lift (k + 1) σ).comp (simplexFace i) = lift k (σ.comp (simplexFace i))
  /-- Constant simplices have constant lifts. -/
  lift_const : ∀ k ≤ n, ∀ b, lift k (ContinuousMap.const _ b) = ContinuousMap.const _ (point b)

/-- The lifts of the faces of a map of the boundary agree on intersections. -/
theorem SimplexSection.lift_eq_of_boundaryFace_eq {p : C(E, B)} {n : ℕ} (S : SimplexSection p n)
    (f : C(SimplexBoundary (n + 1), B)) (i j : Fin (n + 2)) (y y' : stdSimplex ℝ (Fin (n + 1)))
    (h : simplexFace i y = simplexFace j y') :
    S.lift n (f.comp (boundaryFace i)) y = S.lift n (f.comp (boundaryFace j)) y' := by
  have key : ∀ (i j : Fin (n + 2)) (y y' : stdSimplex ℝ (Fin (n + 1))), i < j →
      simplexFace i y = simplexFace j y' →
      S.lift n (f.comp (boundaryFace i)) y = S.lift n (f.comp (boundaryFace j)) y' := by
    intro i j y y' hij h
    cases n with
    | zero => exact absurd h (simplexFace_ne hij.ne y y')
    | succ m =>
      obtain ⟨i₀, j₀, z, hle, rfl, rfl, rfl, rfl⟩ := exists_common_face hij h
      have h₁ := congrArg (fun f => f z) (S.lift_face m m.lt_succ_self
        (f.comp (boundaryFace i₀.castSucc)) j₀)
      have h₂ := congrArg (fun f => f z) (S.lift_face m m.lt_succ_self
        (f.comp (boundaryFace j₀.succ)) i₀)
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      refine congrArg (fun f => S.lift m f z) (ContinuousMap.ext fun w => ?_)
      exact congrArg f (Subtype.ext (simplexFace_simplexFace hle w))
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j y y' hij h
  · rw [simplexFace_injective i h]
  · exact (key j i y' y hij h.symm).symm

/-- The lifts of the faces of a simplex agree on intersections. -/
theorem SimplexSection.lift_eq_of_face_eq {p : C(E, B)} {n : ℕ} (S : SimplexSection p n)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), B)) (i j : Fin (n + 2)) (y y' : stdSimplex ℝ (Fin (n + 1)))
    (h : simplexFace i y = simplexFace j y') :
    S.lift n (σ.comp (simplexFace i)) y = S.lift n (σ.comp (simplexFace j)) y' :=
  S.lift_eq_of_boundaryFace_eq (σ.comp (boundaryInclusion (n + 1))) i j y y' h

namespace IsSimplexTorsor

variable {F : Type*} [Group F] [TopologicalSpace F] [MulAction F E] [ContinuousSMul F E]
  {p : C(E, B)}

omit [ContinuousSMul F E] in
/-- Two maps to `E` over one map to `B` differ by a map to the group. -/
theorem exists_smul_eq (h : IsSimplexTorsor F p) {Z : Type*} [TopologicalSpace Z] (u v : C(Z, E))
    (huv : p.comp u = p.comp v) : ∃ g : C(Z, F), ∀ z, g z • u z = v z := by
  obtain ⟨d, hd⟩ := h.exists_difference
  exact ⟨d.comp ⟨fun z => ⟨(u z, v z), congrArg (fun f => f z) huv⟩, by fun_prop⟩, fun z => hd _⟩

/-- A simplex has a lift with given compatible lifts of the faces. -/
theorem exists_lift_step (h : IsSimplexTorsor F p) {n : ℕ} (S : SimplexSection p n)
    (hF : FillsBoundary F n) (σ : C(stdSimplex ℝ (Fin (n + 2)), B)) :
    ∃ τ : C(stdSimplex ℝ (Fin (n + 2)), E), p.comp τ = σ ∧
      (∀ i, τ.comp (simplexFace i) = S.lift n (σ.comp (simplexFace i))) ∧
      ∀ b, σ = ContinuousMap.const _ b → τ = ContinuousMap.const _ (S.point b) := by
  by_cases hσ : ∃ b, σ = ContinuousMap.const _ b
  · obtain ⟨b, rfl⟩ := hσ
    refine ⟨ContinuousMap.const _ (S.point b), ContinuousMap.ext fun y => ?_, fun i => ?_,
      fun b' hb' => ?_⟩
    · have := congrArg (fun f => f (stdSimplex.vertex 0))
        (S.comp_lift n le_rfl (ContinuousMap.const _ b))
      rw [S.lift_const n le_rfl] at this
      exact this
    · exact (S.lift_const n le_rfl b).symm
    · have : b = b' := congrArg (fun f => f (stdSimplex.vertex 0)) hb'
      rw [this]
  · obtain ⟨t, ht⟩ := h.exists_lift _ σ
    obtain ⟨u, hu⟩ := exists_glue_faces (fun i => S.lift n (σ.comp (simplexFace i)))
      (S.lift_eq_of_face_eq σ)
    obtain ⟨d, hd⟩ := h.exists_smul_eq (t.comp (boundaryInclusion _)) u (by
      refine ContinuousMap.ext fun x => ?_
      obtain ⟨i, y, rfl⟩ := exists_boundaryFace_eq x
      have h₁ := congrArg (fun f => f y) (hu i)
      have h₂ := congrArg (fun f => f y) (S.comp_lift n le_rfl (σ.comp (simplexFace i)))
      have h₃ := congrArg (fun f => f (simplexFace i y)) ht
      exact h₃.trans (h₂.symm.trans (congrArg p h₁.symm)))
    obtain ⟨g, hg⟩ := hF d
    refine ⟨⟨fun y => g y • t y, by fun_prop⟩, ContinuousMap.ext fun y => ?_, fun i =>
      ContinuousMap.ext fun y => ?_, fun b hb => absurd ⟨b, hb⟩ hσ⟩
    · exact (h.proj_smul _ _).trans (congrArg (fun f => f y) ht)
    · have h₁ := congrArg (fun f => f (boundaryFace i y)) hg
      have h₂ := hd (boundaryFace i y)
      rw [← h₁] at h₂
      exact h₂.trans (congrArg (fun f => f y) (hu i))

/-- **Simplices have compatible lifts** up to the dimension in which maps of boundaries to the group
extend. -/
theorem nonempty_simplexSection (h : IsSimplexTorsor F p) (n : ℕ)
    (hF : ∀ k < n, FillsBoundary F k) : Nonempty (SimplexSection p n) := by
  classical
  induction n with
  | zero =>
    choose t ht using fun b : B => h.exists_lift 0 (ContinuousMap.const _ b)
    refine ⟨⟨fun b => t b default, fun k σ => ContinuousMap.const _ (t (σ (stdSimplex.vertex 0))
      default), fun k hk σ => ?_, fun k hk => absurd hk k.not_lt_zero, fun k hk b => rfl⟩⟩
    obtain rfl := Nat.le_zero.1 hk
    refine ContinuousMap.ext fun y => ?_
    have := congrArg (fun f => f default) (ht (σ (stdSimplex.vertex 0)))
    exact this.trans (congrArg σ (Subsingleton.elim _ _))
  | succ n ih =>
    obtain ⟨S⟩ := ih fun k hk => hF k (hk.trans n.lt_succ_self)
    choose τ h₁ h₂ h₃ using h.exists_lift_step S (hF n n.lt_succ_self)
    let L : ∀ k, C(stdSimplex ℝ (Fin (k + 1)), B) → C(stdSimplex ℝ (Fin (k + 1)), E) :=
      Function.update S.lift (n + 1) τ
    have hL : ∀ k ≤ n, L k = S.lift k := fun k hk => Function.update_of_ne (by omega) _ _
    have hL' : L (n + 1) = τ := Function.update_self _ _ _
    refine ⟨⟨S.point, L, fun k hk σ => ?_, fun k hk σ i => ?_, fun k hk b => ?_⟩⟩
    · rcases hk.lt_or_eq with hk | rfl
      · rw [hL k (Nat.lt_succ_iff.1 hk)]
        exact S.comp_lift k (Nat.lt_succ_iff.1 hk) σ
      · rw [hL']
        exact h₁ σ
    · rw [hL k (Nat.lt_succ_iff.1 hk)]
      rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
      · rw [hL (k + 1) hk]
        exact S.lift_face k hk σ i
      · rw [hL']
        exact h₂ σ i
    · rcases hk.lt_or_eq with hk | rfl
      · rw [hL k (Nat.lt_succ_iff.1 hk)]
        exact S.lift_const k (Nat.lt_succ_iff.1 hk) b
      · rw [hL']
        exact h₃ _ b rfl

end IsSimplexTorsor

end Supplements
