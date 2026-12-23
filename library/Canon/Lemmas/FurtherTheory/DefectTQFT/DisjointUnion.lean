/-
Disjoint unions of labelled complexes, up to the choice of renamings.
-/
import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation

/-!
# Disjoint unions of labelled complexes

Renaming two complexes to disjoint sets of vertices and uniting them gives a complex whose space
is the sum of the two spaces, with the strata of the summands; up to isomorphism it does not
depend on the two renamings.

## Main results

* `FurtherTheory.exists_sum_homeomorph`: the space of a disjoint union.
* `FurtherTheory.equivalent_union_map`: independence of the renamings.
* `FurtherTheory.orient_union_map_singleton`: the signs of the points of a union.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {f g : ℕ → ℕ}

/-- Images of two complexes on disjoint sets of vertices are disjoint. -/
theorem disjoint_vertices_map (hf : Set.InjOn f P.vertices) (hg : Set.InjOn g Q.vertices)
    (hd : Disjoint (f '' P.vertices) (g '' Q.vertices)) :
    Disjoint (P.map f).vertices (Q.map g).vertices := by
  rwa [vertices_map hf, vertices_map hg]

/-- Two points of complexes without common vertex have different coordinates. -/
theorem val_ne_of_disjoint {P₁ P₂ : StratifiedComplex L c}
    (hd : Disjoint P₁.vertices P₂.vertices) (x : P₁.Space) (y : P₂.Space) : x.1 ≠ y.1 := by
  intro h
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  have hvx : x.1 v ≠ 0 := (mem_filter.1 hv).2
  refine Set.disjoint_left.1 hd (mem_vertices_of_mem x.2.2.2.1 hv) ?_
  by_contra hvy
  exact hvx (h ▸ y.2.2.1 v fun hm => hvy (StratifiedComplex.mem_vertexFinset.1 hm))

/-- The space of a disjoint union is the sum of the spaces, stratum by stratum. -/
theorem exists_sum_homeomorph (hf : Set.InjOn f P.vertices) (hg : Set.InjOn g Q.vertices)
    (hd : Disjoint (f '' P.vertices) (g '' Q.vertices)) :
    ∃ h : P.Space ⊕ Q.Space ≃ₜ ((P.map f).union (Q.map g)).Space,
      (∀ x, ((P.map f).union (Q.map g)).labelAt (h (.inl x)) = P.labelAt x) ∧
        ∀ y, ((P.map f).union (Q.map g)).labelAt (h (.inr y)) = Q.labelAt y := by
  obtain ⟨i, -⟩ := exists_iso_map P hf
  obtain ⟨j, -⟩ := exists_iso_map Q hg
  have hd' := disjoint_vertices_map hf hg hd
  have h₁ := Sub.union_left (P.map f) (Q.map g)
  have h₂ := Sub.union_right_of_disjoint hd'
  let a : P.Space → ((P.map f).union (Q.map g)).Space := h₁.point ∘ i.toHomeomorph
  let b : Q.Space → ((P.map f).union (Q.map g)).Space := h₂.point ∘ j.toHomeomorph
  have hb : Function.Bijective (Sum.elim a b) := by
    refine ⟨(h₁.injective_point.comp i.toHomeomorph.injective).sumElim
      (h₂.injective_point.comp j.toHomeomorph.injective) fun x y hxy =>
        val_ne_of_disjoint hd' _ _ (congrArg Subtype.val hxy), fun z => ?_⟩
    rcases exists_point_of_cover h₁ h₂ (faces_union _ _).subset z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨.inl (i.toHomeomorph.symm y), by simp [a]⟩
    · exact ⟨.inr (j.toHomeomorph.symm y), by simp [b]⟩
  let H : P.Space ⊕ Q.Space ≃ₜ ((P.map f).union (Q.map g)).Space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
      ((h₁.continuous_point.comp i.toHomeomorph.continuous).sumElim
        (h₂.continuous_point.comp j.toHomeomorph.continuous))
  exact ⟨H, fun x => (h₁.labelAt_point _).trans (i.labelAt_eq x),
    fun y => (h₂.labelAt_point _).trans (j.labelAt_eq y)⟩

/-- Up to isomorphism a disjoint union does not depend on the renamings of the summands. -/
theorem equivalent_union_map {f' g' : ℕ → ℕ} (hf : Set.InjOn f P.vertices)
    (hg : Set.InjOn g Q.vertices) (hd : Disjoint (f '' P.vertices) (g '' Q.vertices))
    (hf' : Set.InjOn f' P.vertices) (hg' : Set.InjOn g' Q.vertices)
    (hd' : Disjoint (f' '' P.vertices) (g' '' Q.vertices)) :
    Equivalent ((P.map f).union (Q.map g)) ((P.map f').union (Q.map g')) := by
  classical
  let a := Function.invFunOn f P.vertices
  let b := Function.invFunOn g Q.vertices
  let k : ℕ → ℕ := fun v => if v ∈ f '' P.vertices then f' (a v) else g' (b v)
  have hl : ∀ v ∈ P.vertices, k (f v) = f' v := fun v hv => by
    rw [show k (f v) = f' (a (f v)) from if_pos ⟨v, hv, rfl⟩,
      show a (f v) = v from hf.leftInvOn_invFunOn hv]
  have hr : ∀ v ∈ Q.vertices, k (g v) = g' v := fun v hv => by
    rw [show k (g v) = g' (b (g v)) from if_neg fun h => Set.disjoint_left.1 hd h ⟨v, hv, rfl⟩,
      show b (g v) = v from hg.leftInvOn_invFunOn hv]
  have hk : Set.InjOn k ((P.map f).vertices ∪ (Q.map g).vertices) := by
    rw [vertices_map hf, vertices_map hg]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) h
    · rw [hl p hp, hl q hq] at h
      rw [hf' hp hq h]
    · rw [hl p hp, hr q hq] at h
      exact absurd ⟨q, hq, h.symm⟩ (Set.disjoint_left.1 hd' ⟨p, hp, rfl⟩)
    · rw [hr p hp, hl q hq] at h
      exact absurd ⟨p, hp, h⟩ (Set.disjoint_left.1 hd' ⟨q, hq, rfl⟩)
    · rw [hr p hp, hr q hq] at h
      rw [hg' hp hq h]
  have hkP : Set.InjOn k (f '' P.vertices) := by
    rw [← vertices_map hf]; exact hk.mono Set.subset_union_left
  have hkQ : Set.InjOn k (g '' Q.vertices) := by
    rw [← vertices_map hg]; exact hk.mono Set.subset_union_right
  have he : ((P.map f).union (Q.map g)).map k = (P.map f').union (Q.map g') := by
    rw [map_union hk, map_map hf hkP, map_map hg hkQ,
      map_congr (f := k ∘ f) (g := f') (fun v hv => hl v hv) (hkP.comp hf (Set.mapsTo_image _ _)),
      map_congr (f := k ∘ g) (g := g') (fun v hv => hr v hv) (hkQ.comp hg (Set.mapsTo_image _ _))]
  obtain ⟨e, -⟩ := exists_iso_map ((P.map f).union (Q.map g)) (f := k) (by rwa [vertices_union])
  exact he ▸ ⟨e⟩

/-- A point top in its stratum keeps label and sign in a disjoint union, on either side. -/
theorem orient_union_map_singleton (hf : Set.InjOn f P.vertices) (hg : Set.InjOn g Q.vertices)
    (hd : Disjoint (f '' P.vertices) (g '' Q.vertices)) :
    (∀ v x, P.label {v} = some x → P.IsTop {v} →
      ((P.map f).union (Q.map g)).label {f v} = some x ∧
        ((P.map f).union (Q.map g)).orient {f v} = P.orient {v}) ∧
    ∀ v x, Q.label {v} = some x → Q.IsTop {v} →
      ((P.map f).union (Q.map g)).label {g v} = some x ∧
        ((P.map f).union (Q.map g)).orient {g v} = Q.orient {v} := by
  have key : ∀ (R S : StratifiedComplex L c) (h : ℕ → ℕ), Set.InjOn h R.vertices →
      Sub (R.map h) S → ∀ v x, R.label {v} = some x → R.IsTop {v} →
        S.label {h v} = some x ∧ S.orient {h v} = R.orient {v} := by
    intro R S h hh hs v x hx ht
    have hv : ({v} : Finset ℕ) ∈ R.faces := ht.mem_faces
    have hT := orient_map_image hh ht
    rw [image_singleton] at hT
    refine ⟨?_, ?_⟩
    · rw [hs.label_eq _ hT.1.mem_faces, ← image_singleton h v,
        label_map_image hh (subset_vertexFinset hv), hx]
    · rw [hs.orient_eq _ hT.1, hT.2]
      simp [relabelSign, filter_singleton]
  exact ⟨key P _ f hf (Sub.union_left _ _),
    key Q _ g hg (Sub.union_right_of_disjoint (disjoint_vertices_map hf hg hd))⟩

end FurtherTheory

end
