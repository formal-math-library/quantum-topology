/-
The states of a sphere with other names of its vertices.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.RenamedEdges
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Signs
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Spread

/-!
# The states of a sphere with other names of its vertices

A permutation of the names of the vertices of a decorated sphere renames the hubs of the vertices,
so the states remain the same.

## Main results

* `FurtherNotions.RTDefect.areRenamed_map`: the edges at the vertices with other names.
* `FurtherNotions.RTDefect.isStateSpace_map`: the states do not depend on the names of the vertices.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

section Complex

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} (f : Equiv.Perm ℕ)

/-- The labels of the simplices with the new names. -/
theorem label_map_perm (s : Finset ℕ) : (S.map f).label (s.image f) = S.label s := by
  by_cases h : s ⊆ S.vertexFinset
  · exact label_map_image f.injective.injOn h
  · have h₁ : ¬ (S.label s).isSome := fun h' => h (subset_vertexFinset h')
    have h₂ : ¬ ((S.map f).label (s.image f)).isSome := fun h' => by
      obtain ⟨t, ht, h''⟩ := exists_of_mem_faces_map h'
      exact h (Finset.image_injective f.injective h'' ▸ subset_vertexFinset ht)
    rw [Option.not_isSome_iff_eq_none.1 h₁, Option.not_isSome_iff_eq_none.1 h₂]

theorem mem_faces_map_perm {s : Finset ℕ} : s.image f ∈ (S.map f).faces ↔ s ∈ S.faces := by
  rw [mem_faces, mem_faces, label_map_perm]

theorem isWallEdge_map {v u : ℕ} : IsWallEdge (S.map f) (f v) (f u) ↔ IsWallEdge S v u := by
  have h := label_map_perm (S := S) f {v, u}
  rw [Finset.image_insert, Finset.image_singleton] at h
  rw [IsWallEdge, IsWallEdge, h, f.injective.ne_iff]

/-- Pieces of walls with the new names. -/
theorem isPiece_map {M : Set ℕ} {l : List ℕ} :
    IsPiece (S.map f) (f '' M) (l.map f) ↔ IsPiece S M l := by
  refine and_congr ?_ (and_congr ?_ (by simp))
  · exact (List.isChain_map f).trans (List.IsChain.iff fun _ _ => isWallEdge_map f)
  · refine f.surjective.forall₂.trans (forall₂_congr fun u w => not_congr ?_)
    rw [List.infix_map_iff]
    refine ⟨fun ⟨l, h, h'⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    rwa [← List.map_injective_iff.2 f.injective (a₁ := [u, w, u]) h'] at h

/-- The ends of pieces of walls with the new names. -/
theorem areEnds_map {M : Set ℕ} {x y : ℕ × ℕ} :
    AreEnds (S.map f) (f '' M) (f x.1, f x.2) (f y.1, f y.2) ↔ AreEnds S M x y := by
  refine (List.map_surjective_iff.2 f.surjective).exists.trans (exists_congr fun l =>
    and_congr (isPiece_map f) (and_congr ?_ ?_))
  · exact List.prefix_map_iff_of_injective (l₁ := [x.1, x.2]) f.injective
  · rw [← List.map_reverse]
    exact List.prefix_map_iff_of_injective (l₁ := [y.1, y.2]) f.injective

/-- The end of a piece of wall is an edge in the wall. -/
theorem AreEnds.isWallEdge {M : Set ℕ} {x y : ℕ × ℕ} (h : AreEnds S M x y) :
    IsWallEdge S x.1 x.2 := by
  obtain ⟨l, hl, ⟨t, rfl⟩, -⟩ := h
  exact (List.isChain_cons_cons.1 hl.1).1

/-- Edges in walls have the same sign. -/
theorem endSign_map {x : ℕ × ℕ} (h : IsWallEdge S x.1 x.2) :
    endSign (S.map f) (f x.1, f x.2) = endSign S x := by
  obtain ⟨hne, w, hw⟩ := h
  have ho := (orient_map_image f.injective.injOn (P := S) (f := f) (s := {x.1, x.2})
    ⟨_, hw, by simp [Finset.card_pair hne]⟩).2
  rw [Finset.image_insert, Finset.image_singleton] at ho
  exact endSign_image hne (f.injective.ne hne) ho

/-- Triangles with the new names. -/
theorem IsTri.map {δ : ℤˣ} {x y z : ℕ} (h : IsTri S δ x y z) :
    IsTri (S.map f) δ (f x) (f y) (f z) := by
  have hs := (mem_faces_map_perm f).2 h.2.1
  have ho := (orient_map_image f.injective.injOn h.isTop).2
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hs ho
  exact h.image f.injective.injOn hs ho

/-- The edges at the vertices with the new names. -/
theorem areRenamed_map {D : DefectTQFT.DefectData 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) {v : ℕ} (hv : v ∈ S.vertices) :
    AreRenamed (fun x => some (f x.1, f x.2)) S (S.map f) v (f v) := by
  have hl (u) : (S.map f).label {f v, f u} = S.label {v, u} := by
    simpa [Finset.image_insert] using label_map_perm (S := S) f {v, u}
  have hv' : (S.map f).label {f v} = S.label {v} := by simpa using hl v
  refine ⟨hv', fun x hx => ?_, fun u x hx => by rw [← Option.some.inj hx], fun u x hu hf hx => ?_,
    fun u hu => ⟨_, rfl, endSign_map f (x := (v, u)) hu⟩, fun l h => ?_⟩
  · have ho := (orient_map_image f.injective.injOn (P := S) (f := f) (s := {v})
      ⟨_, hv'.symm.trans hx, rfl⟩).2
    simpa [relabelSign, Finset.filter_singleton] using ho
  · obtain rfl := Option.some.inj hx
    exact ⟨f.injective.ne hu.symm, hl u⟩
  · have hr : renameStar (fun x => some (f x.1, f x.2)) v l = l.map f :=
      congrFun List.filterMap_eq_map l
    rw [hr]
    refine ⟨h.1.map f.injective, fun u => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := f.surjective u
      rw [List.mem_map_of_injective f.injective, h.2.1, f.injective.ne_iff, mem_faces, mem_faces,
        hl]
    · rw [← Cycle.map_coe, Cycle.chain_map]
      exact (h.chain_isTri hS hv).imp fun _ _ h => (h.map f).2

end Complex

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι} (f : Equiv.Perm ℕ)

variable [LeftRigidCategory (regionProduct E I).carrier]

/-- The states of a sphere do not depend on the names of its vertices. -/
theorem isStateSpace_map (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {X : Type v} [AddCommGroup X] [Module k X]
    (hX : IsStateSpace S I X) : IsStateSpace (S.map f) I X := by
  obtain ⟨F, H, hF, hH, ⟨e⟩⟩ := hX
  have hf := f.injective.injOn (s := S.vertices)
  have hfg (y x : ℕ × ℕ) (h : some (f y.1, f y.2) = some x) : (f.symm x.1, f.symm x.2) = y := by
    obtain rfl := Option.some.inj h
    simp
  let r (F : WallHub P E I) : WallHub P E I :=
    F.rename (fun x => some (f x.1, f x.2)) fun x => (f.symm x.1, f.symm x.2)
  refine ⟨fun v => r (F (f.symm v)), r H, fun v hv => ?_, ?_, ?_⟩
  · rw [vertices_map hf] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    beta_reduce
    rw [f.symm_apply_apply]
    exact (areRenamed_map f hS hu).isVertexHub hfg (hF u hu)
  · rw [vertexFinset_map hf, Finset.image_val_of_injOn f.injective.injOn, Multiset.map_map]
    simp only [Function.comp_apply, f.symm_apply_apply]
    exact Hub.joinSteps_rename hfg (fun _ _ _ _ y _ _ => ⟨_, rfl, rfl⟩) hH
  · refine ⟨e.trans (Hub.nonempty_linearEquiv_rename k hfg (fun w x x' h y _ hx => ?_)
      fun w y _ y' _ => ?_).some⟩
    · obtain rfl := Option.some.inj hx
      exact (endSign_map f ((isWallEdge_map f).1 h.2.isWallEdge)).symm
    · have hl := label_map_perm (S := S) f {y.1, y.2}
      rw [Finset.image_insert, Finset.image_singleton] at hl
      simp [wallEnds, vertices_map hf, areEnds_map, hl]

end FurtherNotions.RTDefect

end
