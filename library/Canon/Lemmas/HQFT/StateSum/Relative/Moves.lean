/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.MoveIdentities
import Canon.Lemmas.HQFT.StateSum.Restrict
import Canon.Lemmas.StateSum.Graded.FrozenRename
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.StateSum.Graded.PositionalFlip

/-!
# Moves of the state sum of representatives relative to the boundary

A manifold with boundary is the deletion of the apex `q` of a singular manifold, and the degrees
of the edges are given by a function of their ends.  The state sum of the representatives of a
graded category on the deletion, whose weights away from the boundary are those of the degrees,
is kept by two moves away from the boundary.

* `HQFT.StateSum.Reps.normalized_positionalSum_stellar`: stellar subdivision of a simplex that
  spans no face with `q`.
* `HQFT.StateSum.Reps.positionalSum_map_deletion`: renamings of the vertices that keep the order
  on the boundary.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w w' v₁ u₁

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {q : V}

open TensorNetwork in
/-- In an oriented singular manifold every triangle of the deletion of `q` is a face of a
tetrahedron of the deletion. -/
theorem exists_face_deletion (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : (K.deletion q).OrdTriangle) :
    ∃ σ : (K.deletion q).OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 := by
  classical
  by_cases h : coneTuple q t ∈ P
  · obtain ⟨σ, hσ, -⟩ := existsUnique_vectorSlot_deletion hK hP t fun h' => h'.2 h
    refine ⟨σ, ?_⟩
    unfold IsVectorSlot at hσ
    split_ifs at hσ <;> tauto
  · obtain ⟨σ, hσ, -⟩ := existsUnique_covectorSlot_deletion hK hP t h
    refine ⟨σ, ?_⟩
    unfold IsCovectorSlot at hσ
    split_ifs at hσ <;> tauto

end PreAbstractSimplicialComplex

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {K : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)} {q : ℕ}

/-- The degrees of the pairs of points of a finite set lie in a finite set that contains one and
is closed under inversion. -/
theorem exists_finset_degrees {V : Type*} (H : V → V → G) {U : Set V} (hU : U.Finite) :
    ∃ F : Finset G, (1 : G) ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧ ∀ x ∈ U, ∀ y ∈ U, H x y ∈ F := by
  classical
  let F₀ := (hU.toFinset ×ˢ hU.toFinset).image fun p => H p.1 p.2
  refine ⟨insert 1 (F₀ ∪ F₀.image (·⁻¹)), Finset.mem_insert_self _ _, fun g hg => ?_,
    fun x hx y hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨(x, y), Finset.mem_product.2 ⟨hU.mem_toFinset.2 hx, hU.mem_toFinset.2 hy⟩, rfl⟩))⟩
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg ⊢
  rcases hg with rfl | hg | ⟨h, hh, rfl⟩
  · exact Or.inl inv_one
  · exact Or.inr (Or.inr ⟨g, hg, rfl⟩)
  · exact Or.inr (Or.inl (by rwa [inv_inv]))

variable {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

/-- On the deletion of the apex of a singular manifold the state sum of the representatives is
that of their label model over a set containing the degrees of all edges. -/
theorem Reps.positionalSum_deletion_eq_model (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) {de : ℕ → ℕ → R.Label → k} (wt : ℕ → ℕ → ℕ → ℕ → k)
    (hde : ∀ (e : (K.deletion q).OrdEdge) (j : R.Label), de e.1.1 e.1.2 j ≠ 0 → j.1 ∈ F)
    (P' : Set (Fin 4 → ℕ)) :
    _root_.StateSum.positionalSum R.gp R.gn ∅ de wt (K.deletion q) P' =
      _root_.StateSum.positionalSum (R.model hN).gp (R.model hN).gn ∅
        (fun x y j => de x y (R.incl F j)) (fun x y z i => wt x y z i) (K.deletion q) P' :=
  R.positionalSum_eq_model hN (finite_faces_deletion hK.1) hde fun t =>
    Or.inr ((exists_face_deletion hK hP t).imp fun _ h => ⟨fun _ h' => h', h⟩)

variable {H : ℕ → ℕ → G} {de : ℕ → ℕ → R.Label → k} {wt : ℕ → ℕ → ℕ → ℕ → k}

/-- **Stellar subdivision away from the boundary.**  The normalised state sum of the
representatives on the deletion of `q` is unchanged by the subdivision, with a new vertex `a`,
of a simplex `e` that spans no face with `q`, when the degrees multiply along the triples of
every tetrahedron at `e` together with `a` and the edges there have the full weights of their
degrees. -/
theorem Reps.normalized_positionalSum_stellar [DecidableEq G] (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    {e : Finset ℕ} (he : e ∈ K.faces) (h2 : 2 ≤ e.card) (hqe : insert q e ∉ K.faces) {a : ℕ}
    (ha : a ∉ K.vertices) (haq : a ≠ q)
    (hde : ∀ x y j, x < y → de x y j ≠ 0 → j.1 = H x y)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    (hflat : ∀ T ∈ K.faces, T.card = 4 → e ⊆ T → ∀ b ∈ insert a T, ∀ c ∈ insert a T,
      ∀ d ∈ insert a T, H b d = H c d * H b c)
    (hnew : ∀ T ∈ K.faces, T.card = 4 → e ⊆ T → ∀ x ∈ insert a T, ∀ y ∈ insert a T, x < y →
      ∀ j, de x y j = if j.1 = H x y then R.weight j else 0) :
    (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (K.stellarSubdivisionB e a).vertices.ncard *
        _root_.StateSum.positionalSum R.gp R.gn ∅ de wt
          ((K.stellarSubdivisionB e a).deletion q) (stellarOrientation P e a) =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ K.vertices.ncard *
        _root_.StateSum.positionalSum R.gp R.gn ∅ de wt (K.deletion q) P := by
  obtain ⟨F, h1, hinv, hHF⟩ :=
    exists_finset_degrees H ((finite_vertices hK.1).insert a)
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  obtain ⟨D, hs⟩ := R.exists_swapData hN hinv
  have hstar : ∀ j, D.star (D.star j) = j := fun j =>
    R.incl_injective F (by rw [hs, hs, R.star_star])
  have hsub : (K.stellarSubdivisionB e a).vertices ⊆ insert a K.vertices := by
    rintro v (⟨hv, -⟩ | ⟨hav, -, -⟩)
    · exact Or.inr hv
    · exact Or.inl (Finset.mem_singleton.1 hav).symm
  have hdeF : ∀ {L : PreAbstractSimplicialComplex ℕ}, L.vertices ⊆ insert a K.vertices →
      ∀ (x : (L.deletion q).OrdEdge) (j : R.Label), de x.1.1 x.1.2 j ≠ 0 → j.1 ∈ F :=
    fun hL x j hj => hde _ _ j x.2.1 hj ▸ hHF _
      (hL (subset_vertices_of_mem x.verts_mem.1 (by simp [OrdEdge.verts]))) _
      (hL (subset_vertices_of_mem x.verts_mem.1 (by simp [OrdEdge.verts])))
  have hKa := hK.stellarSubdivision_of_two_le he h2 ha
  have hPa := hP.stellarOrientation_of_two_le hK he h2 ha
  rw [R.positionalSum_deletion_eq_model hN hK hP wt (hdeF (Set.subset_insert _ _)),
    R.positionalSum_deletion_eq_model hN hKa hPa wt (hdeF hsub)]
  refine _root_.StateSum.LabelModel.normalized_positionalSum_stellarSubdivision D hstar hK hP he
    h2 hqe ha haq (fun x y z hxy hyz h => funext fun i => congrFun (hwt x y z hxy hyz h) i) hD
    ?_
  rintro s t ⟨T, hT, hcard, heT, hst⟩
  have hTU : ∀ x ∈ s ∪ t, x ∈ insert a K.vertices := fun x hx => by
    rw [hst] at hx
    exact (Finset.mem_insert.1 hx).imp id fun h => subset_vertices_of_mem hT h
  exact R.hasMoveIdentities hN hγ hs h1 (hst ▸ hflat T hT hcard heT)
    (fun x hx y hy _ => hHF x (hTU x hx) y (hTU y hy)) (fun x _ y _ hxy j => hde x y _ hxy)
    fun x hx y hy hxy _ j =>
      hnew T hT hcard heT x (hst ▸ hx) y (hst ▸ hy) hxy (R.incl F j)

section Completion

variable {J I₀ : Type*}

/-- The vertices with `q` moved above all others. -/
def toTop (q x : ℕ) : WithTop ℕ :=
  if x = q then ⊤ else WithTop.some x

theorem toTop_injective (q : ℕ) : Function.Injective (toTop q) := fun x y h => by
  unfold toTop at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (WithTop.coe_ne_top (a := y))
  · exact absurd h (WithTop.coe_ne_top (a := x))
  · exact WithTop.coe_injective h

/-- Weights of the edges with one label of weight one at the top. -/
def topEdgeWeight [DecidableEq J] (de : ℕ → ℕ → J → k) (j₀ : J) (a b : WithTop ℕ) (j : J) : k :=
  if a = ⊤ ∨ b = ⊤ then (if j = j₀ then 1 else 0) else de (a.untopD 0) (b.untopD 0) j

/-- Weights of the triangles with one state of weight one at the top. -/
def topTriangleWeight [DecidableEq I₀] (wt : ℕ → ℕ → ℕ → I₀ → k) (i₀ : I₀)
    (a b c : WithTop ℕ) (i : I₀) : k :=
  if a = ⊤ ∨ b = ⊤ ∨ c = ⊤ then (if i = i₀ then 1 else 0)
  else wt (a.untopD 0) (b.untopD 0) (c.untopD 0) i

/-- The sum on the deletion of `q` is the sum on the complex in which `q` is a ghost above all
other vertices. -/
theorem positionalSum_toTop [DecidableEq J] [DecidableEq I₀]
    (hfin : K.faces.Finite) (gp gn : _root_.StateSum.TetWeights k J I₀)
    (de : ℕ → ℕ → J → k) (wt : ℕ → ℕ → ℕ → I₀ → k) (j₀ : J) (i₀ : I₀) :
    _root_.StateSum.positionalSum gp gn {⊤} (topEdgeWeight de j₀) (topTriangleWeight wt i₀)
        (K.map (toTop q)) ((toTop q ∘ ·) '' P) =
      _root_.StateSum.positionalSum gp gn ∅ de wt (K.deletion q) P := by
  have hval : ∀ {x : ℕ}, x ≠ q → toTop q x = WithTop.some x := fun h => if_neg h
  have hne : ∀ {s : Finset ℕ}, s ∈ (K.deletion q).faces → ∀ x ∈ s, toTop q x = WithTop.some x :=
    fun hs x hx => hval fun h => hs.2 (h ▸ hx)
  have himg : ∀ {s : Finset ℕ}, s ∈ (K.deletion q).faces →
      s.image (WithTop.some : ℕ → WithTop ℕ) = s.image (toTop q) := fun hs =>
    Finset.image_congr fun x hx => (hne hs x hx).symm
  have hf : IsOrdEmbedding (WithTop.some : ℕ → WithTop ℕ) (K.deletion q) (K.map (toTop q)) :=
    ⟨WithTop.coe_injective, fun x y h _ => WithTop.coe_lt_coe.2 h,
      fun s hs => mem_faces_map.2 ⟨s, hs.1, (himg hs).symm⟩⟩
  have hpre : ∀ {u : Finset (WithTop ℕ)}, u ∈ (K.map (toTop q)).faces → ⊤ ∉ u →
      ∃ s ∈ (K.deletion q).faces, s.image (WithTop.some : ℕ → WithTop ℕ) = u := by
    intro u hu htop
    obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 hu
    have hd : s ∈ (K.deletion q).faces :=
      ⟨hs, fun h => htop (Finset.mem_image.2 ⟨q, h, if_pos rfl⟩)⟩
    exact ⟨s, hd, himg hd⟩
  refine _root_.StateSum.positionalSum_eq_of_isOrdEmbedding hf (by exact hfin.image _)
    (fun x => iff_of_false WithTop.coe_ne_top (Set.notMem_empty x)) (fun σ => ?_)
    (fun e => funext fun j => if_neg (by simp)) (fun t => funext fun i => if_neg (by simp))
    (fun σ hσ => ?_) j₀ (fun e he => ?_) i₀ (fun t ht => ?_)
  · have hv : (WithTop.some : ℕ → WithTop ℕ) ∘ σ.toFun = toTop q ∘ σ.toFun :=
      funext fun i => (hne σ.verts_mem _ (σ.image_toFun ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
    rw [hv]
    exact (toTop_injective q).comp_left.mem_set_image
  · by_contra hQ
    push Not at hQ
    obtain ⟨s, hs, hs'⟩ := hpre σ.2.2.2.2 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm (hQ 0), Ne.symm (hQ 1), Ne.symm (hQ 2), Ne.symm (hQ 3)⟩)
    exact hσ (hf.exists_push_tetrahedron σ hs hs')
  · have hn : e.1.1 = ⊤ ∨ e.1.2 = ⊤ := by
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨s, hs, hs'⟩ := hpre e.2.2 (by simp [Ne.symm hn.1, Ne.symm hn.2])
      exact he (hf.exists_push_edge e hs hs')
    exact ⟨by simp [topEdgeWeight, hn], fun j hj => by simp [topEdgeWeight, hn, hj]⟩
  · have hn : t.1.1 = ⊤ ∨ t.1.2.1 = ⊤ ∨ t.1.2.2 = ⊤ := by
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨s, hs, hs'⟩ := hpre t.2.2.2
        (by simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2])
      exact ht (hf.exists_push_triangle t hs hs')
    exact ⟨by simp [topTriangleWeight, hn], fun j hj => by simp [topTriangleWeight, hn, hj]⟩

end Completion

/-- **Renaming away from the boundary.**  The state sum of the representatives on the deletion
of `q` is kept by a renaming `f` that keeps the order of every edge that spans a face with `q`,
carries the weights there along and carries the degrees along everywhere, when all other edges
have the full weights of their degrees and all other triangles weight one. -/
theorem Reps.positionalSum_map_deletion [DecidableEq G]
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {f : ℕ → ℕ}
    (hf : Set.InjOn f (insert q K.vertices))
    (hmono : ∀ x y, x < y → x ≠ q → y ≠ q → ({q, x, y} : Finset ℕ) ∈ K.faces → f x < f y)
    {H' : ℕ → ℕ → G} (hH : ∀ x y, ({x, y} : Finset ℕ) ∈ (K.deletion q).faces → H' (f x) (f y) = H x y)
    (hinv : ∀ x y, ({x, y} : Finset ℕ) ∈ (K.deletion q).faces → H y x = (H x y)⁻¹)
    {de' : ℕ → ℕ → R.Label → k}
    (hde : ∀ x y j, x < y → ({x, y} : Finset ℕ) ∈ (K.deletion q).faces → de x y j ≠ 0 →
      j.1 = H x y)
    (hcone : ∀ x y, x < y → ({q, x, y} : Finset ℕ) ∈ K.faces → x ≠ q → y ≠ q →
      de' (f x) (f y) = de x y)
    (hfull : ∀ x y, x < y → ({x, y} : Finset ℕ) ∈ (K.deletion q).faces →
      ({q, x, y} : Finset ℕ) ∉ K.faces → ∀ j, de x y j = if j.1 = H x y then R.weight j else 0)
    (hfull' : ∀ x y, f x < f y → ({x, y} : Finset ℕ) ∈ (K.deletion q).faces →
      ({q, x, y} : Finset ℕ) ∉ K.faces →
        ∀ j, de' (f x) (f y) j = if j.1 = H' (f x) (f y) then R.weight j else 0)
    {wt' : ℕ → ℕ → ℕ → ℕ → k}
    (hwtCone : ∀ x y z, x < y → y < z → x ≠ q → y ≠ q → z ≠ q →
      ({q, x, y, z} : Finset ℕ) ∈ K.faces → wt' (f x) (f y) (f z) = wt x y z)
    (hwt : ∀ x y z, x < y → y < z → ({x, y, z} : Finset ℕ) ∈ (K.deletion q).faces →
      insert q ({x, y, z} : Finset ℕ) ∉ K.faces → wt x y z = fun _ => 1)
    (hwt' : ∀ x y z, x < y → y < z → ({x, y, z} : Finset ℕ) ∈ ((K.map f).deletion (f q)).faces →
      insert (f q) ({x, y, z} : Finset ℕ) ∉ (K.map f).faces → wt' x y z = fun _ => 1) :
    _root_.StateSum.positionalSum R.gp R.gn ∅ de' wt' ((K.map f).deletion (f q)) ((f ∘ ·) '' P) =
      _root_.StateSum.positionalSum R.gp R.gn ∅ de wt (K.deletion q) P := by
  classical
  have hfV : Set.InjOn f K.vertices := hf.mono (Set.subset_insert _ _)
  have hfq : ∀ {x}, x ∈ K.vertices → (f x = f q ↔ x = q) := fun hx =>
    ⟨fun h => hf (Or.inr hx) (Or.inl rfl) h, fun h => h ▸ rfl⟩
  obtain ⟨F, h1, hFinv, hHF⟩ := exists_finset_degrees H (finite_vertices hK.1)
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  have hN1 : ∀ a b c : R.FinLabel F,
      R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N + 1 := fun a b c =>
    (hN a b c).trans N.le_succ
  obtain ⟨D, hs⟩ := R.exists_swapData hN1 hFinv
  obtain ⟨i₁⟩ : Nonempty (Fin (R.n 1)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hD (by rw [R.categoryDim_eq_sum, Finset.univ_eq_empty, Finset.sum_empty])
  let j₀ : R.FinLabel F := ⟨⟨1, h1⟩, i₁⟩
  have hdeF : ∀ (e : (K.deletion q).OrdEdge) (j : R.Label),
      de e.1.1 e.1.2 j ≠ 0 → j.1 ∈ F := fun e j hj => hde _ _ j e.2.1 e.2.2 hj ▸ hHF _
    (subset_vertices_of_mem e.verts_mem.1 (by simp [OrdEdge.verts])) _
    (subset_vertices_of_mem e.verts_mem.1 (by simp [OrdEdge.verts]))
  have hdeF' : ∀ (e : ((K.map f).deletion (f q)).OrdEdge) (j : R.Label),
      de' e.1.1 e.1.2 j ≠ 0 → j.1 ∈ F := by
    intro e j hj
    obtain ⟨s, hs', hse⟩ := mem_faces_map.1 e.2.2.1
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (show e.1.1 ∈ s.image f by rw [hse]; simp)
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 (show e.1.2 ∈ s.image f by rw [hse]; simp)
    have hm : ({x, y} : Finset ℕ) ∈ K.faces :=
      mem_faces_of_subset hs' (by simp [Finset.insert_subset_iff, hx, hy]) ⟨x, by simp⟩
    have hxq : x ≠ q := fun h => e.2.2.2 (by rw [← hxe, ← hye, h]; simp)
    have hyq : y ≠ q := fun h => e.2.2.2 (by rw [← hxe, ← hye, h]; simp)
    have hxV := subset_vertices_of_mem hs' hx
    have hyV := subset_vertices_of_mem hs' hy
    have hlt : f x < f y := hxe ▸ hye ▸ e.2.1
    rw [← hxe, ← hye] at hj
    by_cases hc : ({q, x, y} : Finset ℕ) ∈ K.faces
    · rcases (show x ≠ y from fun h => hlt.ne (h ▸ rfl)).lt_or_gt with hxy | hxy
      · rw [hcone x y hxy hc hxq hyq] at hj
        exact hde _ _ j hxy ⟨hm, by simp [Ne.symm hxq, Ne.symm hyq]⟩ hj ▸ hHF _ hxV _ hyV
      · exact absurd (hmono y x hxy hyq hxq (by rwa [Finset.pair_comm])) (lt_asymm hlt)
    · rw [hfull' x y hlt ⟨hm, by simp [Ne.symm hxq, Ne.symm hyq]⟩ hc] at hj
      by_cases hg : j.1 = H' (f x) (f y)
      · rw [hg, hH x y ⟨hm, by simp [Ne.symm hxq, Ne.symm hyq]⟩]
        exact hHF _ hxV _ hyV
      · exact absurd (if_neg hg) hj
  rw [R.positionalSum_deletion_eq_model hN1 hK hP wt hdeF,
    R.positionalSum_deletion_eq_model hN1 (hK.map_of_injOn hfV) (hP.map_of_injOn hfV) wt' hdeF',
    ← positionalSum_toTop (hK.map_of_injOn hfV).1 _ _ _ _ j₀ (0 : Fin (N + 1)),
    ← positionalSum_toTop hK.1 _ _ _ _ j₀ (0 : Fin (N + 1))]
  let f' : WithTop ℕ → WithTop ℕ := fun y => toTop (f q) (f (Function.invFun (toTop q) y))
  have hf' : ∀ x, f' (toTop q x) = toTop (f q) (f x) := fun x =>
    congrArg (fun z => toTop (f q) (f z)) (Function.leftInverse_invFun (toTop_injective q) x)
  have hcomp : f' ∘ toTop q = toTop (f q) ∘ f := funext hf'
  rw [map_map, ← hcomp, ← map_map,
    show (toTop (f q) ∘ ·) '' ((f ∘ ·) '' P) = (f' ∘ ·) '' ((toTop q ∘ ·) '' P) by
      simp only [Set.image_image, ← Function.comp_assoc, hcomp]]
  have hinj : Set.InjOn f' (K.map (toTop q)).vertices := by
    rw [vertices_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hf', hf'] at h
    rw [hfV hx hy (toTop_injective _ h)]
  have hK' := hK.map_of_injOn (f := toTop q) (toTop_injective q).injOn
  have hP' := hP.map_of_injOn (f := toTop q) (toTop_injective q).injOn
  have hval : ∀ {r x : ℕ}, x ≠ r → toTop r x = WithTop.some x := fun h => if_neg h
  have htop : ∀ r, toTop r r = ⊤ := fun r => if_pos rfl
  have htop' : ∀ r x, toTop r x = ⊤ ↔ x = r := fun r x =>
    ⟨fun h => toTop_injective r (h.trans (htop r).symm), fun h => h ▸ htop r⟩
  refine _root_.StateSum.LabelModel.positionalSum_map (R.model hN1) D hK' hP' hinj
    ⟨?_, ?_, ?_, ?_⟩
  · rw [vertices_map]
    rintro _ ⟨x, hx, rfl⟩
    simp only [hf', Set.mem_singleton_iff, htop', hfq hx]
  all_goals intro e
  case refine_4 =>
    obtain ⟨⟨A, B, E⟩, hAB, hBE, hm⟩ := e
    obtain ⟨s, hs', hse⟩ := mem_faces_map.1 hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (show A ∈ s.image (toTop q) by rw [hse]; simp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (show B ∈ s.image (toTop q) by rw [hse]; simp)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (show E ∈ s.image (toTop q) by rw [hse]; simp)
    have hxq : x ≠ q := fun h => by subst h; simp [htop] at hAB
    have hyq : y ≠ q := fun h => by subst h; simp [htop] at hBE
    have hxyz : ({x, y, z} : Finset ℕ) ∈ K.faces :=
      mem_faces_of_subset hs' (by simp [Finset.insert_subset_iff, hx, hy, hz]) ⟨x, by simp⟩
    have hfx := (hfq (subset_vertices_of_mem hs' hx)).not.2 hxq
    have hfy := (hfq (subset_vertices_of_mem hs' hy)).not.2 hyq
    have hxy : x < y := by simpa [hval hxq, hval hyq] using hAB
    simp only [hf']
    rcases eq_or_ne z q with rfl | hzq
    · refine Or.inl ⟨?_, ?_, funext fun i => ?_⟩
      · rw [hval hfx, hval hfy]
        refine WithTop.coe_lt_coe.2 ?_
        exact hmono x y hxy hxq hyq (by rwa [Finset.pair_comm y z, Finset.insert_comm x z] at hxyz)
      · simp [hval hfy, htop]
      · simp [topTriangleWeight, htop]
    have hfz := (hfq (subset_vertices_of_mem hs' hz)).not.2 hzq
    have hyz : y < z := by simpa [hval hyq, hval hzq] using hBE
    by_cases hc : ({q, x, y, z} : Finset ℕ) ∈ K.faces
    · have hpair : ∀ {a b : ℕ}, a ∈ ({x, y, z} : Finset ℕ) → b ∈ ({x, y, z} : Finset ℕ) →
          ({q, a, b} : Finset ℕ) ∈ K.faces := fun ha hb => mem_faces_of_subset hc
        (Finset.insert_subset_insert q (by simp [Finset.insert_subset_iff] at ha hb ⊢; tauto))
        ⟨q, by simp⟩
      refine Or.inl ⟨?_, ?_, funext fun i => ?_⟩
      · rw [hval hfx, hval hfy]
        refine WithTop.coe_lt_coe.2 ?_
        exact hmono x y hxy hxq hyq (hpair (by simp) (by simp))
      · rw [hval hfy, hval hfz]
        refine WithTop.coe_lt_coe.2 ?_
        exact hmono y z hyz hyq hzq (hpair (by simp) (by simp))
      · simp only [topTriangleWeight, hval hxq, hval hyq, hval hzq, hval hfx, hval hfy, hval hfz,
          WithTop.coe_ne_top, or_self, if_false]
        exact congrFun (hwtCone x y z hxy hyz hxq hyq hzq hc) i
    · have hout : ∀ w ∈ K.faces, q ∈ w → x ∈ w → y ∈ w → z ∈ w → False := fun w hw hq hx hy hz =>
        hc (mem_faces_of_subset hw (by simp [Finset.insert_subset_iff, *]) ⟨q, by simp⟩)
      refine Or.inr ⟨fun i => ?_, fun t ht i => ?_, fun σ hσ i hi => ?_⟩
      · simp only [topTriangleWeight, hval hxq, hval hyq, hval hzq, WithTop.coe_ne_top, or_self,
          if_false]
        exact congrFun (hwt x y z hxy hyz
          ⟨hxyz, by simp [Ne.symm hxq, Ne.symm hyq, Ne.symm hzq]⟩ hc) i
      · obtain ⟨⟨a, b, c⟩, hab, hbc, hm'⟩ := t
        simp only [OrdTriangle.verts, Finset.image_insert, Finset.image_singleton, hf', hval hfx,
          hval hfy, hval hfz] at ht
        have hmem : ∀ u ∈ ({a, b, c} : Finset (WithTop ℕ)),
            u = WithTop.some (f x) ∨ u = WithTop.some (f y) ∨ u = WithTop.some (f z) := fun u hu => by
          rw [ht] at hu
          simpa using hu
        have hu : ∀ u ∈ ({a, b, c} : Finset (WithTop ℕ)), ∃ n : ℕ, u = WithTop.some n := fun u hu => by
          rcases hmem u hu with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        obtain ⟨a, rfl⟩ := hu a (by simp)
        obtain ⟨b, rfl⟩ := hu b (by simp)
        obtain ⟨c, rfl⟩ := hu c (by simp)
        have himage : ({a, b, c} : Finset ℕ) = {f x, f y, f z} :=
          Finset.image_injective WithTop.coe_injective (by simpa using ht)
        simp only [topTriangleWeight, WithTop.coe_ne_top, or_self, if_false,
          WithTop.untopD_coe]
        rw [hwt' a b c (WithTop.coe_lt_coe.1 hab) (WithTop.coe_lt_coe.1 hbc) (himage ▸
          ⟨mem_faces_map.2 ⟨_, hxyz, by simp [Finset.image_insert]⟩,
            by simp [Ne.symm hfx, Ne.symm hfy, Ne.symm hfz]⟩)]
        rw [himage]
        intro hh
        obtain ⟨w, hw, hwe⟩ := mem_faces_map.1 hh
        have hpre : ∀ v ∈ insert q K.vertices,
            f v ∈ insert (f q) ({f x, f y, f z} : Finset ℕ) → v ∈ w := fun v hv hv' => by
          obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 (hwe.symm ▸ hv')
          exact hf (Or.inr (subset_vertices_of_mem hw hu)) hv hue ▸ hu
        exact hout w hw (hpre q (Or.inl rfl) (by simp))
          (hpre x (Or.inr (subset_vertices_of_mem hs' hx)) (by simp))
          (hpre y (Or.inr (subset_vertices_of_mem hs' hy)) (by simp))
          (hpre z (Or.inr (subset_vertices_of_mem hs' hz)) (by simp))
      · obtain ⟨w, hw, hwe⟩ := mem_faces_map.1 σ.2.2.2.2
        have hpre : ∀ v, toTop q v ∈ σ.verts → v ∈ w := fun v hv =>
          (toTop_injective q).mem_finset_image.1 (hwe.symm ▸ hv)
        refine hout w hw (hpre q ?_) (hpre x (hσ ?_)) (hpre y (hσ ?_)) (hpre z (hσ ?_))
        · rw [htop, ← Set.mem_singleton_iff.1 hi, ← σ.image_toFun]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        all_goals simp [OrdTriangle.verts]
  all_goals
    intro hlt j
    obtain ⟨⟨A, B⟩, hAB, hm⟩ := e
    obtain ⟨s, hs', hse⟩ := mem_faces_map.1 hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (show A ∈ s.image (toTop q) by rw [hse]; simp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (show B ∈ s.image (toTop q) by rw [hse]; simp)
    have hxq : x ≠ q := fun h => by subst h; simp [htop] at hAB
    have hxV := subset_vertices_of_mem hs' hx
    have hyV := subset_vertices_of_mem hs' hy
    have hfx := (hfq hxV).not.2 hxq
    simp only [hf'] at hlt ⊢
    rcases eq_or_ne y q with rfl | hyq
    · simp [htop, topEdgeWeight] at hlt ⊢
    have hfy := (hfq hyV).not.2 hyq
    have hxy : x < y := by simpa [hval hxq, hval hyq] using hAB
    have hmxy : ({x, y} : Finset ℕ) ∈ K.faces :=
      mem_faces_of_subset hs' (by simp [Finset.insert_subset_iff, hx, hy]) ⟨x, by simp⟩
    simp only [hval hfx, hval hfy, WithTop.coe_lt_coe] at hlt
    simp only [topEdgeWeight, hval hxq, hval hyq, hval hfx, hval hfy, WithTop.coe_ne_top,
      or_self, if_false]
  case refine_2 =>
    show de' (f x) (f y) (R.incl F j) = de x y (R.incl F j)
    by_cases hc : ({q, x, y} : Finset ℕ) ∈ K.faces
    · rw [hcone x y hxy hc hxq hyq]
    · have hd : ({x, y} : Finset ℕ) ∈ (K.deletion q).faces :=
        ⟨hmxy, by simp [Ne.symm hxq, Ne.symm hyq]⟩
      rw [hfull x y hxy hd hc, hfull' x y hlt hd hc, hH x y hd]
  case refine_3 =>
    show de' (f y) (f x) (R.incl F (D.star j)) = de x y (R.incl F j)
    have hd : ({y, x} : Finset ℕ) ∈ (K.deletion q).faces :=
      ⟨Finset.pair_comm x y ▸ hmxy, by simp [Ne.symm hxq, Ne.symm hyq]⟩
    have hc : ({q, x, y} : Finset ℕ) ∉ K.faces := fun hc =>
      lt_asymm hlt (hmono x y hxy hxq hyq hc)
    rw [hfull x y hxy ⟨hmxy, by simp [Ne.symm hxq, Ne.symm hyq]⟩ hc,
      hfull' y x hlt hd (Finset.pair_comm x y ▸ hc), hs, R.fst_star, R.weight_star,
      hH y x hd, hinv x y ⟨hmxy, by simp [Ne.symm hxq, Ne.symm hyq]⟩]
    simp [inv_inj]

end HQFT.StateSum
