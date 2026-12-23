/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.NormalForm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusPresentation

/-!
# A label in the torus

The torus is wound round a loop in the direction of its second coordinate, so that an edge of the
triangulation in this direction goes once round the loop.  The face that is dual to the edge has the
class of the loop as its label if the edge runs from its upper to its lower vertex.

## Main definitions

* `FurtherTheory.GraphHQFT.TorusPlexus.winding`: the map of the torus.
* `FurtherTheory.GraphHQFT.TorusPlexus.windingPresentation`: the plexus in the torus with this map.
* `FurtherTheory.GraphHQFT.TorusPlexus.torusPresentation`: the plexus for any map, in general form.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.isValue_of_forall_eq`: for a map on the whole
  manifold, any path in a tetrahedron gives its element of the group.
* `FurtherTheory.GraphHQFT.TorusPlexus.isLabel_winding`, `exists_isLabel_winding`: the label.
-/

open Set AbstractSimplicialComplex
open FurtherTheorems.GraphHQFT (seg)
open scoped Manifold ContDiff unitInterval

universe w' v'

noncomputable section

/-- The coordinates of the points of an edge. -/
theorem TriangulationB.Simplex.symm_toSingular_seg {M : Type*} [TopologicalSpace M]
    {T : TriangulationB M} {d : ℕ} (s : T.Simplex d) (i j : Fin (d + 1)) (t : I) :
    (T.toHomeomorph.symm (s.toSingular (seg (stdSimplex.vertex i) (stdSimplex.vertex j) t))).1 =
      (1 - t : ℝ) • Pi.single (s.vertex i) 1 + (t : ℝ) • Pi.single (s.vertex j) 1 := by
  refine (congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)).trans ?_
  change FunOnFinite.linearMap ℝ ℝ s.vertex (AffineMap.lineMap
    (stdSimplex.vertex i : stdSimplex ℝ (Fin (d + 1))).1
      (stdSimplex.vertex j : stdSimplex ℝ (Fin (d + 1))).1 (t : ℝ)) = _
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
  exact congrArg₂ (fun a b => (1 - t : ℝ) • a + (t : ℝ) • b)
    (FunOnFinite.linearMap_piSingle ℝ ℝ _ i 1) (FunOnFinite.linearMap_piSingle ℝ ℝ _ j 1)

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **For a map on the whole manifold** the element of the group given by a tetrahedron is the class
of the image of any path in it. -/
theorem StateSumPresentation.isValue_of_forall_eq {P : GGraph X x} {Q : StateSumPresentation P}
    {f : C(P.space.W, X)} (hf : ∀ w, Q.map.1.1 w = f w) {s : Q.T.Simplex 3} {i j : Fin 4}
    (q : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) (stdSimplex.vertex j)) (p : Path x x)
    (hp : ∀ t, p t = f (s.toSingular (q t))) :
    Q.IsValue φ s (s.vertex i) (s.vertex j) (φ (.mk p)) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨δ, hδ⟩ := exists_through s (Finset.orderEmbOfFin_mem _ s.2.2 i)
    (Finset.orderEmbOfFin_mem _ s.2.2 j)
  obtain ⟨q', hq', -⟩ := exists_lift hδ
  obtain ⟨p', hp'⟩ := exists_loop δ
  have e : ∀ t, p' t = f (s.toSingular (q' t)) := fun t =>
    (hp' t).trans ((hf _).trans (congrArg f (hq' t).symm))
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' q
  have h : p'.Homotopic p := ⟨{
    toFun := fun z => f (s.toSingular (H z))
    continuous_toFun := (f.comp s.toSingular).continuous.comp H.continuous
    map_zero_left := fun t => (congrArg (f ∘ s.toSingular) (H.apply_zero t)).trans (e t).symm
    map_one_left := fun t => (congrArg (f ∘ s.toSingular) (H.apply_one t)).trans (hp t).symm
    prop' := fun a t ht => (congrArg (f ∘ s.toSingular) (H.eq_fst a ht)).trans (e t).symm }⟩
  exact ⟨δ, hδ, p', hp', congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 h)⟩

namespace TorusPlexus

open TorusCobordism Manifold.FlatTorus TorusKuhn

/-- The torus, **wound** three times round a loop in the direction of its second coordinate. -/
def winding (γ : Path x x) : C(Torus, X) where
  toFun w := AddCircle.liftIco 1 0 γ.extend
    (3 • (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).symm w 1)
  continuous_toFun :=
    (AddCircle.liftIco_zero_continuous (by simp) γ.continuous_extend.continuousOn).comp
      ((continuous_const_smul _).comp ((continuous_apply (1 : Fin 3)).comp
        (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).symm.continuous))

theorem winding_wind (γ : Path x x) (s z : ℝ) (n : ℤ) (t : I) :
    winding γ (wind (s, (n + t) / 3, z)) = γ t := by
  have h : (3 • (((n + t) / 3 : ℝ) : AddCircle (1 : ℝ))) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, show 3 • ((n + t) / 3 : ℝ) = n + t by simp; ring, AddCircle.coe_add,
      (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp⟩, zero_add]
  have e : winding γ (wind (s, (n + t) / 3, z)) =
      AddCircle.liftIco 1 0 γ.extend ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← h]
    exact congrArg (fun q : Manifold.FlatTorus 3 => AddCircle.liftIco 1 0 γ.extend (3 • q 1))
      ((Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).symm_apply_apply _)
  rw [e]
  rcases t.2.2.eq_or_lt with ht | ht
  · obtain rfl : t = 1 := Subtype.ext ht
    rw [Set.Icc.coe_one, AddCircle.coe_period, ← AddCircle.coe_zero,
      AddCircle.liftIco_zero_coe_apply (by simp)]
    simp
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, ht⟩, γ.extend_apply t.2]

theorem winding_level (γ : Path x x) (s : ℝ) (n : ℤ) (z : ℝ) :
    winding γ (wind (s, n / 3, z)) = x := by
  simpa using winding_wind γ s z n 0

/-- The plexus in the torus, with this map. -/
abbrev windingPresentation (γ : Path x x) :
    StateSumPresentation (gGraph (winding γ) (winding_level γ)) :=
  presentation (winding γ) (winding_level γ)

/-- The levels of the vertices. -/
theorem exists_level_eq {v : Fin (3 ^ 3)} {a b : ℝ} {n : ℤ}
    (h : triangulation.vertex v = wind (a, n / 3, b)) :
    ∃ m : ℤ, n = (TorusKuhn.level v 1 : ℕ) + 3 * m := by
  rw [vertex_eq, wind_eq_wind_iff] at h
  obtain ⟨-, ⟨m, hm⟩, -⟩ := h
  refine ⟨m, ?_⟩
  have : (n : ℝ) = ((TorusKuhn.level v 1 : ℕ) : ℝ) + 3 * m := by
    simp only at hm
    linarith
  exact_mod_cast this

/-- An edge in the direction of the second coordinate goes once round the loop. -/
theorem winding_toSingular_seg (γ : Path x x) (s : (triangulation.reindex number).Simplex 3)
    (i j : Fin 4) {a b a' b' : ℝ} {n : ℤ}
    (h₁ : (triangulation.reindex number).vertex (s.vertex i) = wind (a, n / 3, b))
    (h₀ : (triangulation.reindex number).vertex (s.vertex j) = wind (a', (n + 1) / 3, b')) (t : I) :
    winding γ (s.toSingular (seg (stdSimplex.vertex i) (stdSimplex.vertex j) t)) = γ t := by
  obtain ⟨u : Fin (3 ^ 3), hu⟩ := (triangulation.reindexVertex number).surjective (s.vertex i)
  obtain ⟨v : Fin (3 ^ 3), hv⟩ := (triangulation.reindexVertex number).surjective (s.vertex j)
  obtain ⟨m, hm⟩ := exists_level_eq (v := u) <|
    (TriangulationB.vertex_reindex triangulation number u).symm.trans ((congrArg _ hu).trans h₁)
  obtain ⟨m', hm'⟩ := exists_level_eq (v := v) (n := n + 1) <|
    (TriangulationB.vertex_reindex triangulation number v).symm.trans <| (congrArg _ hv).trans <| by
      exact_mod_cast h₀
  have hl : TorusKuhn.level v 1 = TorusKuhn.level u 1 + 1 := by
    generalize TorusKuhn.level v 1 = l at *
    generalize TorusKuhn.level u 1 = l' at *
    fin_cases l <;> fin_cases l' <;> simp at hm hm' ⊢ <;> omega
  set w := s.toSingular (seg (stdSimplex.vertex i) (stdSimplex.vertex j) t)
  obtain ⟨y, hy⟩ : ∃ y : (complex 3).stdRealization, triangulation.toHomeomorph y = w :=
    triangulation.toHomeomorph.surjective w
  have e : y.1 = (1 - t : ℝ) • Pi.single u 1 + (t : ℝ) • Pi.single v 1 := by
    funext k
    have hk : ∀ r : Fin (3 ^ 3), (Pi.single (triangulation.reindexVertex number r) (1 : ℝ) :
        Fin (triangulation.reindex number).numVertices → ℝ) (triangulation.reindexVertex number k) =
          (Pi.single r (1 : ℝ) : Fin (3 ^ 3) → ℝ) k := fun r => by
      by_cases h : k = r
      · rw [h, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' =>
          h ((triangulation.reindexVertex number).injective h')]
    have h := congrFun (s.symm_toSingular_seg i j t) (triangulation.reindexVertex number k)
    rw [← hu, ← hv] at h
    refine (congrArg (fun y : (complex 3).stdRealization => y.1 k)
      (triangulation.toHomeomorph.symm_apply_eq.2 hy.symm)).symm.trans
        ((TriangulationB.symm_reindex triangulation number w k).symm.trans (h.trans ?_))
    exact congrArg₂ (fun a b => (1 - t : ℝ) • a + (t : ℝ) • b) (hk u) (hk v)
  have hw : ∀ l, weight y.1 1 l = (1 - t) * (if TorusKuhn.level u 1 = l then 1 else 0) +
      t * (if TorusKuhn.level v 1 = l then 1 else 0) := fun l => by
    rw [e, weight_add, weight_smul, weight_smul, weight_single, weight_single]
  obtain ⟨b, hb⟩ := exists_isCubePoint y.2
  have h₂ := hb.weight_add_two 1
  have h₃ := hw (b 1 + 1)
  have hI : weight y.1 1 (b 1 + 1) ∈ I := mem_Icc_of_mem_stdSimplex
    (weight_mem_stdSimplex ((complex 3).realization_subset_stdSimplex y.2) 1) _
  have hp : w = wind (((b 0 : ℕ) + weight y.1 0 (b 0 + 1)) / 3,
      (((b 1 : ℕ) : ℤ) + weight y.1 1 (b 1 + 1)) / 3,
      ((b 2 : ℕ) + weight y.1 2 (b 2 + 1)) / 3) := by
    refine hy.symm.trans ((toHomeomorph_eq_wind_iff hb).2 fun j => ⟨0, ?_⟩)
    fin_cases j <;> simp [coord]
  rw [hp, winding_wind γ _ _ _ ⟨_, hI⟩]
  rw [hw, hl] at h₂
  rw [hl] at h₃
  generalize weight y.1 1 (b 1 + 1) = c at *
  generalize b 1 = β at *
  generalize TorusKuhn.level u 1 = l at *
  have key : c = t ∨ c = 0 ∧ (t : ℝ) = 1 ∨ c = 1 ∧ (t : ℝ) = 0 := by
    fin_cases β <;> fin_cases l <;> simp at h₂ h₃ <;>
      first
      | exact .inl (by linarith)
      | exact .inr (.inl ⟨by linarith, by linarith⟩)
      | exact .inr (.inr ⟨by simp [h₃, h₂], by simp [h₂]⟩)
  rcases key with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact congrArg γ (Subtype.ext h)
  · rw [show t = 1 from Subtype.ext h', γ.target]
    exact (congrArg γ (Subtype.ext h)).trans γ.source
  · rw [show t = 0 from Subtype.ext h', γ.source]
    exact (congrArg γ (Subtype.ext h)).trans γ.target

/-- **The label of a face** that is dual to an edge in the direction of the second coordinate, from
its upper to its lower vertex: the class of the loop. -/
theorem isLabel_winding (γ : Path x x) {s : (windingPresentation γ).T.Simplex 3} {i : Fin 4}
    {j : Fin 3} {a b a' b' : ℝ} {n : ℤ}
    (h₁ : (windingPresentation γ).T.vertex (((s.face i).face j).vertex 1) = wind (a, n / 3, b))
    (h₀ : (windingPresentation γ).T.vertex (((s.face i).face j).vertex 0) =
      wind (a', (n + 1) / 3, b')) :
    (windingPresentation γ).IsLabel φ (Quot.mk _ ((windingPresentation γ).side s i, j))
      (φ (.mk γ)) := by
  have hv : ∀ k, ((s.face i).face j).vertex k = s.vertex (i.succAbove (j.succAbove k)) :=
    fun k => by rw [TriangulationB.Simplex.face_vertex, TriangulationB.Simplex.face_vertex]
  have := StateSumPresentation.isValue_of_forall_eq φ (Q := windingPresentation γ)
    (f := winding γ) (fun _ => rfl) (s := s) (seg _ _) γ fun t => (winding_toSingular_seg γ s
      (i.succAbove (j.succAbove 1)) (i.succAbove (j.succAbove 0)) (hv 1 ▸ h₁) (hv 0 ▸ h₀) t).symm
  rw [← hv, ← hv] at this
  exact ⟨s, i, j, rfl, this⟩

/-- The corners of a tetrahedron with such an edge. -/
def turnCorner : Fin 4 → Fin (3 ^ 3) :=
  ![0, 1, 6, 10]

theorem turnCorner_mem : Finset.univ.image turnCorner ∈ (complex 3).faces :=
  ⟨by simp, ![0, 2, 0], by decide +kernel, by decide +kernel⟩

theorem number_turnCorner_lt : ∀ i j, i < j →
    (number : Equiv.Perm (Fin (3 ^ 3))) (turnCorner i) < number (turnCorner j) := by
  decide +kernel

/-- **There is such a face.** -/
theorem exists_isLabel_winding (γ : Path x x) :
    ∃ s : (windingPresentation γ).T.Simplex 3,
      (windingPresentation γ).T.vertex (((s.face 3).face 1).vertex 1) = wind (0, 2 / 3, 0) ∧
      (windingPresentation γ).T.vertex (((s.face 3).face 1).vertex 0) = wind (0, 1, 0) ∧
      (windingPresentation γ).IsLabel φ (Quot.mk _ ((windingPresentation γ).side s 3, 1))
        (φ (.mk γ)) := by
  let s : (triangulation.reindex number).Simplex 3 :=
    ⟨(Finset.univ.image turnCorner).image (triangulation.reindexVertex number),
      (TriangulationB.image_mem_reindex_faces_iff _).2 turnCorner_mem,
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans (by decide +kernel)⟩
  have hs : ∀ i, s.vertex i = triangulation.reindexVertex number (turnCorner i) :=
    TriangulationB.Simplex.vertex_eq_of_strictMono s
      (fun i => triangulation.reindexVertex number (turnCorner i))
      (fun i j h => number_turnCorner_lt i j h)
      fun i => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hv : ∀ k, (triangulation.reindex number).vertex (((s.face 3).face 1).vertex k) =
      triangulation.vertex (turnCorner ((3 : Fin 4).succAbove ((1 : Fin 3).succAbove k))) :=
    fun k => by
      rw [TriangulationB.Simplex.face_vertex, TriangulationB.Simplex.face_vertex, hs]
      exact TriangulationB.vertex_reindex _ _ _
  have h₁ : (triangulation.reindex number).vertex (((s.face 3).face 1).vertex 1) =
      wind (0, 2 / 3, 0) := by
    have e : TorusKuhn.level (turnCorner 2) = ![0, 2, 0] := by decide +kernel
    refine (hv 1).trans ((vertex_eq (turnCorner 2)).trans ?_)
    rw [e]
    simp
  have h₀ : (triangulation.reindex number).vertex (((s.face 3).face 1).vertex 0) =
      wind (0, 1, 0) := by
    have e : TorusKuhn.level (turnCorner 0) = 0 := by decide +kernel
    refine (hv 0).trans ((vertex_eq (turnCorner 0)).trans ?_)
    rw [e]
    exact wind_eq_wind_iff.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 0, by simp⟩
  exact ⟨s, h₁, h₀, isLabel_winding φ γ (n := 2) (a := 0) (b := 0) (a' := 0) (b' := 0)
    (h₁.trans (by norm_num)) (h₀.trans (by norm_num))⟩

/-- Two coupons joined by an arc in the torus.  The map to `X` takes every level of vertices to
`x`. -/
def torusPresentation (f : C(TorusCobordism.Torus, X))
    (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x) : PlexusPresentation (gGraph f hf) :=
  (presentation f hf).toPlexusPresentation fun (c : Fin 2) => match c with
    | 0 => (presentation f hf).back_lt_front (leg x 0)
    | 1 => (presentation f hf).back_lt_front (leg x 1)

end TorusPlexus

end FurtherTheory.GraphHQFT
