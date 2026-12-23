import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Pachner
import Canon.Lemmas.SimplicialComplex.SquareCircle

/-!
# Complexes with spherical links are combinatorial manifolds

In the proof of Pachner's theorem a sphere is a complex that arises from the boundary of a simplex
by bistellar moves, and a complex has spherical links if the links of its vertices are such spheres.
This file shows that the finite complexes with this property are the combinatorial manifolds.

## Main results

* `Published2.Links.PiecewiseLinear.isSphere_iff`: spheres agree.
* `Published2.Links.PiecewiseLinear.hasSphereLinks_iff`: complexes with spherical links agree with
  combinatorial manifolds.
-/

open Geometry.SimplicialComplex PreAbstractSimplicialComplex

noncomputable section

namespace Published2.Links.PiecewiseLinear

variable {V : Type*} [DecidableEq V]

/-- A chain of bistellar moves and renamings from a finite complex ends in a finite complex that is
piecewise linearly homeomorphic to it. -/
theorem exists_plEquiv_of_chain {n : ℕ} {P : PreAbstractSimplicialComplex V} (hP : P.faces.Finite)
    {L : Set (Finset V)} (h : Pachner.Chain (some (n + 1)) (Pachner.augment P) L) :
    ∃ Q : PreAbstractSimplicialComplex V, Q.faces.Finite ∧ Pachner.augment Q = L ∧
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) := by
  induction h with
  | refl => exact ⟨P, hP, rfl, nonempty_plEquiv_of_injOn hP (f := id) (Set.injOn_id _) (by simp)⟩
  | tail _ hstep ih =>
    obtain ⟨Q, hQ, rfl, ⟨e⟩⟩ := ih
    obtain ⟨-, ⟨A, B, hAB, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨hpair, -⟩ := isBistellarPair_iff_isExchange.2 ⟨hAB, hadm⟩
      obtain ⟨e'⟩ := hpair.nonempty_plEquiv hQ
      exact ⟨_, finite_faces_bistellarFlip hQ A B, augment_bistellarFlip hpair, ⟨e.trans e'⟩⟩
    · obtain ⟨e'⟩ := nonempty_plEquiv_of_injOn hQ (Q := Q.map π) (f := π) π.injective.injOn rfl
      exact ⟨Q.map π, hQ.image _, Pachner.augment_map Q π, ⟨e.trans e'⟩⟩

/-- The boundary of a simplex on `n + 1` vertices is piecewise linearly homeomorphic to the boundary
of the standard `n`-simplex. -/
theorem exists_augment_eq_boundary {n : ℕ} {Δ : Finset V} (hΔ : Δ.card = n + 1) :
    ∃ P : PreAbstractSimplicialComplex V, P.faces.Finite ∧ Pachner.augment P = Pachner.boundary Δ ∧
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (stdSimplexBoundary n)) := by
  let g : Fin (n + 1) → V := fun i => (Δ.equivFinOfCardEq hΔ).symm i
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (Δ.equivFinOfCardEq hΔ).symm.injective
  have hgΔ : Finset.univ.image g = Δ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Δ.equivFinOfCardEq hΔ).symm i).2,
      fun hx => ⟨Δ.equivFinOfCardEq hΔ ⟨x, hx⟩, by simp [g]⟩⟩
  have hfin : (properFaces n).faces.Finite := Set.toFinite _
  refine ⟨(properFaces n).map g, hfin.image _, Set.ext fun t => ?_, ?_⟩
  · rw [Pachner.augment_map, Pachner.mem_boundary, ← hgΔ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Finset.image_subset_image (Finset.subset_univ u), fun hs => ?_⟩
      rw [Finset.image_subset_image_iff hg, Finset.univ_subset_iff] at hs
      exact hu.elim (fun hu => Finset.univ_nonempty.ne_empty (hs.symm.trans hu)) fun hu => hu.2 hs
    · rintro ⟨hsub, hn⟩
      obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
      exact ⟨u, u.eq_empty_or_nonempty.imp id fun hne => ⟨hne, fun hu => hn (hu ▸ subset_rfl)⟩,
        rfl⟩
  · obtain ⟨e⟩ := nonempty_plEquiv_of_injOn hfin (Q := (properFaces n).map g) (f := g) hg.injOn rfl
    exact ⟨e.symm⟩

/-- The spheres of the proof are combinatorial spheres. -/
theorem isCombinatorialSphere_of_isSphere {n : ℕ} {L : PreAbstractSimplicialComplex V}
    (h : Pachner.IsSphere (n + 1) (Pachner.augment L)) :
    (onFinsupp (𝕜 := ℝ) L).IsCombinatorialSphere n := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  obtain ⟨P, hP, hPΔ, ⟨e⟩⟩ := exists_augment_eq_boundary hΔ
  obtain ⟨Q, -, hQL, ⟨e'⟩⟩ := exists_plEquiv_of_chain hP (hPΔ ▸ hch)
  obtain rfl := Pachner.augment_injective hQL
  exact ⟨e'.symm.trans e⟩

/-- **The spheres agree.** For an infinite type of vertices, in which the moves always find new
ones, a finite complex arises from the boundary of a simplex on `n + 2` vertices by bistellar moves
exactly when its standard realisation is a combinatorial `n`-sphere. -/
theorem isSphere_iff [Infinite V] {n : ℕ} {L : PreAbstractSimplicialComplex V}
    (hL : L.faces.Finite) :
    Pachner.IsSphere (n + 1) (Pachner.augment L) ↔
      (onFinsupp (𝕜 := ℝ) L).IsCombinatorialSphere n := by
  refine ⟨isCombinatorialSphere_of_isSphere, fun ⟨e⟩ => ?_⟩
  obtain ⟨Δ, hΔ⟩ := Infinite.exists_subset_card_eq V (n + 2)
  obtain ⟨P, hP, hPΔ, ⟨e'⟩⟩ := exists_augment_eq_boundary hΔ
  obtain ⟨f, hf, hch⟩ := Pachner.exists_chain_of_plEquiv hP hL (e'.trans e.symm)
  have hfin := Pachner.isFiniteComplex_augment hL
  have hch' := hch.chain_of_hasSphereLinks n.succ_pos
    (hPΔ ▸ (Pachner.isSphere_boundary hΔ).hasSphereLinks)
  obtain ⟨π, hπ⟩ := Pachner.exists_perm_eqOn (S := hfin.finite_vertexSet.toFinset) (f := f)
    (g := id) (by rw [Set.Finite.coe_toFinset, Pachner.vertexSet_augment]; exact hf)
    (Set.injOn_id _)
  have hback : Pachner.rename π (Pachner.rename f (Pachner.augment L)) = Pachner.augment L := by
    rw [Pachner.rename_rename]
    exact (Pachner.rename_congr hfin fun x hx => hπ x ((Set.Finite.mem_toFinset _).2 hx)).trans
      (Pachner.rename_id _)
  have hπ' := Pachner.Chain.of_rename (D := some (n + 1)) (hfin.rename f) π
  rw [hback] at hπ'
  exact ⟨Δ, hΔ, hPΔ ▸ hch'.trans hπ'⟩

/-- The link of a vertex in the standard realisation is the standard realisation of the link. -/
theorem link_single_onFinsupp_eq (K : PreAbstractSimplicialComplex V) (v : V) :
    (onFinsupp (𝕜 := ℝ) K).link {Finsupp.single v 1} = onFinsupp (K.link {v}) := by
  refine link_single_onFinsupp _ _ _ fun u => ?_
  rw [disjoint_comm, Finset.union_comm]
  exact ⟨fun hu => ⟨(K.isRelLowerSet_faces hu.2.2).2 Finset.subset_union_left hu.1, hu.2⟩,
    fun hu => ⟨(K.isRelLowerSet_faces hu.1).1, hu.2⟩⟩

/-- A finite complex whose vertex links are spheres of the proof is a combinatorial manifold,
whatever its vertices are taken from. -/
theorem isCombinatorialManifold_of_hasSphereLinks {n : ℕ} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (h : Pachner.HasSphereLinks (n + 1) (Pachner.augment K)) :
    (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifold n := by
  refine ⟨finite_faces_realisation hK, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hx
  have hs := h v (Or.inr hv)
  rw [← Pachner.augment_link K hv, Nat.add_sub_cancel] at hs
  rw [link_single_onFinsupp_eq]
  cases n with
  | zero =>
    have h0 : (K.link {v}).faces = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (K.link {v}).isRelLowerSet_faces ht |>.1.card_pos.not_ge (hs.card_le (Or.inr ht))
    show (onFinsupp (𝕜 := ℝ) (K.link {v})).faces = ∅
    rw [faces_onFinsupp, h0, Set.image_empty]
  | succ m => exact isCombinatorialSphere_of_isSphere hs

/-- **Complexes with spherical links are the combinatorial manifolds.** For an infinite type of
vertices, in which the moves always find new ones, a finite complex has spherical links of the
dimension that belongs to `n` exactly when its standard realisation is a combinatorial
`n`-manifold. -/
theorem hasSphereLinks_iff [Infinite V] {n : ℕ} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) :
    Pachner.HasSphereLinks (n + 1) (Pachner.augment K) ↔
      (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifold n :=
  ⟨isCombinatorialManifold_of_hasSphereLinks hK, fun h => by
    obtain ⟨e⟩ := nonempty_plEquiv_of_injOn hK (Q := K) (f := id) (Set.injOn_id _) (by simp)
    exact Pachner.hasSphereLinks_of_plEquiv hK h e⟩

end Published2.Links.PiecewiseLinear
