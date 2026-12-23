/-
The lifted cells of a covered polyhedron and the lifted triangulation of a covering.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Bridge.Proofs.TorusTheorem.Homology.Faces
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Published2.Covering.LiftedComplex

/-!
# Lifted cells and their signed faces

The proofs on the torus theorem triangulate the part of a covering `p : T → M` of a 3-manifold that
lies above a polyhedron in `M`.  The polyhedron is the image of a simplicial complex `K` under a map
`ρ`, and a lifted cell is the finite set of the points of `T` at the vertices of a lift of a
simplex.  Officially the lifted triangulation belongs to a covering of the polyhedron `|K|` itself,
here the one that `ρ` pulls back from `p`; its points are the pairs of a point of `|K|` and a point
of `T` above its image.  The lifted cells are the simplices of that triangulation, and their signed
faces are its simplicial boundary.

## Main definitions

* `Published2.Links.LiftedCells.below`: the covering of `|K|` pulled back from `p`.
* `Published2.Links.LiftedCells.cellEquiv`: the lifted cells as simplices of the triangulation.

## Main results

* `Published2.Links.LiftedCells.mem_liftedFaces_iff`: the lifted faces.
* `Published2.Links.LiftedCells.mapDomain_d_single`: the signed faces of a cell.
-/

open Geometry
open Canon.SphereTheorem (liftedFaces)
open Published2.Covering (liftedComplex)
open TorusTheorem (LiftedCell cellErase cellFace pointOrder vertexSign)
open scoped Classical

noncomputable section

namespace Published2.Links.LiftedCells

variable {M T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : T → M}
  {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {k : ℕ}

/-- The projection of the covering of the polyhedron of `K` that the map `ρ` pulls back from `p`. -/
def below (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M)
    (z : {z : K.space × T // ρ z.1 = p z.2}) : K.space := z.1.1

/-- The projection is a covering if `p` is one. -/
theorem isCoveringMap_below [TopologicalSpace M] (hp : IsCoveringMap p)
    (hρ : ContinuousOn ρ K.space) : IsCoveringMap (below p K ρ) :=
  hp.pullback_fst hρ.domRestrict

/-- The vertices of the lifted triangulation: the points above the vertices of `K`. -/
abbrev LiftedVertex (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) :=
  {e : {z : K.space × T // ρ z.1 = p z.2} // (below p K ρ e : E) ∈ K.vertices}

/-- **Lifted faces.**  For all maps `p` and `ρ` and every simplicial complex `K`: the lifted faces
of the proofs are the sets of points of `T` that belong to the simplices of the lifted triangulation
of the covering of `|K|` that `ρ` pulls back from `p`. -/
theorem mem_liftedFaces_iff {a : Finset T} :
    a ∈ liftedFaces p K ρ ↔
      ∃ t ∈ liftedComplex K (below p K ρ), t.image (fun e => e.1.1.2) = a := by
  constructor
  · rintro ⟨s, hs, σ, ⟨hc, hσ⟩, rfl⟩
    have hK := K.convexHull_subset_space hs
    have hv : ∀ v ∈ s, v ∈ K.vertices := fun v hv =>
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    let σ' : C(convexHull ℝ (s : Set E), {z : K.space × T // ρ z.1 = p z.2}) :=
      ⟨fun x => ⟨(⟨x, hK x.2⟩, σ x), (hσ x x.2).symm⟩,
        ((continuous_subtype_val.subtype_mk _).prodMk hc.domRestrict).subtype_mk _⟩
    let t : Finset (LiftedVertex p K ρ) :=
      s.attach.image fun v : s => ⟨σ' ⟨v, subset_convexHull ℝ _ v.2⟩, hv v v.2⟩
    refine ⟨t, ⟨s, hs, σ', fun x => rfl, fun e => ?_⟩, ?_⟩
    · simp only [t, Finset.mem_image, Finset.mem_attach, true_and]
      exact ⟨fun ⟨v, hv⟩ => ⟨_, v.2, congrArg Subtype.val hv⟩,
        fun ⟨x, hx, hxe⟩ => ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩
    · conv_rhs => rw [← Finset.attach_image_val (s := s)]
      rw [Finset.image_image, Finset.image_image]
      rfl
  · rintro ⟨t, ⟨s, hs, σ, hσ, ht⟩, rfl⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    let τ : E → T := fun y => if hy : y ∈ convexHull ℝ (s : Set E) then (σ ⟨y, hy⟩).1.2 else
      (σ ⟨v, subset_convexHull ℝ _ hv⟩).1.2
    have hτ : ∀ x : convexHull ℝ (s : Set E), τ x = (σ x).1.2 := fun x => dif_pos x.2
    refine ⟨s, hs, τ, ⟨?_, fun y hy => ?_⟩, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_snd.comp (continuous_subtype_val.comp σ.continuous)).congr fun x =>
        (hτ x).symm
    · rw [hτ ⟨y, hy⟩, ← (σ ⟨y, hy⟩).2]
      exact congrArg ρ (hσ ⟨y, hy⟩)
    · ext z
      simp only [Finset.mem_image, ht]
      constructor
      · rintro ⟨e, ⟨x, hx, hxe⟩, rfl⟩
        exact ⟨x, hx, (hτ x).trans (by rw [hxe])⟩
      · rintro ⟨y, hy, rfl⟩
        have hx := subset_convexHull ℝ (s : Set E) hy
        have hK := K.down_closed hs (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)
        exact ⟨⟨σ ⟨y, hx⟩, Set.mem_of_eq_of_mem (hσ ⟨y, hx⟩) hK⟩, ⟨_, hy, rfl⟩, (hτ ⟨y, hx⟩).symm⟩

omit [TopologicalSpace T] in
/-- A vertex of the lifted triangulation is given by its point. -/
theorem point_injective (hρ : Set.InjOn ρ K.space) :
    Function.Injective fun e : LiftedVertex p K ρ => e.1.1.2 := fun e e' h =>
  Subtype.ext <| Subtype.ext <| Prod.ext (Subtype.ext <| hρ e.1.1.1.2 e'.1.1.1.2 <|
    e.1.2.trans ((congrArg p h).trans e'.1.2.symm)) h

omit [TopologicalSpace T] in
/-- The vertices of the lifted triangulation have an order that agrees with that of the points below
them. -/
theorem exists_linearOrder (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) :
    ∃ o : LinearOrder (LiftedVertex p K ρ), ∀ e e',
      o.le e e' → (pointOrder E).le (below p K ρ e) (below p K ρ e') := by
  let _ := pointOrder E
  let _ := pointOrder T
  refine ⟨LinearOrder.lift' (fun e => toLex ((below p K ρ e : E), e.1.1.2)) fun e e' h => ?_,
    fun e e' h => ?_⟩
  · have h' := Prod.ext_iff.1 (toLex.injective h)
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext h'.1) h'.2))
  · exact (Prod.Lex.le_iff.1 h).elim le_of_lt fun h => h.1.le

section Order

variable [LinearOrder (LiftedVertex p K ρ)]

/-- **Lifted cells.**  For every map `ρ` that is injective on `|K|`, as for a polyhedron in `M`, and
every `k`: the lifted cells of dimension `k` of the proofs are the `k`-simplices of the lifted
triangulation of the covering of `|K|` that `ρ` pulls back from `p`.  A simplex corresponds to the
set of the points of `T` at its vertices. -/
def cellEquiv (hρ : Set.InjOn ρ K.space) (k : ℕ) :
    (liftedComplex K (below p K ρ)).Simplex k ≃ LiftedCell p K ρ k :=
  .ofBijective (fun x => ⟨x.vertices.image fun e => e.1.1.2, mem_liftedFaces_iff.2 ⟨_, x.mem, rfl⟩,
    (Finset.card_image_of_injective _ (point_injective hρ)).trans x.card_eq⟩) <| by
  constructor
  · exact fun x y h => AbstractSimplicialComplex.Simplex.ext <|
      Finset.image_injective (point_injective hρ) (congrArg Subtype.val h)
  · rintro ⟨a, ha, hk⟩
    obtain ⟨t, ht, rfl⟩ := mem_liftedFaces_iff.1 ha
    exact ⟨⟨t, ht, (Finset.card_image_of_injective _ (point_injective hρ)).symm.trans hk⟩, rfl⟩

omit [LinearOrder (LiftedVertex p K ρ)] in
/-- The vertices of a lifted simplex lie above different points. -/
theorem injOn_below {t : Finset (LiftedVertex p K ρ)} (ht : t ∈ liftedComplex K (below p K ρ)) :
    Set.InjOn (fun e : LiftedVertex p K ρ => (below p K ρ e : E)) t := by
  obtain ⟨s, hs, σ, hσ, ht⟩ := ht
  intro e he e' he' h
  obtain ⟨x, -, hx⟩ := (ht e).1 he
  obtain ⟨y, -, hy⟩ := (ht e').1 he'
  have hxy : x = y := Subtype.ext <| (hσ x).symm.trans <| Eq.trans (by rw [hx, hy]; exact h) (hσ y)
  exact Subtype.ext (hx.symm.trans (hxy ▸ hy))

/-- **Signed faces.**  Let `coord` be inverse to `ρ` on `|K|`, and let the vertices of the lifted
triangulation be ordered as the points below them, which is possible by `exists_linearOrder`.  Then
the signed faces of a lifted cell are the boundary of the corresponding simplex in the simplicial
chain complex of the lifted triangulation with rational coefficients. -/
theorem mapDomain_d_single (hc : Set.LeftInvOn coord ρ K.space)
    (ho : ∀ e e' : LiftedVertex p K ρ, e ≤ e' → (pointOrder E).le (below p K ρ e) (below p K ρ e'))
    (x : (liftedComplex K (below p K ρ)).Simplex (k + 1)) :
    Finsupp.mapDomain (cellEquiv hc.injOn k)
      ((((liftedComplex K (below p K ρ)).simplicialChainComplex ℚ).d (k + 1) k).hom
        (Finsupp.single x 1)) = cellFace p K ρ coord k (cellEquiv hc.injOn (k + 1) x) := by
  let _ := pointOrder E
  let b : Fin (k + 2) → T := fun m => (x.vertex m).1.1.2
  have hb : StrictMono fun m => (coord ∘ p) (b m) := fun m n hmn => by
    have h : ∀ e : LiftedVertex p K ρ, (coord ∘ p) e.1.1.2 = (below p K ρ e : E) := fun e =>
      (congrArg coord e.1.2.symm).trans (hc e.1.1.1.2)
    have hlt : x.vertex m < x.vertex n := x.vertex.strictMono hmn
    simp only [b, h]
    exact (ho _ _ hlt.le).lt_of_ne fun he =>
      hlt.ne (injOn_below x.mem (x.vertex_mem m) (x.vertex_mem n) he)
  have hx : ∀ e, e ∈ x.vertices ↔ ∃ m, x.vertex m = e := fun e => by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin x.vertices x.card_eq]
    rfl
  have himg : (cellEquiv hc.injOn (k + 1) x).1 = Finset.univ.image b := by
    ext v
    refine Finset.mem_image.trans ?_
    simp [hx, b]
  have hmem : ∀ m, b m ∈ (cellEquiv hc.injOn (k + 1) x).1 := fun m =>
    himg ▸ Finset.mem_image_of_mem b (Finset.mem_univ m)
  have hsign : ∀ m, vertexSign (coord ∘ p) (cellEquiv hc.injOn (k + 1) x).1 (b m) =
      (-1) ^ (m : ℕ) := fun m => by
    rw [himg]
    exact TorusTheorem.vertexSign_of_strictMono hb m
  have hface : ∀ m, cellEquiv hc.injOn k (x.deleteVertex m) =
      cellErase (cellEquiv hc.injOn (k + 1) x) (hmem m) := fun m =>
    Subtype.ext (@Finset.image_erase _ _ _ LinearOrder.toDecidableEq _
      (point_injective hc.injOn) _ _)
  have hd : AbstractSimplicialComplex.simplicialBoundaryMap (liftedComplex K (below p K ρ)) ℚ k
      (Finsupp.single x 1) = ∑ m : Fin (k + 2), ((-1) ^ (m : ℕ) : ℤ) •
        Finsupp.single (x.deleteVertex m) (1 : ℚ) :=
    (Finsupp.linearCombination_single ℚ 1 x).trans (one_smul ℚ _)
  refine (congrArg (Finsupp.mapDomain _) ((LinearMap.congr_fun
    (AbstractSimplicialComplex.d_hom_succ ℚ _ k) _).trans hd)).trans ?_
  rw [Finsupp.mapDomain_finsetSum, cellFace]
  refine Finset.sum_bij (fun m _ => ⟨b m, hmem m⟩) (fun m _ => Finset.mem_attach _ _)
    (fun m _ n _ h => ?_) (fun v _ => ?_) fun m _ => ?_
  · exact hb.injective (congrArg (fun v => (coord ∘ p) v.1) h)
  · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (Eq.subset himg v.2)
    exact ⟨m, Finset.mem_univ m, Subtype.ext hm⟩
  · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hface, hsign]
    simp

end Order

end Published2.Links.LiftedCells
