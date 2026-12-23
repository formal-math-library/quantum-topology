/-
The cup product form of an ordered complex, in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.SimplicialCup.RankedSum
import Canon.Other.Proofs.Manifold.Triangulation.Signature

/-!
# The cup product form of an ordered complex

In the proofs an ordered complex with a sign on each simplex of dimension four has a pairing of real
cochains of degree two, `Canon.OrderedSimplicialComplex.cupPairing`, and a quadratic form on the
cocycles, `Canon.OrderedSimplicialComplex.cupForm`.  When the simplices are ordered by a total order
of all vertices, these are the official pairing and the official form on the signed sum of the
simplices, with the cochains translated by `Published2.Links.SimplicialCup.cochainEquiv`.  This
holds for every oriented combinatorial 4-manifold, where the proofs use them.

## Main results

* `Published2.Links.SimplicialCup.cupPairing_eq`: the pairings agree.
* `Published2.Links.SimplicialCup.cupFormIsometry`: the quadratic forms agree.
-/

noncomputable section

open Published2.SimplicialCohomology AbstractSimplicialComplex Canon.CupOrder

namespace Published2.Links.SimplicialCup

open Published2.SimplicialCup

variable {V : Type*} [DecidableEq V] [LinearOrder V] {K : Canon.OrderedSimplicialComplex V} {n : ℕ}

/-- A simplex of the proofs is determined by its vertices. -/
def simplexEquiv (K : Canon.OrderedSimplicialComplex V) (n : ℕ) :
    K.Simplex n ≃ K.toAbstractSimplicialComplex.Simplex n :=
  Equiv.ofBijective (fun t => ⟨t.vertices, t.2.2, t.card_vertices⟩)
    ⟨fun _ _ h => Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (congrArg Simplex.vertices h), fun s =>
      (Canon.OrderedSimplicialComplex.exists_simplex (K := K) s.mem s.card_eq).imp fun _ h =>
        Simplex.ext h⟩

/-- In an order induced by a total order of the vertices the two lists of the vertices agree. -/
theorem vertex_simplexEquiv (hK : ∀ v w, K.rel v w → v < w) (t : K.Simplex n) :
    ⇑(simplexEquiv K n t).vertex = t.1 :=
  (Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem t.1 (Finset.mem_univ i))
    fun i j hij => hK _ _ (t.2.1 i j hij)).symm

/-- The value on a simplex of the official cochain. -/
theorem valueEquiv_simplexEquiv (hK : ∀ v w, K.rel v w → v < w) (a : K.Simplex n → ℝ)
    (t : K.Simplex n) : valueEquiv _ n (cochainEquiv K n a) (simplexEquiv K n t) = a t :=
  valueEquiv_cochainEquiv_of_lt K hK a t

/-- **Coboundaries.**  The translation of cochains respects the coboundary. -/
theorem coboundary_cochainEquiv (hK : ∀ v w, K.rel v w → v < w) (a : K.Simplex n → ℝ) :
    coboundary K.toAbstractSimplicialComplex ℝ ℝ n (cochainEquiv K n a) =
      cochainEquiv K (n + 1) (K.simplicialCoboundary ℝ n a) := by
  have hd : (K.toAbstractSimplicialComplex.simplicialChainComplex ℝ).d (n + 1) n =
      ModuleCat.ofHom (simplicialBoundaryMap K.toAbstractSimplicialComplex ℝ n) :=
    ChainComplex.of_d (fun q => ModuleCat.of ℝ (K.toAbstractSimplicialComplex.Simplex q →₀ ℝ))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K.toAbstractSimplicialComplex ℝ q)) n
  refine (valueEquiv K.toAbstractSimplicialComplex (n + 1)).injective (funext fun s => ?_)
  obtain ⟨t, rfl⟩ := (simplexEquiv K (n + 1)).surjective s
  rw [valueEquiv_simplexEquiv hK]
  have hface (i : Fin (n + 2)) :
      (simplexEquiv K (n + 1) t).deleteVertex i = simplexEquiv K n (t.face i) := by
    refine Simplex.ext (Eq.trans ?_ (t.vertices_face i).symm)
    have hv : (simplexEquiv K (n + 1) t).vertex i = t.1 i := congrFun (vertex_simplexEquiv hK t) i
    rw [← hv]
    exact Finset.ext fun v => by simp only [Simplex.deleteVertex, Finset.mem_erase]; rfl
  have hval (φ : (K.toAbstractSimplicialComplex.simplicialChainComplex ℝ).X n →ₗ[ℝ] ℝ)
      (S : K.toAbstractSimplicialComplex.Simplex (n + 1)) :
      valueEquiv _ (n + 1) (coboundary K.toAbstractSimplicialComplex ℝ ℝ n φ) S =
        ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * valueEquiv _ n φ (S.deleteVertex i) := by
    change φ (((K.toAbstractSimplicialComplex.simplicialChainComplex ℝ).d (n + 1) n).hom
      (Finsupp.single S 1)) = _
    rw [hd]
    change φ (simplicialBoundaryMap K.toAbstractSimplicialComplex ℝ n (Finsupp.single S 1)) = _
    rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul]
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_zsmul φ _ _).trans ?_
    rw [zsmul_eq_mul]
    push_cast
    rfl
  rw [hval]
  exact Finset.sum_congr rfl fun i _ => by rw [hface, valueEquiv_simplexEquiv hK]

/-- **Cocycles.**  The cocycles of the proofs are translated to the official ones. -/
def cocyclesEquiv (hK : ∀ v w, K.rel v w → v < w) (n : ℕ) :
    LinearMap.ker (K.simplicialCoboundary ℝ n) ≃ₗ[ℝ] cocycles K.toAbstractSimplicialComplex ℝ ℝ n :=
  (cochainEquiv K n).ofSubmodules _ _ <| by
    ext φ
    obtain ⟨a, rfl⟩ := (cochainEquiv K n).surjective φ
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, cocycles,
      LinearMap.mem_ker, coboundary_cochainEquiv hK, LinearEquiv.map_eq_zero_iff]

section Pairing

variable [Fintype V] (sign : K.Simplex 4 → ℤˣ)

/-- The signed sum of the simplices of dimension four. -/
def signedSum : (K.toAbstractSimplicialComplex.simplicialChainComplex ℝ).X (2 + 2) :=
  (∑ t : K.Simplex 4, Finsupp.single (simplexEquiv K 4 t) ((sign t : ℤ) : ℝ) :
    K.toAbstractSimplicialComplex.Simplex 4 →₀ ℝ)

/-- **The cup product pairing.**  If the simplices are ordered by a total order of the vertices, the
pairing of the proofs for given signs is the official pairing on the signed sum of the simplices. -/
theorem cupPairing_eq (hK : ∀ v w, K.rel v w → v < w) (a b : K.Simplex 2 → ℝ) :
    K.cupPairing sign a b =
      cupPairing 2 2 (signedSum sign) (cochainEquiv K 2 a) (cochainEquiv K 2 b) := by
  have key := cupPairing_eq_sum (K := K.toAbstractSimplicialComplex)
    (∑ t : K.Simplex 4, Finsupp.single (simplexEquiv K 4 t) ((sign t : ℤ) : ℝ))
    (valueEquiv_cochainEquiv K a) (valueEquiv_cochainEquiv K b)
  refine Eq.trans ?_ key.symm
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.sum_single_index (zero_mul _), vertex_simplexEquiv hK]
  exact congrArg _ (congrArg₂ (· * ·) (altExt_simplex K a (t.triangle 0 1 2 _)).symm
    (altExt_simplex K b (t.triangle 2 3 4 _)).symm)

/-- **The cup product form.**  If the simplices are ordered by a total order of the vertices, the
quadratic form of the proofs for given signs is isometric to the official form on the signed sum of
the simplices, by the translation of cocycles. -/
def cupFormIsometry (hK : ∀ v w, K.rel v w → v < w) :
    (K.cupForm sign).IsometryEquiv (cupForm 2 (signedSum sign)) where
  toLinearEquiv := cocyclesEquiv hK 2
  map_app' a := (cupPairing_eq sign hK a.1 a.1).symm

omit [LinearOrder V] in
/-- The simplices of an oriented combinatorial 4-manifold are ordered by a total order. -/
theorem lt_of_rel (M : Canon.OrientedCombinatorialFourManifold V) :
    let := M.order
    ∀ v w, M.rel v w → v < w :=
  fun v w h => ((M.rel_iff v w).1 h).1

end Pairing

end Published2.Links.SimplicialCup
