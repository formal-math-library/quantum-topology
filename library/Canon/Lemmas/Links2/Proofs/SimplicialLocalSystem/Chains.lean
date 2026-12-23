/-
Local systems on simplicial complexes with numbered vertices and the official ones.
-/
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Other.Proofs.Manifold.Torsion.LocalSystem
import Canon.Published2.SimplicialLocalSystem

/-!
# Simplicial local systems in two versions

A local system of free modules of rank `r` on a simplicial complex is officially a `1`-cocycle with
values in the invertible matrices.  In the proofs the vertices of the complex are `0, …, n - 1`, and
only the edges read upwards have a matrix, the transport from the smaller vertex to the larger one.
The two notions agree, for all complexes, and so do the chains with these coefficients.

## Main results

* `cocycleEquiv`: a local system as a cocycle, the only one with these transports by
  `eq_cocycleEquiv_iff`.
* `boundary_eq`: the boundary of the proofs is the matrix of the official one.
* `differential_eq`: the based chain complex of the proofs consists of the matrices of the official
  chain complex in its official basis.
-/

open scoped Matrix

noncomputable section

namespace Published2.Links.SimplicialLocalSystem

variable {n r : ℕ} {K : AbstractSimplicialComplex (Fin n)} {F : Type*} [CommRing F]

/-- The transports along the edges in both directions: from `b` to `a`. -/
def value (L : Canon.SimplicialLocalSystem K F r) (a b : Fin n) : GL (Fin r) F :=
  if b < a then L.transport b a else if a < b then (L.transport a b)⁻¹ else 1

/-- Along an edge read upwards the value is the transport. -/
theorem value_of_lt (L : Canon.SimplicialLocalSystem K F r) {a b : Fin n} (h : a < b) :
    value L b a = L.transport a b :=
  if_pos h

/-- There is no transport from a vertex to itself. -/
theorem value_self (L : Canon.SimplicialLocalSystem K F r) (a : Fin n) : value L a a = 1 := by
  simp [value]

/-- The transport in the other direction. -/
theorem value_swap (L : Canon.SimplicialLocalSystem K F r) (a b : Fin n) :
    value L b a = (value L a b)⁻¹ := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [value, h, h.not_gt]
  · simp [value]
  · simp [value, h, h.not_gt]

/-- On a triangle the transports are quotients of those from its smallest vertex. -/
theorem value_eq (L : Canon.SimplicialLocalSystem K F r) {s : Finset (Fin n)} (hs : s ∈ K.faces)
    {m a b : Fin n} (hm : m ∈ s) (hmin : ∀ v ∈ s, m ≤ v) (ha : a ∈ s) (hb : b ∈ s) :
    value L a b = value L a m * (value L b m)⁻¹ := by
  have key : ∀ {a b : Fin n}, a ∈ s → b ∈ s → b < a →
      value L a b = value L a m * (value L b m)⁻¹ := by
    intro a b ha hb h
    rcases (hmin b hb).eq_or_lt with rfl | hmb
    · rw [value_self, inv_one, mul_one]
    · rw [eq_mul_inv_iff_mul_eq, value_of_lt L h, value_of_lt L hmb, value_of_lt L (hmb.trans h)]
      refine L.transport_mul m b a hmb h (K.isRelLowerSet_faces.mem_of_le hs ?_ (by simp))
      simp [Finset.insert_subset_iff, hm, ha, hb]
  rcases lt_trichotomy b a with h | rfl | h
  · exact key ha hb h
  · rw [value_self, mul_inv_cancel]
  · rw [value_swap, key hb ha h, mul_inv_rev, inv_inv]

/-- **The local systems of the proofs are the official cocycles** with values in the invertible
matrices: the value at `b, a` carries the fibre over `a` to the fibre over `b`. -/
def cocycleEquiv : Canon.SimplicialLocalSystem K F r ≃ SimplicialCocycle K (GL (Fin r) F) where
  toFun L :=
    { toFun := value L
      map_self := value_self L
      map_swap := value_swap L
      map_of_notMem := fun a b h => by
        have h1 := L.transport_eq_one a b fun h' => h h'.2
        have h2 := L.transport_eq_one b a fun h' => h (Finset.pair_comm b a ▸ h'.2)
        simp [value, h1, h2]
      isFlat := fun a b c h => by
        have hne : ({a, b, c} : Finset (Fin n)).Nonempty := by simp
        have hv {x y : Fin n} := value_eq L h (Finset.min'_mem _ hne)
          (fun v hv => Finset.min'_le _ v hv) (a := x) (b := y)
        show value L a b * value L b c * value L c a = 1
        rw [hv (x := a) (y := b) (by simp) (by simp), hv (x := b) (y := c) (by simp) (by simp),
          hv (x := c) (y := a) (by simp) (by simp)]
        group }
  invFun c := .ofTransport (fun a b => c b a) fun x y z _ _ h => by
    have h1 := c.isFlat z y x (by
      rwa [Finset.pair_comm, Finset.insert_comm, Finset.pair_comm z])
    exact (mul_eq_one_iff_eq_inv.1 h1).trans (c.map_swap _ _).symm
  left_inv L := Canon.SimplicialLocalSystem.ext_edges fun a b hab h =>
    (Canon.SimplicialLocalSystem.ofTransport_apply hab h).trans (value_of_lt L hab)
  right_inv c := by
    have key {a b : Fin n} (hab : a < b) (t) :
        (Canon.SimplicialLocalSystem.ofTransport (K := K) (fun a b => c b a) t).transport a b =
          c b a := by
      by_cases h : ({a, b} : Finset (Fin n)) ∈ K.faces
      · exact Canon.SimplicialLocalSystem.ofTransport_apply hab h
      · exact (Canon.SimplicialLocalSystem.transport_eq_one _ a b fun h' => h h'.2).trans
          (c.map_of_notMem b a (Finset.pair_comm b a ▸ h)).symm
    refine SimplicialCocycle.ext (funext fun a => funext fun b => ?_)
    rcases lt_trichotomy a b with h | rfl | h
    · exact (value_swap _ _ _).trans ((congrArg _ ((value_of_lt _ h).trans (key h _))).trans
        (c.map_swap b a).symm)
    · exact (value_self _ _).trans (c.map_self a).symm
    · exact (value_of_lt _ h).trans (key h _)

/-- The cocycle is the only one with the given transports along the edges. -/
theorem eq_cocycleEquiv_iff (L : Canon.SimplicialLocalSystem K F r)
    (c : SimplicialCocycle K (GL (Fin r) F)) : c = cocycleEquiv L ↔
      ∀ a b, a < b → ({a, b} : Finset (Fin n)) ∈ K → c b a = L.transport a b := by
  refine ⟨fun h a b hab _ => h ▸ value_of_lt L hab, fun h => ?_⟩
  refine cocycleEquiv.symm_apply_eq.1 (Canon.SimplicialLocalSystem.ext_edges fun a b hab hK => ?_)
  exact (value_of_lt (cocycleEquiv.symm c) hab).symm.trans
    ((congrArg (fun c : SimplicialCocycle K (GL (Fin r) F) => c b a)
      (cocycleEquiv.apply_symm_apply c)).trans (h a b hab hK))

/-! ### Chains -/

/-- A simplex, given by the increasing list of its vertices or by their set. -/
def simplexEquiv (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Canon.OrderedFace K k ≃ K.Simplex k where
  toFun σ := ⟨Finset.univ.map σ.1.toEmbedding, σ.2, by simp⟩
  invFun s := ⟨s.vertex, by
    have h : Finset.univ.map s.vertex.toEmbedding = s.vertices :=
      Finset.map_orderEmbOfFin_univ _ _
    exact h ▸ s.mem⟩
  left_inv σ := Subtype.ext (RelEmbedding.ext fun i =>
    Finset.orderEmbOfFin_eq_of_strictMono _ (by simp) σ.1.strictMono i)
  right_inv s := AbstractSimplicialComplex.Simplex.ext (Finset.map_orderEmbOfFin_univ _ _)

/-- The vertices of a simplex in increasing order. -/
theorem vertex_simplexEquiv {k : ℕ} (σ : Canon.OrderedFace K k) (i : Fin (k + 1)) :
    (simplexEquiv K k σ).vertex i = σ.1 i :=
  Finset.orderEmbOfFin_eq_of_strictMono _
    (fun j => Finset.mem_map_of_mem σ.1.toEmbedding (Finset.mem_univ j)) σ.1.strictMono i

/-- The faces of a simplex. -/
theorem deleteVertex_simplexEquiv {k : ℕ} (σ : Canon.OrderedFace K (k + 1)) (i : Fin (k + 2)) :
    (simplexEquiv K (k + 1) σ).deleteVertex i = simplexEquiv K k (σ.face i) := by
  refine AbstractSimplicialComplex.Simplex.ext (Finset.ext fun v => ?_)
  show v ∈ (Finset.univ.map σ.1.toEmbedding).erase ((simplexEquiv K (k + 1) σ).vertex i) ↔
    v ∈ Finset.univ.map (σ.face i).1.toEmbedding
  rw [vertex_simplexEquiv]
  simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Canon.OrderedFace.face_apply]
  constructor
  · rintro ⟨hv, j, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq fun h : j = i => hv (congrArg σ.1 h)
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ.1.injective.ne (Fin.succAbove_ne i j), _, rfl⟩

/-- The official basis of the chains, numbered by the increasing lists of vertices with the
coordinates of the fibre. -/
def basis (c : SimplicialCocycle K (GL (Fin r) F)) (k : ℕ) :
    Module.Basis (Canon.OrderedFace K k × Fin r) F (K.Simplex k →₀ Fin r → F) :=
  (Published2.SimplicialLocalSystem.basis c k).reindex
    ((simplexEquiv K k).symm.prodCongr (Equiv.refl _))

/-- A vector of the basis is a simplex with a basis vector of the fibre. -/
theorem basis_apply (c : SimplicialCocycle K (GL (Fin r) F)) (k : ℕ)
    (p : Canon.OrderedFace K k × Fin r) :
    basis c k p = Finsupp.single (simplexEquiv K k p.1) (Pi.single p.2 (1 : F)) := by
  refine ((Published2.SimplicialLocalSystem.basis c k).reindex_apply _ _).trans ?_
  refine ((Finsupp.basis fun _ : K.Simplex k => Pi.basisFun F (Fin r)).reindex_apply
    (Equiv.sigmaEquivProd _ _) _).trans ?_
  rw [Finsupp.coe_basis]
  exact congrArg _ (Pi.basisFun_apply F (Fin r) p.2)

/-- The coordinates of a chain. -/
theorem basis_repr_apply (c : SimplicialCocycle K (GL (Fin r) F)) (k : ℕ)
    (x : K.Simplex k →₀ Fin r → F) (p : Canon.OrderedFace K k × Fin r) :
    (basis c k).repr x p = x (simplexEquiv K k p.1) p.2 :=
  rfl

/-- The transport to the first vertex of a face. -/
theorem coe_value_face (L : Canon.SimplicialLocalSystem K F r) {k : ℕ}
    (σ : Canon.OrderedFace K (k + 1)) (m : Fin (k + 2)) :
    (value L ((σ.face m).1 0) (σ.1 0) : Matrix (Fin r) (Fin r) F) = L.faceTransport σ m := by
  rw [Canon.OrderedFace.face_apply, Canon.SimplicialLocalSystem.faceTransport]
  split_ifs with h
  · subst h
    rw [Fin.succAbove_zero, Fin.succ_zero_eq_one, value_of_lt L (σ.1.strictMono Fin.zero_lt_one)]
  · rw [Fin.succAbove_ne_zero_zero h, value_self, Units.val_one]

/-- **The boundary of the proofs is the matrix of the official boundary.** -/
theorem boundary_eq (L : Canon.SimplicialLocalSystem K F r) (k : ℕ) :
    L.boundary k = LinearMap.toMatrix (basis (cocycleEquiv L) (k + 1)) (basis (cocycleEquiv L) k)
      (Published2.SimplicialLocalSystem.boundary (cocycleEquiv L) k) := by
  classical
  refine Matrix.ext fun p q => Eq.trans ?_ (LinearMap.toMatrix_apply _ _ _ p q).symm
  have h : Published2.SimplicialLocalSystem.boundary (cocycleEquiv L) k
      (basis (cocycleEquiv L) (k + 1) q) = ∑ m : Fin (k + 2), (-1 : ℤ) ^ (m : ℕ) •
        Finsupp.single (simplexEquiv K k (q.1.face m))
          (L.faceTransport q.1 m *ᵥ Pi.single q.2 (1 : F)) := by
    rw [basis_apply, Published2.SimplicialLocalSystem.boundary_single]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [deleteVertex_simplexEquiv, vertex_simplexEquiv, vertex_simplexEquiv]
    exact congrArg (fun A : Matrix (Fin r) (Fin r) F => (-1 : ℤ) ^ (m : ℕ) •
      Finsupp.single (simplexEquiv K k (q.1.face m)) (A *ᵥ Pi.single q.2 1))
        (coe_value_face L q.1 m)
  rw [h, basis_repr_apply, Finsupp.finsetSum_apply, Finset.sum_apply]
  simp only [Canon.SimplicialLocalSystem.boundary, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs
  · rw [Matrix.mulVec_single_one, Pi.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  · rw [smul_zero, Pi.zero_apply]

/-- The same basis, numbered as in the based complex of the proofs. -/
def numberedBasis (L : Canon.SimplicialLocalSystem K F r) (k : ℕ) :
    Module.Basis (Fin (L.chainComplex.rank k)) F
      ((Published2.SimplicialLocalSystem.chainComplex (cocycleEquiv L)).X k) :=
  (basis (cocycleEquiv L) k).reindex (Canon.SimplicialLocalSystem.index k)

/-- **The based chain complex of the proofs is the official one**: its differentials are the
matrices of the differentials of the official chain complex in the official basis. -/
theorem differential_eq (L : Canon.SimplicialLocalSystem K F r) (k : ℕ) :
    L.chainComplex.differential k = Torsion.basisMatrix
      (Published2.SimplicialLocalSystem.chainComplex (cocycleEquiv L)) (numberedBasis L) k := by
  have hd : (Published2.SimplicialLocalSystem.chainComplex (cocycleEquiv L)).d (k + 1) k =
      ModuleCat.ofHom (Published2.SimplicialLocalSystem.boundary (cocycleEquiv L) k) :=
    ChainComplex.of_d (fun k => ModuleCat.of F (K.Simplex k →₀ Fin r → F))
      (fun k => ModuleCat.ofHom (Published2.SimplicialLocalSystem.boundary (cocycleEquiv L) k)) k
  refine Matrix.ext fun i j => Eq.trans ?_ (LinearMap.toMatrix_apply _ _ _ i j).symm
  have h := (congrFun (congrFun (boundary_eq L k) ((Canon.SimplicialLocalSystem.index k).symm i))
    ((Canon.SimplicialLocalSystem.index (k + 1)).symm j)).trans (LinearMap.toMatrix_apply _ _ _ _ _)
  rw [hd]
  refine Eq.trans (show _ = L.boundary k ((Canon.SimplicialLocalSystem.index k).symm i)
    ((Canon.SimplicialLocalSystem.index (k + 1)).symm j) from rfl) (h.trans ?_)
  have hj : numberedBasis L (k + 1) j = basis (cocycleEquiv L) (k + 1)
      ((Canon.SimplicialLocalSystem.index (k + 1)).symm j) :=
    (basis (cocycleEquiv L) (k + 1)).reindex_apply (Canon.SimplicialLocalSystem.index (k + 1)) j
  rw [hj]
  exact ((basis (cocycleEquiv L) k).repr_reindex_apply _ (Canon.SimplicialLocalSystem.index k)
    i).symm

end Published2.Links.SimplicialLocalSystem
