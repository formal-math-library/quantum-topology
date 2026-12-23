/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TetrahedralRotations
import Canon.Lemmas.HQFT.DualSkeleton.Basic
import Canon.Lemmas.StateSum.LinkGraph

/-!
# The vertices and the rims of a dual skeleton

The vectors of the rims of a dual skeleton, bent into morphisms, are dual families for the trace
pairing, and the number of the graph round a vertex of the skeleton is the weight of its tetrahedron
in the model of Barrett and Westbury at the bent vectors.

## Main definitions

* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.edgeObj`: the object on an edge run from
  its larger vertex.
* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.split`,
  `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.merge`: the bent vectors of a triangle.

## Main results

* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.isDualPair`: the bent vectors of a rim.
* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.linkGraphValue_eq_negWeight`,
  `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.linkGraphValue_eq_posWeight`: the number of
  the graph round a vertex.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringDiagram TensorNetwork
open PreAbstractSimplicialComplex SpineCalculus TetrahedralLabelling

universe w v₁ u₁

noncomputable section

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The vertices of an ordered triangle are distinct. -/
theorem OrdTriangle.ne (t : K.OrdTriangle) :
    t.1.2.2 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.1 ∧ t.1.1 ≠ t.1.2.2 :=
  ⟨t.2.2.1.ne', t.2.1.ne', t.lt02.ne⟩

/-- The vertices of an ordered tetrahedron, numbered by a permutation, span a face. -/
theorem OrdTetrahedron.image_toFun_comp_mem (σ : K.OrdTetrahedron) (π : Equiv.Perm (Fin 4)) :
    Finset.univ.image (σ.toFun ∘ π) ∈ K.faces := by
  rw [← Finset.image_image, Finset.image_univ_of_surjective π.surjective, σ.image_toFun]
  exact σ.verts_mem

end PreAbstractSimplicialComplex

namespace HQFT.DualSkeleton.ColouredRegions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

section Graph

variable {L : TetrahedralLabelling C}

/-- The cyclic isomorphism at a vertex with given ends. -/
theorem cyclicMap_comp_eqToHom {τ : alternatingGroup (Fin 4)} {e₁ e₂ e₃ : C × Bool}
    (h : [e₁, e₂, e₃] = L.ends τ) (h' : [e₂, e₃, e₁] = L.ends (τ * turn))
    (v : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) :
    L.cyclicMap τ (v ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h)) =
      turnEnds v ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) h') := by
  obtain ⟨h1, h2⟩ := List.cons.inj h
  obtain ⟨h2, h3⟩ := List.cons.inj h2
  obtain ⟨h3, -⟩ := List.cons.inj h3
  subst h1 h2 h3
  exact (congrArg (L.cyclicMap τ) (Category.comp_id v)).trans (Category.comp_id (turnEnds v)).symm

/-- The number of a tetrahedral graph with symmetrised vectors is invariant under the rotations of
the tetrahedron. -/
theorem graphValue_relabel [IsSpherical C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
    {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x) (ρ : alternatingGroup (Fin 4)) :
    graphValue k ((L.relabel ρ).tetrahedralGraph fun τ => x (ρ * τ)) =
      graphValue k (L.tetrahedralGraph x) :=
  congrArg (endScalar k) (congrArg (Quot.lift (fun D => (denote (graphCoupons C)).map D)
    fun _ _ h => denote_eq_of_sphereMove h) (hx.sameGraph_relabel ρ)).symm

end Graph

variable {V : Type*} {X : ColouredRegions V C} {x y z : V}

omit [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Another numbering of the vertices of a tetrahedron rotates its graph. -/
theorem relabel_linkLabelling (p : Fin 4 → V) (hp : Function.Injective p)
    (ρ : alternatingGroup (Fin 4)) :
    (X.linkLabelling p hp).relabel ρ = X.linkLabelling (p ∘ ρ.1) (hp.comp ρ.1.injective) := by
  have h : ∀ (ρ : alternatingGroup (Fin 4)) (a b : Fin 4), a ≠ b →
      TuraevViro.oppositeEdge (ρ.1 a) (ρ.1 b) =
        (ρ.1 (TuraevViro.oppositeEdge a b).1, ρ.1 (TuraevViro.oppositeEdge a b).2) := by
    decide +kernel
  unfold relabel linkLabelling
  congr 1
  funext a b hab
  simp only [h ρ a b hab, Function.comp_apply]

variable (X) in
/-- The object met on the way from the ball of `x` to that of `y`. -/
abbrev obj (x y : V) : C :=
  signedEnd id (X.cross x y)

variable (X) in
/-- The objects met on the two ways between two balls, as duals. -/
@[instance_reducible]
def pairing {x y : V} (h : x ≠ y) : ExactPairing (X.obj x y) (X.obj y x) :=
  endPairing (X.cross_swap x y h)

/-- A vector of a rim, bent into a morphism that splits an object. -/
def split (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x y z) :
    X.obj x z ⟶ X.obj x y ⊗ X.obj y z :=
  letI := X.pairing h.2.2.symm
  Pivotal.splitLast (A := X.obj x y) (B := X.obj y z) (D := X.obj z x) (X.obj x z) v

/-- A vector of the opposite rim, bent into a morphism that merges two objects. -/
def merge (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x z y) :
    X.obj x y ⊗ X.obj y z ⟶ X.obj x z :=
  letI := X.pairing h.1
  letI := X.pairing h.2.1
  mergeVertex (X.obj y x) (X.obj z y) v

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

namespace ContractionVectors

variable [LinearOrder V] {K : PreAbstractSimplicialComplex V} (B : X.ContractionVectors K k)

/-- The vectors with the indices `c` at the graph of a tetrahedron with the vertices `p`. -/
def linkVectors (p : Fin 4 → V) (hp : Function.Injective p) (c : Fin 4 → Fin B.card)
    (τ : alternatingGroup (Fin 4)) : (X.linkLabelling p hp).multiplicitySpace τ :=
  B.vec (c (τ.1 0)) _ _ _ ≫
    eqToHom (congrArg (fun l => rowObj (endRow id l)) (X.ends_linkLabelling p hp τ).symm)

/-- They are symmetrised. -/
theorem isSymmetrized_linkVectors {p : Fin 4 → V} (hp : Function.Injective p)
    (c : Fin 4 → Fin B.card) (hK : Finset.univ.image p ∈ K.faces) :
    (X.linkLabelling p hp).IsSymmetrized (B.linkVectors p hp c) := by
  intro τ
  refine Eq.trans ?_ (cyclicMap_comp_eqToHom (X.ends_linkLabelling p hp τ).symm
    (X.ends_linkLabelling p hp (τ * turn)).symm _).symm
  have h := B.vec_turn (c (τ.1 0)) (p (τ.1 3)) (p (τ.1 2)) (p (τ.1 1))
    ⟨hp.ne (τ.1.injective.ne (by decide)), hp.ne (τ.1.injective.ne (by decide)),
      hp.ne (τ.1.injective.ne (by decide))⟩
    (mem_faces_of_subset hK (by intro v; simp; aesop) ⟨_, Finset.mem_insert_self _ _⟩)
  rw [← h]
  rfl

/-- The number of the graph is the same for numberings that differ by an even permutation. -/
theorem graphValue_linkVectors_comp [IsSpherical C] {p : Fin 4 → V} (hp : Function.Injective p)
    (c : Fin 4 → Fin B.card) (hK : Finset.univ.image p ∈ K.faces)
    (ρ : alternatingGroup (Fin 4)) :
    graphValue k ((X.linkLabelling (p ∘ ρ.1) (hp.comp ρ.1.injective)).tetrahedralGraph
      (B.linkVectors (p ∘ ρ.1) (hp.comp ρ.1.injective) (c ∘ ρ.1))) =
      graphValue k ((X.linkLabelling p hp).tetrahedralGraph (B.linkVectors p hp c)) := by
  rw [← graphValue_relabel k (B.isSymmetrized_linkVectors hp c hK) ρ]
  have key : ∀ (L : TetrahedralLabelling C) (hL : (X.linkLabelling p hp).relabel ρ = L)
      (x : ∀ τ, L.multiplicitySpace τ), (∀ τ, x τ = B.linkVectors p hp c (ρ * τ) ≫
        eqToHom (by subst hL; rfl)) →
      graphValue k (L.tetrahedralGraph x) = graphValue k
        (((X.linkLabelling p hp).relabel ρ).tetrahedralGraph
          fun τ => B.linkVectors p hp c (ρ * τ)) := by
    rintro _ rfl x hx
    rw [show x = fun τ => B.linkVectors p hp c (ρ * τ) from
      funext fun τ => (hx τ).trans (Category.comp_id _)]
  refine key _ (relabel_linkLabelling p hp ρ) _ fun τ => ?_
  simp only [linkVectors, Category.assoc, eqToHom_trans]
  rfl

end ContractionVectors

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The pairing of the two orientations of a rim is the trace pairing of the bent vectors. -/
theorem rimPairing_eq (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x z y)
    (w : X.rimModule x y z) :
    X.rimPairing k ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩ v w =
      StateSum.tracePairing (StateSum.sphericalTrace k) _ _ (split h w) (merge h v) :=
  endScalar_thetaGraph k (X.cross_swap x z h.2.2.symm) (X.cross_swap z y h.2.1.symm)
    (X.cross_swap y x h.1.symm) (X.cross_swap y z h.2.1) (X.cross_swap x y h.1) v w _

/-- The two vectors can exchange their roles. -/
theorem rimPairing_eq' (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x y z)
    (w : X.rimModule x z y) :
    X.rimPairing k h v w =
      StateSum.tracePairing (StateSum.sphericalTrace k) _ _ (split h v) (merge h w) := by
  let := X.pairing h.1
  let := X.pairing h.2.1
  let := X.pairing h.2.1.symm
  let := X.pairing h.2.2
  let := X.pairing h.2.2.symm
  refine (rimPairing_eq ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩ v w).trans
    ((StateSum.sphericalTrace_apply k _).trans (Eq.trans (congrArg (endScalar k) ?_)
      (StateSum.sphericalTrace_apply k _).symm))
  exact leftTrace_split_merge_comm (X := X.obj x z) (Y := X.obj z y) (Z := X.obj x y) (X.obj z x)
    (X.obj y z) (X.obj y x) (endPairing_compatible (X.cross_swap z y h.2.1.symm)
      (X.cross_swap y z h.2.1)) v w

namespace ContractionVectors

variable [LinearOrder V] {K : PreAbstractSimplicialComplex V} (B : X.ContractionVectors K k)

/-- **The bent vectors of a rim** are dual families for the trace pairing. -/
theorem isDualPair (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (hK : {x, y, z} ∈ K.faces) :
    IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) (X.obj x z)
      (X.obj x y ⊗ X.obj y z)) (fun i => ColouredRegions.split h (B.vec i x y z))
      fun i => ColouredRegions.merge h (B.vec i x z y) := by
  let := X.pairing h.1
  let := X.pairing h.2.1
  let := X.pairing h.2.2.symm
  constructor
  · intro f
    obtain ⟨v, rfl⟩ := (bijective_splitLast (A := X.obj x y) (B := X.obj y z) (D := X.obj z x)
      (X.obj x z)).2 f
    conv_rhs => rw [← B.sum_smul h hK v]
    refine Eq.trans ?_ (map_sum (splitLastLinearMap (k := k) (A := X.obj x y) (B := X.obj y z)
      (D := X.obj z x) (X.obj x z)) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rimPairing_eq']
    exact (map_smul (splitLastLinearMap (k := k) (A := X.obj x y) (B := X.obj y z)
      (D := X.obj z x) (X.obj x z)) _ _).symm
  · intro f
    obtain ⟨v, rfl⟩ := (bijective_mergeVertex (A := X.obj x y) (B := X.obj y z) (Z := X.obj x z)
      (X.obj y x) (X.obj z y)).2 f
    conv_rhs => rw [← B.sum_smul ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩
      (by rwa [Finset.pair_comm z y]) v]
    refine Eq.trans ?_ (map_sum (mergeVertexLinearMap (k := k) (A := X.obj x y) (B := X.obj y z)
      (Z := X.obj x z) (X.obj y x) (X.obj z y)) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rimPairing_eq]
    exact (map_smul (mergeVertexLinearMap (k := k) (A := X.obj x y) (B := X.obj y z)
      (Z := X.obj x z) (X.obj y x) (X.obj z y)) _ _).symm

variable (X) in
/-- The object on an edge run from its larger vertex to the smaller one. -/
abbrev edgeObj (e : K.OrdEdge) : C :=
  X.obj e.1.2 e.1.1

/-- The bent vector of an ordered triangle that splits the object on its longest edge. -/
def split (i : Fin B.card) (t : K.OrdTriangle) :
    edgeObj X t.edge1 ⟶ edgeObj X t.edge0 ⊗ edgeObj X t.edge2 :=
  ColouredRegions.split t.ne (B.vec i t.1.2.2 t.1.2.1 t.1.1)

/-- The bent vector of an ordered triangle that merges the objects on the other two edges. -/
def merge (i : Fin B.card) (t : K.OrdTriangle) :
    edgeObj X t.edge0 ⊗ edgeObj X t.edge2 ⟶ edgeObj X t.edge1 :=
  ColouredRegions.merge t.ne (B.vec i t.1.2.2 t.1.1 t.1.2.1)

variable (m : K.OrdTriangle → Fin B.card) (σ : K.OrdTetrahedron) {π : Equiv.Perm (Fin 4)}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] in
/-- The number of the graph round a vertex, for the vectors that belong to it. -/
theorem linkGraphValue_eq (π : Equiv.Perm (Fin 4)) : B.linkGraphValue m σ π =
    graphValue k ((X.linkLabelling _ (σ.toFun_injective.comp π.injective)).tetrahedralGraph
      (B.linkVectors (σ.toFun ∘ π) (σ.toFun_injective.comp π.injective)
        fun a => m (![σ.face0, σ.face1, σ.face2, σ.face3] (π a)))) :=
  rfl

/-- The number depends on the numbering of the vertices by its sign only. -/
theorem linkGraphValue_eq_of_sign {π₀ : Equiv.Perm (Fin 4)}
    (h : Equiv.Perm.sign π = Equiv.Perm.sign π₀) :
    B.linkGraphValue m σ π = B.linkGraphValue m σ π₀ := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : alternatingGroup (Fin 4), π = π₀ * ρ.1 :=
    ⟨⟨π₀⁻¹ * π, by rw [Equiv.Perm.mem_alternatingGroup, map_mul, h, ← map_mul, inv_mul_cancel,
      map_one]⟩, by simp⟩
  exact B.graphValue_linkVectors_comp (σ.toFun_injective.comp π₀.injective)
    (fun a => m (![σ.face0, σ.face1, σ.face2, σ.face3] (π₀ a))) (σ.image_toFun_comp_mem π₀) ρ

/-- **The graph round a vertex**, for an even numbering of the vertices of its tetrahedron: its
number is the weight of the negative tetrahedron at the bent vectors. -/
theorem linkGraphValue_eq_negWeight (h : Equiv.Perm.sign π = 1) :
    B.linkGraphValue m σ π = StateSum.negWeight (StateSum.sphericalTrace k)
      (edgeObj X σ.face3.edge2) (edgeObj X σ.face3.edge1) (edgeObj X σ.face3.edge0)
      (edgeObj X σ.face0.edge0) (edgeObj X σ.face0.edge1) (edgeObj X σ.face1.edge1)
      (B.split (m σ.face0) σ.face0) (B.split (m σ.face2) σ.face2)
      (B.merge (m σ.face1) σ.face1) (B.merge (m σ.face3) σ.face3) := by
  rw [B.linkGraphValue_eq_of_sign m σ (h.trans sign_cycle3.symm), linkGraphValue_eq, graphValue,
    endScalar_tetrahedralGraph_eq_negWeight _ _ k
      (B.isSymmetrized_linkVectors _ _ (σ.image_toFun_comp_mem cycle3))]
  exact congr (congr (congr (congrArg (StateSum.negWeight (StateSum.sphericalTrace k)
      (edgeObj X σ.face3.edge2) (edgeObj X σ.face3.edge1) (edgeObj X σ.face3.edge0)
      (edgeObj X σ.face0.edge0) (edgeObj X σ.face0.edge1) (edgeObj X σ.face1.edge1))
    (congrArg (ColouredRegions.split σ.face0.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.split σ.face2.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.merge σ.face1.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.merge σ.face3.ne) (Category.comp_id _))

/-- **The graph round a vertex**, for an odd numbering of the vertices of its tetrahedron: its
number is the weight of the positive tetrahedron at the bent vectors. -/
theorem linkGraphValue_eq_posWeight (h : Equiv.Perm.sign π = -1) :
    B.linkGraphValue m σ π = StateSum.posWeight (StateSum.sphericalTrace k)
      (edgeObj X σ.face3.edge2) (edgeObj X σ.face3.edge1) (edgeObj X σ.face3.edge0)
      (edgeObj X σ.face0.edge0) (edgeObj X σ.face0.edge1) (edgeObj X σ.face1.edge1)
      (B.split (m σ.face1) σ.face1) (B.split (m σ.face3) σ.face3)
      (B.merge (m σ.face0) σ.face0) (B.merge (m σ.face2) σ.face2) := by
  rw [B.linkGraphValue_eq_of_sign m σ (h.trans sign_cycle4.symm), linkGraphValue_eq, graphValue,
    endScalar_tetrahedralGraph_eq_posWeight _ _ k
      (B.isSymmetrized_linkVectors _ _ (σ.image_toFun_comp_mem cycle4))]
  exact congr (congr (congr (congrArg (StateSum.posWeight (StateSum.sphericalTrace k)
      (edgeObj X σ.face3.edge2) (edgeObj X σ.face3.edge1) (edgeObj X σ.face3.edge0)
      (edgeObj X σ.face0.edge0) (edgeObj X σ.face0.edge1) (edgeObj X σ.face1.edge1))
    (congrArg (ColouredRegions.split σ.face1.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.split σ.face3.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.merge σ.face0.ne) (Category.comp_id _)))
    (congrArg (ColouredRegions.merge σ.face2.ne) (Category.comp_id _))

end ContractionVectors

end HQFT.DualSkeleton.ColouredRegions
