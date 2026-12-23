import Canon.Lemmas.FurtherTheory.TuraevViro.Theory
import Canon.Lemmas.FurtherTheory.TuraevViro.TriangleBases
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.StateSum.TracePairing

/-!
# The Turaev–Viro theory and the family of simple objects

The Turaev–Viro theory does not depend on the family of representatives of the simple objects with
which it is computed.

* `FurtherTheory.isTuraevViroTQFT_congr`
-/

open CategoryTheory MonoidalCategory DefectTQFT PreAbstractSimplicialComplex TensorCat TensorNetwork
open FurtherTheory.StateSumBases
open scoped TensorProduct

universe u v u₁

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

variable {n n' : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
  {S' : Fin n' → {Y : C // IsSimpleObject k Y}} {σ : Fin n ≃ Fin n'} (φ : ∀ j, (S j : C) ≅ S' (σ j))

/-- The transport of the states of a triangle along isomorphisms of its objects. -/
def stateCongr {X X' Y Y' Z Z' : {Y : C // IsSimpleObject k Y}} (φX : (X : C) ≅ X')
    (φY : (Y : C) ≅ Y') (φZ : (Z : C) ≅ Z') :
    (StateSum.categoryModel k C).H X' Y' Z' ≃ₗ[k] (StateSum.categoryModel k C).H X Y Z :=
  Linear.homCongr k φY.symm (φX.symm ⊗ᵢ φZ.symm)

include φ in
/-- The states of the triangles of two isomorphic families have one dimension. -/
theorem finrank_congr (x y z : Fin n) :
    Module.finrank k ((StateSum.categoryModel k C).H (S x) (S y) (S z)) =
      Module.finrank k ((StateSum.categoryModel k C).H (S' (σ x)) (S' (σ y)) (S' (σ z))) :=
  (stateCongr (φ x) (φ y) (φ z)).finrank_eq.symm

/-- The bases `b'` of the states of one family are transported to the bases `b` of another. -/
def Corresponds (b b' : TriangleBases k C) : Prop :=
  ∀ x y z i, b (S x) (S y) (S z) i = StateSum.isoVec (φ x) (φ y) (φ z)
    (b' (S' (σ x)) (S' (σ y)) (S' (σ z)) (Fin.cast (finrank_congr φ x y z) i))

/-- Bases can be transported. -/
theorem exists_corresponds (hS : Function.Injective S) (b' : TriangleBases k C) :
    ∃ b, Corresponds φ b b' := by
  obtain ⟨b, hb⟩ := exists_triangleBases hS fun x y z =>
    ((b' (S' (σ x)) (S' (σ y)) (S' (σ z))).map (stateCongr (φ x) (φ y) (φ z))).reindex
      (finCongr (finrank_congr φ x y z).symm)
  refine ⟨b, fun x y z i => ?_⟩
  rw [hb, Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact (Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _)

variable {φ} {b b' : TriangleBases k C}

/-- The covectors dual to corresponding bases correspond. -/
theorem Corresponds.exists_dual (h : Corresponds φ b b') (hC : IsNonDegenerate C) :
    ∃ (D : ∀ x y z, Fin (Module.finrank k ((StateSum.categoryModel k C).H (S x) (S y) (S z))) →
        ((S x : C) ⊗ S z ⟶ (S y : C)))
      (D' : ∀ x y z, Fin (Module.finrank k
        ((StateSum.categoryModel k C).H (S' (σ x)) (S' (σ y)) (S' (σ z)))) →
          ((S' (σ x) : C) ⊗ S' (σ z) ⟶ (S' (σ y) : C))),
      (∀ x y z, IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) _ _)
        (b (S x) (S y) (S z)) (D x y z) ∧
        (∀ v j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ v (D x y z j) =
          (b (S x) (S y) (S z)).repr v j) ∧
        IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) _ _)
          (b' (S' (σ x)) (S' (σ y)) (S' (σ z))) (D' x y z) ∧
        ∀ v j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ v (D' x y z j) =
          (b' (S' (σ x)) (S' (σ y)) (S' (σ z))).repr v j) ∧
      ∀ x y z i, D x y z i = StateSum.isoCovec (φ x) (φ y) (φ z)
        (D' x y z (Fin.cast (finrank_congr φ x y z) i)) := by
  choose D hD hr using fun x y z => exists_dual_basis hC b (S x) (S y) (S z)
  choose D' hD' hr' using fun x y z => exists_dual_basis hC b' (S' (σ x)) (S' (σ y)) (S' (σ z))
  refine ⟨D, D', fun x y z => ⟨hD x y z, hr x y z, hD' x y z, hr' x y z⟩, fun x y z i => ?_⟩
  have hpair : ∀ j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ (b (S x) (S y) (S z) j)
      (StateSum.isoCovec (φ x) (φ y) (φ z) (D' x y z (Fin.cast (finrank_congr φ x y z) i))) =
      if j = i then 1 else 0 := fun j => by
    rw [h x y z j]
    refine (StateSum.tr_isoVec_comp_isoCovec (tr := StateSum.sphericalTrace k)
      (fun _ _ => StateSum.sphericalTrace_comp_comm k) (φ x) (φ y) (φ z)
      (b' (S' (σ x)) (S' (σ y)) (S' (σ z)) (Fin.cast (finrank_congr φ x y z) j))
      (D' x y z (Fin.cast (finrank_congr φ x y z) i))).trans ((hr' x y z _ _).trans ?_)
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr (Fin.cast_injective _).eq_iff rfl rfl
  have h1 := (hD x y z).2 (StateSum.isoCovec (φ x) (φ y) (φ z)
    (D' x y z (Fin.cast (finrank_congr φ x y z) i)))
  simp only [hpair, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    at h1
  exact h1

/-- The matrix coefficients of the two tetrahedra are the same in corresponding bases. -/
theorem Corresponds.coefficient_eq (h : Corresponds φ b b') (hC : IsNonDegenerate C)
    {x₀₁ x₀₂ x₁₂ x₂₃ x₁₃ x₀₃ : Fin n}
    (i₀ : Fin (Module.finrank k ((StateSum.categoryModel k C).H (S x₂₃) (S x₁₃) (S x₁₂))))
    (i₁ : Fin (Module.finrank k ((StateSum.categoryModel k C).H (S x₂₃) (S x₀₃) (S x₀₂))))
    (i₂ : Fin (Module.finrank k ((StateSum.categoryModel k C).H (S x₁₃) (S x₀₃) (S x₀₁))))
    (i₃ : Fin (Module.finrank k ((StateSum.categoryModel k C).H (S x₁₂) (S x₀₂) (S x₀₁)))) :
    ((b (S x₂₃) (S x₁₃) (S x₁₂)).tensorProduct (b (S x₁₃) (S x₀₃) (S x₀₁))).repr
      ((StateSum.categoryModel k C).pos (S x₀₁) (S x₀₂) (S x₁₂) (S x₂₃) (S x₁₃) (S x₀₃)
        (b (S x₂₃) (S x₀₃) (S x₀₂) i₁ ⊗ₜ[k] b (S x₁₂) (S x₀₂) (S x₀₁) i₃)) (i₀, i₂) =
    ((b' (S' (σ x₂₃)) (S' (σ x₁₃)) (S' (σ x₁₂))).tensorProduct
        (b' (S' (σ x₁₃)) (S' (σ x₀₃)) (S' (σ x₀₁)))).repr
      ((StateSum.categoryModel k C).pos (S' (σ x₀₁)) (S' (σ x₀₂)) (S' (σ x₁₂)) (S' (σ x₂₃))
        (S' (σ x₁₃)) (S' (σ x₀₃))
        (b' (S' (σ x₂₃)) (S' (σ x₀₃)) (S' (σ x₀₂)) (Fin.cast (finrank_congr φ _ _ _) i₁) ⊗ₜ[k]
          b' (S' (σ x₁₂)) (S' (σ x₀₂)) (S' (σ x₀₁)) (Fin.cast (finrank_congr φ _ _ _) i₃)))
      (Fin.cast (finrank_congr φ _ _ _) i₀, Fin.cast (finrank_congr φ _ _ _) i₂) ∧
    ((b (S x₂₃) (S x₀₃) (S x₀₂)).tensorProduct (b (S x₁₂) (S x₀₂) (S x₀₁))).repr
      ((StateSum.categoryModel k C).neg (S x₀₁) (S x₀₂) (S x₁₂) (S x₂₃) (S x₁₃) (S x₀₃)
        (b (S x₂₃) (S x₁₃) (S x₁₂) i₀ ⊗ₜ[k] b (S x₁₃) (S x₀₃) (S x₀₁) i₂)) (i₁, i₃) =
    ((b' (S' (σ x₂₃)) (S' (σ x₀₃)) (S' (σ x₀₂))).tensorProduct
        (b' (S' (σ x₁₂)) (S' (σ x₀₂)) (S' (σ x₀₁)))).repr
      ((StateSum.categoryModel k C).neg (S' (σ x₀₁)) (S' (σ x₀₂)) (S' (σ x₁₂)) (S' (σ x₂₃))
        (S' (σ x₁₃)) (S' (σ x₀₃))
        (b' (S' (σ x₂₃)) (S' (σ x₁₃)) (S' (σ x₁₂)) (Fin.cast (finrank_congr φ _ _ _) i₀) ⊗ₜ[k]
          b' (S' (σ x₁₃)) (S' (σ x₀₃)) (S' (σ x₀₁)) (Fin.cast (finrank_congr φ _ _ _) i₂)))
      (Fin.cast (finrank_congr φ _ _ _) i₁, Fin.cast (finrank_congr φ _ _ _) i₃) := by
  obtain ⟨D, D', hD, hDi⟩ := h.exists_dual hC
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), StateSum.sphericalTrace k X (f ≫ g) =
    StateSum.sphericalTrace k Y (g ≫ f) := fun _ _ => StateSum.sphericalTrace_comp_comm k
  constructor
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₁₃ x₁₂).1 (hD x₁₃ x₀₃ x₀₁).1 (hD x₂₃ x₁₃ x₁₂).2.1 (hD x₁₃ x₀₃ x₀₁).2.1 _ _ _).trans
      (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans (Eq.trans ?_
      ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₁₃ x₁₂).2.2.1 (hD x₁₃ x₀₃ x₀₁).2.2.1 (hD x₂₃ x₁₃ x₁₂).2.2.2
      (hD x₁₃ x₀₃ x₀₁).2.2.2 _ _ _).trans (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm)
    rw [h, h, hDi, hDi]
    exact StateSum.posWeight_isoVec_isoCovec hcyc _ _ _ _ _ _ _ _ _ _
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₀₃ x₀₂).1 (hD x₁₂ x₀₂ x₀₁).1 (hD x₂₃ x₀₃ x₀₂).2.1 (hD x₁₂ x₀₂ x₀₁).2.1 _ _ _).trans
      (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans (Eq.trans ?_
      ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₀₃ x₀₂).2.2.1 (hD x₁₂ x₀₂ x₀₁).2.2.1 (hD x₂₃ x₀₃ x₀₂).2.2.2
      (hD x₁₂ x₀₂ x₀₁).2.2.2 _ _ _).trans (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm)
    rw [h, h, hDi, hDi]
    exact StateSum.negWeight_isoVec_isoCovec hcyc _ _ _ _ _ _ _ _ _ _

section Colourings

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The weight of a tetrahedron is the same in corresponding bases. -/
theorem Corresponds.tetrahedronWeight_eq (h : Corresponds φ b b') (hC : IsNonDegenerate C)
    (P : Set (Fin 4 → V)) (c : Colouring k S K fun _ => Finset.univ) (σ' : K.OrdTetrahedron) :
    (StateSum.categoryModel k C).tetrahedronWeight b P (fun e => S (c.1 e).1) c.2 σ' =
      (StateSum.categoryModel k C).tetrahedronWeight b' P (fun e => S' (σ (c.1 e).1))
        (fun t => Fin.cast (finrank_congr φ _ _ _) (c.2 t)) σ' := by
  have h := h.coefficient_eq hC (x₀₁ := (c.1 σ'.face3.edge2).1) (x₀₂ := (c.1 σ'.face3.edge1).1)
    (x₁₂ := (c.1 σ'.face3.edge0).1) (x₂₃ := (c.1 σ'.face0.edge0).1) (x₁₃ := (c.1 σ'.face0.edge1).1)
    (x₀₃ := (c.1 σ'.face1.edge1).1) (c.2 σ'.face0) (c.2 σ'.face1) (c.2 σ'.face2) (c.2 σ'.face3)
  unfold StateSum.Model.tetrahedronWeight
  by_cases hp : σ'.toFun ∈ P
  · exact (if_pos hp).trans (h.1.trans (if_pos hp).symm)
  · exact (if_neg hp).trans (h.2.trans (if_neg hp).symm)

variable (φ) in
/-- The colourings by two isomorphic families correspond. -/
def familyColouringEquiv [Fintype V] : Colouring k S K (fun _ => Finset.univ) ≃
    Colouring k S' K (fun _ => Finset.univ) :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun _ => σ.subtypeEquiv fun _ => by simp)
    fun _ => Equiv.piCongrRight fun _ => finCongr (finrank_congr φ _ _ _)

/-- The correspondence commutes with restrictions. -/
theorem restricts_familyColouringEquiv [Fintype V] {U : Type} [LinearOrder U] [Fintype U]
    {L : PreAbstractSimplicialComplex U} (ι : U → V) (c : Colouring k S K fun _ => Finset.univ)
    (d : Colouring k S L fun _ => Finset.univ) :
    Restricts ι (familyColouringEquiv φ c) (familyColouringEquiv φ d) ↔ Restricts ι c d :=
  and_congr (forall₃_congr fun _ _ _ => σ.injective.eq_iff) Iff.rfl

end Colourings

/-- Isomorphic objects have one dimension. -/
theorem sphericalTrace_id_congr {X Y : C} (e : X ≅ Y) :
    StateSum.sphericalTrace k X (𝟙 X) = StateSum.sphericalTrace k Y (𝟙 Y) := by
  have h := StateSum.tr_conj_iso (tr := StateSum.sphericalTrace k)
    (fun _ _ => StateSum.sphericalTrace_comp_comm k) e (𝟙 Y)
  rwa [Category.id_comp, e.hom_inv_id] at h

include φ in
/-- Isomorphic families have one dimension. -/
theorem colourDim_congr : colourDim k S Finset.univ = colourDim k S' Finset.univ := by
  let e : {j // j ∈ (Finset.univ : Finset (Fin n))} ≃ {j // j ∈ (Finset.univ : Finset (Fin n'))} :=
    σ.subtypeEquiv fun _ => by simp
  unfold colourDim PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun j => ?_
  rw [← StateSum.sphericalTrace_id, ← StateSum.sphericalTrace_id, sphericalTrace_id_congr (φ j)]
  rfl

/-- The state sums for two isomorphic families are the same in corresponding bases. -/
theorem Corresponds.matrix_eq (h : Corresponds φ b b') (hC : IsNonDegenerate C)
    {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂) (c₂ : τ₂.Colouring k S)
    (c₁ : τ₁.Colouring k S) :
    (basisCoordinates S b).matrix t c₂ c₁ = (basisCoordinates S' b').matrix t
      (familyColouringEquiv φ c₂) (familyColouringEquiv φ c₁) := by
  classical
  refine congrArg₂ (fun x y : k => x⁻¹ ^ _ * y) (colourDim_congr (φ := φ))
    (Fintype.sum_equiv (familyColouringEquiv φ) _ _ fun c => if_congr
      (and_congr (restricts_familyColouringEquiv _ _ _).symm
        (restricts_familyColouringEquiv _ _ _).symm)
      (congrArg₂ (· * ·) (finprod_congr fun _ => h.tetrahedronWeight_eq hC _ c _)
        (finprod_congr fun e => if_congr Iff.rfl rfl (sphericalTrace_id_congr (φ _)))) rfl)

section Complete

variable (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
  (hS' : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S' i : C)))

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
include hS in
/-- A family of representatives has every object once. -/
theorem eq_of_iso {i j : Fin n} (e : (S i : C) ≅ S j) : i = j := by
  obtain ⟨l, -, hu⟩ := hS _ (S i).2
  exact (hu i ⟨Iso.refl _⟩).trans (hu j ⟨e⟩).symm

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
include hS hS' in
/-- Two families of representatives are isomorphic after a renumbering. -/
theorem exists_equiv_iso : ∃ σ : Fin n ≃ Fin n', ∀ j, Nonempty ((S j : C) ≅ S' (σ j)) := by
  choose σ hσ using fun j => (hS' _ (S j).2).exists
  refine ⟨Equiv.ofBijective σ ⟨fun i j hij => ?_, fun i => ?_⟩, hσ⟩
  · obtain ⟨e⟩ := hσ i
    obtain ⟨e'⟩ := hσ j
    exact eq_of_iso hS (e ≪≫ eqToIso (by rw [hij]) ≪≫ e'.symm)
  · obtain ⟨j, ⟨e⟩, -⟩ := hS _ (S' i).2
    obtain ⟨e'⟩ := hσ j
    exact ⟨j, eq_of_iso hS' (e'.symm ≪≫ e.symm)⟩

include hS hS' in
/-- A theory computed with one family of representatives is computed with every other. -/
theorem isTuraevViroTQFT_of_complete {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (hT : IsTuraevViroTQFT S' T) : IsTuraevViroTQFT S T := by
  obtain ⟨σ, hσ⟩ := exists_equiv_iso hS hS'
  let b' : TriangleBases k C := fun _ _ _ => Module.finBasis k _
  obtain ⟨b, hb⟩ := exists_corresponds (fun j => (hσ j).some)
    (fun i j h => eq_of_iso hS (eqToIso (congrArg Subtype.val h))) b'
  obtain ⟨⟨hC, hd, -⟩, h⟩ := (isTuraevViroTQFT_iff_computes S' b' T).1 hT
  exact (isTuraevViroTQFT_iff_computes S b T).2 ⟨⟨hC, hd, hS⟩, h.change <|
    .ofEquiv (fun _ => familyColouringEquiv _) (hb.matrix_eq hC.1.2.1) fun _ _ _ _ hc =>
      ⟨(restricts_familyColouringEquiv _ _ _).2 hc.1,
        (restricts_familyColouringEquiv _ _ _).2 hc.2⟩⟩

include hS hS' in
/-- **The Turaev–Viro theory does not depend on the representatives of the simple objects.** -/
theorem isTuraevViroTQFT_congr {T : BordismB.TQFT 2 (ModuleCat.{u} k)} :
    IsTuraevViroTQFT S T ↔ IsTuraevViroTQFT S' T :=
  ⟨isTuraevViroTQFT_of_complete hS' hS, isTuraevViroTQFT_of_complete hS hS'⟩

end Complete

end FurtherTheory

end
