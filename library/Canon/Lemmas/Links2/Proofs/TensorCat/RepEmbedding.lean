/-
The functor `V ↦ V ⊗ 𝟙` of the proofs and the official embedding of the representations.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep

/-!
# The embedding of the representations into an equivariantization

For an action `T` of a group by linear functors on a linear monoidal category with finite
biproducts, the proofs construct one functor `TensorCat.Gauging.repFunctor T` from the finite
dimensional representations to the equivariantization, with `V ↦ V ⊗ 𝟙`.  Officially such a
functor is characterised, by `TensorCat.Equivariant.IsRepEmbedding`.  The two agree: the official
embeddings are the monoidal functors isomorphic to `repFunctor T`.

## Main statements

* `isRepEmbedding_iff`: the functors agree up to monoidal isomorphism.
* `isRepEmbeddingVia_iff_eq_repCoreMonoidal`: the monoidal structure.
* `existsUnique_iso_repObj`, `map_comp_repU`: the objects with their equivariant structure.
* `ε_comp_eq_repε`: the unit isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open _root_.TensorCat _root_.TensorCat.Gauging _root_.TensorCat.Equivariant

universe w v u

namespace Published2.Links.TensorCat

section Transport

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {T : GroupAction G C}

/-- A monoidal functor that is monoidally isomorphic to an official embedding is one. -/
theorem isRepEmbeddingVia_of_iso {F F' : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal] [F'.Monoidal]
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
    (h : IsRepEmbeddingVia F e) (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom] :
    IsRepEmbeddingVia F' fun V => (Linear.rightComp k (𝟙_ C) (φ.hom.app V).1).comp (e V) := by
  obtain ⟨hnat, hbij, heq, hε, hμ⟩ := h
  have hinv : ∀ V, (φ.hom.app V).1 ≫ (φ.inv.app V).1 = 𝟙 _ := fun V =>
    congrArg Subtype.val (φ.hom_inv_id_app V)
  have hinv' : ∀ V, (φ.inv.app V).1 ≫ (φ.hom.app V).1 = 𝟙 _ := fun V =>
    congrArg Subtype.val (φ.inv_hom_id_app V)
  refine ⟨fun V V' f x => ?_, fun V X => ⟨fun f f' hf => ?_, fun L => ?_⟩, fun V g x => ?_, ?_,
    fun V V' x x' => ?_⟩
  · change e V' (f.hom.hom x) ≫ (φ.hom.app V').1 = (e V x ≫ (φ.hom.app V).1) ≫ (F'.map f).1
    rw [hnat, Category.assoc, Category.assoc]
    exact congrArg (e V x ≫ ·) (congrArg Subtype.val (φ.hom.naturality f))
  · have h1 : (φ.hom.app V).1 ≫ f = (φ.hom.app V).1 ≫ f' := by
      refine (hbij V X).1 (LinearMap.ext fun x => ?_)
      have := LinearMap.congr_fun hf x
      change (e V x ≫ (φ.hom.app V).1) ≫ f = (e V x ≫ (φ.hom.app V).1) ≫ f' at this
      rwa [Category.assoc, Category.assoc] at this
    rw [← Category.id_comp f, ← hinv', Category.assoc, h1, reassoc_of% hinv']
  · obtain ⟨f, rfl⟩ := (hbij V X).2 L
    refine ⟨(φ.inv.app V).1 ≫ f, LinearMap.ext fun x => ?_⟩
    change (e V x ≫ (φ.hom.app V).1) ≫ (φ.inv.app V).1 ≫ f = e V x ≫ f
    rw [Category.assoc, reassoc_of% hinv]
  · change ε (T.F g) ≫ (T.F g).map (e V x ≫ (φ.hom.app V).1) ≫ ((F'.obj V).u g).hom =
      e V (V.obj.ρ g x) ≫ (φ.hom.app V).1
    rw [← heq, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      (φ.hom.app V).2 g]
  · change e (𝟙_ (Rep.FinDim k G)) (1 : k) ≫ (φ.hom.app _).1 = _
    rw [hε]
    exact congrArg Subtype.val (NatTrans.IsMonoidal.unit (τ := φ.hom))
  · change e (V ⊗ V') (x ⊗ₜ x') ≫ (φ.hom.app _).1 = (λ_ (𝟙_ C)).inv ≫
      ((e V x ≫ (φ.hom.app V).1) ⊗ₘ (e V' x' ≫ (φ.hom.app V').1)) ≫ (μ F' V V').1
    have h1 := congrArg Subtype.val (NatTrans.IsMonoidal.tensor (τ := φ.hom) V V')
    rw [comp_val, comp_val, tensorHom_val] at h1
    rw [hμ, Category.assoc, Category.assoc, h1, ← tensorHom_comp_tensorHom, Category.assoc]

end Transport

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (T : GroupAction G C) [∀ g, (T.F g).Additive] [∀ g, Functor.Linear k (T.F g)]

/-- The functor of the proofs, with its vectors, is an official embedding. -/
theorem isRepEmbeddingVia_repFunctor :
    IsRepEmbeddingVia (repFunctor (k := k) T) fun V => repVec C V := by
  refine ⟨fun V V' f x => (repVec_comp_repMap f x).symm, fun V X => ⟨fun f f' h =>
    (isUnitMultiple_repVec V).hom_ext fun x => LinearMap.congr_fun h x, fun L =>
    ⟨(isUnitMultiple_repVec V).desc L, LinearMap.ext fun x => (isUnitMultiple_repVec V).fac L x⟩⟩,
    fun V g x => ?_, ?_, fun V V' x x' => (repVec_tensor_comp_repμIso V V' x x').symm⟩
  · change ε (T.F g) ≫ (T.F g).map (repVec C V x) ≫ (repU T V g).hom = repVec C V (V.obj.ρ g x)
    rw [map_repVec_comp_repU, Functor.Monoidal.ε_η_assoc]
  · change repVec C (𝟙_ (Rep.FinDim k G)) (1 : k) = (repεIso (C := C) (k := k) (G := G)).hom
    rw [← smul_comp_repεIso (C := C) (1 : k), one_smul, Category.id_comp]

/-- A monoidal functor from the finite dimensional representations to the equivariantization is
an official embedding exactly when it is monoidally isomorphic to the functor
`TensorCat.Gauging.repFunctor` of the proofs, for every linear action on a linear monoidal category
with finite biproducts. -/
theorem isRepEmbedding_iff (F : Rep.FinDim k G ⥤ Equivariant T) [F.Monoidal] :
    IsRepEmbedding F ↔ ∃ φ : F ≅ repFunctor T, NatTrans.IsMonoidal φ.hom := by
  constructor
  · exact fun h => h.exists_iso ⟨_, isRepEmbeddingVia_repFunctor T⟩
  · rintro ⟨φ, hφ⟩
    have : NatTrans.IsMonoidal φ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal φ.inv)
    exact ⟨_, isRepEmbeddingVia_of_iso (isRepEmbeddingVia_repFunctor T) φ.symm⟩

/-- There is exactly one monoidal structure on the functor of the proofs for which it is, with its
vectors, the official embedding: the structure `TensorCat.Gauging.repCoreMonoidal`. -/
theorem isRepEmbeddingVia_iff_eq_repCoreMonoidal (m : (repFunctor (k := k) T).CoreMonoidal) :
    (letI := m.toMonoidal; IsRepEmbeddingVia (repFunctor (k := k) T) fun V => repVec C V) ↔
      m = repCoreMonoidal T := by
  refine ⟨fun h => ?_, fun h => h ▸ isRepEmbeddingVia_repFunctor T⟩
  obtain ⟨-, -, -, hε, hμ⟩ := h
  obtain ⟨-, -, -, hε', hμ'⟩ := isRepEmbeddingVia_repFunctor (k := k) T
  have h1 : m.εIso = (repCoreMonoidal T).εIso :=
    Iso.ext (Equivariant.hom_ext (hε.symm.trans hε'))
  have h2 : m.μIso = (repCoreMonoidal T).μIso := by
    funext V W
    exact Iso.ext (Equivariant.hom_ext (repCarrier_tensor_hom_ext fun x y =>
      (hμ V W x y).symm.trans (hμ' V W x y)))
  cases m
  cases h1
  cases h2
  rfl

section Compare

variable {T} {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}

/-- The equivariant object `TensorCat.Gauging.repObj T V` of the proofs is the value at `V` of every
official embedding: exactly one isomorphism of equivariant objects matches the vectors. -/
theorem existsUnique_iso_repObj (h : IsRepEmbeddingVia F e) (V : Rep.FinDim k G) :
    ∃! i : F.obj V ≅ repObj T V, ∀ x, e V x ≫ i.hom.1 = repVec C V x := by
  obtain ⟨φ, -, hφ⟩ := h.exists_iso (isRepEmbeddingVia_repFunctor T)
  exact ⟨φ.app V, hφ V, fun i hi => Iso.ext (Equivariant.hom_ext ((h.2.1 V _).1
    (LinearMap.ext fun x => (hi x).trans (hφ V x).symm)))⟩

/-- The structure isomorphisms `TensorCat.Gauging.repU T V g` of the proofs are those of the value
at `V` of every official embedding, read on the underlying objects along the map `f` that matches
the vectors. -/
theorem map_comp_repU (h : IsRepEmbeddingVia F e) {V : Rep.FinDim k G}
    {f : (F.obj V).obj ⟶ repObjCarrier V} (hf : ∀ x, e V x ≫ f = repVec C V x) (g : G) :
    (T.F g).map f ≫ (repU T V g).hom = ((F.obj V).u g).hom ≫ f := by
  obtain ⟨i, hi, -⟩ := existsUnique_iso_repObj h V
  obtain rfl : i.hom.1 = f :=
    (h.2.1 V _).1 (LinearMap.ext fun x => (hi x).trans (hf x).symm)
  exact i.hom.2 g

/-- The unit isomorphism `TensorCat.Gauging.repε T` of the proofs is that of every official
embedding, along the map `f` that matches the vectors. -/
theorem ε_comp_eq_repε (h : IsRepEmbeddingVia F e)
    {f : (F.obj (𝟙_ _)).obj ⟶ repObjCarrier (𝟙_ (Rep.FinDim k G))}
    (hf : ∀ x, e (𝟙_ _) x ≫ f = repVec C (𝟙_ _) x) :
    (ε F).1 ≫ f = (repε (k := k) T).hom.1 := by
  rw [← h.2.2.2.1]
  exact (hf _).trans (isRepEmbeddingVia_repFunctor (k := k) T).2.2.2.1

end Compare

end Published2.Links.TensorCat
