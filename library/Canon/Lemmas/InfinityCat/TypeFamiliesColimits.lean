import Canon.InfinityCat.Good
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.TypeFamiliesTensor
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Sifted colimits of finite families of types

The symmetric monoidal infinity-category of sets with disjoint union, the nerve of the
category of finite families of types over the nerve of pointed finite sets, is compatible with
colimits indexed by every small connected simplicial set, in particular by every small sifted
one: its underlying infinity-category, the nerve of the category of types, has these colimits,
and every tensor functor is the nerve of a functor `X ↦ W ⊕ X`, which preserves the colimits
indexed by a connected simplicial set.  So this symmetric monoidal infinity-category, which is
not a poset, is good.  Conversely it is compatible with the colimits of no other shape: the
disjoint union with the one-point type is a tensor functor, and it does not preserve the
colimit of the constant diagram at the empty type over a shape that is not connected.

## Main results

* `InfinityCat.TypeFam.preservesColimitsOfShape_nerveMap_of_iso_sumLeft`: the nerve of a
  functor isomorphic to `X ↦ W ⊕ X` preserves colimits indexed by a connected simplicial set.
* `InfinityCat.TypeFam.preservesColimitsOfShape_nerveMap_sumLeft_iff`: for `W` nonempty, the
  nerve of `X ↦ W ⊕ X` preserves `K`-indexed colimits exactly when `K` is connected.
* `InfinityCat.TypeFam.isCompatibleWithColimitsOfShape_proj_of_isConnected`,
  `InfinityCat.TypeFam.isCompatibleWithColimitsOfShape_proj`: compatibility with colimits
  indexed by a connected, in particular by a sifted, simplicial set with a small set of
  vertices.
* `InfinityCat.TypeFam.exists_isTensorFunctor`: tensor functors exist, for every number of
  variables and all fixed objects.
* `InfinityCat.TypeFam.isCompatibleWithColimitsOfShape_proj_iff`: compatibility with
  `K`-indexed colimits holds exactly when `K` is connected;
  `InfinityCat.TypeFam.not_isCompatibleWithColimitsOfShape_proj_const`: it fails for a constant
  simplicial set with two distinct points.
* `InfinityCat.TypeFam.isGood_proj`: finite families of types are a good symmetric monoidal
  infinity-category.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeFam

/-- The nerve of a functor from types to types that is naturally isomorphic to the disjoint
union with a fixed type preserves colimits indexed by a connected simplicial set. -/
theorem preservesColimitsOfShape_nerveMap_of_iso_sumLeft (K : SSet.{1}) [K.IsConnected]
    {W : Type} {Γ : Type ⥤ Type} (e : Γ ≅ sumLeft W) :
    PreservesColimitsOfShape K (nerveMap Γ) :=
  preservesColimitsOfShape_nerveMap_of_sum K Γ (fun X ↦ (e.app X).toEquiv)
    (fun f z ↦ ConcreteCategory.congr_hom (e.hom.naturality f) z)

/-- The nerve of the disjoint union with a fixed nonempty type preserves the colimits indexed
by a simplicial set `K` exactly when `K` is connected. -/
theorem preservesColimitsOfShape_nerveMap_sumLeft_iff (K : SSet.{1}) (W : Type) [Nonempty W] :
    PreservesColimitsOfShape K (nerveMap (sumLeft W)) ↔ K.IsConnected :=
  preservesColimitsOfShape_nerveMap_sum_iff K (sumLeft W) (fun X ↦ Equiv.refl (W ⊕ X))
    (fun _ _ ↦ rfl)

/-- The nerve of finite families of types is compatible with colimits indexed by every
connected simplicial set whose set of vertices is small: the nerve of the category of types
has these colimits and the disjoint union with a fixed type preserves them. -/
theorem isCompatibleWithColimitsOfShape_proj_of_isConnected (K : SSet.{1})
    [Small.{0} (K _⦋0⦌)] [K.IsConnected] : IsCompatibleWithColimitsOfShape K (𝟙 _) proj := by
  refine (isCompatibleWithColimitsOfShape_id_iff K proj).2
    ⟨(hasColimitsOfShape_nerve_type K).of_iso underlyingIso, fun n i V G hG ↦ ?_⟩
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := exists_iso_sumLeft_of_isTensorFunctor n i V G hG
  exact (preservesColimitsOfShape_nerveMap_of_iso_sumLeft K e).iso_comp_iso underlyingIso.symm
    underlyingIso

/-- The functor from types to `n`-tuples of types whose member of index `i` is the identity
and whose member of index `j ≠ i` is constant at `W j`. -/
def insertFunctor {n : ℕ} (i : Fin n) (W : {j : Fin n // j ≠ i} → Type) :
    Type ⥤ (Fin n → Type) :=
  Functor.pi' fun k ↦ if h : k = i then 𝟭 Type else (Functor.const Type).obj (W ⟨k, h⟩)

/-- The member of index `i` of the tuple is the identity functor. -/
theorem insertFunctor_comp_eval_self {n : ℕ} (i : Fin n) (W : {j : Fin n // j ≠ i} → Type) :
    insertFunctor i W ⋙ Pi.eval (fun _ : Fin n => Type) i = 𝟭 Type :=
  (Functor.pi'_eval _ i).trans (dif_pos rfl)

/-- The member of index `j ≠ i` of the tuple is the constant functor at `W j`. -/
theorem insertFunctor_comp_eval_of_ne {n : ℕ} (i : Fin n) (W : {j : Fin n // j ≠ i} → Type)
    (j : {j : Fin n // j ≠ i}) :
    insertFunctor i W ⋙ Pi.eval (fun _ : Fin n => Type) j.1 = (Functor.const Type).obj (W j) :=
  (Functor.pi'_eval _ j.1).trans (dif_neg j.2)

/-- Tensor functors of the nerve of finite families of types exist: for every `n`, every
index `i` and all objects `V j`, `j ≠ i`, the nerve of the functor that sends a type `X` to
the disjoint union of the `n`-tuple with `X` in the place `i` and the types of the `V j` in
the other places is an `n`-fold tensor product in the variable `i`. -/
theorem exists_isTensorFunctor (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying proj : SSet.{1}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor proj (NFin.rho n) (NFin.fold n) i V
      G := by
  let W : {j : Fin n // j ≠ i} → Type := fun j ↦ nerveEquiv (underlyingIso.inv.app _ (V j))
  let L : (underlying proj : SSet.{1}) ⟶ fibre proj (NFin.pt n) :=
    underlyingIso.inv ≫ nerveMap (insertFunctor i W) ≫ (fibreIso n).hom
  have key : ∀ j : Fin n, L ≫ (fibreIso n).inv ≫
      nerveMap (Pi.eval (fun _ : Fin n => Type) j) ≫ underlyingIso.hom =
      underlyingIso.inv ≫ nerveMap (insertFunctor i W ⋙ Pi.eval (fun _ : Fin n => Type) j) ≫
        underlyingIso.hom := by
    intro j
    rw [nerveMap_comp']
    simp [L]
  refine ⟨_, fun j ↦ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) j) ≫
    underlyingIso.hom, (fibreIso n).inv ≫ nerveMap (sigmaFunctor n) ≫ underlyingIso.hom, L,
    fun j ↦ isAssociatedFunctor_rho n j, isAssociatedFunctor_fold n, rfl, ?_, fun j ↦ ?_⟩
  · have h : L ≫ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫
        underlyingIso.hom = 𝟙 _ := by
      rw [key, insertFunctor_comp_eval_self]
      have h1 : nerveMap (𝟭 Type) = 𝟙 (nerve Type) := rfl
      rw [h1, Category.id_comp, Iso.inv_hom_id]
    rw [h]
    exact areNaturallyEquivalent_refl _
  · have h : L ≫ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) j.1) ≫
        underlyingIso.hom = const (V j) := by
      rw [key, insertFunctor_comp_eval_of_ne, nerveMap_const]
      have h1 : nerveEquiv.symm (W j) = underlyingIso.inv.app _ (V j) :=
        Equiv.symm_apply_apply nerveEquiv _
      have h2 : underlyingIso.hom.app _ (underlyingIso.inv.app _ (V j)) = V j :=
        congrFun (congrArg (fun φ : (underlying proj : SSet.{1}) ⟶ underlying proj ↦
          (φ.app (op ⦋0⦌) : _ → _)) underlyingIso.inv_hom_id) (V j)
      exact (congrArg (underlyingIso.inv ≫ ·) (const_comp _ _)).trans
        ((comp_const _ _).trans (congrArg const ((congrArg _ h1).trans h2)))
    rw [h]
    exact areNaturallyEquivalent_refl _

/-- The nerve of finite families of types is compatible with the colimits indexed by a
simplicial set `K` with a small set of vertices exactly when `K` is connected: the disjoint
union with the one-point type is a tensor functor, and it preserves `K`-indexed colimits only
for connected `K`. -/
theorem isCompatibleWithColimitsOfShape_proj_iff (K : SSet.{1}) [Small.{0} (K _⦋0⦌)] :
    IsCompatibleWithColimitsOfShape K (𝟙 _) proj ↔ K.IsConnected := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isCompatibleWithColimitsOfShape_proj_of_isConnected K⟩
  by_contra hK
  let V : {j : Fin 2 // j ≠ 0} → (underlying proj : SSet.{1}) _⦋0⦌ := fun _ ↦
    underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm (PUnit.{1} : Type))
  obtain ⟨G, hG⟩ := exists_isTensorFunctor 2 0 V
  have hpres := ((isCompatibleWithColimitsOfShape_id_iff K proj).1 h).2 2 0 V G hG
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := exists_iso_sumLeft_of_isTensorFunctor 2 0 V G hG
  have h1 : PreservesColimitsOfShape K (nerveMap Γ) := by
    have h2 := hpres.iso_comp_iso underlyingIso underlyingIso.symm
    simpa using h2
  have h3 : underlyingIso.inv.app (op ⦋0⦌)
      (underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm (PUnit.{1} : Type))) =
      nerveEquiv.symm (PUnit.{1} : Type) :=
    congrFun (congrArg (fun φ : nerve Type ⟶ nerve Type ↦ (φ.app (op ⦋0⦌) : _ → _))
      underlyingIso.hom_inv_id) _
  have w : Σ j : {j : Fin 2 // j ≠ 0}, nerveEquiv (underlyingIso.inv.app _ (V j)) :=
    ⟨⟨1, by decide⟩, cast (congrArg (fun x ↦ (nerveEquiv x : Type)) h3).symm PUnit.unit⟩
  have : Nonempty (Γ.obj PEmpty) := ⟨(e.app PEmpty).toEquiv.symm (Sum.inl w)⟩
  exact not_preservesColimitsOfShape_nerveMap_of_nonempty K hK Γ h1

/-- The nerve of finite families of types is not compatible with the colimits indexed by a
constant simplicial set with two distinct points, a shape that is not empty and not sifted:
the disjoint union with a nonempty type does not commute with binary disjoint unions. -/
theorem not_isCompatibleWithColimitsOfShape_proj_const {P : Type 1} [Small.{0} P] {a b : P}
    (h : a ≠ b) :
    ¬ IsCompatibleWithColimitsOfShape ((SimplicialObject.const (Type 1)).obj P) (𝟙 _)
      proj := by
  have : Small.{0} (((SimplicialObject.const (Type 1)).obj P : SSet.{1}) _⦋0⦌) :=
    inferInstanceAs (Small.{0} P)
  exact fun hc ↦ not_isConnected_const h ((isCompatibleWithColimitsOfShape_proj_iff _).1 hc)

/-- The nerve of finite families of types is compatible with colimits indexed by every sifted
simplicial set whose set of vertices is small, because a sifted simplicial set is
connected. -/
theorem isCompatibleWithColimitsOfShape_proj (K : SSet.{1}) [Small.{0} (K _⦋0⦌)]
    (hK : IsSifted K) : IsCompatibleWithColimitsOfShape K (𝟙 _) proj :=
  have := isConnected_of_isSifted hK
  isCompatibleWithColimitsOfShape_proj_of_isConnected K

/-- The symmetric monoidal infinity-category of finite families of types, with the disjoint
union as tensor product, is good. -/
theorem isGood_proj : IsGood proj :=
  ⟨inferInstance, fun K hK hs ↦
    have := hK (op ⦋0⦌)
    isCompatibleWithColimitsOfShape_proj K hs⟩

end TypeFam

end InfinityCat
