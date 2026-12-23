/-
A linear category with a right adjoint in `Alg₁(Cat_k)` whose unit has adjoints is semisimple.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjointRetract
import Canon.Lemmas.HigherFusion.GappedBoundary.RetractSemisimple

/-!
# Linear categories with dualizable units

* `HigherFusion.BimodCatC.isFiniteAbelian_and_isSemisimple_of_adjunction`: if a 1-morphism `M`
  from the unit object to itself has a right adjoint whose unit has adjoints on both sides, the
  category `M` is semisimple finite abelian. The unit at the line is projective, hence a retract
  of a finite sum of pure tensors, and the zigzag turns this into a presentation of the identity
  of `M` as a retract of a finite sum of functors through finite-dimensional vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace HigherFusion.BimodCatC

universe w

variable {k : Type w} [Field k]

/-- A 1-morphism from the unit object to itself with a right adjoint whose unit has adjoints on
both sides is a semisimple finite abelian category. -/
theorem isFiniteAbelian_and_isSemisimple_of_adjunction
    {M R : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)} (adj : Adjunction M R)
    (hu : HasBothAdjoints adj.unit) : IsFiniteAbelian k M.carrier ∧ IsSemisimple M.carrier := by
  obtain ⟨-, g, ⟨adjg⟩⟩ := hu
  let o : (TensorCatC.vect k).carrier := 𝟙_ _
  let ω : adj.GF.carrier := adj.unit.toFunctor.obj o
  have : PreservesFiniteColimits g.toFunctor := g.isRightExactLinear.2.2
  have : Projective ω :=
    @projective_of_rightAdjoint _ _ _ _ _ _ (bimoduleFunctorAdjunction adjg) _ _
      (fgModuleCat_projective _)
  obtain ⟨n, c, d, q, hq⟩ := exists_epi_of_isRelativeDeligneKellyProduct
    adj.compGF.isRelativeDeligneKellyProduct ω
  let S : Fin n → adj.GF.carrier := fun i => (adj.compGF.functor.functor.obj (c i)).obj (d i)
  have : HasFiniteBiproducts adj.GF.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
  let b : ⨁ S ⟶ ω := biproduct.desc q
  have : Epi b := ⟨fun f g hfg => hq f g fun i => by
    simpa [b] using congrArg (fun t => biproduct.ι S i ≫ t) hfg⟩
  let σ : ω ⟶ ⨁ S := Projective.factorThru (𝟙 ω) b
  have hσ : ∑ i, (σ ≫ biproduct.π S i) ≫ q i = 𝟙 ω := by
    calc ∑ i, (σ ≫ biproduct.π S i) ≫ q i = σ ≫ b := by
          simp only [Category.assoc, ← Preadditive.comp_sum, b, biproduct.desc_eq]
      _ = 𝟙 ω := Projective.factorThru_comp _ _
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, he₁⟩, ⟨-, -, -, -, ea, hea⟩, -, ⟨ψ⟩, ⟨e₂, he₂⟩,
    ⟨φ⟩⟩ := adj.left_zigzag
  let J : adj.GF.carrier → M.carrier ⥤ X.carrier := fun y => cX.functor.functor.flip.obj y
  let U : X.carrier ⥤ M.carrier := a'.toFunctor ⋙ h₂.toFunctor
  let D : Y.carrier ⥤ M.carrier := h₂.toFunctor
  let e₁' : ∀ m : M.carrier, h₁.toFunctor.obj (m ⊙ᵣ o) ≅ (J ω).obj m := fun m => e₁ m o
  have n₁ : ∀ {m m' : M.carrier} (f : m ⟶ m'), h₁.toFunctor.map (f ⊵ᵣ o) ≫ (e₁' m').hom =
      (e₁' m).hom ≫ (J ω).map f := fun {m m'} f => by
    have h := he₁.1 f (𝟙 o)
    have e1 : ((Composite.rightUnit M).functor.functor.obj m').map (𝟙 o) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e2 : adj.unit.toFunctor.map (𝟙 o) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    rw [e1, e2, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h
    exact h
  -- `m ↦ m ⊠ ω` is the first functor of the zigzag
  let u : J ω ≅ h₁.toFunctor := NatIso.ofComponents
    (fun m => (e₁' m).symm ≪≫ h₁.toFunctor.mapIso (ρᵣ m)) fun {m m'} f => by
      change (J ω).map f ≫ (e₁' m').inv ≫ h₁.toFunctor.map (ρᵣ m').hom =
        ((e₁' m).inv ≫ h₁.toFunctor.map (ρᵣ m).hom) ≫ h₁.toFunctor.map f
      rw [← cancel_epi (e₁' m).hom, ← reassoc_of% n₁ f, Iso.hom_inv_id_assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← MonoidalRightAction.actionUnitIso_hom_naturality]
  let φ' : h₁.toFunctor ⋙ U ≅ 𝟭 M.carrier :=
    { hom := φ.hom.1, inv := φ.inv.1
      hom_inv_id := congrArg Subtype.val φ.hom_inv_id
      inv_hom_id := congrArg Subtype.val φ.inv_hom_id }
  let i₁ : J ω ⋙ U ≅ 𝟭 M.carrier := Functor.isoWhiskerRight u U ≪≫ φ'
  let ψ' : a.toFunctor ⋙ a'.toFunctor ≅ 𝟭 Y.carrier :=
    { hom := ψ.hom.1, inv := ψ.inv.1
      hom_inv_id := congrArg Subtype.val ψ.hom_inv_id
      inv_hom_id := congrArg Subtype.val ψ.inv_hom_id }
  -- the functors through finite-dimensional vector spaces
  let E : Fin n → M.carrier ⥤ FGModuleCat.{w} k := fun i =>
    adj.compFG.functor.functor.flip.obj (c i) ⋙ adj.counit.toFunctor
  let G : Fin n → FGModuleCat.{w} k ⥤ M.carrier := fun i =>
    (Composite.leftUnit M).functor.functor.flip.obj (d i)
  let v : ∀ i, ((adj.compFG.functor.functor.flip.obj (c i) ⋙ cY.functor.functor.flip.obj (d i)) ⋙
      a.toFunctor) ≅ J (S i) := fun i =>
    NatIso.ofComponents (fun m => ea m (c i) (d i)) fun {m m'} f => by
      have h := hea.1 f (𝟙 (c i)) (𝟙 (d i))
      have e1 : (adj.compFG.functor.functor.obj m').map (𝟙 (c i)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have e2 : (cY.functor.functor.obj ((adj.compFG.functor.functor.obj m').obj (c i))).map
          (𝟙 (d i)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have e3 : (adj.compGF.functor.functor.map (𝟙 (c i))).app (d i) ≫
          (adj.compGF.functor.functor.obj (c i)).map (𝟙 (d i)) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.comp_id]
      rw [e1, e2, e3, Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_id,
        Category.comp_id] at h
      exact h
  let e : ∀ i, cY.functor.functor.flip.obj (d i) ⋙ D ≅ adj.counit.toFunctor ⋙ G i := fun i =>
    NatIso.ofComponents (fun z => e₂ z (d i)) fun {z z'} f => by
      have h := he₂.1 f (𝟙 (d i))
      have e1 : (cY.functor.functor.obj z').map (𝟙 (d i)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have e2 : ((Composite.leftUnit M).functor.functor.obj (adj.counit.toFunctor.obj z')).map
          ((𝟙 M : M ⟶ M).toFunctor.map (𝟙 (d i))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [e1, e2, Category.comp_id, Category.comp_id] at h
      exact h
  let i₂ : ∀ i, J (S i) ⋙ U ≅ E i ⋙ G i := fun i =>
    Functor.isoWhiskerRight (v i).symm U ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ψ' h₂.toFunctor ≪≫ h₂.toFunctor.leftUnitor) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (e i) ≪≫
      (Functor.associator _ _ _).symm
  let t {y y' : adj.GF.carrier} (f : y ⟶ y') : J y ⋙ U ⟶ J y' ⋙ U :=
    Functor.whiskerRight (cX.functor.functor.flip.map f) U
  let s : ∀ i, 𝟭 M.carrier ⟶ E i ⋙ G i := fun i =>
    i₁.inv ≫ t (σ ≫ biproduct.π S i) ≫ (i₂ i).hom
  let p : ∀ i, E i ⋙ G i ⟶ 𝟭 M.carrier := fun i => (i₂ i).inv ≫ t (q i) ≫ i₁.hom
  have hsp : ∀ m : M.carrier, ∑ i, (s i).app m ≫ (p i).app m = 𝟙 m := fun m => by
    obtain ⟨_, -, -⟩ := cX.functor.isRightExactBilinear.1 m
    have : U.Additive := by
      obtain ⟨_, -, -⟩ := a'.isRightExactLinear
      obtain ⟨_, -, -⟩ := h₂.isRightExactLinear
      exact inferInstanceAs (a'.toFunctor ⋙ h₂.toFunctor).Additive
    have h1 : ∀ i, (s i).app m ≫ (p i).app m = i₁.inv.app m ≫
        U.map ((cX.functor.functor.obj m).map ((σ ≫ biproduct.π S i) ≫ q i)) ≫ i₁.hom.app m :=
      fun i => by
        simp only [s, p, t, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc,
          Functor.whiskerRight_app, Functor.flip_map_app, Functor.map_comp]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Functor.map_sum, ← Functor.map_sum, hσ, CategoryTheory.Functor.map_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact i₁.inv_hom_id_app m
  have hE : ∀ i, IsRightExactLinear k (E i) := fun i =>
    (adj.compFG.functor.isRightExactBilinear.2 (c i)).comp adj.counit.isRightExactLinear
  have : ∀ i, (E i).Additive := fun i => (hE i).1
  have : ∀ i, (E i).Linear k := fun i => (hE i).2.1
  have : ∀ i, (G i).Additive := fun i => ((Composite.leftUnit M).functor.isRightExactBilinear.2 _).1
  have : HasFiniteBiproducts M.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : IsIdempotentComplete M.carrier := isIdempotentComplete_of_hasCoequalizers M.carrier
  exact isFiniteAbelian_and_isSemisimple_of_retract k E G s p hsp

end HigherFusion.BimodCatC
