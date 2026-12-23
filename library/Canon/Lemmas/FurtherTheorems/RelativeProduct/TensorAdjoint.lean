import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.FurtherTheorems.RelativeProduct.GluingAlgebra
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Published3.ModularExtension.GluingAlgebra

/-!
# The gluing algebra and the right adjoint of the tensor product

Let `B` be a braided fusion category. Its tensor product extends to a linear monoidal functor `t`
from the Deligne product `B ⊠ B` to `B`, and `t` has a right adjoint `R`. So `R 𝟙` is an algebra.
Let `F : B × B ⥤ P` be a monoidal functor to a fusion category that is, on the morphisms between two
pairs, an isomorphism from the tensor product of the morphism spaces. Then `F` extends to a linear
monoidal functor `G` from `B ⊠ B`. The gluing algebras for `F`, which are the algebras isomorphic to
`G (R 𝟙)`, are the pairing algebras for `F` and the reverse braiding of `B`.

* `FurtherTheorems.IsPairingAlgebra.rightAdjoint`: the algebra `R 𝟙` is a pairing algebra.
* `FurtherTheorems.IsPairingAlgebra.exists_tensor_adjunction`: the functors `t` and `R` exist.
* `FurtherTheorems.IsPairingAlgebra.exists_iso`: the pairing algebra is unique up to isomorphism.
* `FurtherTheorems.isGluingAlgebra_iff`: the gluing algebras are the pairing algebras.
* `Published3.IsGluingAlgebra.of_iso`, `Published3.IsGluingAlgebra.of_natIso`: being the gluing
  algebra depends on the algebra and on the functor only up to isomorphism.
-/

open CategoryTheory MonoidalCategory Functor TensorCat TensorProduct Limits
open scoped Obj

universe v v' v₁ v₂ u u' u₁ u₂

namespace FurtherTheorems.IsPairingAlgebra

section RightAdjoint

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
  [MonoidalCategory Q] {D : B × B ⥤ Q} [D.Monoidal]

/-- Let `D` exhibit the Deligne product `B ⊠ B`, let `t : B ⊠ B ⥤ B` be the tensor product functor
and let `R` be right adjoint to `t`. Then the algebra `R 𝟙` is a pairing algebra. -/
theorem rightAdjoint (hD : IsDeligneProduct ℂ D) {t : Q ⥤ B} [t.Monoidal] {R : B ⥤ Q}
    [R.LaxMonoidal] (adj : t ⊣ R) [adj.IsMonoidal] (e : D ⋙ t ≅ tensor B)
    [NatTrans.IsMonoidal e.hom] :
    @IsPairingAlgebra B _ _ (reverseBraiding B) Q _ _ D _ (R.obj (𝟙_ B)) _ := by
  let φ (x y : B) : (x ⊗ y ⟶ 𝟙_ B) ≃ (D.obj (x, y) ⟶ R.obj (𝟙_ B)) :=
    (e.app (x, y)).symm.homFromEquiv.trans (adj.homEquiv _ _)
  have hφ {x y : B} (f : x ⊗ y ⟶ 𝟙_ B) :
      t.map (φ x y f) ≫ adj.counit.app _ = e.hom.app (x, y) ≫ f :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have hext {Z : Q} {f g : Z ⟶ R.obj (𝟙_ B)}
      (h : t.map f ≫ adj.counit.app _ = t.map g ≫ adj.counit.app _) : f = g :=
    (adj.homEquiv _ _).symm.injective
      ((adj.homEquiv_counit _ _ _).trans (h.trans (adj.homEquiv_counit _ _ _).symm))
  refine ⟨φ, fun {x x' y y'} a b f => hext ?_, hext ?_, fun {x x' y y'} f g => hext ?_,
    fun {Z} u v h => ?_⟩
  · rw [hφ, t.map_comp, Category.assoc, hφ]
    exact (e.hom.naturality_assoc (Prod.mkHom a b) f).symm
  · have h1 : LaxMonoidal.ε t ≫ t.map (LaxMonoidal.ε D) ≫ e.hom.app (𝟙_ B, 𝟙_ B) =
        (λ_ (𝟙_ B)).inv :=
      (Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.unit (τ := e.hom))
    rw [t.map_comp, Category.assoc, hφ, obj.η_def, ← cancel_epi (LaxMonoidal.ε t), reassoc_of% h1]
    simp [adj.map_ε_comp_counit_app_unit]
  · have h1 : LaxMonoidal.μ t (D.obj (x, y)) (D.obj (x', y')) ≫
        t.map (LaxMonoidal.μ D (x, y) (x', y')) ≫ e.hom.app (x ⊗ x', y ⊗ y') =
          (e.hom.app (x, y) ⊗ₘ e.hom.app (x', y')) ≫ tensorμ x y x' y' :=
      (Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.tensor (τ := e.hom) (x, y) (x', y'))
    have h2 : tensorμ x y x' y' ≫ @tensorμ B _ _ (reverseBraiding B) x x' y y' = 𝟙 _ :=
      tensorμ_tensorδ x y x' y'
    have h3 : t.map (R.map (MonObj.mul (X := 𝟙_ B))) ≫ adj.counit.app (𝟙_ B) =
        adj.counit.app _ ≫ (λ_ (𝟙_ B)).hom := adj.counit_naturality _
    rw [t.map_comp, Category.assoc, hφ, obj.μ_def, ← cancel_epi (LaxMonoidal.μ t _ _),
      reassoc_of% h1, reassoc_of% h2, t.map_comp, t.map_comp, Category.assoc, Category.assoc,
      ← LaxMonoidal.μ_natural_assoc, h3,
      adj.map_μ_comp_counit_app_tensor_assoc, Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, hφ, hφ]
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩ := hD.exists_biproduct (R.obj (𝟙_ B))
    rw [← cancel_epi i.hom]
    refine hb.isColimit.hom_ext fun j => ?_
    have := h (X j.as) (Y j.as) ((φ _ _).symm (b.ι j.as ≫ i.hom))
    simpa using this

end RightAdjoint

section Map

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] {P : Type u'} [Category.{v'} P]
  [MonoidalCategory P] {D : B × B ⥤ Q} [D.Monoidal] {A : Q} [MonObj A]

/-- A monoidal functor that is bijective on the morphisms from pairs to a pairing algebra carries it
to a pairing algebra, provided that the images of these morphisms generate its image. -/
theorem map_obj (h : IsPairingAlgebra D A) (G : Q ⥤ P) [G.Monoidal]
    (hG : ∀ x y, Function.Bijective (G.map : (D.obj (x, y) ⟶ A) → _))
    (hA : ∀ {Z : P} (u v : G.obj A ⟶ Z),
      (∀ (x y : B) (f : D.obj (x, y) ⟶ A), G.map f ≫ u = G.map f ≫ v) → u = v) :
    IsPairingAlgebra (D ⋙ G) (G.obj A) := by
  obtain ⟨φ, h1, h2, h3, -⟩ := h
  refine ⟨fun x y => (φ x y).trans (Equiv.ofBijective _ (hG x y)), fun {x x' y y'} a b f => ?_, ?_,
    fun {x x' y y'} f g => ?_, fun u v huv => hA u v fun x y f => ?_⟩
  · change G.map (φ x y _) = G.map (D.map _) ≫ G.map (φ x' y' f)
    rw [h1, G.map_comp]
  · change (LaxMonoidal.ε G ≫ G.map (LaxMonoidal.ε D)) ≫ G.map (φ _ _ _) = LaxMonoidal.ε G ≫ G.map _
    rw [Category.assoc, ← G.map_comp, h2]
  · change (LaxMonoidal.μ G _ _ ≫ G.map (LaxMonoidal.μ D _ _)) ≫ G.map (φ _ _ _) =
      (G.map (φ x y f) ⊗ₘ G.map (φ x' y' g)) ≫ LaxMonoidal.μ G _ _ ≫ G.map _
    rw [Category.assoc, ← G.map_comp, h3, G.map_comp, LaxMonoidal.μ_natural_assoc]
  · have := huv x y ((φ x y).symm f)
    simpa using this

end Map

section Pairs

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] {Q : Type u'}
  [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] {P : Type u₁} [Category.{v} P] [Preadditive P]
  [Linear ℂ P] {D : B × B ⥤ Q} {F : B × B ⥤ P} {G : Q ⥤ P} [G.Additive]

/-- Let `G` be an additive functor from the Deligne product `B ⊠ B` whose restriction `F` to pairs
is an isomorphism from the tensor product of the morphism spaces. Then `G` is bijective on the
morphisms from a pair to any object. -/
theorem bijective_map_of_pairs (hD : IsDeligneProduct ℂ D)
    (hF : ∀ X X' Y Y' : B, ∃ e : ((X ⟶ X') ⊗[ℂ] (Y ⟶ Y')) ≃ₗ[ℂ] (F.obj (X, Y) ⟶ F.obj (X', Y')),
      ∀ f g, e (f ⊗ₜ g) = F.map (Prod.mkHom f g)) (e : D ⋙ G ≅ F) (p : B × B) (Z : Q) :
    Function.Bijective (G.map : (D.obj p ⟶ Z) → _) := by
  have h1 (q : B × B) : Function.Bijective (G.map : (D.obj p ⟶ D.obj q) → _) := by
    obtain ⟨a, ha⟩ := hD.exists_homEquiv p.1 q.1 p.2 q.2
    obtain ⟨b, hb⟩ := hF p.1 q.1 p.2 q.2
    have h2 (s) : G.map (a s) = (e.app p).hom ≫ b s ≫ (e.app q).inv := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [ha, hb]
        exact (NatIso.naturality_2 e (Prod.mkHom f g)).symm
      | add s t hs ht => simp [hs, ht]
    have h3 : (G.map : (D.obj p ⟶ D.obj q) → _) =
        ((e.app p).homCongr (e.app q)).symm ∘ b ∘ a.symm := by
      ext f
      obtain ⟨s, rfl⟩ := a.surjective f
      simpa using h2 s
    rw [h3]
    exact (Equiv.bijective _).comp (b.bijective.comp a.symm.bijective)
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩ := hD.exists_biproduct Z
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · rw [← cancel_mono i.inv]
    refine hb.isLimit.hom_ext fun j => (h1 (X j.as, Y j.as)).1 ?_
    change G.map ((f ≫ i.inv) ≫ b.π j.as) = G.map ((g ≫ i.inv) ≫ b.π j.as)
    simp only [G.map_comp, h]
  · choose f hf using fun j => (h1 (X j, Y j)).2 (g ≫ G.map (i.inv ≫ b.π j))
    refine ⟨∑ j, f j ≫ b.ι j ≫ i.hom, ?_⟩
    have h2 : ∑ j, (i.inv ≫ b.π j) ≫ b.ι j ≫ i.hom = 𝟙 Z := by
      have := congrArg (i.inv ≫ · ≫ i.hom) (IsBilimit.total hb)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this
    rw [G.map_sum, ← Category.comp_id g, ← G.map_id, ← h2, G.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [G.map_comp, hf, Category.assoc, ← G.map_comp]

end Pairs

section Fusion

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- The tensor product of a braided fusion category `B` extends to a linear monoidal functor from
the Deligne product `B ⊠ B`, and this functor has a right adjoint. -/
theorem exists_tensor_adjunction {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] {D : B × B ⥤ Q} [D.Monoidal] (hD : IsDeligneProduct ℂ D) :
    ∃ (t : Q ⥤ B) (_ : t.Monoidal) (e : D ⋙ t ≅ tensor B) (R : B ⥤ Q) (_ : R.LaxMonoidal)
      (adj : t ⊣ R), t.Linear ℂ ∧ NatTrans.IsMonoidal e.hom ∧ adj.IsMonoidal := by
  have := hD.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Q)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Q)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ B
  obtain ⟨t, _, _, _, e, _⟩ := FurtherTheory.RTDefect.exists_monoidal_extension hD
    (G := tensor B) fun X X' Y Y' => ⟨TensorProduct.lift (tensorHomₗ ℂ X X' Y Y'), fun f g => rfl⟩
  have := preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ t
  let _ := IsLocallyFinite.toAbelian ℂ B
  have := IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits t
    (IsLocallyFinite.finite_hom (k := ℂ) (C := B))
  let adj := Adjunction.ofIsLeftAdjoint t
  let _ := adj.rightAdjointLaxMonoidal
  exact ⟨t, _, e, _, _, adj, inferInstance, inferInstance, inferInstance⟩

/-- Let `F` be a functor of pairs to a fusion category that is an isomorphism from the tensor
product of the morphism spaces. Then any two pairing algebras for `F` are isomorphic as algebras. -/
theorem exists_iso {P : Type u'} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [IsFusion ℂ P] {F : B × B ⥤ P} [F.Monoidal]
    (hF : ∀ X X' Y Y' : B, ∃ e : ((X ⟶ X') ⊗[ℂ] (Y ⟶ Y')) ≃ₗ[ℂ] (F.obj (X, Y) ⟶ F.obj (X', Y')),
      ∀ f g, e (f ⊗ₜ g) = F.map (Prod.mkHom f g)) {A A' : P} [MonObj A] [MonObj A']
    (hA : @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ F _ A _)
    (hA' : @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ F _ A' _) :
    ∃ i : A ≅ A', IsMonHom i.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  let _ := IsMultitensor.rigidCategory ℂ B
  have := SimpleClass.finite_of_isFiniteAbelian ℂ B
  let _ := Fintype.ofFinite (SimpleClass B)
  have h1 {x x' y y' : B} (g : F.obj (x, y) ⟶ F.obj (x', y')) :
      g ∈ AddSubgroup.closure {g | ∃ a b, CanonicalAlgebra.emap F a b = g} := by
    obtain ⟨e, he⟩ := hF x x' y y'
    obtain ⟨t, rfl⟩ := e.surjective g
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero e).symm ▸ zero_mem _
    | tmul a b => exact AddSubgroup.subset_closure ⟨a, b, (he _ _).symm⟩
    | add s t hs ht => exact (map_add e s t).symm ▸ add_mem hs ht
  have h2 : CanonicalAlgebra.IsBilinear F ℂ := by
    constructor
    all_goals intro X X' Y Y'
    all_goals obtain ⟨e, he⟩ := hF X X' Y Y'
    · intro a a' b
      rw [← he, ← he, ← he, add_tmul, e.map_add]
    · intro a b b'
      rw [← he, ← he, ← he, tmul_add, e.map_add]
    · intro c a b
      rw [← he, ← he, ← smul_tmul', e.map_smul]
    · intro c a b
      rw [← he, ← he, tmul_smul, e.map_smul]
  have h3 {A : P} [MonObj A]
      (hA : @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ F _ A _) :=
    exists_iso_coendObj (E := F) (fun c : SimpleClass B => (c.out)ᘁ) h2
      (isSplitSemisimple_out ℂ inferInstance) h1
      (fun f _ => IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite ℂ f) hA
  obtain ⟨i, h4, h5⟩ := h3 hA
  obtain ⟨j, h6, h7⟩ := h3 hA'
  refine ⟨i.symm ≪≫ j, ?_, ?_⟩
  · rw [← h4, ← h6]
    simp
  · rw [← cancel_epi (i.hom ⊗ₘ i.hom), ← Category.assoc, ← h5, tensorHom_comp_tensorHom_assoc]
    simpa using h7

end Fusion

end FurtherTheorems.IsPairingAlgebra

namespace FurtherTheorems

open IsPairingAlgebra Published3

/-- Let `F` be a monoidal functor from pairs of objects of a braided fusion category `B` to a fusion
category that is an isomorphism from the tensor product of the morphism spaces. The gluing algebras
for `F` are the pairing algebras for `F` and the reverse braiding of `B`. -/
theorem isGluingAlgebra_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] {P : Type u'} [Category.{v} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [IsFusion ℂ P] (F : B × B ⥤ P) [F.Monoidal]
    (hF : ∀ X X' Y Y' : B, ∃ e : ((X ⟶ X') ⊗[ℂ] (Y ⟶ Y')) ≃ₗ[ℂ] (F.obj (X, Y) ⟶ F.obj (X', Y')),
      ∀ f g, e (f ⊗ₜ g) = F.map (Prod.mkHom f g)) (A : P) [MonObj A] :
    IsGluingAlgebra F A ↔ @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ F _ A _ := by
  -- the image of `R 𝟙` is a pairing algebra
  have key {Q : Type (max 1 u)} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
      {D : B × B ⥤ Q} [D.Monoidal] (hD : IsDeligneProduct ℂ D) {t : Q ⥤ B} [t.Monoidal]
      (e : D ⋙ t ≅ tensor B) [NatTrans.IsMonoidal e.hom] {R : B ⥤ Q} [R.LaxMonoidal] (adj : t ⊣ R)
      [adj.IsMonoidal] {G : Q ⥤ P} [G.Monoidal] [G.Additive] (e' : D ⋙ G ≅ F)
      [NatTrans.IsMonoidal e'.hom] :
      @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ F _ (G.obj (R.obj (𝟙_ B))) _ :=
    have h := @map_obj B _ _ (reverseBraiding B) Q _ _ P _ _ D _ (R.obj (𝟙_ B)) _
      (rightAdjoint hD adj e) G _ (fun x y => bijective_map_of_pairs hD hF e' (x, y) _)
      fun u v huv => hD.generates.hom_ext_one fun a s => huv a.1 a.2 s
    have : NatTrans.IsMonoidal e'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e'.inv)
    @of_natIso B _ _ (reverseBraiding B) P _ _ (D ⋙ G) _ _ _ h F _ e'.symm _
  constructor
  · rintro ⟨-, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', i, hD, _, _, _, _, _, _, _⟩
    exact @of_iso B _ _ (reverseBraiding B) P _ _ F _ _ _ _ _ (key hD e adj e') i _
  · intro h
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
    have := IsLocallyFinite.hasFiniteBiproducts ℂ P
    let _ : Linear ℂ (DeligneProduct ℂ B B) := matCompletionLinear ℂ _
    have hD : IsDeligneProduct ℂ (DeligneProduct.box ℂ B B) :=
      DeligneProduct.isDeligneProduct_box ℂ B B
    have := hD.isFusion
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ B B)
    obtain ⟨t, _, e, R, _, adj, _, _, _⟩ := exists_tensor_adjunction hD
    obtain ⟨G, _, _, _, e', _⟩ := FurtherTheory.RTDefect.exists_monoidal_extension hD (G := F)
      fun X X' Y Y' => (hF X X' Y Y').imp' LinearEquiv.toLinearMap fun _ he => he
    obtain ⟨i, _⟩ := exists_iso hF (key hD e adj e') h
    exact ⟨inferInstance, _, _, _, _, _, _, _, t, _, e, R, _, adj, G, _, e', i, hD, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end FurtherTheorems

namespace Published3.IsGluingAlgebra

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {P : Type u'} [Category.{v'} P] [Preadditive P] [Linear ℂ P]
  [MonoidalCategory P] {F : B × B ⥤ P} [F.Monoidal]

/-- An algebra that is isomorphic to a gluing algebra is a gluing algebra. -/
theorem of_iso {A A' : P} [MonObj A] [MonObj A'] (h : IsGluingAlgebra F A)
    (i : A ≅ A') [IsMonHom i.hom] : IsGluingAlgebra F A' := by
  obtain ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', j, h1, h2, h3, h4, h5, h6, h7,
    _⟩ := h
  exact ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', j ≪≫ i, h1, h2, h3, h4, h5, h6, h7,
    inferInstanceAs (IsMonHom (j.hom ≫ i.hom))⟩

/-- A gluing algebra for a functor is one for every monoidally isomorphic functor. -/
theorem of_natIso {A : P} [MonObj A] (h : IsGluingAlgebra F A) {F' : B × B ⥤ P}
    [F'.Monoidal] (s : F ≅ F') [NatTrans.IsMonoidal s.hom] : IsGluingAlgebra F' A := by
  obtain ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', j, h1, h2, h3, h4, h5, h6, _,
    h7⟩ := h
  exact ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e' ≪≫ s, j, h1, h2, h3, h4, h5, h6,
    inferInstanceAs (NatTrans.IsMonoidal (e'.hom ≫ s.hom)), h7⟩

/-- The gluing algebra of two functors, with the identity functor before the second or not. -/
theorem id_comp_iff {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
    {N : Type u₂} [Category.{v₂} N] [MonoidalCategory N] (F : B ⥤ M) [F.Monoidal] (G : B ⥤ N)
    [G.Monoidal] (T : M × N ⥤ P) [T.Monoidal] {A : P} [MonObj A] :
    IsGluingAlgebra (F.prod (𝟭 B ⋙ G) ⋙ T) A ↔ IsGluingAlgebra (F.prod G ⋙ T) A := by
  let e : F.prod G ⋙ T ≅ F.prod (𝟭 B ⋙ G) ⋙ T := Iso.refl _
  have : NatTrans.IsMonoidal e.hom := by
    refine ⟨?_, fun x y => ?_⟩
    · simp only [LaxMonoidal.comp_ε, e, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
      exact congrArg (_ ≫ T.map ·) (by ext <;> simp)
    · simp only [LaxMonoidal.comp_μ, e, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
        id_tensorHom_id, Category.id_comp]
      exact congrArg (_ ≫ T.map ·) (by ext <;> simp)
  have : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
  exact ⟨fun h => h.of_natIso e.symm, fun h => h.of_natIso e⟩

end Published3.IsGluingAlgebra
