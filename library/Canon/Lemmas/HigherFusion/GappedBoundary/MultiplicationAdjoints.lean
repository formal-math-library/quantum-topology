/-
A tensor category whose unit and multiplication have adjoints is finite semisimple abelian.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.HigherFusion.GappedBoundary.RetractSemisimple
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Semisimplicity from adjoints of the unit and of the multiplication

Let `C` be a tensor category in the sense of Freed and Teleman: finitely cocomplete, linear,
monoidal, with product right exact in each variable. Let `T` exhibit `P` as `C ⊠ C`, let `m` be
the multiplication `P ⥤ C` and `u : V ⥤ C` the unit functor out of vector spaces. Suppose that
`m` has a left adjoint `mL` that commutes with left multiplication, that `u` has a left adjoint
`uL` and that the unit object is projective. Then `C` is self-dual: with
`L = (u ∘ uL) ⊠ id` one has `L ∘ mL ≅ id`, and as the object `mL 𝟙` is projective it is a
retract of a sum `⊕ bᵢ ⊠ cᵢ`, so that the identity of `C` is a retract of
`x ↦ ⊕ uL (x ⊗ bᵢ) · cᵢ`. Hence `C` is a semisimple finite abelian category.

* `HigherFusion.isIdempotentComplete_of_hasCoequalizers`
* `HigherFusion.exists_natural_of_cover`, `HigherFusion.natTrans_ext_of_cover`
* `HigherFusion.nonempty_iso_id_of_multiplication_adjoints`: `L ∘ mL ≅ id`
* `HigherFusion.isFiniteAbelian_and_isSemisimple_of_multiplication_adjoints`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat MonoidalCategory

universe w v v' u u'

/-- In a category with coequalizers every idempotent splits. -/
theorem isIdempotentComplete_of_hasCoequalizers (C : Type u) [Category.{v} C] [HasCoequalizers C] :
    IsIdempotentComplete C where
  idempotents_split X p hp := by
    refine ⟨coequalizer (𝟙 X) p, coequalizer.desc p (by rw [hp, Category.id_comp]),
      coequalizer.π (𝟙 X) p, ?_, coequalizer.π_desc _ _⟩
    ext
    rw [coequalizer.π_desc_assoc, ← coequalizer.condition, Category.id_comp, Category.comp_id]

section Cover

variable (k : Type w) [Field k] {V : Type u'} [Category.{v'} V] [Preadditive V] [Linear k V]
  {e : V}
  (hcov : ∀ X : V, ∃ (n : ℕ) (a : Fin n → (e ⟶ X)) (b : Fin n → (X ⟶ e)),
    ∑ t, b t ≫ a t = 𝟙 X)
  (hend : ∀ f : e ⟶ e, ∃ r : k, f = r • 𝟙 e)
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

include hcov in
/-- Natural transformations between additive functors out of a category covered by copies of
one object are equal once they agree at that object. -/
theorem natTrans_ext_of_cover {F G : V ⥤ E} [F.Additive] {η η' : F ⟶ G}
    (h : η.app e = η'.app e) : η = η' := by
  ext X
  obtain ⟨n, a, b, hab⟩ := hcov X
  rw [← Category.id_comp (η.app X), ← Category.id_comp (η'.app X), ← F.map_id, ← hab, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [F.map_comp, Category.assoc, NatTrans.naturality, h]

include hcov hend in
/-- Vector spaces, seen as a category covered by copies of a line, have the universal property
of the line: a family of morphisms `F e ⟶ G e`, natural in a parameter, extends to natural
transformations, natural in the parameter. -/
theorem exists_natural_of_cover {A : Type*} [Category A] (F G : A → V ⥤ E)
    [∀ c, (F c).Additive] [∀ c, (F c).Linear k] [∀ c, (G c).Additive] [∀ c, (G c).Linear k]
    (t : ∀ c, (F c).obj e ⟶ (G c).obj e) :
    ∃ τ : ∀ c, F c ⟶ G c, (∀ c, (τ c).app e = t c) ∧
      ∀ {c c' : A} (φ : F c ⟶ F c') (ψ : G c ⟶ G c'), φ.app e ≫ t c' = t c ≫ ψ.app e →
        φ ≫ τ c' = τ c ≫ ψ := by
  choose n a b hab using hcov
  have hnat : ∀ c {X Y : V} (f : X ⟶ Y),
      (F c).map f ≫ ∑ j, (F c).map (b Y j) ≫ t c ≫ (G c).map (a Y j) =
        (∑ i, (F c).map (b X i) ≫ t c ≫ (G c).map (a X i)) ≫ (G c).map f := by
    intro c X Y f
    choose r hr using fun i j => hend (a X i ≫ f ≫ b Y j)
    calc _ = ∑ j, (F c).map ((∑ i, b X i ≫ a X i) ≫ f ≫ b Y j) ≫ t c ≫ (G c).map (a Y j) := by
          rw [Preadditive.comp_sum, hab X]
          simp only [Category.id_comp, Functor.map_comp, Category.assoc]
      _ = ∑ i, ∑ j, (F c).map (b X i) ≫ t c ≫ (G c).map ((a X i ≫ f ≫ b Y j) ≫ a Y j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Preadditive.sum_comp, Functor.map_sum, Category.assoc]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Category.assoc]
          rw [Category.assoc (b X i), Category.assoc (b X i), Category.assoc (a X i)]
          rw [hr i j]
          simp [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      _ = _ := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Preadditive.comp_sum, ← Functor.map_sum, Category.assoc, ← Functor.map_comp]
          rw [hab Y, Category.comp_id]
  let τ : ∀ c, F c ⟶ G c := fun c =>
    { app := fun X => ∑ i, (F c).map (b X i) ≫ t c ≫ (G c).map (a X i)
      naturality := fun _ _ f => hnat c f }
  have he : ∀ c, (τ c).app e = t c := by
    intro c
    choose r hr using fun i => hend (b e i)
    calc (τ c).app e = ∑ i, (F c).map (b e i) ≫ t c ≫ (G c).map (a e i) := rfl
      _ = ∑ i, t c ≫ (G c).map (b e i ≫ a e i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hr i]
          simp [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      _ = t c := by
          rw [← Preadditive.comp_sum, ← Functor.map_sum, hab e,
            CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨τ, he, fun {c c'} φ ψ h => natTrans_ext_of_cover
    (fun X => ⟨n X, a X, b X, hab X⟩) ?_⟩
  simpa [he] using h

end Cover

section Multiplication

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteColimits C]
  (hC : rexBifunctors k C C C (curriedTensor C))
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] {T : C ⥤ C ⥤ P}
  (hT : IsDeligneKellyProduct k T) {m : P ⥤ C} (hm : rexFunctors k P C m)
  (μ : T ⋙ (Functor.whiskeringRight C P C).obj m ≅ curriedTensor C)
  {mL : C ⥤ P} (adjm : mL ⊣ m)
  {V : Type u'} [Category.{v'} V] [Preadditive V] [Linear k V]
  {e : V}
  (hcov : ∀ X : V, ∃ (n : ℕ) (a : Fin n → (e ⟶ X)) (b : Fin n → (X ⟶ e)),
    ∑ t, b t ≫ a t = 𝟙 X)
  (hend : ∀ f : e ⟶ e, ∃ r : k, f = r • 𝟙 e)
  {U : V ⥤ C} [U.Additive] [U.Linear k] [PreservesFiniteColimits U] (iU : U.obj e ≅ 𝟙_ C)
  {uL : C ⥤ V} [uL.Additive] [uL.Linear k] (adju : uL ⊣ U)

include hC hT μ adjm hcov hend iU adju in
/-- The zigzag of the self-duality: for the functor `L : P ⥤ C` with
`L (b ⊠ c) ≅ U (uL b) ⊗ c`, the composite of the left adjoint of the multiplication with `L` is
isomorphic to the identity, being left adjoint to `x ↦ m (𝟙 ⊠ x) ≅ x`. -/
theorem nonempty_iso_id_of_multiplication_adjoints :
    ∃ L : P ⥤ C, rexFunctors k P C L ∧
      Nonempty (T ⋙ (Functor.whiskeringRight C P C).obj L ≅ (uL ⋙ U) ⋙ curriedTensor C) ∧
        Nonempty (mL ⋙ L ≅ 𝟭 C) := by
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := hT.hasFiniteColimits
  have : HasBinaryBiproducts P := HasBinaryBiproducts.of_hasBinaryCoproducts
  have : PreservesColimitsOfSize.{0, 0} uL := adju.leftAdjoint_preservesColimits
  have hB : rexBifunctors k C C C ((uL ⋙ U) ⋙ curriedTensor C) :=
    ⟨fun b => hC.1 _, fun c => rexFunctors_comp k C
      (⟨inferInstance, inferInstance, comp_preservesFiniteColimits uL U⟩ :
        rexFunctors k C C (uL ⋙ U)) (hC.2 c)⟩
  obtain ⟨L, hL, ⟨l⟩⟩ := exists_factorization_of_isDeligneKellyProduct hT _ hB
  let J : C ⥤ P := T.obj (𝟙_ C)
  have hJ : rexFunctors k C P J := hT.rexBifunctor.1 _
  have := hL.1; have := hL.2.1; have := hJ.1; have := hJ.2.1
  let η := adju.unit
  let εu := adju.counit
  let g : uL.obj (𝟙_ C) ⟶ e := uL.map iU.inv ≫ εu.app e
  -- the counit
  let ε : J ⋙ L ⟶ 𝟭 C :=
    (l.app (𝟙_ C)).hom ≫
      (curriedTensor C).map (U.map g ≫ iU.hom) ≫ (leftUnitorNatIso C).hom
  -- the transfer of a vector space across `⊠`
  have hadd : ∀ c : C, (U ⋙ T.flip.obj c).Additive ∧ (U ⋙ T.flip.obj c).Linear k ∧
      (U ⋙ tensorRight c ⋙ J).Additive ∧ (U ⋙ tensorRight c ⋙ J).Linear k := by
    intro c
    obtain ⟨_, _, -⟩ := hT.rexBifunctor.2 c
    obtain ⟨h₁, h₂, -⟩ := hC.2 c
    have : (tensorRight c).Additive := h₁
    have : (tensorRight c).Linear k := h₂
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := fun c => (hadd c).1
  have := fun c => (hadd c).2.1
  have := fun c => (hadd c).2.2.1
  have := fun c => (hadd c).2.2.2
  obtain ⟨τ, hτe, hτnat⟩ := exists_natural_of_cover k hcov hend
    (fun c => U ⋙ T.flip.obj c) (fun c => U ⋙ tensorRight c ⋙ J)
    fun c => (T.map iU.hom).app c ≫ J.map ((λ_ c).inv ≫ iU.inv ▷ c)
  -- the unit on the products of objects
  let β : T ⋙ (Functor.whiskeringRight C P P).obj (𝟭 P) ⟶
      T ⋙ (Functor.whiskeringRight C P P).obj (L ⋙ J) :=
    { app := fun b =>
        { app := fun c => (T.map (η.app b)).app c ≫ (τ c).app (uL.obj b) ≫
            J.map ((l.inv.app b).app c)
          naturality := fun c c' f => by
            have h1 := hτnat (c := c) (c' := c')
              (Functor.whiskerLeft U (T.flip.map f))
              (Functor.whiskerLeft U (Functor.whiskerRight ((curriedTensor C).flip.map f) J))
              (by
                simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app,
                  Functor.flip_map_app, curriedTensor_obj_map]
                rw [NatTrans.naturality_assoc, Category.assoc]
                congr 1
                change J.map f ≫ J.map _ = J.map _ ≫ J.map _
                rw [← J.map_comp, ← J.map_comp, leftUnitor_inv_naturality_assoc,
                  whisker_exchange, Category.assoc])
            have h1' := congrArg (fun t => NatTrans.app t (uL.obj b)) h1
            simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.flip_map_app,
              Functor.whiskerRight_app, curriedTensor_obj_map] at h1'
            have h2 := (l.inv.app b).naturality f
            simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.id_obj,
              Functor.comp_map, Functor.id_map, curriedTensor_obj_map] at h2 ⊢
            rw [NatTrans.naturality_assoc]
            erw [reassoc_of% h1']
            simp only [Category.assoc]
            erw [← J.map_comp, h2, J.map_comp] }
      naturality := fun b b' f => by
        ext c
        have h1 := (τ c).naturality (uL.map f)
        have h2 := congrArg (fun t => NatTrans.app t c) (l.inv.naturality f)
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.id_obj,
          Functor.comp_map, Functor.flip_obj_map, NatTrans.comp_app, curriedTensor_map_app,
          Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, Functor.id_map] at h1 h2 ⊢
        have h3 : f ≫ η.app b' = η.app b ≫ U.map (uL.map f) := η.naturality f
        rw [← Category.assoc, ← NatTrans.comp_app, ← T.map_comp, h3, T.map_comp, NatTrans.comp_app,
          Category.assoc, reassoc_of% h1]
        simp only [Category.assoc]
        rw [← J.map_comp, h2, J.map_comp] }
  obtain ⟨κ, hκ⟩ := exists_natTrans_of_isDeligneKellyProduct hT
    (⟨inferInstance, inferInstance, inferInstance⟩ : rexFunctors k P P (𝟭 P))
    (rexFunctors_comp k P hL hJ) β
  have hκ' : ∀ b c, κ.app ((T.obj b).obj c) = (T.map (η.app b)).app c ≫
      (τ c).app (uL.obj b) ≫ J.map ((l.inv.app b).app c) := hκ
  -- the key identity on vector spaces
  have key : ∀ (X : V) (c : C), L.map ((τ c).app X) ≫ ε.app (U.obj X ⊗ c) =
      (l.hom.app (U.obj X)).app c ≫ U.map (εu.app X) ▷ c := by
    intro X c
    have : ((U ⋙ T.flip.obj c) ⋙ L).Additive := inferInstance
    let l₁ : (U ⋙ T.flip.obj c) ⋙ L ⟶ U ⋙ tensorRight c :=
      Functor.whiskerRight (τ c) L ≫
        { app := fun X => ε.app (U.obj X ⊗ c)
          naturality := fun X Y f => ε.naturality (U.map f ▷ c) }
    let l₂ : (U ⋙ T.flip.obj c) ⋙ L ⟶ U ⋙ tensorRight c :=
      { app := fun X => (l.hom.app (U.obj X)).app c ≫ U.map (εu.app X) ▷ c
        naturality := fun X Y f => by
          have h1 := congrArg (fun t => NatTrans.app t c) (l.hom.naturality (U.map f))
          have h2 : uL.map (U.map f) ≫ εu.app Y = εu.app X ≫ f := εu.naturality f
          simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj,
            Functor.comp_map, Functor.flip_obj_map, NatTrans.comp_app, curriedTensor_map_app,
            Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at h1 ⊢
          rw [reassoc_of% h1, ← comp_whiskerRight, ← U.map_comp, h2, U.map_comp,
            comp_whiskerRight, Category.assoc] }
    have hl : l₁ = l₂ := by
      refine natTrans_ext_of_cover hcov ?_
      change L.map ((τ c).app e) ≫ ε.app (U.obj e ⊗ c) =
        (l.hom.app (U.obj e)).app c ≫ U.map (εu.app e) ▷ c
      rw [hτe c, L.map_comp, Category.assoc]
      have h4 : L.map (J.map ((λ_ c).inv ≫ iU.inv ▷ c)) ≫ ε.app (U.obj e ⊗ c) =
          ε.app c ≫ (λ_ c).inv ≫ iU.inv ▷ c := ε.naturality _
      have h1 := congrArg (fun t => NatTrans.app t c) (l.hom.naturality iU.hom)
      simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj,
        Functor.comp_map, NatTrans.comp_app, curriedTensor_map_app,
        Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at h1
      erw [h4]
      change L.map ((T.map iU.hom).app c) ≫ (((l.hom.app (𝟙_ C)).app c) ≫
        (U.map g ≫ iU.hom) ▷ c ≫ (λ_ c).hom) ≫ (λ_ c).inv ≫ iU.inv ▷ c = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h1, ← comp_whiskerRight, ← comp_whiskerRight]
      congr 2
      simp only [g, Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← U.map_comp_assoc, ← uL.map_comp, Iso.hom_inv_id, uL.map_id, U.map_id]
      exact Category.id_comp _
    exact congrArg (fun t => NatTrans.app t X) hl
  let adjL : L ⊣ J :=
    { unit := κ
      counit := ε
      left_triangle_components := fun X => by
        have h : Functor.whiskerRight κ L ≫
            ({ app := fun X => ε.app (L.obj X)
               naturality := fun X Y f => ε.naturality (L.map f) } :
              (L ⋙ J) ⋙ L ⟶ L) = ({ app := fun X => 𝟙 _ } : 𝟭 P ⋙ L ⟶ L) := by
          refine natTrans_ext_of_isDeligneKellyProduct hT
            (rexFunctors_comp k C
              (⟨inferInstance, inferInstance, inferInstance⟩ : rexFunctors k P P (𝟭 P)) hL)
            hL fun b c => ?_
          change L.map (κ.app ((T.obj b).obj c)) ≫ ε.app (L.obj ((T.obj b).obj c)) = 𝟙 _
          rw [hκ', L.map_comp, L.map_comp, Category.assoc, Category.assoc]
          have h4 : L.map (J.map ((l.inv.app b).app c)) ≫ ε.app (L.obj ((T.obj b).obj c)) =
              ε.app (U.obj (uL.obj b) ⊗ c) ≫ (l.inv.app b).app c := ε.naturality _
          erw [h4, reassoc_of% (key (uL.obj b) c)]
          have h1 := congrArg (fun t => NatTrans.app t c) (l.hom.naturality (η.app b))
          simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj,
            Functor.comp_map, NatTrans.comp_app, curriedTensor_map_app,
            Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at h1
          erw [reassoc_of% h1, ← comp_whiskerRight_assoc, ← U.map_comp,
            adju.left_triangle_components]
          simp
        exact congrArg (fun t => NatTrans.app t X) h
      right_triangle_components := fun x => by
        change κ.app ((T.obj (𝟙_ C)).obj x) ≫ J.map (((l.hom.app (𝟙_ C)).app x) ≫
          (U.map g ≫ iU.hom) ▷ x ≫ (λ_ x).hom) = 𝟙 _
        rw [hκ', Category.assoc, Category.assoc, ← J.map_comp,
          Iso.inv_hom_id_app_app_assoc, comp_whiskerRight, Category.assoc, J.map_comp]
        have h1 := (τ x).naturality g
        simp only [Functor.comp_obj, Functor.comp_map, Functor.flip_obj_map] at h1
        erw [← reassoc_of% h1, hτe x]
        simp only [Category.assoc, ← J.map_comp]
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id, J.map_id, Category.comp_id, ← NatTrans.comp_app, ← NatTrans.comp_app,
          ← T.map_comp, ← T.map_comp]
        have hz : η.app (𝟙_ C) ≫ U.map g ≫ iU.hom = 𝟙 _ := by
          have h2 : iU.inv ≫ η.app (U.obj e) = η.app (𝟙_ C) ≫ U.map (uL.map iU.inv) :=
            η.naturality iU.inv
          simp only [g, Functor.map_comp, Category.assoc]
          rw [← reassoc_of% h2, adju.right_triangle_components_assoc, Iso.inv_hom_id]
          rfl
        rw [hz, T.map_id]
        rfl }
  let iJm : J ⋙ m ≅ 𝟭 C := μ.app (𝟙_ C) ≪≫ leftUnitorNatIso C
  exact ⟨L, hL, ⟨l⟩, ⟨((adjm.comp adjL).ofNatIsoRight iJm).leftAdjointUniq Adjunction.id⟩⟩

include hC hT hm μ adjm hcov hend iU adju in
/-- A tensor category is a semisimple finite abelian category as soon as its unit object is
projective, the unit functor out of vector spaces has a left adjoint and the multiplication has
a left adjoint that commutes with left multiplication. The functor `A` is left multiplication on
`C ⊠ C`. -/
theorem isFiniteAbelian_and_isSemisimple_of_multiplication_adjoints [Projective (𝟙_ C)]
    [IsLocallyFinite k V] [IsSemisimple V]
    (A : C ⥤ P ⥤ P) (hA : ∀ x, (A.obj x).Additive)
    (hmod : Nonempty (A.flip.obj (mL.obj (𝟙_ C)) ≅ mL))
    (hbox : ∀ b c, Nonempty (A.flip.obj ((T.obj b).obj c) ≅ tensorRight b ⋙ T.flip.obj c)) :
    IsFiniteAbelian k C ∧ IsSemisimple C := by
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  have := isIdempotentComplete_of_hasCoequalizers C
  obtain ⟨L, hL, ⟨l⟩, ⟨z⟩⟩ :=
    nonempty_iso_id_of_multiplication_adjoints hC hT μ adjm hcov hend iU adju
  have := hL.1
  have := hm.2.2
  have : m.PreservesEpimorphisms := inferInstance
  have : Projective (mL.obj (𝟙_ C)) := adjm.map_projective _ inferInstance
  obtain ⟨n, b, c, sa, pb, hsp⟩ := exists_retract_of_projective hT (mL.obj (𝟙_ C))
  obtain ⟨iso⟩ := hmod
  let θ : A.flip.obj (mL.obj (𝟙_ C)) ⋙ L ≅ 𝟭 C := Functor.isoWhiskerRight iso L ≪≫ z
  let ι : ∀ i, A.flip.obj ((T.obj (b i)).obj (c i)) ⋙ L ≅
      (tensorRight (b i) ⋙ uL) ⋙ (U ⋙ tensorRight (c i)) := fun i =>
    Functor.isoWhiskerRight (hbox (b i) (c i)).some L ≪≫
      Functor.isoWhiskerLeft (tensorRight (b i)) (((flipFunctor C C C).mapIso l).app (c i))
  have hadd : ∀ d : C, (tensorRight d).Additive ∧ (tensorRight d).Linear k := fun d =>
    ⟨(hC.2 d).1, (hC.2 d).2.1⟩
  have := fun d => (hadd d).1
  have := fun d => (hadd d).2
  refine isFiniteAbelian_and_isSemisimple_of_retract_cover k hcov
    (fun i => tensorRight (b i) ⋙ uL) (fun i => U ⋙ tensorRight (c i))
    (fun i => θ.inv ≫ Functor.whiskerRight (A.flip.map (sa i)) L ≫ (ι i).hom)
    (fun i => (ι i).inv ≫ Functor.whiskerRight (A.flip.map (pb i)) L ≫ θ.hom) fun x => ?_
  have := hA x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, Functor.flip_map_app, ← L.map_comp_assoc, ← Functor.map_comp]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← L.map_sum, ← Functor.map_sum, hsp,
    CategoryTheory.Functor.map_id]
  erw [L.map_id, Category.id_comp]
  exact θ.inv_hom_id_app x

end Multiplication

end HigherFusion
