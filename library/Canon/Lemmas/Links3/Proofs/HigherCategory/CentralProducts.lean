import Canon.BraidedDualizability.Base.Proofs.CenteredProduct

/-!
# Products of central algebras

The proofs on the Morita theory of braided tensor categories present a product of central algebras
by one comparison of central functors on the first factors and one on the second factors.  The
official notion has one comparison on pairs.

## Main result

* `Published3.Links.CentralProducts.algProduct_bijective`: the presentations of a central algebra as
  the product of two others are the same.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor Canon.Bridge.PrTensorCells BraidedDualizability
open PrTensorLemmas (prodSectIso)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Published3.Links.CentralProducts

section Slots

variable {X Y V : Type (u + 1)} [Category.{u} X] [MonoidalCategory X] [Category.{u} Y]
  [MonoidalCategory Y] [Category.{u} V] [MonoidalCategory V]

section Functor

variable (T : X × Y ⥤ V) [T.Monoidal]

/-- A morphism out of the unit in the second slot of a monoidal functor of two variables. -/
theorem whiskerLeft_prodSectIso (a : X) {b : Y} (u : 𝟙_ Y ⟶ b) :
    T.obj (a, 𝟙_ Y) ◁ (ε T ≫ T.map (Prod.mkHom (𝟙 (𝟙_ X)) u)) ≫ (prodSectIso T).hom.app (a, b) =
      (ρ_ _).hom ≫ T.map (Prod.mkHom (𝟙 a) u) := by
  change _ ≫ μ T (a, 𝟙_ Y) (𝟙_ X, b) ≫ T.map (Prod.mkHom (ρ_ a).hom (λ_ b).hom) = _
  rw [Functor.LaxMonoidal.right_unitality, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  erw [μ_natural_right_assoc, ← T.map_comp, ← T.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
  · change _ ◁ u ≫ (λ_ b).hom = (ρ_ (𝟙_ Y)).hom ≫ u
    simp [unitors_equal]

/-- A morphism out of the unit in the first slot of a monoidal functor of two variables. -/
theorem whiskerRight_prodSectIso {a : X} (b : Y) (u : 𝟙_ X ⟶ a) :
    (ε T ≫ T.map (Prod.mkHom u (𝟙 (𝟙_ Y)))) ▷ T.obj (𝟙_ X, b) ≫ (prodSectIso T).hom.app (a, b) =
      (λ_ _).hom ≫ T.map (Prod.mkHom u (𝟙 b)) := by
  change _ ≫ μ T (a, 𝟙_ Y) (𝟙_ X, b) ≫ T.map (Prod.mkHom (ρ_ a).hom (λ_ b).hom) = _
  rw [Functor.LaxMonoidal.left_unitality, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  erw [μ_natural_left_assoc, ← T.map_comp, ← T.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · change u ▷ _ ≫ (ρ_ a).hom = (λ_ (𝟙_ X)).hom ≫ u
    simp [unitors_equal]
  · simp

/-- The unit in the second slot of a monoidal functor of two variables. -/
theorem whiskerLeft_ε (a : X) :
    T.obj (a, 𝟙_ Y) ◁ ε T ≫ (prodSectIso T).hom.app (a, 𝟙_ Y) = (ρ_ _).hom := by
  have h := whiskerLeft_prodSectIso T a (𝟙 (𝟙_ Y))
  have e (a : X) : T.map (Prod.mkHom (𝟙 a) (𝟙 (𝟙_ Y))) = 𝟙 _ := T.map_id (a, 𝟙_ Y)
  rw [e, e] at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

/-- The unit in the first slot of a monoidal functor of two variables. -/
theorem whiskerRight_ε (b : Y) :
    ε T ▷ T.obj (𝟙_ X, b) ≫ (prodSectIso T).hom.app (𝟙_ X, b) = (λ_ _).hom := by
  have h := whiskerRight_prodSectIso T b (𝟙 (𝟙_ X))
  have e (b : Y) : T.map (Prod.mkHom (𝟙 (𝟙_ X)) (𝟙 b)) = 𝟙 _ := T.map_id (𝟙_ X, b)
  rw [e, e] at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

/-- A monoidal functor of two variables keeps the pairs of morphisms that remove a unit on the
right. -/
theorem whiskerLeft_pair {x x' : X} {y y' : Y} {e : 𝟙_ X ⟶ x'} {e' : 𝟙_ Y ⟶ y'} {g : x ⊗ x' ⟶ x}
    {g' : y ⊗ y' ⟶ y} (h : x ◁ e ≫ g = (ρ_ x).hom) (h' : y ◁ e' ≫ g' = (ρ_ y).hom) :
    T.obj (x, y) ◁ (ε T ≫ T.map (Prod.mkHom e e')) ≫ μ T (x, y) (x', y') ≫
      T.map (Prod.mkHom g g') = (ρ_ _).hom := by
  rw [Functor.LaxMonoidal.right_unitality, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, ← T.map_comp]
  exact congrArg (fun t => _ ≫ _ ≫ T.map t) (Prod.ext h h')

/-- A monoidal functor of two variables keeps the pairs of morphisms that remove a unit on the
left. -/
theorem whiskerRight_pair {x x' : X} {y y' : Y} {e : 𝟙_ X ⟶ x'} {e' : 𝟙_ Y ⟶ y'} {g : x' ⊗ x ⟶ x}
    {g' : y' ⊗ y ⟶ y} (h : e ▷ x ≫ g = (λ_ x).hom) (h' : e' ▷ y ≫ g' = (λ_ y).hom) :
    (ε T ≫ T.map (Prod.mkHom e e')) ▷ T.obj (x, y) ≫ μ T (x', y') (x, y) ≫
      T.map (Prod.mkHom g g') = (λ_ _).hom := by
  rw [Functor.LaxMonoidal.left_unitality, MonoidalCategory.comp_whiskerRight, Category.assoc,
    μ_natural_left_assoc, ← T.map_comp]
  exact congrArg (fun t => _ ≫ _ ≫ T.map t) (Prod.ext h h')

end Functor

variable {s₁ s₂ s p₁ p₂ : V} (i : s₁ ⊗ s₂ ≅ s) {L : s₁ ⟶ p₁} {R : s₂ ⟶ p₂}

/-- A tensor product of two morphisms gives back the first one when the second comes from the
unit. -/
theorem left_of_unit {e : 𝟙_ V ⟶ s₂} {m : s₁ ⟶ s} {f : 𝟙_ V ⟶ p₂} {j : p₁ ⊗ p₂ ⟶ p₁}
    (h : s₁ ◁ e ≫ i.hom = (ρ_ s₁).hom ≫ m) (hR : e ≫ R = f) (hj : p₁ ◁ f ≫ j = (ρ_ p₁).hom) :
    m ≫ i.inv ≫ (L ⊗ₘ R) ≫ j = L := by
  have h' : m ≫ i.inv = (ρ_ s₁).inv ≫ s₁ ◁ e := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h', tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, hR,
    whisker_exchange_assoc, hj, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A tensor product of two morphisms gives back the second one when the first comes from the
unit. -/
theorem right_of_unit {e : 𝟙_ V ⟶ s₁} {m : s₂ ⟶ s} {f : 𝟙_ V ⟶ p₁} {j : p₁ ⊗ p₂ ⟶ p₂}
    (h : e ▷ s₂ ≫ i.hom = (λ_ s₂).hom ≫ m) (hL : e ≫ L = f) (hj : f ▷ p₂ ≫ j = (λ_ p₂).hom) :
    m ≫ i.inv ≫ (L ⊗ₘ R) ≫ j = R := by
  have h' : m ≫ i.inv = (λ_ s₂).inv ≫ e ▷ s₂ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h', tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hL,
    ← whisker_exchange_assoc, hj, leftUnitor_naturality, Iso.inv_hom_id_assoc]

end Slots

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  Canon.prodBraidedCategory

variable {k : Type u} [Field k] {A A' AA B B' BB : BrTensCat k} {C : CentralAlg A B}
  {C' : CentralAlg A' B'} {PA : BrTensCat.Product A A' AA} {PB : BrTensCat.Product B B' BB}

section Move

variable {T : TensCat k} {F F' : AA.carrier × BB.bop.carrier ⥤ Center T.carrier} [F.Monoidal]
  [F'.Monoidal] {hb : TensorCat.IsProdBraided F} {hb' : TensorCat.IsProdBraided F'}
  {hc : IsCocontinuousBilinear k (Functor.curry.obj (F ⋙ Center.forget T.carrier))}
  {hc' : IsCocontinuousBilinear k (Functor.curry.obj (F' ⋙ Center.forget T.carrier))}

/-- Presentations of products move along monoidal isomorphisms of the central functor. -/
noncomputable def move (e : F ≅ F') (he : NatTrans.IsMonoidal e.hom)
    (P : CentralAlg.Product C C' PA PB ⟨T, F, hb, hc⟩) :
    CentralAlg.Product C C' PA PB ⟨T, F', hb', hc'⟩ where
  toProduct := P.toProduct
  centralIso p p' := P.centralIso p p' ≪≫ (Center.forget T.carrier).mapIso (e.app _)
  centralIso_naturality f f' := by
    have h := congrArg Center.Hom.f (e.hom.naturality (Prod.mkHom
      (PA.functor.map (Prod.mkHom f.1 f'.1)) (PB.functor.map (Prod.mkHom f.2 f'.2))))
    change _ ≫ (P.centralIso _ _).hom ≫ _ = ((P.centralIso _ _).hom ≫ _) ≫ _
    rw [← Category.assoc, P.centralIso_naturality f f', Category.assoc, Category.assoc]
    exact congrArg _ h
  centralIso_tensor p q p' q' := by
    have h : (μ F _ _).f ≫ (e.hom.app _).f =
        ((e.hom.app (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).f ⊗ₘ
          (e.hom.app (PA.functor.obj (q.1, q'.1), PB.functor.obj (q.2, q'.2))).f) ≫
            (μ F' _ _).f := congrArg Center.Hom.f (he.tensor _ _)
    have h' : (F.map _).f ≫ (e.hom.app _).f = (e.hom.app _).f ≫ (F'.map _).f :=
      congrArg Center.Hom.f (e.hom.naturality (Prod.mkHom
        (μ PA.functor (p.1, p'.1) (q.1, q'.1)) (μ PB.functor (p.2, p'.2) (q.2, q'.2))))
    have hP := congrArg (· ≫ (e.hom.app (PA.functor.obj (p.1 ⊗ q.1, p'.1 ⊗ q'.1),
      PB.functor.obj (p.2 ⊗ q.2, p'.2 ⊗ q'.2))).f) (P.centralIso_tensor p q p' q')
    simp only [Category.assoc] at hP
    refine hP.trans ?_
    erw [Category.assoc, h', reassoc_of% h, Category.assoc]
    exact tensorHom_comp_tensorHom_assoc (C := T.carrier) _ _ _ _ _
  centralIso_unit := by
    have h : (ε F).f ≫ (e.hom.app _).f = (ε F').f := congrArg Center.Hom.f he.unit
    have h' : (F.map _).f ≫ (e.hom.app _).f = (e.hom.app _).f ≫ (F'.map _).f :=
      congrArg Center.Hom.f (e.hom.naturality (Prod.mkHom (ε PA.functor) (ε PB.functor)))
    have hP := congrArg (· ≫ (e.hom.app (PA.functor.obj (𝟙_ _, 𝟙_ _),
      PB.functor.obj (𝟙_ _, 𝟙_ _))).f) P.centralIso_unit
    simp only [Category.assoc] at hP
    refine hP.trans ?_
    erw [Category.assoc, h']
    exact (reassoc_of% h) _
  centralIso_halfBraiding p p' c c' := by
    have h := (e.hom.app (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).comm
      (P.toProduct.functor.obj (c, c'))
    have hP := congrArg (· ≫ _ ◁ (e.hom.app (PA.functor.obj (p.1, p'.1),
      PB.functor.obj (p.2, p'.2))).f) (P.centralIso_halfBraiding p p' c c')
    simp only [Category.assoc] at hP
    refine Eq.trans ?_ (hP.trans ?_)
    · rw [← h]
      exact comp_whiskerRight_assoc (C := T.carrier) _ _ _ _
    · exact congrArg (_ ≫ _ ≫ _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm

end Move

variable {E : CentralAlg AA BB}

/-- A product in the sense of the proofs as an official one. -/
noncomputable def back
    (π : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') (alg E)) :
    CentralAlg.Product C C' PA PB E :=
  move (prodSectIso E.functor) (PrTensorLemmas.isMonoidal_prodSectIso E.functor
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) E.isProdBraided) (algProductBack π)

/-- A presentation of a product is given by that of the tensor categories and its comparison. -/
theorem product_ext {P P' : CentralAlg.Product C C' PA PB E} (h : P.toProduct = P'.toProduct)
    (hc : HEq P.centralIso P'.centralIso) : P = P' := by
  cases P
  cases P'
  cases h
  cases hc
  rfl

/-- A product in the sense of the proofs is given by that of the tensor categories and the two
comparisons of central functors. -/
theorem centralAlgebraProduct_ext
    {π π' : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') (alg E)}
    (h : π.toTensorCatProduct = π'.toTensorCatProduct) (hl : HEq π.leftIso π'.leftIso)
    (hr : HEq π.rightIso π'.rightIso) : π = π' := by
  cases π
  cases π'
  cases h
  cases hl
  cases hr
  rfl

/-- The comparison on pairs is determined by those on the two factors. -/
theorem back_algProduct (P : CentralAlg.Product C C' PA PB E) : back (algProduct P) = P := by
  refine product_ext rfl (heq_of_eq (funext fun p => funext fun p' => Iso.ext ?_))
  have h : (centralPairIso (algProduct P) p p').hom.f =
      ((slotIsoLeft P (p.1, p'.1)).hom ⊗ₘ (slotIsoRight P (p.2, p'.2)).hom) ≫
        μ P.toProduct.functor ((C.left.obj p.1).1, (C'.left.obj p'.1).1)
          ((C.right.obj p.2).1, (C'.right.obj p'.2).1) ≫
          P.toProduct.functor.map (Prod.mkHom ((prodSectIso C.functor).hom.app p).f
            ((prodSectIso C'.functor).hom.app p').f) := by
    change _ ≫ (μ P.toProduct.functor (_, _) (_, _) ≫ P.toProduct.functor.map (𝟙 _)) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  refine (Iso.inv_comp_eq ((Canon.DrinfeldCenter.forget _).mapIso
    (centralPairIso (algProduct P) p p')) (f := ((prodSectIso E.functor).hom.app
      (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).f)
    (g := (P.centralIso p p').hom)).2 ?_
  refine Eq.trans ?_ (congrArg (· ≫ (P.centralIso p p').hom) h.symm)
  refine ((Iso.inv_comp_eq (tensorIso (slotIsoLeft P (p.1, p'.1)) (slotIsoRight P (p.2, p'.2)))).1
    (slots_comp_prodSectIso P p p')).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The comparisons on the two factors are the restrictions of the one on pairs. -/
theorem algProduct_back
    (π : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') (alg E)) :
    algProduct (back π) = π := by
  let _ := π.toTensorCatProduct.monoidal
  have hε {X Y : BrTensCat k} (Z : CentralAlg X Y) :
      𝟙 _ ≫ (ε Z.functor).f ≫ (Z.functor.map (𝟙 _)).f = (ε Z.functor).f := by
    rw [CategoryTheory.Functor.map_id, Center.id_f, Category.id_comp, Category.comp_id]
  have hL : ((ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PA.functor) (𝟙 _))).f) ≫
      π.leftIso.hom.app (𝟙_ _) =
        ε π.box ≫ π.box.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) := by
    have e := π.leftIso_isMonoidal.unit
    change ((𝟙 _ ≫ (ε E.functor).f ≫ (E.functor.map (𝟙 _)).f) ≫ (E.functor.map _).f) ≫ _ =
      _ ≫ π.box.map (Prod.mkHom (𝟙 _ ≫ (ε C.functor).f ≫ (C.functor.map (𝟙 _)).f)
        (𝟙 _ ≫ (ε C'.functor).f ≫ (C'.functor.map (𝟙 _)).f)) at e
    rw [hε, hε, hε] at e
    exact e
  have hR : ((ε E.functor).f ≫ (E.functor.map (Prod.mkHom (𝟙 _) (ε PB.functor))).f) ≫
      π.rightIso.hom.app (𝟙_ _) =
        ε π.box ≫ π.box.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) := by
    have e := π.rightIso_isMonoidal.unit
    change ((𝟙 _ ≫ (ε E.functor).f ≫ (E.functor.map (𝟙 _)).f) ≫ (E.functor.map _).f) ≫ _ =
      _ ≫ π.box.map (Prod.mkHom (𝟙 _ ≫ (ε C.functor).f ≫ (C.functor.map (𝟙 _)).f)
        (𝟙 _ ≫ (ε C'.functor).f ≫ (C'.functor.map (𝟙 _)).f)) at e
    rw [hε, hε, hε] at e
    exact e
  refine centralAlgebraProduct_ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun x => ?_))))
    (heq_of_eq (Iso.ext (NatTrans.ext (funext fun y => ?_))))
  · refine Eq.trans ?_ (left_of_unit ((Center.forget E.carrier).mapIso
      ((prodSectIso E.functor).app (PA.functor.obj x, PB.functor.obj (𝟙_ _))))
      (m := (E.functor.map (Prod.mkHom (𝟙 (PA.functor.obj x)) (ε PB.functor))).f)
      (L := π.leftIso.hom.app x) (R := π.rightIso.hom.app (𝟙_ _))
      (congrArg Center.Hom.f (whiskerLeft_prodSectIso E.functor (PA.functor.obj x) (ε PB.functor)))
      hR (whiskerLeft_pair π.box (congrArg Center.Hom.f (whiskerLeft_ε C.functor x.1))
        (congrArg Center.Hom.f (whiskerLeft_ε C'.functor x.2))))
    change _ ≫ _ ≫ _ ≫ (μ π.box (_, _) (_, _) ≫ π.box.map (𝟙 _)) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  · refine Eq.trans ?_ (right_of_unit ((Center.forget E.carrier).mapIso
      ((prodSectIso E.functor).app (PA.functor.obj (𝟙_ _), PB.functor.obj y)))
      (m := (E.functor.map (Prod.mkHom (ε PA.functor) (𝟙 (PB.functor.obj y)))).f)
      (L := π.leftIso.hom.app (𝟙_ _)) (R := π.rightIso.hom.app y)
      (congrArg Center.Hom.f (whiskerRight_prodSectIso E.functor (PB.functor.obj y)
        (ε PA.functor)))
      hL (whiskerRight_pair π.box (congrArg Center.Hom.f (whiskerRight_ε C.functor y.1))
        (congrArg Center.Hom.f (whiskerRight_ε C'.functor y.2))))
    change _ ≫ _ ≫ _ ≫ (μ π.box (_, _) (_, _) ≫ π.box.map (𝟙 _)) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

/-- **Products of central algebras.**  A presentation of `E` as the product of `C` and `C'` is the
same in both versions; the functor `(c, c') ↦ c ⊠ c'` is kept, and the comparison of central
functors on pairs goes to its restrictions to the two factors. -/
theorem algProduct_bijective : Function.Bijective
    (algProduct : CentralAlg.Product C C' PA PB E → Canon.CentralAlgebraProduct (brProduct PA)
      (brProduct PB) (alg C) (alg C') (alg E)) :=
  ⟨Function.LeftInverse.injective back_algProduct,
    Function.RightInverse.surjective algProduct_back⟩

end Published3.Links.CentralProducts
