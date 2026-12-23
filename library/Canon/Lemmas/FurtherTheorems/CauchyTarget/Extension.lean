/-
Extension of functors and natural isomorphisms from pure tensors of a completed tensor product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.ConstantTheory.Points
import Canon.Lemmas.HandleCalculus.Dualizable.UnitScalar
import Canon.Lemmas.LinearGenerators.Basic
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Closed

/-!
# Extension from pure tensors

For pure tensors `B : CompletedBox S` on Cauchy complete `k`-linear categories and a symmetric
monoidal structure `V` by completed tensor products:

* the pure tensors `x ⊠ y` generate `C ⊗ D`, the pure tensors `(x ⊠ y) ⊠ z` generate
  `(C ⊗ D) ⊗ E`, and the generator `1` generates the unit category;
* a bilinear functor on `C × D` extends to a 1-cell out of `C ⊗ D` (`exists_hom_of_bilinear`), and
  an object of `A` to a 1-cell out of the unit category (`exists_hom_of_obj`);
* the identifications `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` are natural (`mapPure_natural`);
* natural families of isomorphisms on pure tensors extend to invertible 2-cells
  (`exists_iso_of_pure`, `exists_iso_of_pure₃`, `exists_iso_of_unit_pure`,
  `exists_iso_of_pure_unit`).
-/

universe u

open CategoryTheory Bicategory Limits HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}
  (B : CompletedBox S) {C D E A : TwoVect.{u, u, u + 1} k}

/-- The pure tensors generate the completed tensor product. -/
theorem generates_pure : GeneratesSummands fun p : Ob C × Ob D => B.pure p.1 p.2 := fun Z => by
  obtain ⟨n, X, Y, p, s, h⟩ := (B.isCompletedProduct C D).exists_retract Z
  exact ⟨n, fun i => (X i, Y i), p, s, h⟩

/-- A property of the morphisms between two pure tensors which holds for the pure tensors of
morphisms and is stable under sums holds for all of them. -/
theorem pure_induction {x x' : Ob C} {y y' : Ob D}
    {motive : (B.pure x y ⟶ B.pure x' y') → Prop} (zero : motive 0)
    (pure : ∀ (f : x ⟶ x') (g : y ⟶ y'), motive (B.pureHom f g))
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ)) (φ : B.pure x y ⟶ B.pure x' y') :
    motive φ := by
  obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv x x' y y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using zero
  | tmul f g => exact (he f g).symm ▸ pure f g
  | add s t hs ht => simpa only [map_add] using add _ _ hs ht

/-- Composition of pure tensors of morphisms is factorwise. -/
theorem pureHom_comp {x x' x'' : Ob C} {y y' y'' : Ob D} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g : y ⟶ y') (g' : y' ⟶ y'') :
    B.pureHom (f ≫ f') (g ≫ g') = B.pureHom f g ≫ B.pureHom f' g' :=
  (B.box C D).map_comp (f ×ₘ g) (f' ×ₘ g')

/-- The pure tensor of identities is the identity. -/
theorem pureHom_id (x : Ob C) (y : Ob D) : B.pureHom (𝟙 x) (𝟙 y) = 𝟙 (B.pure x y) :=
  (B.box C D).map_id (x, y)

/-- The pure tensor of morphisms is additive in the first variable. -/
theorem pureHom_add_left {x x' : Ob C} {y y' : Ob D} (f f' : x ⟶ x') (g : y ⟶ y') :
    B.pureHom (f + f') g = B.pureHom f g + B.pureHom f' g := by
  obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv x x' y y'
  rw [CompletedBox.pureHom, ← he, TensorProduct.add_tmul, map_add, he, he]

/-- The pure tensor of morphisms is additive in the second variable. -/
theorem pureHom_add_right {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g g' : y ⟶ y') :
    B.pureHom f (g + g') = B.pureHom f g + B.pureHom f g' := by
  obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv x x' y y'
  rw [CompletedBox.pureHom, ← he, TensorProduct.tmul_add, map_add, he, he]

/-- The pure tensor of morphisms is linear in the first variable. -/
theorem pureHom_smul_left {x x' : Ob C} {y y' : Ob D} (r : k) (f : x ⟶ x') (g : y ⟶ y') :
    B.pureHom (r • f) g = r • B.pureHom f g := by
  obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv x x' y y'
  rw [CompletedBox.pureHom, ← he, ← TensorProduct.smul_tmul', map_smul, he]

/-- The pure tensor of morphisms is linear in the second variable. -/
theorem pureHom_smul_right {x x' : Ob C} {y y' : Ob D} (r : k) (f : x ⟶ x') (g : y ⟶ y') :
    B.pureHom f (r • g) = r • B.pureHom f g := by
  obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv x x' y y'
  rw [CompletedBox.pureHom, ← he, TensorProduct.tmul_smul, map_smul, he]

/-- The pure tensor of zero with a morphism is zero. -/
theorem pureHom_zero_left {x x' : Ob C} {y y' : Ob D} (g : y ⟶ y') :
    B.pureHom (0 : x ⟶ x') g = 0 := by
  simpa using pureHom_smul_left B 0 (0 : x ⟶ x') g

/-- The pure tensor of a sum of morphisms in the first variable. -/
theorem pureHom_sum_left {ι : Type*} (s : Finset ι) {x x' : Ob C} {y y' : Ob D}
    (f : ι → (x ⟶ x')) (g : y ⟶ y') :
    B.pureHom (∑ i ∈ s, f i) g = ∑ i ∈ s, B.pureHom (f i) g :=
  map_sum (AddMonoidHom.mk' (fun f : x ⟶ x' => B.pureHom f g)
    fun f f' => pureHom_add_left B f f' g) f s

/-- The pure tensor of a sum of morphisms in the second variable. -/
theorem pureHom_sum_right {ι : Type*} (s : Finset ι) {x x' : Ob C} {y y' : Ob D}
    (f : x ⟶ x') (g : ι → (y ⟶ y')) :
    B.pureHom f (∑ i ∈ s, g i) = ∑ i ∈ s, B.pureHom f (g i) :=
  map_sum (AddMonoidHom.mk' (fun g : y ⟶ y' => B.pureHom f g)
    fun g g' => pureHom_add_right B f g g') g s

/-- The pure tensors of the members of two generating families generate the completed tensor
product. -/
theorem generates_pure_of {I J : Type*} {G : I → Ob C} {H : J → Ob D}
    (hG : GeneratesSummands G) (hH : GeneratesSummands H) :
    GeneratesSummands fun p : I × J => B.pure (G p.1) (H p.2) := by
  intro Z
  obtain ⟨n, j, p, s, hps⟩ := generates_pure B (C := C) (D := D) Z
  choose m₁ q₁ a₁ b₁ hab₁ using fun i => hG (j i).1
  choose m₂ q₂ a₂ b₂ hab₂ using fun i => hH (j i).2
  let eqv := Fintype.equivFin (Σ i, Fin (m₁ i) × Fin (m₂ i))
  refine ⟨_, fun l => (q₁ _ (eqv.symm l).2.1, q₂ _ (eqv.symm l).2.2),
    fun l => p (eqv.symm l).1 ≫ B.pureHom (a₁ _ (eqv.symm l).2.1) (a₂ _ (eqv.symm l).2.2),
    fun l => B.pureHom (b₁ _ (eqv.symm l).2.1) (b₂ _ (eqv.symm l).2.2) ≫ s (eqv.symm l).1, ?_⟩
  refine (eqv.symm.sum_comp fun l => (p l.1 ≫ B.pureHom (a₁ _ l.2.1) (a₂ _ l.2.2)) ≫
    B.pureHom (b₁ _ l.2.1) (b₂ _ l.2.2) ≫ s l.1).trans ?_
  rw [Fintype.sum_sigma, ← hps]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ l : Fin (m₁ i) × Fin (m₂ i), (p i ≫ B.pureHom (a₁ i l.1) (a₂ i l.2)) ≫
        B.pureHom (b₁ i l.1) (b₂ i l.2) ≫ s i
      = p i ≫ B.pureHom (∑ l, a₁ i l ≫ b₁ i l) (∑ l, a₂ i l ≫ b₂ i l) ≫ s i := by
        rw [pureHom_sum_left, Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pureHom_sum_right, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [pureHom_comp]
        simp only [Category.assoc]
    _ = p i ≫ s i := by rw [hab₁, hab₂, pureHom_id]; exact congrArg _ (Category.id_comp _)

/-- The family of all objects generates. -/
theorem generatesSummands_id : GeneratesSummands fun x : Ob C => x :=
  fun Z => ⟨1, fun _ => Z, fun _ => 𝟙 Z, fun _ => 𝟙 Z, by simp⟩

/-- The pure tensors `(x ⊠ y) ⊠ z` generate a threefold product. -/
theorem generates_pure₃ :
    GeneratesSummands fun p : (Ob C × Ob D) × Ob E => B.pure (B.pure p.1.1 p.1.2) p.2 :=
  generates_pure_of B (generates_pure B) generatesSummands_id

/-- A bilinear functor on `C × D` extends to a 1-cell out of `C ⊗ D`. -/
theorem exists_hom_of_bilinear (T : Ob C × Ob D ⥤ Ob A)
    (hT : ∀ (X X' : Ob C) (Y Y' : Ob D),
      ∃ b : TensorProduct k (X ⟶ X') (Y ⟶ Y') →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    ∃ F : S.tensorObj C D ⟶ A, Nonempty (B.box C D ⋙ linFunctor F ≅ T) := by
  have : HasFiniteBiproducts (Ob A) := (toLinCat A).isCauchyComplete.toHasFiniteBiproducts
  have : IsIdempotentComplete (Ob A) := (toLinCat A).isCauchyComplete.toIsIdempotentComplete
  choose b hb using hT
  choose e he using (B.isCompletedProduct C D).exists_homEquiv
  let L : TensorCat.LinearProduct k (Ob C) (Ob D) ⥤ Ob (S.tensorObj C D) :=
    { obj := fun p => B.pure p.1 p.2
      map := fun {p q} t => e p.1 q.1 p.2 q.2 t
      map_id := fun p => (he _ _ _ _ (𝟙 p.1) (𝟙 p.2)).trans ((B.box C D).map_id _)
      map_comp := fun {p q r} s t =>
        TensorCat.map_map₂_comp_of_tmul (e _ _ _ _).toLinearMap (he _ _ _ _)
          (e _ _ _ _).toLinearMap (he _ _ _ _) (e _ _ _ _).toLinearMap (he _ _ _ _) s t }
  have : L.Additive := ⟨fun {p q s t} => (e p.1 q.1 p.2 q.2).map_add s t⟩
  have : L.Linear k := ⟨fun {p q} s a => (e p.1 q.1 p.2 q.2).map_smul a s⟩
  have : L.Full := ⟨fun {p q} φ => ⟨(e p.1 q.1 p.2 q.2).symm φ,
    (e _ _ _ _).apply_symm_apply φ⟩⟩
  have : L.Faithful := ⟨fun {p q} _ _ h => (e p.1 q.1 p.2 q.2).injective h⟩
  let T' : TensorCat.LinearProduct k (Ob C) (Ob D) ⥤ Ob A :=
    { obj := fun p => T.obj (p.1, p.2)
      map := fun {p q} t => b p.1 q.1 p.2 q.2 t
      map_id := fun p => (hb _ _ _ _ (𝟙 p.1) (𝟙 p.2)).trans (T.map_id _)
      map_comp := fun {p q r} s t =>
        TensorCat.map_map₂_comp_of_tmul (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _) (hb _ _ _ _)
          (b _ _ _ _) (hb _ _ _ _) s t }
  have : T'.Additive := ⟨fun {p q s t} => (b p.1 q.1 p.2 q.2).map_add s t⟩
  have : T'.Linear k := ⟨fun {p q} s a => (b p.1 q.1 p.2 q.2).map_smul a s⟩
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_functor_extension (k := k) L (fun Z => by
    obtain ⟨n, X, Y, p, s, h⟩ := (B.isCompletedProduct C D).exists_retract Z
    exact ⟨n, fun j => (X j, Y j), p, s, h⟩) T'
  refine ⟨homMk F, ⟨NatIso.ofComponents (fun p => i.app p) fun {p q} f => ?_⟩⟩
  have h1 := i.hom.naturality (X := p) (Y := q) (TensorCat.LinearProduct.homMk f.1 f.2)
  have h2 : L.map (TensorCat.LinearProduct.homMk (p := p) (q := q) f.1 f.2) =
      (B.box C D).map f := he p.1 q.1 p.2 q.2 f.1 f.2
  exact ((congrArg (fun t => F.map t ≫ i.hom.app q) h2).symm.trans h1).trans
    (congrArg (i.hom.app p ≫ ·) (hb _ _ _ _ f.1 f.2))

/-- A natural family of isomorphisms at the pure tensors extends to an invertible 2-cell. -/
theorem exists_iso_of_pure {F F' : S.tensorObj C D ⟶ A}
    (τ : ∀ x y, (linFunctor F).obj (B.pure x y) ≅ (linFunctor F').obj (B.pure x y))
    (nat : ∀ {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y'),
      (linFunctor F).map (B.pureHom f g) ≫ (τ x' y').hom =
        (τ x y).hom ≫ (linFunctor F').map (B.pureHom f g)) :
    ∃ η : F ≅ F', ∀ x y, appIso η (B.pure x y) = τ x y := by
  obtain ⟨η, hη⟩ := (generates_pure B).exists_iso (F := linFunctor F) (F' := linFunctor F')
    (fun p => τ p.1 p.2) fun p q φ => by
      induction φ using pure_induction B with
      | zero => simp
      | pure f g => exact nat f g
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨homIsoMk η, fun x y => Iso.ext (hη (x, y))⟩

/-- A natural family of isomorphisms at the pure tensors `(x ⊠ y) ⊠ z` extends to an invertible
2-cell. -/
theorem exists_iso_of_pure₃ {F F' : S.tensorObj (S.tensorObj C D) E ⟶ A}
    (τ : ∀ x y z, (linFunctor F).obj (B.pure (B.pure x y) z) ≅
      (linFunctor F').obj (B.pure (B.pure x y) z))
    (nat : ∀ {x x' : Ob C} {y y' : Ob D} {z z' : Ob E} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z'),
      (linFunctor F).map (B.pureHom (B.pureHom f g) h) ≫ (τ x' y' z').hom =
        (τ x y z).hom ≫ (linFunctor F').map (B.pureHom (B.pureHom f g) h)) :
    ∃ η : F ≅ F', ∀ x y z, appIso η (B.pure (B.pure x y) z) = τ x y z := by
  obtain ⟨η, hη⟩ := (generates_pure₃ B).exists_iso (F := linFunctor F) (F' := linFunctor F')
    (fun p => τ p.1.1 p.1.2 p.2) fun p q φ => by
      induction φ using pure_induction B with
      | zero => simp
      | pure f h =>
        induction f using pure_induction B with
        | zero => simp [pureHom_zero_left]
        | pure f g => exact nat f g h
        | add φ ψ hφ hψ => simp [pureHom_add_left, Functor.map_add, hφ, hψ]
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨homIsoMk η, fun x y z => Iso.ext (hη ((x, y), z))⟩

variable (V : CompletedSymMonBicat k)

/-- The generator generates the unit category. -/
theorem generates_unitObj : GeneratesSummands fun _ : PUnit.{1} => V.unitObj := fun Z => by
  obtain ⟨n, p, s, h⟩ := V.unitObj_generates Z
  exact ⟨n, fun _ => PUnit.unit, p, s, h⟩

/-- The isomorphisms `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` are natural in `x` and `y`. -/
theorem mapPure_natural {C C' D D' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (G : D ⟶ D')
    {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    (linFunctor (V.monoidal.tensorHom F G)).map (V.box.pureHom f g) ≫
        (V.box.mapPure F G x' y').hom =
      (V.box.mapPure F G x y).hom ≫ V.box.pureHom ((linFunctor F).map f) ((linFunctor G).map g) :=
  (V.box.boxMap F G).hom.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)

/-- The inverses of the isomorphisms `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` are natural in `x` and `y`. -/
theorem mapPure_inv_natural {C C' D D' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C')
    (G : D ⟶ D') {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    V.box.pureHom ((linFunctor F).map f) ((linFunctor G).map g) ≫ (V.box.mapPure F G x' y').inv =
      (V.box.mapPure F G x y).inv ≫
        (linFunctor (V.monoidal.tensorHom F G)).map (V.box.pureHom f g) :=
  (V.box.boxMap F G).inv.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)

/-- An object of `A` is the value at the generator of a 1-cell out of the unit category. -/
theorem exists_hom_of_obj (X : Ob A) :
    ∃ e : V.monoidal.tensorUnit.unit ⟶ A, Nonempty ((linFunctor e).obj V.unitObj ≅ X) := by
  choose a ha using V.exists_smul_unitObj
  have hu : ∀ {r r' : k}, r • 𝟙 V.unitObj = r' • 𝟙 V.unitObj → r = r' :=
    fun h => (smul_id_unitObj_bijective V).1 h
  have : HasFiniteBiproducts (Ob A) := (toLinCat A).isCauchyComplete.toHasFiniteBiproducts
  have : IsIdempotentComplete (Ob A) := (toLinCat A).isCauchyComplete.toIsIdempotentComplete
  have : HasFiniteBiproducts (Ob V.monoidal.tensorUnit.unit) :=
    (toLinCat V.monoidal.tensorUnit.unit).isCauchyComplete.toHasFiniteBiproducts
  have : IsIdempotentComplete (Ob V.monoidal.tensorUnit.unit) :=
    (toLinCat V.monoidal.tensorUnit.unit).isCauchyComplete.toIsIdempotentComplete
  let L := inducedFunctor fun _ : PUnit.{u + 1} => V.unitObj
  have : L.Linear k := { map_smul := fun _ _ => rfl }
  let T : InducedCategory (Ob V.monoidal.tensorUnit.unit)
      (fun _ : PUnit.{u + 1} => V.unitObj) ⥤ Ob A :=
    { obj := fun _ => X
      map := fun f => a f.hom • 𝟙 X
      map_id := fun _ => by
        rw [InducedCategory.id_hom, show a (𝟙 V.unitObj) = 1 from hu (by rw [← ha, one_smul]),
          one_smul]
      map_comp := fun f g => by
        have h : a (f ≫ g).hom = a g.hom * a f.hom := hu (by
          rw [← ha, InducedCategory.comp_hom]
          conv_lhs => rw [ha f.hom, ha g.hom]
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm])
        rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm] }
  have : T.Additive := ⟨fun {p q f g} => by
    change a (f.hom + g.hom) • 𝟙 X = a f.hom • 𝟙 X + a g.hom • 𝟙 X
    rw [show a (f.hom + g.hom) = a f.hom + a g.hom from
      hu (by rw [← ha, add_smul, ← ha, ← ha]), add_smul]⟩
  have : T.Linear k := ⟨fun {p q} f r => by
    change a (r • f.hom) • 𝟙 X = r • a f.hom • 𝟙 X
    rw [show a (r • f.hom) = r * a f.hom from
      hu (by rw [← ha, mul_smul, ← ha]), mul_smul]⟩
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_functor_extension (k := k) L (fun Z => by
    obtain ⟨n, p, s, h⟩ := V.unitObj_generates Z
    exact ⟨n, fun _ => PUnit.unit, p, s, h⟩) T
  exact ⟨homMk F, ⟨i.app PUnit.unit⟩⟩

/-- A scalar moves from one variable of a pure tensor of morphisms to the other. -/
theorem pureHom_smul_swap {x x' : Ob C} {y y' : Ob D} (r : k) (f : x ⟶ x') (g : y ⟶ y') :
    V.box.pureHom (r • f) g = V.box.pureHom f (r • g) :=
  (pureHom_smul_left V.box r f g).trans (pureHom_smul_right V.box r f g).symm

/-- A family of isomorphisms at the pure tensors `1 ⊠ x`, natural in `x`, extends to an
invertible 2-cell. -/
theorem exists_iso_of_unit_pure {F F' : V.monoidal.tensorObj V.monoidal.tensorUnit.unit C ⟶ A}
    (τ : ∀ x, (linFunctor F).obj (V.box.pure V.unitObj x) ≅
      (linFunctor F').obj (V.box.pure V.unitObj x))
    (nat : ∀ {x x' : Ob C} (g : x ⟶ x'),
      (linFunctor F).map (V.box.pureHom (𝟙 V.unitObj) g) ≫ (τ x').hom =
        (τ x).hom ≫ (linFunctor F').map (V.box.pureHom (𝟙 V.unitObj) g)) :
    ∃ η : F ≅ F', ∀ x, appIso η (V.box.pure V.unitObj x) = τ x := by
  obtain ⟨η, hη⟩ := (generates_pure_of V.box (generates_unitObj V)
      (generatesSummands_id (C := C))).exists_iso (F := linFunctor F) (F' := linFunctor F')
    (fun p => τ p.2) fun p q φ => by
      induction φ using pure_induction V.box with
      | zero => simp
      | pure f g =>
        obtain ⟨r, rfl⟩ := V.exists_smul_unitObj f
        rw [pureHom_smul_swap]
        exact nat (r • g)
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨homIsoMk η, fun x => Iso.ext (hη (PUnit.unit, x))⟩

/-- A family of isomorphisms at the pure tensors `x ⊠ 1`, natural in `x`, extends to an
invertible 2-cell. -/
theorem exists_iso_of_pure_unit {F F' : V.monoidal.tensorObj C V.monoidal.tensorUnit.unit ⟶ A}
    (τ : ∀ x, (linFunctor F).obj (V.box.pure x V.unitObj) ≅
      (linFunctor F').obj (V.box.pure x V.unitObj))
    (nat : ∀ {x x' : Ob C} (g : x ⟶ x'),
      (linFunctor F).map (V.box.pureHom g (𝟙 V.unitObj)) ≫ (τ x').hom =
        (τ x).hom ≫ (linFunctor F').map (V.box.pureHom g (𝟙 V.unitObj))) :
    ∃ η : F ≅ F', ∀ x, appIso η (V.box.pure x V.unitObj) = τ x := by
  obtain ⟨η, hη⟩ := (generates_pure_of V.box (generatesSummands_id (C := C))
      (generates_unitObj V)).exists_iso (F := linFunctor F) (F' := linFunctor F')
    (fun p => τ p.1) fun p q φ => by
      induction φ using pure_induction V.box with
      | zero => simp
      | pure f g =>
        obtain ⟨r, rfl⟩ := V.exists_smul_unitObj g
        rw [← pureHom_smul_swap]
        exact nat (r • f)
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨homIsoMk η, fun x => Iso.ext (hη (x, PUnit.unit))⟩

end FurtherTheorems.CauchyTarget
