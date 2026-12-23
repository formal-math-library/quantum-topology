/-
The values on objects of a zigzag formed with another associativity functor.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.TensorCat.TC.Adjunction

/-!
# Objects of zigzags

A zigzag of an adjunction of bimodule categories is formed with an associator.  Let the value of
its unit at the unit be a sum of pure tensors, which holds for semisimple factors over an
algebraically closed field.  If another functor between the triple composites changes pure tensors
by fixed objects `sⱼ`, `tⱼ` of the middle category, then the zigzag formed with it acts on objects
as the sum of the `sⱼ ⊗ tⱼ`.
For the two regular module categories such a sum is invertible as soon as it is central, and
a functor acting on objects as an invertible object is invertible.

## Main results

* `FusionFieldTheory.Dualizable.nonempty_leftZigzag_obj_iso`,
  `FusionFieldTheory.Dualizable.nonempty_rightZigzag_obj_iso`: the two zigzags on objects.
* `FusionFieldTheory.Dualizable.nonempty_inverse_regularVect`,
  `FusionFieldTheory.Dualizable.nonempty_inverse_vectRegular`: the sums are invertible.
* `FusionFieldTheory.Dualizable.exists_inverse_of_obj_iso_actionLeft`,
  `FusionFieldTheory.Dualizable.exists_inverse_of_obj_iso_actionRight`: functors acting on
  objects as invertible objects.
* `FusionFieldTheory.Dualizable.nonempty_tensor_comm_regularVect`,
  `FusionFieldTheory.Dualizable.nonempty_tensor_comm_vectRegular`: such objects of the regular
  module categories are central.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w v u v' u'

variable {k : Type w} [Field k]

/-- An object of the left category acting on an isomorphism. -/
abbrev actionRightIso {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
    [Category.{v'} D] [MonoidalLeftAction C D] (c : C) {x y : D} (e : x ≅ y) :
    c ⊙ₗ x ≅ c ⊙ₗ y :=
  ((MonoidalLeftAction.curriedAction C D).obj c).mapIso e

/-- An object of the right category acting on an isomorphism. -/
abbrev actionLeftIso {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
    [Category.{v'} D] [MonoidalRightAction C D] {x y : D} (e : x ≅ y) (c : C) :
    x ⊙ᵣ c ≅ y ⊙ᵣ c :=
  ((MonoidalRightAction.curriedAction C D).obj c).mapIso e

/-- Acting from the right on the second factor of a pure tensor acts on the pure tensor. -/
abbrev pureTensorRightIso {A C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A C}
    {N : FinBimodCat k C D} {P : FinBimodCat k A D} (c : Composite M N P) (m : M.carrier)
    (n : N.carrier) (d : D.carrier) :
    pureTensor c m n ⊙ᵣ d ≅ pureTensor c m (n ⊙ᵣ d) :=
  Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n d

/-- Acting from the left on the first factor of a pure tensor acts on the pure tensor. -/
abbrev pureTensorLeftIso {A C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A C}
    {N : FinBimodCat k C D} {P : FinBimodCat k A D} (c : Composite M N P) (a : A.carrier)
    (m : M.carrier) (n : N.carrier) :
    a ⊙ₗ pureTensor c m n ≅ pureTensor c (a ⊙ₗ m) n :=
  Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a m

/-- The component at an object of an isomorphism of bimodule functors. -/
def objIso {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (φ : f ≅ g) (x : M.carrier) : f.toFunctor.obj x ≅ g.toFunctor.obj x where
  hom := φ.hom.1.app x
  inv := φ.inv.1.app x
  hom_inv_id := congrArg (fun t => t.1.app x) φ.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app x) φ.inv_hom_id

section Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [IsSemisimple C] {D : Type u'} [Category.{v'} D] [Preadditive D]

include k in
/-- An additive functor out of a semisimple category that takes no nonzero object to zero is
faithful. -/
theorem faithful_of_reflects_isZero (F : C ⥤ D) [F.Additive]
    (h : ∀ x : C, IsZero (F.obj x) → IsZero x) : F.Faithful := by
  suffices H : ∀ {x y : C} (f : x ⟶ y), F.map f = 0 → f = 0 from
    ⟨fun {x y} {f g} e => sub_eq_zero.1 (H (f - g) (by rw [F.map_sub, e, sub_self]))⟩
  intro x y f hf
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  -- the image is a direct summand of both ends
  let p : x ⟶ image f := factorThruImage f
  let i : image f ⟶ y := image.ι f
  have hp : Epi p := inferInstanceAs (Epi (factorThruImage f))
  have := IsSemisimple.isSplitEpi_of_epi p
  have := IsSemisimple.isSplitMono_of_mono i
  have hI : IsZero (F.obj (image f)) := by
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (F.obj (image f)) = F.map (section_ p ≫ (p ≫ i) ≫ retraction i) := by
          simp only [Category.assoc, IsSplitMono.id, Category.comp_id, IsSplitEpi.id,
            F.map_id]
      _ = 0 := by
          rw [show p ≫ i = f from image.fac f, F.map_comp, F.map_comp, hf]
          simp
  rw [← image.fac f, (h _ hI).eq_of_tgt (factorThruImage f) 0, zero_comp]

include k in
/-- A linear functor between semisimple categories is an equivalence when some linear functor
undoes it on objects, from both sides. -/
theorem isEquivalence_of_obj_iso [Linear k D] [IsLocallyFinite k D] [IsSemisimple D] (F : C ⥤ D)
    [F.Additive] [F.Linear k]
    (G : D ⥤ C) [G.Additive] [G.Linear k] (e : ∀ x, Nonempty (G.obj (F.obj x) ≅ x))
    (e' : ∀ y, Nonempty (F.obj (G.obj y) ≅ y)) : F.IsEquivalence := by
  have hF : F.Faithful := faithful_of_reflects_isZero (k := k) F fun x hx =>
    (G.map_isZero hx).of_iso (e x).some.symm
  have hG : G.Faithful := faithful_of_reflects_isZero (k := k) G fun y hy =>
    (F.map_isZero hy).of_iso (e' y).some.symm
  refine { faithful := hF, full := ⟨fun {x y} => ?_⟩, essSurj := ⟨fun y => ⟨_, e' y⟩⟩ }
  have := IsLocallyFinite.finite_hom (k := k) x y
  have := IsLocallyFinite.finite_hom (k := k) (F.obj x) (F.obj y)
  have := IsLocallyFinite.finite_hom (k := k) (G.obj (F.obj x)) (G.obj (F.obj y))
  have h₁ := LinearMap.finrank_le_finrank_of_injective
    (f := F.mapLinearMap k (X := x) (Y := y)) F.map_injective
  have h₂ := LinearMap.finrank_le_finrank_of_injective
    (f := G.mapLinearMap k (X := F.obj x) (Y := F.obj y)) G.map_injective
  have h₃ := (Linear.homCongr k (e x).some (e y).some).finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F.mapLinearMap k (X := x) (Y := y)) (by omega)).1 F.map_injective

end Equivalence

section Zigzag

variable {E : FinTensorCat.{w, w, w + 1} k}
  {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
  {P : FinBimodCat k E E} {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
  {η : regular E ⟶ P} {J : Type} [Finite J]

/-- The zigzag on the left factor formed with a functor that moves `sⱼ` and `tⱼ` into pure tensors
acts on objects as the sum of the `sⱼ ⊗ tⱼ`. -/
theorem nonempty_leftZigzag_obj_iso [HasFiniteBiproducts E.carrier] [HasFiniteBiproducts P.carrier]
    {cP : Composite M N P} {cQ : Composite N M Q}
    {X Y : FinBimodCat k E (FinTensorCat.vect k)} [HasFiniteBiproducts Y.carrier]
    {cX : Composite P M X} {cY : Composite M Q Y} {h₁ : M ⟶ X} {a θ : X ⟶ Y} {h₂ : Y ⟶ M}
    (e₁ : (Composite.leftUnit M).IsInduced cX η (𝟙 M) h₁)
    (ea : Composite.IsAssociator cP cX cQ cY a) (hz : Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 M))
    {s t : J → E.carrier}
    (hW : ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (η.toFunctor.obj (𝟙_ E.carrier) ≅ ⨁ fun i => pureTensor cP (m i) (n i)))
    (hθ : ∀ (m : M.carrier) (n : N.carrier) (x : M.carrier),
      Nonempty (θ.toFunctor.obj (pureTensor cX (pureTensor cP m n) x) ≅
        ⨁ fun j => pureTensor cY (s j ⊙ₗ m) (pureTensor cQ (n ⊙ᵣ t j) x)))
    (x : M.carrier) :
    Nonempty ((h₁ ≫ θ ≫ h₂).toFunctor.obj x ≅ (⨁ fun j => s j ⊗ t j) ⊙ₗ x) := by
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := M.carrier)
  obtain ⟨i₁, -⟩ := e₁
  obtain ⟨-, -, -, -, ia, -⟩ := ea
  obtain ⟨φ⟩ := hz
  -- the first functor tensors with the value of the unit at the unit
  let W : P.carrier := η.toFunctor.obj (𝟙_ E.carrier)
  let d : ∀ y : M.carrier, h₁.toFunctor.obj y ≅ pureTensor cX W y :=
    fun y => h₁.toFunctor.mapIso (λₗ y).symm ≪≫ i₁ (𝟙_ E.carrier) y
  obtain ⟨I, _, m, n, ⟨eW⟩⟩ := hW
  let G : P.carrier ⥤ M.carrier :=
    cX.functor.functor.flip.obj x ⋙ θ.toFunctor ⋙ h₂.toFunctor
  let T : J → P.carrier ⥤ M.carrier := fun j =>
    cX.functor.functor.flip.obj (t j ⊙ₗ x) ⋙ a.toFunctor ⋙ h₂.toFunctor ⋙
      (MonoidalLeftAction.curriedAction E.carrier M.carrier).obj (s j)
  have := h₂.isRightExactLinear.1
  have := θ.isRightExactLinear.1
  have := a.isRightExactLinear.1
  have := (cX.functor.isRightExactBilinear.2 x).1
  have : ∀ j, (cX.functor.functor.flip.obj (t j ⊙ₗ x)).Additive :=
    fun j => (cX.functor.isRightExactBilinear.2 _).1
  have : ∀ j, ((MonoidalLeftAction.curriedAction E.carrier M.carrier).obj (s j)).Additive :=
    fun j => (M.leftAction_bilinear.1 _).1
  have := (M.leftAction_bilinear.2 x).1
  obtain ⟨ψ⟩ := nonempty_iso_biproduct_of_summands G T eW fun i =>
    ⟨h₂.toFunctor.mapIso (hθ (m i) (n i) x).some ≪≫ h₂.toFunctor.mapBiproduct _ ≪≫
      biproduct.mapIso fun j =>
        h₂.toFunctor.mapIso
            ((pureTensorLeftIso cY (s j) (m i) (pureTensor cQ (n i ⊙ᵣ t j) x)).symm ≪≫
            (actionRightIso (s j)
              ((cY.functor.functor.obj (m i)).mapIso (cQ.functor.balancing (n i) (t j) x) ≪≫
                (ia (m i) (n i) (t j ⊙ₗ x)).symm))) ≪≫
          (Functor.LeftLinear.μₗIso h₂.toFunctor (s j) _).symm⟩
  exact ⟨h₂.toFunctor.mapIso (θ.toFunctor.mapIso (d x)) ≪≫ ψ ≪≫
    biproduct.mapIso (fun j => actionRightIso (s j)
      (h₂.toFunctor.mapIso (a.toFunctor.mapIso (d (t j ⊙ₗ x)).symm) ≪≫ objIso φ _) ≪≫
        (αₗ (s j) (t j) x).symm) ≪≫
    (((MonoidalLeftAction.curriedAction E.carrier M.carrier).flip.obj x).mapBiproduct _).symm⟩

/-- The zigzag on the right factor formed with a functor that moves `sⱼ` and `uⱼ` into pure
tensors acts on objects as the sum of the `sⱼ ⊗ uⱼ`. -/
theorem nonempty_rightZigzag_obj_iso [HasFiniteBiproducts E.carrier] [HasFiniteBiproducts P.carrier]
    {cP : Composite M N P} {cQ : Composite N M Q}
    {X Y : FinBimodCat k (FinTensorCat.vect k) E} [HasFiniteBiproducts Y.carrier]
    {cX : Composite N P X} {cY : Composite Q N Y} {h₁ : N ⟶ X} {a : Y ⟶ X} {a' θ : X ⟶ Y}
    {h₂ : Y ⟶ N} (e₁ : (Composite.rightUnit N).IsInduced cX (𝟙 N) η h₁)
    (ea : Composite.IsAssociator cQ cY cP cX a) (hi : Nonempty (a ≫ a' ≅ 𝟙 Y))
    (hz : Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 N)) {s t : J → E.carrier}
    (hW : ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (η.toFunctor.obj (𝟙_ E.carrier) ≅ ⨁ fun i => pureTensor cP (m i) (n i)))
    (hθ : ∀ (n : N.carrier) (m : M.carrier) (n' : N.carrier),
      Nonempty (θ.toFunctor.obj (pureTensor cX n (pureTensor cP m n')) ≅
        ⨁ fun j => pureTensor cY (pureTensor cQ n (s j ⊙ₗ m)) (n' ⊙ᵣ t j)))
    (n : N.carrier) :
    Nonempty ((h₁ ≫ θ ≫ h₂).toFunctor.obj n ≅ n ⊙ᵣ ⨁ fun j => s j ⊗ t j) := by
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := N.carrier)
  obtain ⟨i₁, -⟩ := e₁
  obtain ⟨-, -, -, -, ia, -⟩ := ea
  obtain ⟨φ⟩ := hz
  obtain ⟨χ⟩ := hi
  -- the first functor tensors with the value of the unit at the unit
  let W : P.carrier := η.toFunctor.obj (𝟙_ E.carrier)
  let d : ∀ y : N.carrier, h₁.toFunctor.obj y ≅ pureTensor cX y W :=
    fun y => h₁.toFunctor.mapIso (ρᵣ y).symm ≪≫ i₁ y (𝟙_ E.carrier)
  obtain ⟨I, _, m, n', ⟨eW⟩⟩ := hW
  let G : P.carrier ⥤ N.carrier := cX.functor.functor.obj n ⋙ θ.toFunctor ⋙ h₂.toFunctor
  let T : J → P.carrier ⥤ N.carrier := fun j =>
    cX.functor.functor.obj (n ⊙ᵣ s j) ⋙ a'.toFunctor ⋙ h₂.toFunctor ⋙
      (MonoidalRightAction.curriedAction E.carrier N.carrier).obj (t j)
  have := h₂.isRightExactLinear.1
  have := θ.isRightExactLinear.1
  have := a'.isRightExactLinear.1
  have := (cX.functor.isRightExactBilinear.1 n).1
  have : ∀ j, (cX.functor.functor.obj (n ⊙ᵣ s j)).Additive :=
    fun j => (cX.functor.isRightExactBilinear.1 _).1
  have : ∀ j, ((MonoidalRightAction.curriedAction E.carrier N.carrier).obj (t j)).Additive :=
    fun j => (N.rightAction_bilinear.1 _).1
  have := (N.rightAction_bilinear.2 n).1
  let b : ∀ (m : M.carrier) (y y' : N.carrier),
      pureTensor cY (pureTensor cQ y m) y' ≅
        a'.toFunctor.obj (pureTensor cX y (pureTensor cP m y')) := fun m y y' =>
    (objIso χ _).symm ≪≫ a'.toFunctor.mapIso (ia y m y')
  obtain ⟨ψ⟩ := nonempty_iso_biproduct_of_summands G T eW fun i =>
    ⟨h₂.toFunctor.mapIso (hθ n (m i) (n' i)).some ≪≫ h₂.toFunctor.mapBiproduct _ ≪≫
      biproduct.mapIso fun j =>
        h₂.toFunctor.mapIso
            ((pureTensorRightIso cY (pureTensor cQ n (s j ⊙ₗ m i)) (n' i) (t j)).symm ≪≫
            (actionLeftIso
              ((cY.functor.functor.mapIso (cQ.functor.balancing n (s j) (m i)).symm).app (n' i) ≪≫
                b (m i) (n ⊙ᵣ s j) (n' i)) (t j))) ≪≫
          (Functor.RightLinear.μᵣIso h₂.toFunctor _ (t j)).symm⟩
  exact ⟨h₂.toFunctor.mapIso (θ.toFunctor.mapIso (d n)) ≪≫ ψ ≪≫
    biproduct.mapIso (fun j => actionLeftIso
      (h₂.toFunctor.mapIso (a'.toFunctor.mapIso (d (n ⊙ᵣ s j)).symm) ≪≫ objIso φ _) (t j) ≪≫
        (αᵣ n (s j) (t j)).symm) ≪≫
    (((MonoidalRightAction.curriedAction E.carrier N.carrier).flip.obj n).mapBiproduct _).symm⟩

end Zigzag

section Invertible

variable {E : FinTensorCat.{w, w, w + 1} k} [HasFiniteBiproducts E.carrier]
  {J L : Type} [Finite J] [Finite L]

/-- A central sum `P` of `sⱼ ⊗ tⱼ` has an inverse when the unit is the sum of the
`(aᵢ ⊗ sⱼ) ⊗ (tⱼ ⊗ bᵢ)`. -/
theorem nonempty_inverse_of_central {s t : J → E.carrier} {a b : L → E.carrier}
    (hc : ∀ c, Nonempty (c ⊗ (⨁ fun j => s j ⊗ t j) ≅ (⨁ fun j => s j ⊗ t j) ⊗ c))
    (e : Nonempty (𝟙_ E.carrier ≅ ⨁ fun j => ⨁ fun i => (a i ⊗ s j) ⊗ (t j ⊗ b i))) :
    Nonempty ((⨁ fun j => s j ⊗ t j) ⊗ (⨁ fun i => a i ⊗ b i) ≅ 𝟙_ E.carrier) ∧
      Nonempty ((⨁ fun i => a i ⊗ b i) ⊗ (⨁ fun j => s j ⊗ t j) ≅ 𝟙_ E.carrier) := by
  let P : E.carrier := ⨁ fun j => s j ⊗ t j
  have ψ : 𝟙_ E.carrier ≅ P ⊗ ⨁ fun i => a i ⊗ b i :=
    e.some ≪≫ biproductSwap _ ≪≫
      biproduct.mapIso (fun i =>
        biproduct.mapIso (fun j => (α_ (a i) (s j) (t j ⊗ b i)) ≪≫
          whiskerLeftIso (a i) (α_ (s j) (t j) (b i)).symm ≪≫
            (α_ (a i) (s j ⊗ t j) (b i)).symm) ≪≫
        ((tensorLeft (a i) ⋙ tensorRight (b i)).mapBiproduct fun j => s j ⊗ t j).symm ≪≫
        whiskerRightIso (hc (a i)).some (b i) ≪≫ α_ _ _ _) ≪≫
      ((tensorLeft P).mapBiproduct _).symm
  exact ⟨⟨ψ.symm⟩, ⟨(hc _).some ≪≫ ψ.symm⟩⟩

/-- In the triple composite of the regular module categories `E`, `E`, `E` starting from the left
one, a central sum of the objects moved by an invertible functor is invertible. -/
theorem nonempty_inverse_regularVect {P₀ : FinBimodCat k E E}
    {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    {X Y : FinBimodCat k E (FinTensorCat.vect k)} [HasFiniteBiproducts X.carrier]
    [HasFiniteBiproducts Y.carrier] {cP : Composite (regularVect E) (vectRegular E) P₀}
    {cX : Composite P₀ (regularVect E) X} {cQ : Composite (vectRegular E) (regularVect E) Q}
    {cY : Composite (regularVect E) Q Y} {θ : X ⟶ Y} {θi : Y ⟶ X}
    (hi : Nonempty (θ ≫ θi ≅ 𝟙 X)) {s t : J → E.carrier} {s' t' : L → E.carrier}
    (hθ : ∀ a b x : E.carrier,
      Nonempty (θ.toFunctor.obj (pureTensor cX (pureTensor cP a b) x) ≅
        ⨁ fun j => pureTensor cY (s j ⊗ a : E.carrier) (pureTensor cQ (b ⊗ t j : E.carrier) x)))
    (hθi : ∀ a b x : E.carrier,
      Nonempty (θi.toFunctor.obj (pureTensor cY a (pureTensor cQ b x)) ≅
        ⨁ fun i => pureTensor cX (pureTensor cP (s' i ⊗ a : E.carrier) (b ⊗ t' i : E.carrier)) x))
    (hc : ∀ c, Nonempty (c ⊗ (⨁ fun j => s j ⊗ t j) ≅ (⨁ fun j => s j ⊗ t j) ⊗ c)) :
    Nonempty ((⨁ fun j => s j ⊗ t j) ⊗ (⨁ fun i => s' i ⊗ t' i) ≅ 𝟙_ E.carrier) ∧
      Nonempty ((⨁ fun i => s' i ⊗ t' i) ⊗ (⨁ fun j => s j ⊗ t j) ≅ 𝟙_ E.carrier) := by
  obtain ⟨G, _, hG⟩ := exists_functor_tensor cP
  obtain ⟨Φ, hΦ, hp⟩ := exists_equivalence_composite_regularVect cX
  let μ : X.carrier ⥤ E.carrier := Φ.inverse ⋙ G
  have : Φ.functor.Additive := hΦ.1
  have : Φ.inverse.Additive := inferInstance
  have hμ : ∀ a b x : E.carrier,
      Nonempty (μ.obj (pureTensor cX (pureTensor cP a b) x) ≅ a ⊗ (b ⊗ x)) := fun a b x =>
    ⟨G.mapIso (Φ.inverse.mapIso (hp _ x).some.symm ≪≫ (Φ.unitIso.app _).symm ≪≫
      pureTensorRightIso cP a b x) ≪≫ (hG _ _).some⟩
  have := θi.isRightExactLinear.1
  refine nonempty_inverse_of_central hc
    ⟨(λ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm ≪≫ (hμ _ _ _).some.symm ≪≫
      μ.mapIso ((objIso hi.some _).symm ≪≫ θi.toFunctor.mapIso (hθ _ _ _).some ≪≫
        θi.toFunctor.mapBiproduct _) ≪≫ μ.mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
      μ.mapIso (hθi _ _ _).some ≪≫ μ.mapBiproduct _ ≪≫ biproduct.mapIso fun i =>
        (hμ _ _ _).some ≪≫
          tensorIso (whiskerLeftIso (s' i) (ρ_ (s j))) (ρ_ _ ≪≫ whiskerRightIso (λ_ (t j)) _)⟩

/-- In the triple composite of the regular module categories starting from the right one, a
central sum of the objects moved by an invertible functor is invertible. -/
theorem nonempty_inverse_vectRegular {P₀ : FinBimodCat k E E}
    {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    {X Y : FinBimodCat k (FinTensorCat.vect k) E} [HasFiniteBiproducts X.carrier]
    [HasFiniteBiproducts Y.carrier] {cP : Composite (regularVect E) (vectRegular E) P₀}
    {cX : Composite (vectRegular E) P₀ X} {cQ : Composite (vectRegular E) (regularVect E) Q}
    {cY : Composite Q (vectRegular E) Y} {θ : X ⟶ Y} {θi : Y ⟶ X}
    (hi : Nonempty (θ ≫ θi ≅ 𝟙 X)) {s t : J → E.carrier} {a b : L → E.carrier}
    (hθ : ∀ n m x : E.carrier,
      Nonempty (θ.toFunctor.obj (pureTensor cX n (pureTensor cP m x)) ≅
        ⨁ fun j => pureTensor cY (pureTensor cQ n (s j ⊗ m : E.carrier)) (x ⊗ t j : E.carrier)))
    (hθi : ∀ n m x : E.carrier,
      Nonempty (θi.toFunctor.obj (pureTensor cY (pureTensor cQ n m) x) ≅
        ⨁ fun i => pureTensor cX n (pureTensor cP (a i ⊗ m : E.carrier) (x ⊗ b i : E.carrier))))
    (hc : ∀ c, Nonempty (c ⊗ (⨁ fun j => s j ⊗ t j) ≅ (⨁ fun j => s j ⊗ t j) ⊗ c)) :
    Nonempty ((⨁ fun j => s j ⊗ t j) ⊗ (⨁ fun i => a i ⊗ b i) ≅ 𝟙_ E.carrier) ∧
      Nonempty ((⨁ fun i => a i ⊗ b i) ⊗ (⨁ fun j => s j ⊗ t j) ≅ 𝟙_ E.carrier) := by
  obtain ⟨G, _, hG⟩ := exists_functor_tensor cP
  obtain ⟨Φ, hΦ, hp⟩ := exists_equivalence_composite_vectRegular cX
  let μ : X.carrier ⥤ E.carrier := Φ.inverse ⋙ G
  have : Φ.functor.Additive := hΦ.1
  have : Φ.inverse.Additive := inferInstance
  have hμ : ∀ n m x : E.carrier,
      Nonempty (μ.obj (pureTensor cX n (pureTensor cP m x)) ≅ (n ⊗ m) ⊗ x) := fun n m x =>
    ⟨G.mapIso (Φ.inverse.mapIso (hp n _).some.symm ≪≫ (Φ.unitIso.app _).symm ≪≫
      pureTensorLeftIso cP n m x) ≪≫ (hG _ _).some⟩
  have := θi.isRightExactLinear.1
  refine nonempty_inverse_of_central hc
    ⟨(ρ_ _).symm ≪≫ whiskerRightIso (ρ_ _).symm _ ≪≫ (hμ _ _ _).some.symm ≪≫
      μ.mapIso ((objIso hi.some _).symm ≪≫ θi.toFunctor.mapIso (hθ _ _ _).some ≪≫
        θi.toFunctor.mapBiproduct _) ≪≫ μ.mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
      μ.mapIso (hθi _ _ _).some ≪≫ μ.mapBiproduct _ ≪≫ biproduct.mapIso fun i =>
        (hμ _ _ _).some ≪≫
          tensorIso (λ_ _ ≪≫ whiskerLeftIso (a i) (ρ_ (s j))) (whiskerRightIso (λ_ (t j)) _)⟩

end Invertible

section Action

variable {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}

/-- A functor of a semisimple bimodule category that acts on objects as an invertible object of
the left category has an inverse up to isomorphism. -/
theorem exists_inverse_of_obj_iso_actionLeft [IsSemisimple M.carrier] (z : M ⟶ M)
    {P P' : C.carrier} (hP : Nonempty (P ⊗ P' ≅ 𝟙_ C.carrier))
    (hP' : Nonempty (P' ⊗ P ≅ 𝟙_ C.carrier))
    (hz : ∀ x, Nonempty (z.toFunctor.obj x ≅ P ⊙ₗ x)) :
    ∃ z' : M ⟶ M, Nonempty (z ≫ z' ≅ 𝟙 M) ∧ Nonempty (z' ≫ z ≅ 𝟙 M) := by
  let G : M.carrier ⥤ M.carrier :=
    (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj P'
  obtain ⟨_, _, -⟩ := z.isRightExactLinear
  obtain ⟨_, _, -⟩ := M.leftAction_bilinear.1 P'
  exact exists_inverse_of_isEquivalence z (isEquivalence_of_obj_iso (k := k) z.toFunctor G
    (fun x => ⟨actionRightIso P' (hz x).some ≪≫ (αₗ P' P x).symm ≪≫
      ((MonoidalLeftAction.curriedAction _ M.carrier).mapIso hP'.some).app x ≪≫ λₗ x⟩)
    fun x => ⟨(hz _).some ≪≫ (αₗ P P' x).symm ≪≫
      ((MonoidalLeftAction.curriedAction _ M.carrier).mapIso hP.some).app x ≪≫ λₗ x⟩)

/-- A functor of a semisimple bimodule category that acts on objects as an invertible object of
the right category has an inverse up to isomorphism. -/
theorem exists_inverse_of_obj_iso_actionRight [IsSemisimple M.carrier] (z : M ⟶ M)
    {P P' : D.carrier} (hP : Nonempty (P ⊗ P' ≅ 𝟙_ D.carrier))
    (hP' : Nonempty (P' ⊗ P ≅ 𝟙_ D.carrier))
    (hz : ∀ x, Nonempty (z.toFunctor.obj x ≅ x ⊙ᵣ P)) :
    ∃ z' : M ⟶ M, Nonempty (z ≫ z' ≅ 𝟙 M) ∧ Nonempty (z' ≫ z ≅ 𝟙 M) := by
  let G : M.carrier ⥤ M.carrier :=
    (MonoidalRightAction.curriedAction D.carrier M.carrier).obj P'
  obtain ⟨_, _, -⟩ := z.isRightExactLinear
  obtain ⟨_, _, -⟩ := M.rightAction_bilinear.1 P'
  exact exists_inverse_of_isEquivalence z (isEquivalence_of_obj_iso (k := k) z.toFunctor G
    (fun x => ⟨actionLeftIso (hz x).some P' ≪≫ (αᵣ x P P').symm ≪≫
      ((MonoidalRightAction.curriedAction _ M.carrier).mapIso hP.some).app x ≪≫ ρᵣ x⟩)
    fun x => ⟨(hz _).some ≪≫ (αᵣ x P' P).symm ≪≫
      ((MonoidalRightAction.curriedAction _ M.carrier).mapIso hP'.some).app x ≪≫ ρᵣ x⟩)

/-- An object by which a functor of the regular left module category acts is central. -/
theorem nonempty_tensor_comm_regularVect {E : FinTensorCat.{w, w, w + 1} k}
    (z : regularVect E ⟶ regularVect E) {P : E.carrier}
    (hz : ∀ x : E.carrier, Nonempty (z.toFunctor.obj x ≅ (P ⊗ x : E.carrier))) (c : E.carrier) :
    Nonempty (c ⊗ P ≅ P ⊗ c) :=
  ⟨whiskerLeftIso c ((ρ_ P).symm ≪≫ (hz (𝟙_ E.carrier)).some.symm) ≪≫
    Functor.LeftLinear.μₗIso z.toFunctor c (𝟙_ E.carrier) ≪≫ (hz _).some ≪≫
      whiskerLeftIso P (ρ_ c)⟩

/-- An object by which a functor of the regular right module category acts is central. -/
theorem nonempty_tensor_comm_vectRegular {E : FinTensorCat.{w, w, w + 1} k}
    (z : vectRegular E ⟶ vectRegular E) {P : E.carrier}
    (hz : ∀ x : E.carrier, Nonempty (z.toFunctor.obj x ≅ (x ⊗ P : E.carrier))) (c : E.carrier) :
    Nonempty (c ⊗ P ≅ P ⊗ c) := by
  let u : E.carrier := z.toFunctor.obj (𝟙_ E.carrier)
  let e : u ≅ P := (hz _).some ≪≫ λ_ P
  exact ⟨whiskerRightIso (λ_ c).symm P ≪≫ (hz _).some.symm ≪≫
    (Functor.RightLinear.μᵣIso (C := E.carrier) z.toFunctor
      (𝟙_ E.carrier : (vectRegular E).carrier) c).symm ≪≫ whiskerRightIso e c⟩

end Action

end

end FusionFieldTheory.Dualizable
