/-
Cells of a braided pseudomonoid in `2Vect_k` from a braided linear category.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Extension
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The cells of a braided linear category

Let `A` be a Cauchy complete `k`-linear category with a braided monoidal linear structure.

* `FurtherTheorems.CauchyTarget.BraidedCells V A`: cells on `A` in `2Vect_k` which give to `A` this
  structure: a multiplication with `m (x ⊠ y) ≅ x ⊗ y`, a unit with `e 1 ≅ 𝟙`, and invertible
  2-cells whose components at the pure tensors are the associator, the unitors and the braiding.
* `FurtherTheorems.CauchyTarget.nonempty_braidedCells`: such cells exist.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod TensorProduct

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k)

/-- The pure tensor of two isomorphisms. -/
def pureIso {C D : TwoVect.{u, u, u + 1} k} {x x' : Ob C} {y y' : Ob D} (f : x ≅ x') (g : y ≅ y') :
    V.box.pure x y ≅ V.box.pure x' y' where
  hom := V.box.pureHom f.hom g.hom
  inv := V.box.pureHom f.inv g.inv
  hom_inv_id := by rw [← pureHom_comp, f.hom_inv_id, g.hom_inv_id, pureHom_id]
  inv_hom_id := by rw [← pureHom_comp, f.inv_hom_id, g.inv_hom_id, pureHom_id]

/-- The conjugate of a composite `u ≫ v ≫ t⁻¹` by `u` and `t` is `v`. -/
theorem conj_cancel {A : Type*} [Category* A] {P R S Q : A} (u : P ≅ R) (v : R ≅ S) (t : Q ≅ S) :
    u.symm ≪≫ (u ≪≫ v ≪≫ t.symm) ≪≫ t = v := by
  ext
  simp

section Natural

variable {A : TwoVect.{u, u, u + 1} k} (m : V.monoidal.tensorObj A A ⟶ A)

/-- The images under `m` of pure tensors of morphisms compose factorwise. -/
theorem map_pureHom_comp {x x' x'' y y' y'' : Ob A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    (linFunctor m).map (V.box.pureHom f g) ≫ (linFunctor m).map (V.box.pureHom f' g') =
      (linFunctor m).map (V.box.pureHom (f ≫ f') (g ≫ g')) :=
  ((linFunctor m).map_comp _ _).symm.trans
    (congrArg (linFunctor m).map (pureHom_comp V.box f f' g g').symm)

/-- A composite `u ≫ v ≫ t⁻¹` of three isomorphisms is natural when each of them is. -/
theorem conj_natural {A : Type*} [Category* A] {P P' R R' S S' Q Q' : A} {a : P ⟶ P'} {b : Q ⟶ Q'}
    {a' : R ⟶ R'} {b' : S ⟶ S'} {u : P ≅ R} {u' : P' ≅ R'} {v : R ≅ S} {v' : R' ≅ S'} {t : Q ≅ S}
    {t' : Q' ≅ S'} (hu : a ≫ u'.hom = u.hom ≫ a') (hv : a' ≫ v'.hom = v.hom ≫ b')
    (ht : b ≫ t'.hom = t.hom ≫ b') :
    a ≫ (u' ≪≫ v' ≪≫ t'.symm).hom = (u ≪≫ v ≪≫ t.symm).hom ≫ b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hv]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, ht, Iso.inv_hom_id_assoc]

/-- The right-hand side of the associativity isomorphism is natural. -/
theorem assocTarget_natural {x x' y y' z z' : Ob A} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (linFunctor (V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)).map
        (V.box.pureHom (V.box.pureHom f g) h) ≫
      ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso
          (V.assocPure x' y' z') ≪≫ V.box.mapPure (𝟙 A) m x' (V.box.pure y' z'))).hom =
    ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso
          (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 A) m x (V.box.pure y z))).hom ≫
      (linFunctor m).map (V.box.pureHom f ((linFunctor m).map (V.box.pureHom g h))) := by
  have h2 : (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map
        ((linFunctor (V.monoidal.assocApp A A A)).map (V.box.pureHom (V.box.pureHom f g) h)) ≫
      (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map (V.assocPure x' y' z').hom ≫
        (V.box.mapPure (𝟙 A) m x' (V.box.pure y' z')).hom =
      (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map (V.assocPure x y z).hom ≫
        (V.box.mapPure (𝟙 A) m x (V.box.pure y z)).hom ≫
          V.box.pureHom f ((linFunctor m).map (V.box.pureHom g h)) := by
    rw [← CategoryTheory.Functor.map_comp_assoc, V.assocPure_natural,
      CategoryTheory.Functor.map_comp_assoc, mapPure_natural]
    rfl
  have h2' := congrArg (linFunctor m).map h2
  simp only [CategoryTheory.Functor.map_comp] at h2'
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp,
    Category.assoc]
  exact h2'

end Natural

variable (A : TwoVect.{u, u, u + 1} k) [MonoidalCategory (Ob A)] [BraidedCategory (Ob A)]

/-- Cells on `A` in `2Vect_k` which give to `A` its braided monoidal structure: the product and
the unit on the generators, and the components of the 2-cells at the pure tensors, are those of
`A`. -/
structure BraidedCells where
  /-- The multiplication. -/
  m : V.monoidal.tensorObj A A ⟶ A
  /-- The unit. -/
  e : V.monoidal.tensorUnit.unit ⟶ A
  /-- The associator cell. -/
  α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m
  /-- The left unitor cell. -/
  l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A
  /-- The right unitor cell. -/
  r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A
  /-- The braiding cell. -/
  c : m ≅ V.symmetric.braiding.bApp A A ≫ m
  /-- `x ⊗ y ≅ m (x ⊠ y)`. -/
  μ (x y : Ob A) : x ⊗ y ≅ (linFunctor m).obj (V.box.pure x y)
  μ_natural {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') :
    (f ⊗ₘ g) ≫ (μ x' y').hom = (μ x y).hom ≫ (linFunctor m).map (V.box.pureHom f g)
  /-- `𝟙 ≅ e 1`. -/
  ν : 𝟙_ (Ob A) ≅ (linFunctor e).obj V.unitObj
  assoc_pure (x y z : Ob A) :
    appIso α (V.box.pure (V.box.pure x y) z) =
      (linFunctor m).mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫
        ((linFunctor m).mapIso (pureIso V (μ x y).symm (Iso.refl z)) ≪≫ (μ (x ⊗ y) z).symm ≪≫
          α_ x y z ≪≫ μ x (y ⊗ z) ≪≫
            (linFunctor m).mapIso (pureIso V (Iso.refl x) (μ y z))) ≪≫
        ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso
          (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm
  leftUnit_pure (x : Ob A) :
    appIso l (V.box.pure V.unitObj x) =
      (linFunctor m).mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫
        ((linFunctor m).mapIso (pureIso V ν.symm (Iso.refl x)) ≪≫ (μ (𝟙_ (Ob A)) x).symm ≪≫
          λ_ x) ≪≫ (V.leftPure x).symm
  rightUnit_pure (x : Ob A) :
    appIso r (V.box.pure x V.unitObj) =
      (linFunctor m).mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫
        ((linFunctor m).mapIso (pureIso V (Iso.refl x) ν.symm) ≪≫ (μ x (𝟙_ (Ob A))).symm ≪≫
          ρ_ x) ≪≫ (V.rightPure x).symm
  braid_pure (x y : Ob A) :
    appIso c (V.box.pure x y) =
      (μ x y).symm ≪≫ (β_ x y ≪≫ μ y x) ≪≫ ((linFunctor m).mapIso (V.braidPure x y)).symm

variable [MonoidalPreadditive (Ob A)] [MonoidalLinear k (Ob A)]

/-- The cells of a braided monoidal linear structure on a Cauchy complete category exist. -/
theorem nonempty_braidedCells : Nonempty (BraidedCells V A) := by
  obtain ⟨m, ⟨i⟩⟩ := exists_hom_of_bilinear V.box (C := A) (D := A) (A := A)
    (MonoidalCategory.tensor (Ob A))
    fun X X' Y Y' => ⟨TensorProduct.lift (LinearMap.mk₂ k (fun f g => f ⊗ₘ g)
      (fun f f' g => by simp [MonoidalCategory.tensorHom_def])
      (fun a f g => by simp [MonoidalCategory.tensorHom_def])
      (fun f g g' => by simp [MonoidalCategory.tensorHom_def])
      (fun a f g => by simp [MonoidalCategory.tensorHom_def])),
      fun f g => TensorProduct.lift.tmul f g⟩
  let mf {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') := (linFunctor m).map (V.box.pureHom f g)
  let μ : ∀ x y : Ob A, x ⊗ y ≅ (linFunctor m).obj (V.box.pure x y) := fun x y =>
    (i.app (x, y)).symm
  have μn : ∀ {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y'),
      (f ⊗ₘ g) ≫ (μ x' y').hom = (μ x y).hom ≫ mf f g :=
    fun {x x' y y'} f g => i.inv.naturality (X := (x, y)) (Y := (x', y')) (f ×ₘ g)
  have μn' : ∀ {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y'),
      mf f g ≫ (μ x' y').inv = (μ x y).inv ≫ (f ⊗ₘ g) := fun f g => by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, μn]
  obtain ⟨e, ⟨ν⟩⟩ := exists_hom_of_obj V (A := A) (𝟙_ (Ob A))
  obtain ⟨α, hα⟩ := exists_iso_of_pure₃ V.box
    (F := V.monoidal.tensorHom m (𝟙 A) ≫ m)
    (F' := V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (fun x y z => (linFunctor m).mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫
      ((linFunctor m).mapIso (pureIso V (μ x y).symm (Iso.refl z)) ≪≫ (μ (x ⊗ y) z).symm ≪≫
        α_ x y z ≪≫ μ x (y ⊗ z) ≪≫ (linFunctor m).mapIso (pureIso V (Iso.refl x) (μ y z))) ≪≫
      ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso
        (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm)
    fun {x x' y y' z z'} f g h => by
      refine conj_natural (a' := mf (mf f g) h)
        (b' := mf f (mf g h)) ?_ ?_ (assocTarget_natural V m f g h)
      · exact (((linFunctor m).map_comp _ _).symm.trans (congrArg (linFunctor m).map
          (mapPure_natural V m (𝟙 A) (V.box.pureHom f g) h))).trans ((linFunctor m).map_comp _ _)
      · simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, pureIso,
          Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, μn', Category.comp_id, ← Category.id_comp h,
          ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp]
        rw [reassoc_of% μn', associator_naturality_assoc, reassoc_of% μn, map_pureHom_comp,
          μn, Category.comp_id, map_pureHom_comp, Category.id_comp]
  obtain ⟨l, hl⟩ := exists_iso_of_unit_pure V (F := V.monoidal.tensorHom e (𝟙 A) ≫ m)
    (F' := V.monoidal.tensorUnit.lApp A)
    (fun x => (linFunctor m).mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫
      ((linFunctor m).mapIso (pureIso V ν (Iso.refl x)) ≪≫ (μ (𝟙_ (Ob A)) x).symm ≪≫ λ_ x) ≪≫
        (V.leftPure x).symm)
    fun {x x'} g => by
      refine conj_natural (a' := mf (𝟙 _) g) (b' := g) ?_ ?_ (V.leftPure_natural g)
      · refine ((((linFunctor m).map_comp _ _).symm.trans (congrArg (linFunctor m).map
          (mapPure_natural V e (𝟙 A) (𝟙 V.unitObj) g))).trans ((linFunctor m).map_comp _ _)).trans
            ?_
        rw [(linFunctor e).map_id]
        rfl
      · simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, pureIso,
          Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, Category.id_comp, Category.comp_id,
          ← Category.comp_id ν.hom, ← Category.id_comp g, ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp, Category.comp_id]
        rw [reassoc_of% μn', id_tensorHom, MonoidalCategory.leftUnitor_naturality]
  obtain ⟨r, hr⟩ := exists_iso_of_pure_unit V (F := V.monoidal.tensorHom (𝟙 A) e ≫ m)
    (F' := V.monoidal.tensorUnit.rApp A)
    (fun x => (linFunctor m).mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫
      ((linFunctor m).mapIso (pureIso V (Iso.refl x) ν) ≪≫ (μ x (𝟙_ (Ob A))).symm ≪≫ ρ_ x) ≪≫
        (V.rightPure x).symm)
    fun {x x'} g => by
      refine conj_natural (a' := mf g (𝟙 _)) (b' := g) ?_ ?_ (V.rightPure_natural g)
      · refine ((((linFunctor m).map_comp _ _).symm.trans (congrArg (linFunctor m).map
          (mapPure_natural V (𝟙 A) e g (𝟙 V.unitObj)))).trans ((linFunctor m).map_comp _ _)).trans
            ?_
        rw [(linFunctor e).map_id]
        rfl
      · simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, pureIso,
          Iso.refl_hom, Category.assoc]
        rw [← Category.assoc, map_pureHom_comp, Category.id_comp, Category.comp_id,
          ← Category.comp_id ν.hom, ← Category.id_comp g, ← map_pureHom_comp]
        simp only [Category.assoc, Category.id_comp, Category.comp_id]
        rw [reassoc_of% μn', tensorHom_id, MonoidalCategory.rightUnitor_naturality]
  obtain ⟨c, hc⟩ := exists_iso_of_pure V.box (F := m)
    (F' := V.symmetric.braiding.bApp A A ≫ m)
    (fun x y => (μ x y).symm ≪≫ (β_ x y ≪≫ μ y x) ≪≫ ((linFunctor m).mapIso (V.braidPure x y)).symm)
    fun {x x' y y'} f g => conj_natural (μn' f g)
      (by simp only [Iso.trans_hom, Category.assoc]
          rw [BraidedCategory.braiding_naturality_assoc, μn])
      ((((linFunctor m).map_comp _ _).symm.trans (congrArg (linFunctor m).map
        (V.braidPure_natural f g))).trans ((linFunctor m).map_comp _ _))
  exact ⟨{ m := m, e := e, α := α, l := l, r := r, c := c, μ := μ, μ_natural := μn, ν := ν.symm
           assoc_pure := hα, leftUnit_pure := hl, rightUnit_pure := hr, braid_pure := hc }⟩

variable {V A}

omit [MonoidalPreadditive (Ob A)] [MonoidalLinear k (Ob A)]

namespace BraidedCells

variable (K : BraidedCells V A)

/-- A product of morphisms is the tensor product of `A`, read through `μ`. -/
theorem map_pureHom_eq {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') :
    (linFunctor K.m).map (V.box.pureHom f g) = (K.μ x y).inv ≫ (f ⊗ₘ g) ≫ (K.μ x' y').hom := by
  rw [K.μ_natural, Iso.inv_hom_id_assoc]

/-- The component of the associator cell, between the identifications of its ends, is the associator
of `A`, read through `μ`. -/
theorem assoc_conj (x y z : Ob A) :
    (linFunctor K.m).mapIso (V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z).symm ≪≫
        appIso K.α (V.box.pure (V.box.pure x y) z) ≪≫
        (linFunctor K.m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) K.m)).mapIso
          (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)) =
      (linFunctor K.m).mapIso (pureIso V (K.μ x y).symm (Iso.refl z)) ≪≫ (K.μ (x ⊗ y) z).symm ≪≫
        α_ x y z ≪≫ K.μ x (y ⊗ z) ≪≫
          (linFunctor K.m).mapIso (pureIso V (Iso.refl x) (K.μ y z)) := by
  rw [K.assoc_pure]
  exact conj_cancel ((linFunctor K.m).mapIso (V.box.mapPure K.m (𝟙 A) _ z)) _ _

/-- The component of the left unit cell, between the identifications of its ends, is the left unitor
of `A`, read through `μ` and `ν`. -/
theorem leftUnit_conj (x : Ob A) :
    (linFunctor K.m).mapIso (V.box.mapPure K.e (𝟙 A) V.unitObj x).symm ≪≫
        appIso K.l (V.box.pure V.unitObj x) ≪≫ V.leftPure x =
      (linFunctor K.m).mapIso (pureIso V K.ν.symm (Iso.refl x)) ≪≫ (K.μ (𝟙_ (Ob A)) x).symm ≪≫
        λ_ x := by
  rw [K.leftUnit_pure]
  exact conj_cancel ((linFunctor K.m).mapIso (V.box.mapPure K.e (𝟙 A) V.unitObj x)) _ _

/-- The component of the right unit cell, between the identifications of its ends, is the right
unitor of `A`, read through `μ` and `ν`. -/
theorem rightUnit_conj (x : Ob A) :
    (linFunctor K.m).mapIso (V.box.mapPure (𝟙 A) K.e x V.unitObj).symm ≪≫
        appIso K.r (V.box.pure x V.unitObj) ≪≫ V.rightPure x =
      (linFunctor K.m).mapIso (pureIso V (Iso.refl x) K.ν.symm) ≪≫ (K.μ x (𝟙_ (Ob A))).symm ≪≫
        ρ_ x := by
  rw [K.rightUnit_pure]
  exact conj_cancel ((linFunctor K.m).mapIso (V.box.mapPure (𝟙 A) K.e x V.unitObj)) _ _

/-- The component of the braiding cell, followed by the identification of its end, is the braiding
of `A`, read through `μ`. -/
theorem braid_conj (x y : Ob A) :
    appIso K.c (V.box.pure x y) ≪≫ (linFunctor K.m).mapIso (V.braidPure x y) =
      (K.μ x y).symm ≪≫ β_ x y ≪≫ K.μ y x := by
  rw [K.braid_pure]
  ext
  simp

/-- The associator of `A` is the isomorphism which the associator cell gives. -/
theorem associator_comp (x y z : Ob A) :
    (α_ x y z).hom ≫ (K.μ x (y ⊗ z)).hom ≫
        (linFunctor K.m).map (V.box.pureHom (𝟙 x) (K.μ y z).hom) =
      (K.μ (x ⊗ y) z).hom ≫ (linFunctor K.m).map (V.box.pureHom (K.μ x y).hom (𝟙 z)) ≫
        ((linFunctor K.m).mapIso (V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z).symm ≪≫
          appIso K.α (V.box.pure (V.box.pure x y) z) ≪≫
          (linFunctor K.m).mapIso ((linFunctor (V.monoidal.tensorHom (𝟙 A) K.m)).mapIso
            (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 A) K.m x (V.box.pure y z))).hom := by
  rw [K.assoc_conj]
  simp [pureIso, K.map_pureHom_eq]

/-- The left unitor of `A` is the isomorphism which the left unit cell gives. -/
theorem leftUnitor_eq (x : Ob A) :
    (λ_ x).hom = (K.μ (𝟙_ (Ob A)) x).hom ≫
      (linFunctor K.m).map (V.box.pureHom K.ν.hom (𝟙 x)) ≫
        ((linFunctor K.m).mapIso (V.box.mapPure K.e (𝟙 A) V.unitObj x).symm ≪≫
          appIso K.l (V.box.pure V.unitObj x) ≪≫ V.leftPure x).hom := by
  rw [K.leftUnit_conj]
  simp [pureIso, K.map_pureHom_eq]

/-- The right unitor of `A` is the isomorphism which the right unit cell gives. -/
theorem rightUnitor_eq (x : Ob A) :
    (ρ_ x).hom = (K.μ x (𝟙_ (Ob A))).hom ≫
      (linFunctor K.m).map (V.box.pureHom (𝟙 x) K.ν.hom) ≫
        ((linFunctor K.m).mapIso (V.box.mapPure (𝟙 A) K.e x V.unitObj).symm ≪≫
          appIso K.r (V.box.pure x V.unitObj) ≪≫ V.rightPure x).hom := by
  rw [K.rightUnit_conj]
  simp [pureIso, K.map_pureHom_eq]

/-- The braiding of `A` is the isomorphism which the braiding cell gives. -/
theorem braiding_comp (x y : Ob A) :
    (β_ x y).hom ≫ (K.μ y x).hom = (K.μ x y).hom ≫
      (appIso K.c (V.box.pure x y) ≪≫ (linFunctor K.m).mapIso (V.braidPure x y)).hom := by
  rw [K.braid_conj]
  simp

end BraidedCells

end FurtherTheorems.CauchyTarget
