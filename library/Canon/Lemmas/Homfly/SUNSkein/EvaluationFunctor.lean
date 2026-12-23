/-
Braided functors out of the skein categories into a linear ribbon category.
-/
import Canon.Homfly.CouponSkein
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Homfly.SkeinCategory.CrossingRelation
import Canon.Lemmas.Homfly.SUNSkein.CouponLift
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.TensorCat.FreeLinearLift
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Lemmas.TensorCat.TensorIdeal

/-!
# Evaluation functors of the skein categories

Let `X` be an object of a linear ribbon category `D` at which the three relations of the framed
HOMFLY-PT skein hold.  Then a linear braided functor of the skein category to `D` that preserves
the twists sends the upward point to `X`, up to isomorphism.  If moreover there are morphisms
`ν : 𝟙 ⟶ X^N` and `ν' : X^N ⟶ 𝟙` with `ν' ≫ ν` the quantum antisymmetriser, the skein category
with coupons has such a functor.

* `CategoryTheory.TensorIdeal.kernel`: the morphisms killed by a monoidal linear functor.
* `Homfly.exists_tangleFunctor_to`: the functor on framed tangles.
* `Homfly.SkeinCategory.exists_evaluationFunctor`: the functor of the skein category.
* `Homfly.CouponSkeinCategory.exists_evaluationFunctor`: the functor of the skein category with
  coupons.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB (FT)

noncomputable section

universe w v v' u u'

namespace CategoryTheory.TensorIdeal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {D : Type u'}
  [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
  (G : C ⥤ D) [G.Additive] [G.Linear k] [G.Monoidal]

/-- The morphisms that a linear monoidal functor sends to zero. -/
def kernel : TensorIdeal k C where
  hom X Y := LinearMap.ker (G.mapLinearMap k (X := X) (Y := Y))
  comp_mem {X Y Z α} hα β γ := by
    have h : G.map α = 0 := hα
    constructor
    · change G.map (γ ≫ α) = 0
      rw [G.map_comp, h, Limits.comp_zero]
    · change G.map (α ≫ β) = 0
      rw [G.map_comp, h, Limits.zero_comp]
  tensor_mem {X Y Z T α} hα β := by
    have h : G.map α = 0 := hα
    constructor
    · change G.map (α ⊗ₘ β) = 0
      rw [Functor.Monoidal.map_tensor, h, MonoidalPreadditive.zero_tensor]
      simp
    · change G.map (β ⊗ₘ α) = 0
      rw [Functor.Monoidal.map_tensor, h, MonoidalPreadditive.tensor_zero]
      simp

/-- Membership in the kernel. -/
theorem mem_kernel_iff {X Y : C} (f : X ⟶ Y) : f ∈ (kernel k G).hom X Y ↔ G.map f = 0 :=
  Iff.rfl

end CategoryTheory.TensorIdeal

namespace Homfly

section Transport

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] (G : C ⥤ D) [G.Additive] [G.Linear k]
  [G.Braided] {W : C} {X : D} (e : G.obj W ≅ X)

/-- The image of the power of an object is the power of an isomorphic copy of its image. -/
def powImageIso (n : ℕ) : G.obj (BraidRep.tensorPow W n) ≅ BraidRep.tensorPow X n :=
  (BraidRep.tensorPowIso G W n).symm ≪≫ BraidRep.tensorPowCongr e n

/-- A linear braided functor carries a combination of braids to the same combination. -/
theorem map_braidSumEnd (n : ℕ) (a : MonoidAlgebra k (Braid.BraidGroup n)) :
    G.map (braidSumEnd k W n a) ≫ (powImageIso G e n).hom =
      (powImageIso G e n).hom ≫ braidSumEnd k X n a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add]
    exact ((congrArg (· ≫ _) (G.map_add)).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) hf hg).trans (Preadditive.comp_add _ _ _ _ _ _).symm)))
  | single b r =>
    rw [show braidSumEnd k W n (MonoidAlgebra.single b r) = r • (BraidRep.rep W n b).hom from
        MonoidAlgebra.lift_single _ _ _,
      show braidSumEnd k X n (MonoidAlgebra.single b r) = r • (BraidRep.rep X n b).hom from
        MonoidAlgebra.lift_single _ _ _]
    have h₂ : (BraidRep.tensorPowCongr e n).inv ≫ (BraidRep.rep (G.obj W) n b).hom ≫
        (BraidRep.tensorPowCongr e n).hom = (BraidRep.rep X n b).hom :=
      congrArg Iso.hom (DFunLike.congr_fun (BraidRep.conjAut_comp_rep e n) b)
    have h₁ := congrArg Iso.hom (BraidRep.mapAutTensorPow_rep G W n b)
    rw [BraidRep.mapAutTensorPow_hom] at h₁
    rw [G.map_smul, Linear.smul_comp, Linear.comp_smul, ← h₂, ← h₁]
    simp [powImageIso]

/-- A linear braided functor carries the antisymmetriser to the antisymmetriser. -/
theorem map_antisymmetriser (x s : kˣ) (n : ℕ) :
    G.map (antisymmetriser x s W n) ≫ (powImageIso G e n).hom =
      (powImageIso G e n).hom ≫ antisymmetriser x s X n := by
  rw [antisymmetriser, antisymmetriser]
  exact ((congrArg (· ≫ _) (G.map_smul _ _)).trans ((Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg (_ • ·) (map_braidSumEnd G e n _)).trans (Linear.comp_smul _ _ _ _ _ _).symm)))

end Transport

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {θ : 𝟭 D ≅ 𝟭 D} (hθ : TensorCat.IsRibbon θ) {X : D} {x v : kˣ} {z δ : k}
  (hX : (↑x⁻¹ : k) • (β_ X X).hom - (x : k) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
  (hk : θ.hom.app X = ((x : k) * (↑v⁻¹ : k)) • 𝟙 X)
  (hd : TensorCat.ribbonDim θ X = δ • 𝟙 (𝟙_ D))

include hθ hX hk hd in
/-- **The functor on framed tangles**: a braided functor that preserves the twists, sends the
upward strand to `X` and kills the relators of the skein. -/
theorem exists_tangleFunctor_to :
    ∃ (F : FT ⥤ D) (_ : F.Braided), TensorCat.PreservesTwist F TangleB.FT.twist θ ∧
      Nonempty (F.obj (TangleB.FT.of [false]) ≅ X) ∧
      ∀ {A B : FreeLinear k FT} (f : A ⟶ B),
        f ∈ (skeinTensorIdeal k x v z δ).hom A B → (FreeLinear.lift k F).map f = 0 := by
  let _ : RigidCategory D := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hT⟩ := TangleB.FT.exists_isRibbonFunctor θ hθ (Xᘁ : D)
  let p : ExactPairing (TangleB.FT.of [true]) (TangleB.FT.of [false]) :=
    TangleB.FT.strandPairing true
  let p₁ : ExactPairing (F.obj (TangleB.FT.of [true])) (F.obj (TangleB.FT.of [false])) :=
    Functor.Monoidal.mapExactPairing F (TangleB.FT.of [true]) (TangleB.FT.of [false])
  let p₂ : ExactPairing (Xᘁ : D) X := BraidedCategory.exactPairing_swap X (Xᘁ : D)
  let p₁' : ExactPairing (Xᘁ : D) (F.obj (TangleB.FT.of [false])) := hT ▸ p₁
  let e : F.obj (TangleB.FT.of [false]) ≅ X := rightDualIso p₁' p₂
  refine ⟨F, iF, hF.2.2, ⟨e⟩, fun {A B} f hf => ?_⟩
  refine (TensorIdeal.mem_kernel_iff k (FreeLinear.lift k F) f).1
    (TensorIdeal.generate_le (I := TensorIdeal.kernel k (FreeLinear.lift k F))
      (fun A B g (hg : SkeinRelator x v z δ g) => ?_) A B hf)
  refine (TensorIdeal.mem_kernel_iff k (FreeLinear.lift k F) g).2 ?_
  have hid : ∀ Y : FreeLinear k FT, (FreeLinear.lift k F).map (𝟙 Y) = 𝟙 (F.obj Y.obj) :=
    fun Y => (FreeLinear.lift k F).map_id Y
  cases hg with
  | crossing =>
    rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      FreeLinear.lift_map_single, FreeLinear.lift_map_single, hid, sub_eq_zero]
    exact map_crossing F _ (crossing_congr e hX)
  | kink =>
    refine (Functor.map_sub _).trans (sub_eq_zero.2 ((FreeLinear.lift_map_single F _).trans
      (Eq.trans ?_ ((Functor.map_smul _ _ _).trans (congrArg (_ • ·) (hid _))).symm)))
    refine (hF.2.2 (TangleB.FT.of [false])).trans ((cancel_mono e.hom).1 ?_)
    change θ.hom.app (F.obj (TangleB.FT.of [false])) ≫ e.hom =
      (((x : k) * (↑v⁻¹ : k)) • 𝟙 (F.obj (TangleB.FT.of [false]))) ≫ e.hom
    refine (θ.hom.naturality e.hom).symm.trans ?_
    change e.hom ≫ θ.hom.app X = _
    rw [hk]
    simp
  | circle =>
    refine (Functor.map_sub _).trans (sub_eq_zero.2 ((FreeLinear.lift_map_single F _).trans
      (Eq.trans ?_ ((Functor.map_smul _ _ _).trans (congrArg (_ • ·) (hid _))).symm)))
    rw [map_circle F θ hF.2.2 e (Xᘁ : D), ← ribbonDim_of_iso θ (Iso.refl X) (Xᘁ : D), hd,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]
    rfl

include hθ hX hk hd in
/-- **The evaluation functor of the skein category.** -/
theorem SkeinCategory.exists_evaluationFunctor :
    ∃ (G : SkeinCategory k x v z δ ⥤ D) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      TensorCat.PreservesTwist G (SkeinCategory.twist x v z δ) θ ∧
        Nonempty (G.obj (SkeinCategory.obj x v z δ [false]) ≅ X) := by
  obtain ⟨F, iF, hF, ⟨e⟩, h0⟩ := exists_tangleFunctor_to hθ hX hk hd
  let I := skeinTensorIdeal k x v z δ
  let G : SkeinCategory k x v z δ ⥤ D := I.lift (FreeLinear.lift k F) h0
  let iG : G.Braided := I.liftBraided (FreeLinear.lift k F) h0
  refine ⟨G, iG, inferInstanceAs (I.lift (FreeLinear.lift k F) h0).Additive,
    inferInstanceAs ((I.lift (FreeLinear.lift k F) h0).Linear k), fun Y => ?_, ⟨e⟩⟩
  exact (FreeLinear.lift_map_single F (X := Y.as) (Y := Y.as)
    (TangleB.FT.twist.hom.app Y.as.obj)).trans (hF Y.as.obj)

omit [RightRigidCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- A combination of tangles is sent to the value of the functor that extends the one on
tangles. -/
theorem lift_map_ofTangles {N : ℕ} (F : FT ⥤ D) [F.Braided]
    (hF : ∀ X, F.map (TangleB.FT.twist.hom.app X) = θ.hom.app (F.obj X))
    (t : ∀ b, F.obj (couponSource k N b) ⟶ F.obj (couponTarget k N b))
    {A B : FreeLinear k FT} (f : A ⟶ B) :
    (FreeLinear.lift k (TensorCat.WithCoupons.lift F t hF)).map (ofTangles (N := N) f) =
      (FreeLinear.lift k F).map f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    rw [show ofTangles (N := N) (FreeLinear.single f : A ⟶ B) =
        FreeLinear.single (TensorCat.WithCoupons.inclusion.map f) from Finsupp.mapDomain_single,
      FreeLinear.lift_map_single, FreeLinear.lift_map_single]
    rfl
  | zero =>
    rw [show ofTangles (N := N) (0 : A ⟶ B) = 0 from Finsupp.mapDomain_zero, Functor.map_zero,
      Functor.map_zero]
    rfl
  | add f g hf hg =>
    rw [show ofTangles (N := N) (f + g) = ofTangles f + ofTangles g from Finsupp.mapDomain_add,
      Functor.map_add, Functor.map_add, hf, hg]
    rfl
  | smul r f hf =>
    rw [show ofTangles (N := N) (r • f) = r • ofTangles f from Finsupp.mapDomain_smul r f,
      Functor.map_smul, Functor.map_smul, hf]
    rfl

/-- **The evaluation functor of the skein category with coupons.** -/
theorem CouponSkeinCategory.exists_evaluationFunctor (hθ : TensorCat.IsRibbon θ) {N : ℕ} {s : kˣ}
    (hX : (↑x⁻¹ : k) • (β_ X X).hom - (x : k) • (β_ X X).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (X ⊗ X))
    (hk : θ.hom.app X = ((x : k) * (↑((s ^ N)⁻¹)⁻¹ : k)) • 𝟙 X)
    (hd : TensorCat.ribbonDim θ X = QuantumGroup.qInt s N • 𝟙 (𝟙_ D))
    (ν : 𝟙_ D ⟶ BraidRep.tensorPow X N) (ν' : BraidRep.tensorPow X N ⟶ 𝟙_ D)
    (hν : ν' ≫ ν = antisymmetriser x s X N) :
    ∃ (G : CouponSkeinCategory k N x s ⥤ D) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      TensorCat.PreservesTwist G (CouponSkeinCategory.twist x s) θ ∧
        Nonempty (G.obj (CouponSkeinCategory.obj x s [false]) ≅ X) := by
  obtain ⟨F, iF, hF₀, ⟨e⟩, h0⟩ := exists_tangleFunctor_to hθ hX hk hd
  have hF : ∀ X, F.map (TangleB.FT.twist.hom.app X) = θ.hom.app (F.obj X) := hF₀
  let W : FreeLinear k FT := wordObj k [false]
  let E : F.obj (couponPoints k N) ≅ BraidRep.tensorPow X N :=
    powImageIso (FreeLinear.lift k F) (W := W) e N
  let t : ∀ b, F.obj (couponSource k N b) ⟶ F.obj (couponTarget k N b) := fun b =>
    match b with
    | true => E.hom ≫ ν' ≫ ε F
    | false => η F ≫ ν ≫ E.inv
  let H := FreeLinear.lift k (TensorCat.WithCoupons.lift F t hF)
  have : H.Additive := inferInstanceAs (FreeLinear.lift k _).Additive
  have : H.Linear k := inferInstanceAs ((FreeLinear.lift k _).Linear k)
  let _ : H.Monoidal := FreeLinear.liftMonoidal (TensorCat.WithCoupons.lift F t hF)
  let _ : H.Braided := FreeLinear.liftBraided (TensorCat.WithCoupons.lift F t hF)
  let I := couponSkeinIdeal k N x s
  have hI : ∀ {A B : FreeLinear k (CouponTangle k N)} (f : A ⟶ B),
      f ∈ I.hom A B → H.map f = 0 := by
    intro A B f hf
    refine (TensorIdeal.mem_kernel_iff k H f).1
      (couponSkeinIdeal_le (I := TensorIdeal.kernel k H) (fun h => ?_) ?_ A B hf)
    · exact (lift_map_ofTangles F hF t _).trans
        (h0 _ (TensorIdeal.subset_generate _ _ _ h))
    · refine (H.map_sub).trans (sub_eq_zero.2 ?_)
      refine (FreeLinear.lift_map_single (TensorCat.WithCoupons.lift F t hF) _).trans ?_
      refine Eq.trans ?_ (lift_map_ofTangles F hF t (antisymmetriser x s W N)).symm
      refine (Functor.map_comp _ _ _).trans ?_
      change (E.hom ≫ ν' ≫ ε F) ≫ η F ≫ ν ≫ E.inv =
        (FreeLinear.lift k F).map (antisymmetriser x s W N)
      have h := map_antisymmetriser (FreeLinear.lift k F) (W := W) e x s N
      rw [← hν] at h
      refine (cancel_mono E.hom).1 (Eq.trans ?_ h.symm)
      simp only [Category.assoc, Functor.Monoidal.ε_η_assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
  let G : CouponSkeinCategory k N x s ⥤ D := I.lift H hI
  let iG : G.Braided := I.liftBraided H hI
  refine ⟨G, iG, inferInstanceAs (I.lift H hI).Additive,
    inferInstanceAs ((I.lift H hI).Linear k), fun Y => ?_, ⟨e⟩⟩
  exact (FreeLinear.lift_map_single (TensorCat.WithCoupons.lift F t hF) (X := Y.as) (Y := Y.as)
    (TensorCat.WithCoupons.twist.hom.app Y.as.obj)).trans
      (hF (TensorCat.WithCoupons.ends Y.as.obj))

end Homfly

end
