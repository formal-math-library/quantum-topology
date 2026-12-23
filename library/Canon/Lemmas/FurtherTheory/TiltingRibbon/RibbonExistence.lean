/-
The ribbon structure of the tilting modules exists over every field.
-/
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RootLaws
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.Tilting.Ribbon.RootStructure
import Canon.Lemmas.Tilting.TwistBalanced

/-!
# The ribbon structure of the tilting modules over every field

Let `C` be a Cartan datum of finite type, `L` a positive integer such that `L (x, y)` is an integer
for all weights `x`, `y`, `k` a field of any characteristic and `s` a unit of `k`, roots of unity
included.  `Tilting.IsRibbonStructure C s c θ` says that the isomorphisms `c X Y` between tilting
modules of the restricted quantum group at `q = s ^ L` are the braiding of the R-matrix and that `θ`
is the curl that they make with the pivotal structure of `K_{2ρ}`.

* `FurtherTheory.TiltingRibbon.exists_isRibbonStructure`: such `c` and `θ` exist.
* `FurtherTheory.TiltingRibbon.exists_braidedCategory_isRibbon`: `c` is the braiding of a braided
  category in which `θ` is a ribbon structure: a twist compatible with duals.
* `FurtherTheory.TiltingRibbon.hom_app_eq_rootTwist`: `θ` acts as the inverse of the ribbon element
  of the R-matrix.  When `L` is the determinant of the Cartan matrix, this is
  `QuantumGroup.RestrictedUq.twist` (`FurtherTheory.TiltingRibbon.hom_app_val`).
* `FurtherTheory.TiltingRibbon.braidedCategoryOfIsLongestWord`: the braiding of the R-matrix on
  every class of finite-dimensional representations of type 1 that contains the trivial
  representation and is closed under tensor products.
-/

universe v u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup Tilting CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} {L : ℤ} [hF : Fact C.IsFiniteType]
  [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))]
  [hH : Fact (H =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ L) Fact.out)]
  (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y)

/-- The braiding of the R-matrix as an isomorphism of representations `M ⊗ N ≅ N ⊗ M`, for
finite-dimensional representations of type 1 over any field. -/
noncomputable def braidingIso
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))}
    (hM : RestrictedUq.IsTypeOne (IsRibbonStructure.action M))
    (hN : RestrictedUq.IsTypeOne (IsRibbonStructure.action N)) {w : List I}
    (hw : C.IsLongestWord w) : M ⊗ N ≅ N ⊗ M :=
  Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.ofBijective
      (rootBraiding s (IsRibbonStructure.action M) (IsRibbonStructure.action N) w)
      (bijective_rootBraiding hF.out hL hM hN hw))
    (by
      obtain rfl := hH.out
      exact isRepHom_rootBraiding hF.out hL hM hN hw)

section Hexagon

variable {M N P : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))}
  (hM : RestrictedUq.IsTypeOne (IsRibbonStructure.action M))
  (hN : RestrictedUq.IsTypeOne (IsRibbonStructure.action N))
  (hP : RestrictedUq.IsTypeOne (IsRibbonStructure.action P)) {w : List I}
  (hw : C.IsLongestWord w)

include hL hM hN hP hw in
/-- The first hexagon identity, for finite-dimensional representations of type 1 over any field. -/
theorem rootBraiding_action_tensor_left :
    rootBraiding s (IsRibbonStructure.action (M ⊗ N)) (IsRibbonStructure.action P) w =
      (TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ
        (rootBraiding s (IsRibbonStructure.action M) (IsRibbonStructure.action P) w).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ
        (rootBraiding s (IsRibbonStructure.action N) (IsRibbonStructure.action P) w).lTensor M.V ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).toLinearMap := by
  obtain rfl := hH.out
  exact rootBraiding_tensorRep_left hF.out hL hM hN hP hw

include hL hM hN hP hw in
/-- The second hexagon identity, for finite-dimensional representations of type 1 over any
field. -/
theorem rootBraiding_action_tensor_right :
    rootBraiding s (IsRibbonStructure.action M) (IsRibbonStructure.action (N ⊗ P)) w =
      (TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ
        (rootBraiding s (IsRibbonStructure.action M) (IsRibbonStructure.action P) w).lTensor N.V ∘ₗ
        (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ
        (rootBraiding s (IsRibbonStructure.action M) (IsRibbonStructure.action N) w).rTensor P.V ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap := by
  obtain rfl := hH.out
  exact rootBraiding_tensorRep_right hF.out hL hM hN hP hw

include hL hM hw in
/-- The twist of the R-matrix on the dual of a finite-dimensional representation of type 1 over any
field is the transpose of the twist on the representation. -/
theorem rootTwist_action_rightDual :
    rootTwist s (IsRibbonStructure.action
        (Mᘁ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L)))) w =
      Module.Dual.transpose (R := k) (rootTwist s (IsRibbonStructure.action M) w) := by
  obtain rfl := hH.out
  exact rootTwist_dualRep hF.out hL hM hw

end Hexagon

/-- The braided structure of the R-matrix, along a reduced word `w` of the longest element, on a
class `P` of finite-dimensional representations of type 1 over any field that contains the trivial
representation and the tensor product of any two of its members. -/
@[instance_reducible]
noncomputable def braidedCategoryOfIsLongestWord
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))))
    [P.IsMonoidal] (hP : ∀ M, P M → RestrictedUq.IsTypeOne (IsRibbonStructure.action M))
    {w : List I} (hw : C.IsLongestWord w) :
    BraidedCategory P.FullSubcategory where
  braiding X Y := P.isoMk (braidingIso hL (hP _ X.property) (hP _ Y.property) hw)
  braiding_naturality_right X {Y Z} f := by
    obtain rfl := hH.out
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (rootBraiding_naturality
      (hP _ X.property) (hP _ Y.property) (hP _ X.property) (hP _ Z.property) w
      (Hopf.IsRepHom.id X.obj.ρ) f.hom.2))
  braiding_naturality_left {X Y} f Z := by
    obtain rfl := hH.out
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (rootBraiding_naturality
      (hP _ X.property) (hP _ Z.property) (hP _ Y.property) (hP _ Z.property) w f.hom.2
      (Hopf.IsRepHom.id Z.obj.ρ)))
  hexagon_forward X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        rootBraiding s (IsRibbonStructure.action X.obj)
          (IsRibbonStructure.action (Y.obj ⊗ Z.obj)) w) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).toLinearMap =
      ((rootBraiding s (IsRibbonStructure.action X.obj)
        (IsRibbonStructure.action Z.obj) w).lTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k Y.obj.V X.obj.V Z.obj.V).toLinearMap) ∘ₗ
          (rootBraiding s (IsRibbonStructure.action X.obj)
            (IsRibbonStructure.action Y.obj) w).rTensor Z.obj.V
    rw [rootBraiding_action_tensor_right hL (hP _ X.property) (hP _ Y.property) (hP _ Z.property)
      hw]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        rootBraiding s (IsRibbonStructure.action (X.obj ⊗ Y.obj))
          (IsRibbonStructure.action Z.obj) w) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).symm.toLinearMap =
      ((rootBraiding s (IsRibbonStructure.action X.obj)
        (IsRibbonStructure.action Z.obj) w).rTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap) ∘ₗ
          (rootBraiding s (IsRibbonStructure.action Y.obj)
            (IsRibbonStructure.action Z.obj) w).lTensor X.obj.V
    rw [rootBraiding_action_tensor_left hL (hP _ X.property) (hP _ Y.property) (hP _ Z.property) hw]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

section Tilting

variable {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L)))}
  [hT : Fact (T = IsRibbonStructure.tiltingModules C (s ^ L))]

omit [DecidableEq I] in
include hT in
/-- The tilting modules over any field are of type 1. -/
theorem isTypeOne_action_of_mem (M) (h : T M) :
    RestrictedUq.IsTypeOne (IsRibbonStructure.action M) := by
  rw [hT.out] at h
  exact h.1

/-- **The ribbon structure of the tilting modules exists over every field**, at every unit `s` and
for every positive `L` with `L (x, y)` integral on weights, for every Cartan datum of finite
type. -/
theorem exists_isRibbonStructure_of_dvd (hL : 0 < L ∧ ∀ x y, C.index ∣ L * C.scaledWeightForm x y) :
    ∃ (c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory), IsRibbonStructure C s c θ := by
  obtain ⟨w₀, hw₀⟩ := hF.out.exists_isLongestWord
  let _ := Hopf.FDRep.pivotalCategory (isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
  let _ := T.rightRigidFullSubcategory IsRibbonStructure.fact_rightDual.out
  let _ := T.pivotalFullSubcategory IsRibbonStructure.fact_rightDual.out
  let b := braidedCategoryOfIsLongestWord hL.2 T isTypeOne_action_of_mem hw₀
  refine ⟨fun X Y => β_ X Y, TensorCat.pivotalTwist T.FullSubcategory pivotalIso
    pivotalIso_naturality, ⟨hL, fun w hw X Y => ?_⟩, fun X => ?_⟩
  · have hX := isTypeOne_action_of_mem _ X.property
    have hY := isTypeOne_action_of_mem _ Y.property
    exact (IsRibbonStructure.isBraiding_iff_crossingMap hF.out hX hY hL.2 hw).2
      (rootBraiding_eq_of_isLongestWord hF.out hL.2 hX hY hw₀ hw)
  · rw [TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
    rfl

variable {c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory}

/-- Over any field the twist of the ribbon structure of the tilting modules acts on every tilting
module as the inverse of the ribbon element of the R-matrix, along every reduced word of the
longest element. -/
theorem hom_app_eq_rootTwist (h : IsRibbonStructure C s c θ) {w : List I} (hw : C.IsLongestWord w)
    (X : T.FullSubcategory) :
    (θ.hom.app X).hom.1 = rootTwist s (IsRibbonStructure.action X.obj) w := by
  obtain rfl := hH.out
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ L) hF.out
  rw [h.2 X]
  exact Hopf.FDRep.rightPartialTrace_val (isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
    X.obj (c X X).hom.hom _ (h.hom_eq_crossingMap hw X X)

/-- **The ribbon structure of the tilting modules over any field is a ribbon structure**: the
isomorphisms `c X Y` are the braiding of a braided category, so they are natural and satisfy the
hexagon laws, and `θ` is a twist for it that is compatible with duals. -/
theorem exists_braidedCategory_isRibbon (h : IsRibbonStructure C s c θ) :
    letI := T.rightRigidFullSubcategory IsRibbonStructure.fact_rightDual.out
    ∃ b : BraidedCategory T.FullSubcategory,
      (∀ X Y, @BraidedCategory.braiding _ _ _ b X Y = c X Y) ∧
        @TensorCat.IsRibbon _ _ _ b _ θ := by
  have hL := h.1.1.2
  obtain ⟨w, hw⟩ := hF.out.exists_isLongestWord
  let _ := Hopf.FDRep.pivotalCategory (isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
  let _ := T.rightRigidFullSubcategory IsRibbonStructure.fact_rightDual.out
  let _ := T.pivotalFullSubcategory IsRibbonStructure.fact_rightDual.out
  let b := braidedCategoryOfIsLongestWord hL T isTypeOne_action_of_mem hw
  have e : (fun X Y => @BraidedCategory.braiding _ _ _ b X Y) = c := by
    funext X Y
    exact Iso.ext (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (h.hom_eq_crossingMap hw X Y).symm))
  subst e
  have hθ : θ = TensorCat.pivotalTwist T.FullSubcategory pivotalIso pivotalIso_naturality := by
    ext X
    rw [h.2 X, TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
    rfl
  refine ⟨b, fun _ _ => rfl, ?_, fun X => ?_⟩
  · rw [hθ]
    exact TensorCat.isTwist_pivotalTwist _
  · apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    rw [hom_app_eq_rootTwist h hw Xᘁ]
    refine (Hopf.FDRep.rightAdjointMate_val _).trans ?_
    rw [hom_app_eq_rootTwist h hw X]
    exact (rootTwist_action_rightDual hL (isTypeOne_action_of_mem _ X.property) hw).symm

end Tilting

/-- **The ribbon structure of the tilting modules exists over every field** at `q = s ^ D`, `D` the
determinant of the Cartan matrix. -/
theorem exists_isRibbonStructure (C : CartanDatum I) [hF : Fact C.IsFiniteType] (s : kˣ)
    [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))]
    [hH : Fact (H =
      RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) Fact.out)]
    {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
    [hT : Fact (T = IsRibbonStructure.tiltingModules C (s ^ C.index))] :
    ∃ (c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory), IsRibbonStructure C s c θ :=
  exists_isRibbonStructure_of_dvd ⟨C.index_pos hF.out, fun _ _ => dvd_mul_right _ _⟩

/-- When `L` is the determinant of the Cartan matrix, the twist of the ribbon structure acts on
every tilting module as `QuantumGroup.RestrictedUq.twist`. -/
theorem hom_app_val
    [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))]
    [hH : Fact (H =
      RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) Fact.out)]
    {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
    [hT : Fact (T = IsRibbonStructure.tiltingModules C (s ^ C.index))]
    {c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory} (h : IsRibbonStructure C s c θ) {w : List I}
    (hw : C.IsLongestWord w) (X : T.FullSubcategory) :
    (θ.hom.app X).hom.1 = RestrictedUq.twist C s (IsRibbonStructure.action X.obj) w :=
  (hom_app_eq_rootTwist h hw X).trans (rootTwist_index hF.out _ hw)

end FurtherTheory.TiltingRibbon
