import Canon.Lemmas.DeligneProduct.BraidedExtension
import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.UnitHom
import Canon.Lemmas.TensorCat.WittRelation.CenterEmbeddings
import Canon.Lemmas.TensorCat.WittRelation.ProductExists
import Canon.TensorCat.FusionCenter

/-!
# The laws of the Deligne product of non-degenerate braided fusion categories

Over an algebraically closed field of characteristic zero the Deligne product of non-degenerate
braided fusion categories respects braided equivalences, is associative and commutative up to
braided equivalence and has the category of finite-dimensional vector spaces as unit, and the
Deligne product of two Drinfeld centres of fusion categories is such a centre.

## Main results

* `Published.WittGroup.isBraidedEquivalent_of_isProduct`: products of equivalent categories are
  equivalent.
* `Published.WittGroup.isProduct_symm`, `Published.WittGroup.isProduct_assoc`: the product is
  commutative and associative.
* `Published.WittGroup.vectorSpaces`,
  `Published.WittGroup.isBraidedEquivalent_of_isProduct_vectorSpaces`: the category of vector spaces
  is a unit.
* `Published.WittGroup.isFusionCenter_of_isProduct`: a product of Drinfeld centres is one.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.NondegenerateBraidedFusionCat

universe w v

namespace Published.WittGroup

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section Basic

variable {k : Type w} [Field k]

/-- A non-degenerate braided fusion category is a fusion category. -/
theorem isFusion_obj (C : NondegenerateBraidedFusionCat.{w, v} k) : IsFusion k C.Obj :=
  C.2.2.2.2.2.2.1

/-- A non-degenerate braided fusion category has trivial Müger centre. -/
theorem hasTrivialMugerCenter_obj (C : NondegenerateBraidedFusionCat.{w, v} k) :
    HasTrivialMugerCenter C.Obj :=
  C.2.2.2.2.2.2.2

attribute [local instance] isFusion_obj

/-- The tensor product of a non-degenerate braided fusion category is additive. -/
theorem monoidalPreadditive_obj (C : NondegenerateBraidedFusionCat.{w, v} k) :
    MonoidalPreadditive C.Obj :=
  IsMultitensor.monoidalPreadditiveB k

attribute [local instance] monoidalPreadditive_obj

/-- The tensor product of a non-degenerate braided fusion category is linear. -/
theorem monoidalLinear_obj (C : NondegenerateBraidedFusionCat.{w, v} k) : MonoidalLinear k C.Obj :=
  IsMultitensor.monoidalLinear

end Basic

attribute [local instance] isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

/-- Deligne products of braided equivalent non-degenerate braided fusion categories are braided
equivalent. -/
theorem isBraidedEquivalent_of_isProduct {k : Type w} [Field k]
    {C C' D D' P P' : NondegenerateBraidedFusionCat.{w, v} k} (hP : IsProduct C D P)
    (hP' : IsProduct C' D' P') (hC : IsBraidedEquivalent k C.Obj C'.Obj)
    (hD : IsBraidedEquivalent k D.Obj D'.Obj) : IsBraidedEquivalent k P.Obj P'.Obj := by
  obtain ⟨T, _, hT, hb⟩ := hP
  obtain ⟨T', _, hT', hb'⟩ := hP'
  obtain ⟨S, _, hS, hSb⟩ :=
    exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hT' hb' hC hD (.refl k P'.Obj)
  exact hT.isBraidedEquivalent hb hS hSb

section CharZero

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- A Deligne product of `C` and `D` is a Deligne product of `D` and `C`. -/
theorem isProduct_symm {C D P : NondegenerateBraidedFusionCat.{w, v} k} (h : IsProduct C D P) :
    IsProduct D C P := by
  obtain ⟨T, _, hT, hb⟩ := h
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := exists_braided_pair_of_isDeligneProduct k hT hb
  obtain ⟨h1, h2, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k j i (hasTrivialMugerCenter_obj D)
    (hasTrivialMugerCenter_obj C) (fun X Y => (hij Y X).symm) (hd.trans (mul_comm _ _))
  exact ⟨_, inferInstance, h1, h2⟩

/-- A Deligne product of `C ⊠ D` and `E` is a Deligne product of `C` and `D ⊠ E`. -/
theorem isProduct_assoc {C D E X Y P : NondegenerateBraidedFusionCat.{w, v} k}
    (hX : IsProduct C D X) (hP : IsProduct X E P) (hY : IsProduct D E Y) : IsProduct C Y P := by
  obtain ⟨S, _, hS, hSb⟩ := hX
  obtain ⟨U, _, hU, hUb⟩ := hP
  obtain ⟨T, _, hT, hTb⟩ := hY
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := exists_braided_pair_of_isDeligneProduct k hS hSb
  obtain ⟨a, _, _, _, b, _, _, _, hab, hd'⟩ := exists_braided_pair_of_isDeligneProduct k hU hUb
  have := IsLocallyFinite.hasFiniteBiproducts k P.Obj
  obtain ⟨F, _, _, _, hF⟩ := hT.exists_braided_extension hTb (j ⋙ a) b fun x y => hab (j.obj x) y
  -- the images of `C` and of `D ⊠ E` in the triple product centralize each other
  have hc (x : C.Obj) (y : Y.Obj) : Centralize ((i ⋙ a).obj x) (F.obj y) := by
    obtain ⟨n, d, e, p, q, hpq⟩ := hT.exists_sum_comp_eq_id y
    refine (Centralize.of_sum_comp_eq_id (fun l => F.map (p l)) (fun l => F.map (q l))
      (by simp only [← F.map_comp, ← F.map_sum, hpq, F.map_id]) fun l => ?_).symm
    exact .of_iso_left (hF (d l) (e l)).some.symm
      (((hij x (d l)).map a).symm.tensor_left (hab (i.obj x) (e l)).symm)
  obtain ⟨h1, h2, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k (i ⋙ a) F (hasTrivialMugerCenter_obj C)
    (hasTrivialMugerCenter_obj Y) hc (by rw [hd', hd, hT.FPdimCat_eq_mul, mul_assoc])
  exact ⟨_, inferInstance, h1, h2⟩

/-- A Deligne product of two Drinfeld centres of fusion categories is the Drinfeld centre of a
fusion category. -/
theorem isFusionCenter_of_isProduct {Z W P : NondegenerateBraidedFusionCat.{w, v} k}
    (hP : IsProduct Z W P) (hZ : IsFusionCenter k Z.Obj) (hW : IsFusionCenter k W.Obj) :
    IsFusionCenter k P.Obj := by
  obtain ⟨T, _, hT, hb⟩ := hP
  obtain ⟨A, _, _, _, _, _, _, hA, hZA⟩ := hZ
  obtain ⟨B, _, _, _, _, _, _, hB, hWB⟩ := hW
  obtain ⟨E, _, _, _, _, _, _, hE, S, _, hS, hSb, -⟩ := exists_fusion_center_isDeligneProduct k A B
  obtain ⟨S', _, hS', hSb'⟩ := exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hS hSb
    hZA hWB (.refl k _)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hE, hT.isBraidedEquivalent hb hS' hSb'⟩

end CharZero

section VectorSpaces

variable (k : Type v) [Field k]

/-- The finite-dimensional vector spaces over `k`, as a non-degenerate braided fusion category:
a basis of a space exhibits it as a direct sum of copies of the ground field. -/
noncomputable def vectorSpaces : NondegenerateBraidedFusionCat.{v, v} k :=
  ⟨FGModuleCat.{v} k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fgModuleCat_isFusion,
    fun V _ => ⟨_, fgModuleCatBasisBicone V, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩⟩

variable [IsAlgClosed k] [CharZero k]

/-- The category of vector spaces is the Drinfeld centre of a fusion category: it is its own
centre. -/
theorem isFusionCenter_vectorSpaces : IsFusionCenter k (vectorSpaces k).Obj := by
  have hV : IsFusion k (FGModuleCat.{v} k) := fgModuleCat_isFusion
  let _ : RigidCategory (FGModuleCat.{v} k) := IsMultitensor.rigidCategory k _
  have hZ : IsFusion k (DrinfeldCenter (FGModuleCat.{v} k)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := IsMultitensor.monoidalPreadditiveB k (C := DrinfeldCenter (FGModuleCat.{v} k))
  have := IsMultitensor.monoidalLinear (k := k) (C := DrinfeldCenter (FGModuleCat.{v} k))
  have := IsLocallyFinite.hasFiniteBiproducts k (DrinfeldCenter (FGModuleCat.{v} k))
  have h : FPdimCat k (DrinfeldCenter (FGModuleCat.{v} k)) = 1 := by
    rw [DrinfeldCenter.FPdimCat_eq_sq, FrobeniusPerron.FPdimCat_fgModuleCat, one_pow]
  exact ⟨FGModuleCat.{v} k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hV, (isBraidedEquivalent_fgModuleCat_of_unit IsFusion.unit_end
      (exists_sum_comp_eq_id_of_FPdimCat_eq_one k h)).symm⟩

variable {k}

/-- A Deligne product of the category of vector spaces and `C` is braided equivalent to `C`. -/
theorem isBraidedEquivalent_of_isProduct_vectorSpaces {C P : NondegenerateBraidedFusionCat.{v, v} k}
    (h : IsProduct (vectorSpaces k) C P) : IsBraidedEquivalent k C.Obj P.Obj := by
  obtain ⟨T, _, hT, hb⟩ := h
  obtain ⟨-, -, -, -, j, _, _, _, -, hd⟩ := exists_braided_pair_of_isDeligneProduct k hT hb
  have h1 : 𝟙 (𝟙_ P.Obj) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := P.Obj)
    exact id_nonzero _
  have := faithful_of_monoidal k j h1
  have := full_of_hasTrivialMugerCenter k j (hasTrivialMugerCenter_obj C)
    (IsTensor.unit_end (k := k) (C := P.Obj)).2
  have := essSurj_of_FPdimCat_le k j (by
    rw [hd, show FPdimCat k (vectorSpaces k).Obj = 1 from FrobeniusPerron.FPdimCat_fgModuleCat k,
      one_mul])
  have : j.IsEquivalence := { }
  exact ⟨j, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end VectorSpaces

end Published.WittGroup
