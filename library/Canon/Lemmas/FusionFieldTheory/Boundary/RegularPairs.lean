/-
Pairs of lines in the product of graded vector spaces with the opposite category.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularInvariants
import Canon.Lemmas.TensorCat.ActionFixedPoint
import Canon.Lemmas.TensorCat.ZeroBimodule

/-!
# Pairs of lines

Let `E = C ⊠ Cᵐᵒᵖ` for `C = Vec_G^ω`. Pairs of lines are invertible. An object of `E` which an
additive functor takes to a simple object is one pair, when every pair cut out of it has non-zero
image.

* `FusionFieldTheory.Boundary.nonempty_pair_tensor_inv`: the inverse of a pair.
* `FusionFieldTheory.Boundary.exists_pair_section`: a pair under every non-zero endomorphism.
* `FusionFieldTheory.Boundary.exists_iso_pair_of_simple_obj`: the criterion.
* `FusionFieldTheory.Boundary.not_isZero_pair_action`: pairs kill no object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite

open scoped MonoidalLeftAction

namespace FusionFieldTheory.Boundary

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

/-- Two pairs multiply to the pair of the products, in the opposite order in the second
degree. -/
theorem nonempty_pair_tensor (a b a' b' : G) :
    Nonempty (P.functor.obj (single k ω a, mop (single k ω b)) ⊗
      P.functor.obj (single k ω a', mop (single k ω b')) ≅
        P.functor.obj (single k ω (a * a'), mop (single k ω (b' * b)))) := by
  obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) a a'
  obtain ⟨l'⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) b' b
  exact ⟨Functor.Monoidal.μIso P.functor _ _ ≪≫ P.functor.mapIso (l.prod l'.mop)⟩

/-- The pair of the units of the degrees is the unit. -/
theorem nonempty_pair_unit_iso :
    Nonempty (P.functor.obj (single k ω 1, mop (single k ω 1)) ≅ 𝟙_ E.carrier) :=
  ⟨(Functor.Monoidal.εIso P.functor).symm⟩

/-- A pair is invertible, the inverse degrees giving its inverse. -/
theorem nonempty_pair_tensor_inv (a b : G) :
    Nonempty (P.functor.obj (single k ω a, mop (single k ω b)) ⊗
      P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)) ≅ 𝟙_ E.carrier) := by
  obtain ⟨i⟩ := nonempty_pair_tensor P a b a⁻¹ b⁻¹
  obtain ⟨j⟩ := nonempty_pair_unit_iso P
  exact ⟨i ≪≫ eqToIso (by rw [mul_inv_cancel, inv_mul_cancel]) ≪≫ j⟩

/-- A non-zero endomorphism is non-zero on some pair, between which and the object it has a
retraction. -/
theorem exists_pair_section [IsSemisimple E.carrier] {y : E.carrier} {d : y ⟶ y} (hd : d ≠ 0) :
    ∃ (a b : G) (p : y ⟶ P.functor.obj (single k ω a, mop (single k ω b)))
      (i : P.functor.obj (single k ω a, mop (single k ω b)) ⟶ y), i ≫ d ≫ p = 𝟙 _ := by
  obtain ⟨J, _, a, b, p, i, hsum⟩ := exists_sum_pairs P y
  obtain ⟨j, l, hjl⟩ : ∃ j l, i j ≫ d ≫ p l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hd ?_
    rw [← Category.comp_id d, ← Category.id_comp d, ← hsum, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Category.assoc, Category.assoc, reassoc_of% (h j l), zero_comp, comp_zero]
  have ha : a j = a l := by_contra fun h => hjl (pair_hom_eq_zero P (Or.inl h) _)
  have hb : b j = b l := by_contra fun h => hjl (pair_hom_eq_zero P (Or.inr h) _)
  let c : P.functor.obj (single k ω (a l), mop (single k ω (b l))) ⟶
      P.functor.obj (single k ω (a j), mop (single k ω (b j))) := eqToHom (by rw [ha, hb])
  obtain ⟨r, hr⟩ := exists_eq_smul_id_pair P (a l) (b l) (c ≫ i j ≫ d ≫ p l)
  have hr0 : r ≠ 0 := fun h => hjl (by
    rw [h, zero_smul] at hr
    rw [← cancel_epi c, hr, comp_zero])
  refine ⟨a l, b l, p l, r⁻¹ • (c ≫ i j), ?_⟩
  rw [Linear.smul_comp, Category.assoc, hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- **The criterion.** An object with simple image under an additive functor is one pair, when
every pair cut out of it has non-zero image. -/
theorem exists_iso_pair_of_simple_obj [IsSemisimple E.carrier] {D : Type*} [Category D]
    [Preadditive D] [HasKernels D] (F : E.carrier ⥤ D) [F.Additive] {y : E.carrier}
    [Simple (F.obj y)]
    (h : ∀ a b (p : y ⟶ P.functor.obj (single k ω a, mop (single k ω b)))
      (i : P.functor.obj (single k ω a, mop (single k ω b)) ⟶ y), i ≫ p = 𝟙 _ →
        ¬ IsZero (F.obj (P.functor.obj (single k ω a, mop (single k ω b))))) :
    ∃ a b, Nonempty (y ≅ P.functor.obj (single k ω a, mop (single k ω b))) := by
  have hy : 𝟙 y ≠ 0 := fun h0 => id_nonzero (F.obj y) (by
    rw [← F.map_id, h0, F.map_zero])
  obtain ⟨a, b, p, i, hpi⟩ := exists_pair_section P hy
  rw [Category.id_comp] at hpi
  refine ⟨a, b, ⟨p, i, by_contra fun hne => ?_, hpi⟩⟩
  obtain ⟨a', b', p', i', hpi'⟩ := exists_pair_section P (d := 𝟙 y - p ≫ i)
    fun h0 => hne (sub_eq_zero.1 h0).symm
  have : Mono (F.map i) :=
    (IsSplitMono.mk' ⟨F.map p, by rw [← F.map_comp, hpi, F.map_id]⟩).mono
  have : IsIso (F.map i) := isIso_of_mono_of_nonzero fun h0 => h a b p i hpi
    ((IsZero.iff_id_eq_zero _).2 (by rw [← F.map_id, ← hpi, F.map_comp, h0, zero_comp]))
  have he : F.map (p ≫ i) = 𝟙 _ := by
    rw [F.map_comp, ← cancel_epi (F.map i), ← Category.assoc, ← F.map_comp i p, hpi, F.map_id,
      Category.id_comp, Category.comp_id]
  refine h a' b' ((𝟙 y - p ≫ i) ≫ p') i' hpi' ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← F.map_id, ← hpi', F.map_comp, F.map_comp, F.map_sub, F.map_id, he, sub_self, zero_comp,
    comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The action of a pair kills no object. -/
theorem not_isZero_pair_action {M : FinBimodCat k E (FinTensorCat.vect k)} (a b : G) {n : M.carrier}
    (hn : ¬ IsZero n) :
    ¬ IsZero (P.functor.obj (single k ω a, mop (single k ω b)) ⊙ₗ n : M.carrier) := fun h => by
  obtain ⟨j⟩ := nonempty_pair_tensor_inv P a⁻¹ b⁻¹
  let e : E.carrier := P.functor.obj (single k ω a, mop (single k ω b))
  let e' : E.carrier := P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹))
  let j' : e' ⊗ e ≅ 𝟙_ E.carrier := eqToIso (by simp [e, e']) ≪≫ j
  exact hn ((isZero_leftAction M e' h).of_iso
    ((λₗ n).symm ≪≫ (MonoidalLeftAction.actionRight E.carrier n).mapIso j'.symm ≪≫ αₗ e' e n))

end FusionFieldTheory.Boundary
