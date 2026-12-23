/-
Deligne tensor products of semisimple categories are completions by direct sums.
-/
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.TensorCat.Dual.RexDense

/-!
# Deligne tensor products of semisimple linear categories

Over an algebraically closed field let `T : C × D ⥤ E` exhibit `E` as the Deligne tensor product
of two semisimple locally finite categories.

* `FurtherTheorems.CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct`: `T` is a completion
  under finite direct sums, so that morphisms between the objects `T (x, y)` are tensors of
  morphisms and every object is a direct sum of such objects.
* `FurtherTheorems.CentreMonoidality.isFiniteAbelian_of_isDeligneProduct`: `E` is a finite linear
  abelian category when `C` and `D` are.
* `FurtherTheorems.CentreMonoidality.isRexDense_of_isDeligneProduct`: natural transformations of
  right exact functors out of `E` are determined and prescribed at the objects `T (x, y)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TensorCat CategoryTheory.Semisimple

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

section Semisimple

variable [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D]
  [IsSemisimple D]

/-- The objects `T (x, y)` for representatives `x`, `y` of the simple objects are simple, and every
object is a direct sum of them. -/
theorem exists_schur_family (hT : IsDeligneProduct k T) :
    ∃ S : TensorCat.SimpleClass C × TensorCat.SimpleClass D → E,
      (∀ p q (f : S p ⟶ S q), f = 0 ∨ IsIso f) ∧ (∀ p q, Module.Finite k (S p ⟶ S q)) ∧
        ∀ X : E, ∃ (n : ℕ) (c : Fin n → TensorCat.SimpleClass C × TensorCat.SimpleClass D)
          (b : Bicone fun a => S (c a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := hT.hasFiniteBiproducts
  let S : TensorCat.SimpleClass C × TensorCat.SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    hT.homOrthogonal TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.homOrthogonal_out
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f)
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance f)
  refine ⟨S, SemisimpleAbelian.eq_zero_or_isIso_of_split k S hs fun i j hij f => o.eq_zero hij f,
    fun i j => ?_, fun X => ?_⟩
  · obtain ⟨e, -⟩ := hT.exists_homEquiv i.1.out j.1.out i.2.out j.2.out
    have := IsLocallyFinite.finite_hom (k := k) i.1.out j.1.out
    have := IsLocallyFinite.finite_hom (k := k) i.2.out j.2.out
    exact Module.Finite.equiv e
  · obtain ⟨DX⟩ := hT.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out
      (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
      (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
      (TensorCat.nonempty_decomposition_out k) (TensorCat.nonempty_decomposition_out k) X
    obtain ⟨b, hb, hbil⟩ := DX.exists_bicone
    exact ⟨DX.n, DX.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

/-- A completion under direct sums of two semisimple locally finite categories is semisimple and
locally finite. -/
theorem isLocallyFinite_and_isSemisimple (hT : IsDeligneProduct k T) :
    IsLocallyFinite k E ∧ IsSemisimple E := by
  have := hT.hasFiniteBiproducts
  obtain ⟨S, hschur, hfin, hdec⟩ := exists_schur_family hT
  exact ⟨SemisimpleAbelian.isLocallyFinite_of_family k S hschur hfin hdec,
    SemisimpleAbelian.isSemisimple_of_family S hschur hdec⟩

/-- **Semisimple Deligne tensor products.** A Deligne tensor product of semisimple locally finite
categories over an algebraically closed field is their completion under finite direct sums. -/
theorem isDeligneProduct_of_isDeligneTensorProduct
    (h : IsDeligneTensorProduct k (Functor.curry.obj T)) : IsDeligneProduct k T := by
  have h0 := DeligneSum.isDeligneProduct_box k C D
  obtain ⟨_, _⟩ := isLocallyFinite_and_isSemisimple h0
  obtain ⟨e, he, ⟨φ⟩⟩ := h0.isDeligneTensorProduct.exists_equivalence h
  have := he.1
  have := he.2.1
  have φ' : Functor.curry.obj (DeligneSum.box k C D ⋙ e.functor) ≅ Functor.curry.obj T := φ
  exact (h0.comp_isEquivalence e.functor).of_natIso
    ((Functor.currying.counitIso.app (DeligneSum.box k C D ⋙ e.functor)).symm ≪≫
      Functor.uncurry.mapIso φ' ≪≫ Functor.currying.counitIso.app T)

omit [IsLocallyFinite k C] [IsLocallyFinite k D] in
/-- A completion under direct sums of two finite semisimple categories is a finite linear abelian
category. -/
theorem isFiniteAbelian_of_isDeligneProduct [IsFiniteAbelian k C] [IsFiniteAbelian k D]
    (hT : IsDeligneProduct k T) : IsFiniteAbelian k E := by
  have := hT.hasFiniteBiproducts
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k D
  obtain ⟨S, hschur, hfin, hdec⟩ := exists_schur_family hT
  obtain ⟨m, R, hR⟩ := SemisimpleAbelian.exists_list_of_family S
  refine SemisimpleAbelian.isFiniteAbelian_of_schur k (· ∈ Set.range S)
    (SemisimpleAbelian.schur_range_of_family S hschur) ?_
    (SemisimpleAbelian.forall_bicone_range_of_family S hdec) R hR
  rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

end Semisimple

/-- The functor of a completion under direct sums is dense for right exact functors: every object
is a quotient of an object `T (x, y)`, and natural transformations between right exact linear
functors are prescribed at these objects. -/
theorem isRexDense_of_isDeligneProduct [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (hT : IsDeligneProduct k T) : IsRexDense k T := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨n, X, Y, π, ι, h⟩ := hT.exists_sum_comp_eq_id p
    let f : ∀ i, T.obj (X i, Y i) ⟶ T.obj (⨁ X, ⨁ Y) := fun i =>
      T.map (Prod.mkHom (biproduct.ι X i) (biproduct.ι Y i))
    let g : ∀ i, T.obj (⨁ X, ⨁ Y) ⟶ T.obj (X i, Y i) := fun i =>
      T.map (Prod.mkHom (biproduct.π X i) (biproduct.π Y i))
    have hfg : ∀ i j, f i ≫ g j = if h : i = j then eqToHom (by rw [h]) else 0 := fun i j => by
      change T.map (Prod.mkHom (biproduct.ι X i) (biproduct.ι Y i)) ≫
        T.map (Prod.mkHom (biproduct.π X j) (biproduct.π Y j)) = _
      rw [← T.map_comp]
      change T.map (Prod.mkHom (biproduct.ι X i ≫ biproduct.π X j)
        (biproduct.ι Y i ≫ biproduct.π Y j)) = _
      split_ifs with hij
      · subst hij
        rw [biproduct.ι_π_self, biproduct.ι_π_self]
        exact T.map_id _
      · rw [biproduct.ι_π_ne _ hij, hT.map_zero_left]
    refine ⟨(⨁ X, ⨁ Y), ∑ j, g j ≫ ι j, ?_⟩
    have hs : (∑ i, π i ≫ f i) ≫ ∑ j, g j ≫ ι j = 𝟙 p := by
      rw [← h, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [Category.assoc, ← Category.assoc (f i), hfg, dif_pos rfl, eqToHom_refl,
          Category.id_comp]
      · intro j _ hj
        rw [Category.assoc, ← Category.assoc (f i), hfg, dif_neg hj.symm, zero_comp, comp_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    exact (SplitEpi.mk _ hs).epi
  · have := hF.1
    have := hG.1
    exact ⟨IsDeligneProduct.extend F G (fun x => τ.app x) hT (fun f => τ.naturality f),
      fun x => IsDeligneProduct.extend_app_obj F G _ hT (fun f => τ.naturality f) x⟩

end FurtherTheorems.CentreMonoidality
