/-
Functors of semisimple categories compared by counting simple summands.
-/
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors compared by counting simple summands

An equivalence of semisimple categories keeps the number of simple summands. So a functor that
takes zero morphisms to zero and each object, up to some equivalence, to the value of an additive
functor is additive. An object in which the simple objects occur with multiplicities that grow fast
enough tests two additive functors: if an equivalence carries the value of the one there to that
of the other, it does so at every simple object. Linear functors that agree at the simple objects
are isomorphic.

* `HigherFusion.SimpleCounting.additive_of_equivalences`: the criterion for additivity.
* `HigherFusion.SimpleCounting.exists_testObject`: the test object.
* `HigherFusion.SimpleCounting.nonempty_iso_of_simples`: agreement at the simple objects.
-/

open CategoryTheory CategoryTheory.Limits TensorCat
open Module (finrank)

noncomputable section

namespace HigherFusion.SimpleCounting

universe v₁ v₂ u₁ u₂

variable {k : Type*} [Field k] [IsAlgClosed k]

section Length

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D] [Fintype (SimpleClass D)]

variable (k) in
/-- The number of simple summands. -/
def length (X : D) : ℕ :=
  ∑ w : SimpleClass D, finrank k (w.out ⟶ X)

omit [IsAlgClosed k] [IsSemisimple D] [Fintype (SimpleClass D)] in
/-- Morphisms into a biproduct are families of morphisms. -/
theorem finrank_hom_biproduct' {ι : Type} [Fintype ι] (Y : ι → D) [HasBiproduct Y] (W : D) :
    finrank k (W ⟶ ⨁ Y) = ∑ i, finrank k (W ⟶ Y i) := by
  classical
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  let e : (W ⟶ ⨁ Y) ≃ₗ[k] ∀ i, W ⟶ Y i :=
    { toFun := fun f i => f ≫ biproduct.π Y i
      map_add' := fun f g => funext fun i => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f => funext fun i => Linear.smul_comp _ _ _ _ _ _
      invFun := biproduct.lift
      left_inv := fun f => biproduct.hom_ext _ _ fun i => biproduct.lift_π _ i
      right_inv := fun g => funext fun i => biproduct.lift_π _ i }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

omit [IsSemisimple D] in
/-- A direct sum of simple objects has as many summands as its family. -/
theorem length_of_iso_biproduct {ι : Type} [Fintype ι] {S : ι → D} [HasBiproduct S]
    [∀ i, Simple (S i)] {X : D} (e : X ≅ ⨁ S) : length k X = Fintype.card ι := by
  classical
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  have h : ∀ (w : SimpleClass D) (i : ι), Nonempty (w.out ≅ S i) ↔ SimpleClass.mk (S i) = w :=
    fun w i => by
      rw [← SimpleClass.mk_out w, SimpleClass.mk_eq_mk_iff, SimpleClass.mk_out]
      exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  simp only [length, Semisimple.finrank_hom_of_iso_biproduct (k := k) e, h]
  exact (Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ (SimpleClass.mk (S i))).symm

omit [IsAlgClosed k] [IsLocallyFinite k D] [IsSemisimple D] in
/-- Isomorphic objects have as many summands. -/
theorem length_congr {X Y : D} (e : X ≅ Y) : length k X = length k Y :=
  Finset.sum_congr rfl fun w _ => (Linear.homCongr k (Iso.refl w.out) e).finrank_eq

/-- An equivalence keeps the number of summands. -/
theorem length_obj (A : D ⥤ D) [A.IsEquivalence] (X : D) : length k (A.obj X) = length k X := by
  have := IsLocallyFinite.hasKernels k D
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have : A.Additive := Functor.additive_of_preserves_binary_products A
  obtain ⟨n, S, _, hS, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X)
  have : ∀ i, Simple ((A.obj ∘ S) i) := fun i => simple_obj A (S i)
  rw [length_of_iso_biproduct e,
    length_of_iso_biproduct (A.mapIso e ≪≫ A.mapBiproduct S)]

omit [IsAlgClosed k] [IsSemisimple D] in
/-- A biproduct has the summands of its parts. -/
theorem length_biprod (X Y : D) [HasBinaryBiproduct X Y] :
    length k (X ⊞ Y) = length k X + length k Y := by
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  rw [length, length, length, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  let e : (w.out ⟶ X ⊞ Y) ≃ₗ[k] (w.out ⟶ X) × (w.out ⟶ Y) :=
    { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp
      invFun := fun p => biprod.lift p.1 p.2
      left_inv := fun f => by ext <;> simp
      right_inv := fun p => by simp }
  rw [e.finrank_eq, Module.finrank_prod]

/-- An object without summands is zero. -/
theorem isZero_of_length_eq_zero {X : D} (h : length k X = 0) : IsZero X := by
  have := IsLocallyFinite.hasKernels k D
  have := IsLocallyFinite.hasFiniteBiproducts k D
  obtain ⟨n, S, _, hS, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X)
  rw [length_of_iso_biproduct e, Fintype.card_fin] at h
  subst h
  exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => i.elim0)) e

end Length

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D] [Fintype (SimpleClass D)]

variable (k)

omit [IsSemisimple C] in
include k in
/-- **Additivity by counting.** A functor that takes zero morphisms to zero and each object, up
to an equivalence, to the value of an additive functor is additive. -/
theorem additive_of_equivalences (F L : C ⥤ D) [F.PreservesZeroMorphisms] [L.Additive]
    (h : ∀ X, ∃ A : D ⥤ D, A.IsEquivalence ∧ Nonempty (A.obj (F.obj X) ≅ L.obj X)) :
    F.Additive := by
  have := IsLocallyFinite.hasKernels k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := hasBinaryBiproducts_of_finite_biproducts C
  have := hasBinaryBiproducts_of_finite_biproducts D
  have hl : ∀ X, length k (F.obj X) = length k (L.obj X) := fun X => by
    obtain ⟨A, hA, ⟨e⟩⟩ := h X
    rw [← length_obj A, length_congr e]
  suffices ∀ X Y : C, PreservesBinaryBiproduct X Y F from
    have : PreservesBinaryBiproducts F := ⟨fun {X Y} => this X Y⟩
    Functor.additive_of_preservesBinaryBiproducts F
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  intro X Y
  let i := biprod.desc (F.map (biprod.inl : X ⟶ X ⊞ Y)) (F.map (biprod.inr : Y ⟶ X ⊞ Y))
  let p := biprod.lift (F.map (biprod.fst : X ⊞ Y ⟶ X)) (F.map (biprod.snd : X ⊞ Y ⟶ Y))
  have hip : i ≫ p = 𝟙 _ := by
    ext <;> simp [i, p, ← Functor.map_comp]
  -- the complement has no summands
  let e := 𝟙 (F.obj (X ⊞ Y)) - p ≫ i
  have hie : i ≫ e = 0 := by simp [e, reassoc_of% hip]
  let κ := kernel.ι p
  let t : F.obj (X ⊞ Y) ≅ (F.obj X ⊞ F.obj Y) ⊞ kernel p :=
    { hom := biprod.lift p (kernel.lift p e (by simp [e, hip]))
      inv := biprod.desc i κ
      hom_inv_id := by simp [e, κ, biprod.lift_desc]
      inv_hom_id := by
        refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_
        · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hip,
            biprod.inl_fst, Category.comp_id]
        · simp [← cancel_mono (kernel.ι p), hie]
        · simp [κ]
        · simp [κ, ← cancel_mono (kernel.ι p), e] }
  have hz : IsZero (kernel p) := isZero_of_length_eq_zero (k := k) (by
    have h₁ := length_congr (k := k) t
    rw [length_biprod, length_biprod, hl, hl, hl,
      length_congr (k := k) (L.mapBiprod X Y), length_biprod] at h₁
    omega)
  have hpi : p ≫ i = 𝟙 _ := by
    have he : e = 0 := by
      have : kernel.lift p e (by simp [e, hip]) = 0 := hz.eq_of_tgt _ _
      rw [← kernel.lift_ι p e (by simp [e, hip]), this, zero_comp]
    exact (sub_eq_zero.1 he).symm
  have : Mono (F.biprodComparison X Y) := (SplitMono.mk i hpi).mono
  exact preservesBinaryBiproduct_of_mono_biprodComparison F

omit [IsAlgClosed k] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [IsSemisimple D]
  [Fintype (SimpleClass D)] in
/-- Morphisms from an object into the value at a direct sum are counted summand by summand. -/
theorem finrank_hom_obj_biproduct (F : C ⥤ D) [F.Additive] {ι : Type} [Fintype ι] (S : ι → C)
    [HasBiproduct S] (W : D) :
    finrank k (W ⟶ F.obj (⨁ S)) = ∑ i, finrank k (W ⟶ F.obj (S i)) := by
  rw [(Linear.homCongr k (Iso.refl W) (F.mapBiproduct S)).finrank_eq]
  exact finrank_hom_biproduct' _ _

variable [Fintype (SimpleClass C)]

omit [IsSemisimple C] in
include k in
/-- **The test object.** At it, an equivalence that carries the value of the one additive functor
to that of the other does so at every simple object. -/
theorem exists_testObject (H K : C ⥤ D) [H.Additive] [K.Additive] :
    ∃ P : C, ∀ (A : D ⥤ D) [A.IsEquivalence], Nonempty (A.obj (H.obj P) ≅ K.obj P) →
      ∀ s : C, Simple s → Nonempty (A.obj (H.obj s) ≅ K.obj s) := by
  have := IsLocallyFinite.hasKernels k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  let e := (Fintype.equivFin (SimpleClass C)).symm
  let S : Fin (Fintype.card (SimpleClass C)) → C := fun i => (e i).out
  let N := (∑ i, (length k (H.obj (S i)) + length k (K.obj (S i)))) + 1
  let T : (Σ i : Fin (Fintype.card (SimpleClass C)), Fin (N ^ (i : ℕ))) → C := fun p => S p.1
  refine ⟨⨁ T, fun A _ ⟨φ⟩ => ?_⟩
  have : A.Additive := Functor.additive_of_preserves_binary_products A
  have hb : ∀ (w : SimpleClass D) (X : D) (j : Fin (Fintype.card (SimpleClass C))),
      (length k X = length k (H.obj (S j)) ∨ length k X = length k (K.obj (S j))) →
        finrank k (w.out ⟶ X) < N := fun w X j hX => by
    have h₁ : finrank k (w.out ⟶ X) ≤ length k X :=
      Finset.single_le_sum (f := fun w : SimpleClass D => finrank k (w.out ⟶ X))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    have h₂ : length k (H.obj (S j)) + length k (K.obj (S j)) ≤
        ∑ i, (length k (H.obj (S i)) + length k (K.obj (S i))) :=
      Finset.single_le_sum (f := fun i => length k (H.obj (S i)) + length k (K.obj (S i)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have key : ∀ i, Nonempty (A.obj (H.obj (S i)) ≅ K.obj (S i)) := by
    suffices ∀ (w : SimpleClass D) i,
        finrank k (w.out ⟶ A.obj (H.obj (S i))) = finrank k (w.out ⟶ K.obj (S i)) from
      fun i => (nonempty_decomposition_out k _).some.nonempty_iso_of_finrank_hom_eq (k := k)
        (nonempty_decomposition_out k _).some SimpleClass.homOrthogonal_out
        (fun w f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k w.out) f).imp
          fun _ h => h.symm)
        (fun w => id_nonzero w.out) fun w => this w i
    intro w i
    let a : Fin (Fintype.card (SimpleClass C)) → Fin N := fun j =>
      ⟨finrank k (w.out ⟶ A.obj (H.obj (S j))), hb w _ j (Or.inl (length_obj A _))⟩
    let b : Fin (Fintype.card (SimpleClass C)) → Fin N := fun j =>
      ⟨finrank k (w.out ⟶ K.obj (S j)), hb w _ j (Or.inr rfl)⟩
    have h := (Linear.homCongr k (Iso.refl w.out) φ).finrank_eq
    rw [show A.obj (H.obj (⨁ T)) = (H ⋙ A).obj (⨁ T) from rfl, finrank_hom_obj_biproduct,
      finrank_hom_obj_biproduct, Fintype.sum_sigma, Fintype.sum_sigma] at h
    replace h : ∑ j : Fin _, ∑ _x : Fin (N ^ (j : ℕ)), (a j : ℕ) =
        ∑ j : Fin _, ∑ _x : Fin (N ^ (j : ℕ)), (b j : ℕ) := h
    simp only [Fin.sum_const, smul_eq_mul, mul_comm (N ^ _)] at h
    have hab : finFunctionFinEquiv a = finFunctionFinEquiv b := Fin.ext (by
      rw [finFunctionFinEquiv_apply_val, finFunctionFinEquiv_apply_val]
      exact h)
    exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective hab) i)
  intro s hs
  obtain ⟨w, ⟨f⟩⟩ := SimpleClass.exists_nonempty_iso_out s hs
  obtain ⟨g⟩ := key (e.symm w)
  have hw : S (e.symm w) = w.out := congrArg (·.out) (e.apply_symm_apply w)
  let f' : s ≅ S (e.symm w) := f ≪≫ eqToIso hw.symm
  exact ⟨A.mapIso (H.mapIso f') ≪≫ g ≪≫ (K.mapIso f').symm⟩

omit [Fintype (SimpleClass C)] [IsLocallyFinite k D] [IsSemisimple D]
  [Fintype (SimpleClass D)] in
include k in
/-- **Agreement at the simple objects.** Linear functors out of a semisimple category that agree
at the simple objects are isomorphic. -/
theorem nonempty_iso_of_simples (H K : C ⥤ D) [H.Additive] [K.Additive] [H.Linear k] [K.Linear k]
    (h : ∀ s : C, Simple s → Nonempty (H.obj s ≅ K.obj s)) : Nonempty (H ≅ K) := by
  have := IsLocallyFinite.hasKernels k C
  let t : ∀ w : SimpleClass C, H.obj w.out ≅ K.obj w.out := fun w => (h w.out inferInstance).some
  obtain ⟨τ, -⟩ := Semisimple.exists_natIso_of_additive (X := fun w : SimpleClass C => w.out)
    (nonempty_decomposition_out k) H K t fun {w w'} u => by
      by_cases hw : w = w'
      · subst hw
        obtain ⟨c, rfl⟩ := exists_smul_id_eq
          (IsLocallyFinite.bijective_algebraMap_end k w.out) u
        simp [H.map_smul, K.map_smul]
      · rw [SimpleClass.homOrthogonal_out.eq_zero hw u]
        simp
  exact ⟨τ⟩

end HigherFusion.SimpleCounting
