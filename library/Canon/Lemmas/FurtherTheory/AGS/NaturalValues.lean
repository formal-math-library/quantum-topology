import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Natural automorphisms with prescribed values at simple objects

In a semisimple category every family of non-zero scalars on the simple objects is that of an
automorphism of the identity functor.

## Main results

* `FurtherTheory.exists_natIso_values`: every family of non-zero scalars occurs.
-/

universe w v u

open CategoryTheory TensorCat

namespace FurtherTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- Every family of non-zero scalars on the classes of simple objects is the family of values of
an automorphism of the identity functor. -/
theorem exists_natIso_values (r : SimpleClass C → k) (hr : ∀ a, r a ≠ 0) :
    ∃ c : 𝟭 C ≅ 𝟭 C, ∀ a : SimpleClass C, c.hom.app a.out = r a • 𝟙 a.out := by
  classical
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  let D := fun X : C => (nonempty_decomposition_out k X).some
  let K : (SimpleClass C → k) → ∀ X : C, X ⟶ X :=
    fun s X => ∑ j, s ((D X).idx j) • (D X).π j ≫ (D X).ι j
  have hnat : ∀ s {X Y : C} (f : X ⟶ Y), f ≫ K s Y = K s X ≫ f := fun s {X Y} f => by
    have h : ∀ j l, s ((D Y).idx l) • ((D X).ι j ≫ f ≫ (D Y).π l) =
        s ((D X).idx j) • ((D X).ι j ≫ f ≫ (D Y).π l) := fun j l => by
      by_cases he : (D X).idx j = (D Y).idx l
      · rw [show s ((D X).idx j) = s ((D Y).idx l) from congrArg s he]
      · rw [SimpleClass.homOrthogonal_out.eq_zero he ((D X).ι j ≫ f ≫ (D Y).π l), smul_zero,
          smul_zero]
    calc f ≫ K s Y = ∑ j, (D X).π j ≫ (D X).ι j ≫ f ≫ K s Y := ((D X).total_comp _).symm
      _ = ∑ j, ∑ l, s ((D Y).idx l) • (D X).π j ≫
            ((D X).ι j ≫ f ≫ (D Y).π l) ≫ (D Y).ι l := by
        simp only [K, Preadditive.comp_sum, Linear.comp_smul, Category.assoc]
      _ = ∑ j, ∑ l, s ((D X).idx j) • (D X).π j ≫
            ((D X).ι j ≫ f ≫ (D Y).π l) ≫ (D Y).ι l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Linear.comp_smul, ← Linear.smul_comp, h j l, Linear.smul_comp, Linear.comp_smul]
      _ = ∑ j, s ((D X).idx j) • (D X).π j ≫ (D X).ι j ≫ f := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.smul_sum, ← Preadditive.comp_sum]
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, (D Y).total, Category.comp_id]
      _ = K s X ≫ f := by
        simp only [K, Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  have hmul : ∀ s t : SimpleClass C → k, (∀ a, s a * t a = 1) → ∀ X : C, K s X ≫ K t X = 𝟙 X :=
    fun s t hst X => by
      rw [← (D X).total]
      simp only [K, Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum,
        Linear.comp_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ j) h]
      · rw [smul_smul, Category.assoc, ← Category.assoc ((D X).ι j), (D X).ι_π, Category.id_comp,
          _root_.mul_comm, hst, one_smul]
      · rw [Category.assoc, ← Category.assoc ((D X).ι l), (D X).ι_π_ne l j hl,
          Limits.zero_comp, Limits.comp_zero, smul_zero]
  refine ⟨NatIso.ofComponents (fun X => ⟨K r X, K (fun a => (r a)⁻¹) X,
    hmul _ _ (fun a => mul_inv_cancel₀ (hr a)) X,
    hmul _ _ (fun a => inv_mul_cancel₀ (hr a)) X⟩) (hnat r), fun a => ?_⟩
  show K r a.out = _
  rw [← (D a.out).total, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : a = (D a.out).idx j
  · rw [← congrArg r he]
  · rw [SimpleClass.homOrthogonal_out.eq_zero he ((D a.out).π j), Limits.zero_comp, smul_zero,
      smul_zero]

end FurtherTheory
