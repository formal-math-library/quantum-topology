/-
Dual families of morphisms for the composition pairing.
-/
import Canon.Lemmas.TensorCat.HomTrace

/-!
# Dual families for composition

In a semisimple linear category with scalar endomorphisms of simple objects the composition
`(A ⟶ X) × (X ⟶ A) → End A`, for `A` simple, is a perfect pairing, so every finite basis of the
morphisms `A ⟶ X` has a dual family.

## Main results

* `LatticeConjectures.Skein.exists_dual_family`: dual families for composition.
-/

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

namespace LatticeConjectures.Skein

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Every basis of the morphisms from a simple object `A` to an object `X` of a fusion category
has a dual family of morphisms `X ⟶ A` for composition. -/
theorem exists_dual_family {A X : C} [Simple A] {ι : Type*} [DecidableEq ι]
    (e : Module.Basis ι k (A ⟶ X)) :
    ∃ g : ι → (X ⟶ A), ∀ i j, e i ≫ g j = if i = j then 𝟙 A else 0 := by
  classical
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨a, ⟨φ⟩⟩ := SimpleClass.exists_nonempty_iso_out A inferInstance
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) X
  have hs : ∀ (b : SimpleClass C) (f : b.out ⟶ b.out), ∃ c : k, f = c • 𝟙 b.out := fun b f =>
    exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k b.out).2 f
  have h0 : ∀ b : SimpleClass C, 𝟙 b.out ≠ 0 := SimpleClass.id_out_ne_zero
  refine ⟨fun j => ∑ t, e.repr (φ.hom ≫ D.incl a t) j • (D.proj a t ≫ φ.inv), fun i j => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : {j : Fin D.n // D.idx j = a} → k,
      φ.inv ≫ e i = ∑ t, c t • D.incl a t :=
    D.exists_eq_sum_smul_incl SimpleClass.homOrthogonal_out hs _
  have hcoord : ∀ t, e i ≫ D.proj a t ≫ φ.inv = c t • 𝟙 A := fun t => by
    have h : φ.inv ≫ e i ≫ D.proj a t = c t • 𝟙 a.out := by
      rw [← Category.assoc, hc, Preadditive.sum_comp, Finset.sum_eq_single t]
      · rw [Linear.smul_comp, D.incl_proj, if_pos rfl]
      · intro s _ hs'
        rw [Linear.smul_comp, D.incl_proj, if_neg hs', smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Iso.inv_comp_eq] at h
    rw [← Category.assoc, h]
    simp
  have hrepr : ∑ t, e.repr (φ.hom ≫ D.incl a t) j * c t = e.repr (e i) j := by
    have h : e i = ∑ t, c t • (φ.hom ≫ D.incl a t) := by
      rw [(Iso.inv_comp_eq φ).mp hc, Preadditive.comp_sum]
      simp [Linear.comp_smul]
    conv_rhs => rw [h]
    simp [map_sum, map_smul, mul_comm]
  simp only [Preadditive.comp_sum, Linear.comp_smul, hcoord, smul_smul]
  rw [← Finset.sum_smul, hrepr, e.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

end LatticeConjectures.Skein
