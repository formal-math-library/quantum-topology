/-
One-sided tensor inverses in semisimple tensor categories are two-sided.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SimpleBasis
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# One-sided tensor inverses

In a monoidal category with a simple basis the objects are determined by their multiplicities and
tensoring with an object acts on them by a matrix of natural numbers.  So an object with a right
tensor inverse has it as a left one.

* `FusionFieldTheory.Dualizable.SimpleBasis.nonempty_iso_of_mult_eq`: multiplicities determine
  objects.
* `FusionFieldTheory.Dualizable.exists_simpleBasis`: finite semisimple categories have a basis.
* `FusionFieldTheory.Dualizable.SimpleBasis.nonempty_tensor_comm`: `x ⊗ y ≅ 1` gives `y ⊗ x ≅ 1`.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite semisimple category has a simple basis. -/
theorem exists_simpleBasis [IsFiniteAbelian k C] [IsSemisimple C] :
    Nonempty (SimpleBasis k C) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, hS, hS'⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  let I := {i : Fin n // ∀ j < i, ¬ Nonempty (S j ≅ S i)}
  have rep : ∀ X : C, Simple X → ∃ r : I, Nonempty (X ≅ S r.1) := fun X hX => by
    obtain ⟨i, hi⟩ := hS' X hX
    let t := Finset.univ.filter fun j => Nonempty (X ≅ S j)
    have ht : t.Nonempty := ⟨i, by simp [t, hi]⟩
    obtain ⟨e⟩ : Nonempty (X ≅ S (t.min' ht)) := (Finset.mem_filter.1 (t.min'_mem ht)).2
    refine ⟨⟨t.min' ht, fun j hj h => ?_⟩, ⟨e⟩⟩
    exact (t.min'_le j (by simp [t]; exact ⟨e ≪≫ h.some.symm⟩)).not_gt hj
  refine ⟨{ Index := I, obj := fun i => S i.1
            hom_finite := fun X Y => IsLocallyFinite.finite_hom X Y
            id_ne_zero := fun i => have := hS i.1; id_nonzero (S i.1)
            eq_zero := fun {s t} hst f => ?_
            exists_decomposition := fun X => ?_ }⟩
  · have := hS s.1
    have := hS t.1
    by_contra hf
    have := isIso_of_hom_simple hf
    rcases lt_trichotomy s.1 t.1 with h | h | h
    · exact t.2 _ h ⟨asIso f⟩
    · exact hst (Subtype.ext h)
    · exact s.2 _ h ⟨(asIso f).symm⟩
  · obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    choose σ hσ using fun q => rep (T q) (hT q)
    refine ⟨m, σ, fun q => (hσ q).some.inv ≫ b.ι q ≫ e.inv,
      fun q => e.hom ≫ b.π q ≫ (hσ q).some.hom, fun q => by simp,
      fun q r h => by simp [bicone_ι_π_ne_assoc b h], ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc (b.π _) (b.ι _)]
    rw [← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

namespace SimpleBasis

variable (S : SimpleBasis k C)

/-- Objects with the same multiplicities are isomorphic. -/
theorem nonempty_iso_of_mult_eq {X Y : C} (h : ∀ s, S.mult s X = S.mult s Y) :
    Nonempty (X ≅ Y) := by
  classical
  obtain ⟨n, σ, i, p, hip, hne, hsum⟩ := S.exists_decomposition X
  obtain ⟨n', σ', i', p', hip', hne', hsum'⟩ := S.exists_decomposition Y
  have count : ∀ {Z : C} {m : ℕ} (τ : Fin m → S.Index) (j : ∀ q, S.obj (τ q) ⟶ Z)
      (r : ∀ q, Z ⟶ S.obj (τ q)), (∀ q, j q ≫ r q = 𝟙 _) →
      (∀ q q', q ≠ q' → j q ≫ r q' = 0) → ∑ q, r q ≫ j q = 𝟙 Z →
      ∀ s, Fintype.card {q // τ q = s} = S.mult s Z := fun {Z m} τ j r h₁ h₂ h₃ s => by
    refine Nat.eq_of_mul_eq_mul_right (S.finrank_end_pos s) ?_
    have := fun q => S.hom_finite (S.obj s) (S.obj (τ q))
    rw [S.mult_mul, finrank_hom_eq_sum j r h₁ h₂ h₃, Fintype.card_subtype, Finset.card_filter,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [hq, one_mul]
    · rw [zero_mul, ← S.mult_mul s (S.obj (τ q)), S.mult_of_ne (Ne.symm hq), zero_mul]
  have hcard : ∀ s, Fintype.card {q // σ q = s} = Fintype.card {q // σ' q = s} := fun s => by
    rw [count σ i p hip hne hsum, count σ' i' p' hip' hne' hsum', h]
  let e : Fin n ≃ Fin n' := Equiv.ofFiberEquiv fun s => Fintype.equivOfCardEq (hcard s)
  have he : ∀ q, σ' (e q) = σ q := Equiv.ofFiberEquiv_map _
  let c : ∀ q, S.obj (σ q) ≅ S.obj (σ' (e q)) := fun q => eqToIso (congrArg S.obj (he q).symm)
  refine ⟨{ hom := ∑ q, p q ≫ (c q).hom ≫ i' (e q)
            inv := ∑ q, p' (e q) ≫ (c q).inv ≫ i q
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · simp only [Preadditive.sum_comp, Category.assoc]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans hsum
    rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single q]
    · rw [reassoc_of% hip' (e q), Iso.hom_inv_id_assoc]
    · intro r _ hr
      rw [← Category.assoc (i' (e q)), hne' _ _ fun h => hr (e.injective h).symm]
      simp
    · simp
  · simp only [Preadditive.sum_comp, Category.assoc]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans
      ((Equiv.sum_comp e fun r => p' r ≫ i' r).trans hsum')
    rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single q]
    · rw [reassoc_of% hip q, Iso.inv_hom_id_assoc]
    · intro r _ hr
      rw [← Category.assoc (i q), hne _ _ (Ne.symm hr)]
      simp
    · simp

include S in
/-- A right tensor inverse is a left one. -/
theorem nonempty_tensor_comm [MonoidalCategory C] [MonoidalPreadditive C] {x y : C}
    (e : x ⊗ y ≅ 𝟙_ C) : Nonempty (y ⊗ x ≅ 𝟙_ C) := by
  classical
  let L : C → Matrix S.Index S.Index ℤ := fun a u s => (S.mult u (a ⊗ S.obj s) : ℤ)
  let v : C → S.Index → ℤ := fun X s => (S.mult s X : ℤ)
  have act : ∀ a X, v (a ⊗ X) = (L a).mulVec (v X) := fun a X => funext fun u => by
    have h : S.mult u (a ⊗ X) = ∑ s, S.mult s X * S.mult u (a ⊗ S.obj s) :=
      S.mult_map S (tensorLeft a) u X
    simp [v, L, Matrix.mulVec, dotProduct, h, mul_comm]
  have h₁ : L x * L y = 1 := by
    ext u s
    have h := congrFun (act x (y ⊗ S.obj s)) u
    rw [act y (S.obj s)] at h
    simp only [v] at h
    rw [S.mult_congr u ((α_ x y (S.obj s)).symm ≪≫ whiskerRightIso e (S.obj s) ≪≫ λ_ _)] at h
    rw [Matrix.mulVec_mulVec] at h
    have hs : (fun t => (S.mult t (S.obj s) : ℤ)) = Pi.single s 1 := by
      funext t
      rcases eq_or_ne t s with rfl | ht
      · simp [S.mult_self]
      · simp [S.mult_of_ne ht, ht]
    rw [hs, Matrix.mulVec_single_one] at h
    refine h.symm.trans ?_
    rw [Matrix.one_apply]
    rcases eq_or_ne u s with rfl | hu
    · simp [S.mult_self]
    · simp [S.mult_of_ne hu, hu]
  refine S.nonempty_iso_of_mult_eq fun s => ?_
  have h : v (y ⊗ x) s = v (𝟙_ C) s := by
    have hx : v x = (L x).mulVec (v (𝟙_ C)) := by
      rw [← act]
      funext t
      simp [v, S.mult_congr t (ρ_ x).symm]
    rw [act, hx, Matrix.mulVec_mulVec, mul_eq_one_comm.1 h₁, Matrix.one_mulVec]
  simpa [v] using h

end SimpleBasis

end FusionFieldTheory.Dualizable
