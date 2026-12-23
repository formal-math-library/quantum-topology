/-
Morphisms of simple objects in a semisimple class.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.GroundRing
import Canon.RelativeModular.Spherical.SemisimpleClass
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Morphisms of simple objects in a semisimple class

Over a field an object whose endomorphisms are the multiples of its identity is a zero object or has
an endomorphism algebra of dimension one. The zero objects among the summands of a direct sum can be
left out, so over a field a class is semisimple when its objects are finite direct sums of objects
with an endomorphism algebra of dimension one and two such objects that are not isomorphic have no
non-zero morphism between them.

In a semisimple class a non-zero morphism between simple objects is an isomorphism, and a non-zero
morphism from a simple object to any object is a split monomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : ObjectProperty C}

namespace Supplements

/-- Over a field the endomorphisms of an object are the scalars when the multiples of its identity
are all of them and the identity is not zero. -/
theorem isSimple_iff_span_id_eq_top {V : C} :
    ModifiedTrace.IsSimple k V ↔ Submodule.span k {𝟙 V} = ⊤ ∧ 𝟙 V ≠ 0 := by
  rw [Submodule.span_singleton_eq_top_iff]
  refine ⟨fun h => ⟨h.2, fun h0 => one_ne_zero (h.1 (?_ : (1 : k) • 𝟙 V = (0 : k) • 𝟙 V))⟩,
    fun h => ⟨smul_left_injective k h.2, h.1⟩⟩
  rw [h0, smul_zero, smul_zero]

end Supplements

variable [MonoidalCategory C]

namespace FurtherTheory

open Supplements (isSimple_iff_span_id_eq_top)

/-- Over a field every object of a semisimple class is a direct sum of finitely many objects of the
class whose endomorphism algebras have dimension one: the zero summands are left out. -/
theorem IsSemisimpleClass.exists_bicone (h : IsSemisimpleClass k D) (V : C) (hV : D V) :
    ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W), b.pt = V ∧ Nonempty b.IsBilimit ∧
      ∀ i, D (W i) ∧ ModifiedTrace.IsSimple k (W i) := by
  classical
  obtain ⟨n, W, b, rfl, ⟨hb⟩, hW⟩ := h.exists_directSum V hV
  let e := (Fintype.equivFin {i // 𝟙 (W i) ≠ 0}).symm
  refine ⟨_, fun j => W (e j), ⟨b.pt, fun j => b.π (e j), fun j => b.ι (e j), fun i j => ?_⟩, rfl,
    ⟨isBilimitOfTotal _ ?_⟩,
    fun j => ⟨(hW _).1, isSimple_iff_span_id_eq_top.2 ⟨(hW _).2, (e j).2⟩⟩⟩
  · simp only [b.ι_π, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
    congr
  · have h0 (i : Fin n) (hi : b.π i ≫ b.ι i ≠ 0) : 𝟙 (W i) ≠ 0 := fun h0 =>
      hi (by rw [← Category.comp_id (b.π i), h0, comp_zero, zero_comp])
    refine (e.sum_comp fun i => b.π i ≫ b.ι i).trans (Eq.trans ?_ (IsBilimit.total hb))
    exact (Finset.sum_subtype {i | 𝟙 (W i) ≠ 0} (by simp) fun i => b.π i ≫ b.ι i).symm.trans
      (Finset.sum_filter_of_ne fun i _ => h0 i)

/-- Two objects of a semisimple class that are not isomorphic and whose endomorphism algebras have
dimension one have no non-zero morphism between them. -/
theorem IsSemisimpleClass.eq_zero_of_isEmpty_iso (h : IsSemisimpleClass k D) (V W : C) (hV : D V)
    (hW : D W) (hsV : ModifiedTrace.IsSimple k V) (hsW : ModifiedTrace.IsSimple k W)
    (he : IsEmpty (V ≅ W)) (f : V ⟶ W) : f = 0 :=
  h.hom_eq_zero V W hV hW (isSimple_iff_span_id_eq_top.1 hsV).1
    (isSimple_iff_span_id_eq_top.1 hsW).1 he f

/-- A non-zero morphism between simple objects of a semisimple class is an isomorphism. -/
theorem IsSemisimpleClass.isIso_of_ne_zero (h : IsSemisimpleClass k D) {V W : C} (hV : D V)
    (hW : D W) (hsV : ModifiedTrace.IsSimple k V) (hsW : ModifiedTrace.IsSimple k W) {f : V ⟶ W}
    (hf : f ≠ 0) : IsIso f := by
  obtain ⟨e⟩ : Nonempty (V ≅ W) := by
    by_contra he
    exact hf (h.eq_zero_of_isEmpty_iso V W hV hW hsV hsW (not_nonempty_iff.1 he) f)
  obtain ⟨c, hc⟩ := hsV.2 (f ≫ e.inv)
  have hf' : f = c • e.hom := by
    rw [← Category.comp_id f, ← e.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf (hf'.trans (zero_smul k _))
  exact ⟨c⁻¹ • e.inv, by simp [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, hc0],
    by simp [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, hc0]⟩

/-- The identity of an object of a semisimple class is a sum of morphisms through simple objects of
the class. -/
theorem IsSemisimpleClass.exists_sum_eq_id (h : IsSemisimpleClass k D) {P : C} (hP : D P) :
    ∃ (n : ℕ) (S : Fin n → C) (a : ∀ i, P ⟶ S i) (b : ∀ i, S i ⟶ P),
      (∀ i, D (S i) ∧ ModifiedTrace.IsSimple k (S i)) ∧ ∑ i, a i ≫ b i = 𝟙 P := by
  obtain ⟨n, S, b, rfl, ⟨hb⟩, hS⟩ := h.exists_bicone P hP
  exact ⟨n, S, b.π, b.ι, hS, IsBilimit.total hb⟩

/-- A non-zero morphism from a simple object of a semisimple class to an object of the class is a
split monomorphism. -/
theorem IsSemisimpleClass.exists_comp_eq_id (h : IsSemisimpleClass k D) {V P : C} (hV : D V)
    (hs : ModifiedTrace.IsSimple k V) (hP : D P) {f : V ⟶ P} (hf : f ≠ 0) :
    ∃ g : P ⟶ V, f ≫ g = 𝟙 V := by
  obtain ⟨n, S, a, b, hS, hab⟩ := h.exists_sum_eq_id hP
  obtain ⟨i, hi⟩ : ∃ i, f ≫ a i ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hf ?_
    rw [← Category.comp_id f, ← hab, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hn, zero_comp]
  have := h.isIso_of_ne_zero hV (hS i).1 hs (hS i).2 hi
  exact ⟨a i ≫ inv (f ≫ a i), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end FurtherTheory

namespace Supplements

open FurtherTheory (IsSemisimpleClass)

/-- When the endomorphisms of the unit object are the scalars, a class is semisimple when each of
its objects is a direct sum of finitely many objects of the class whose endomorphism algebras have
dimension one, and two such objects of the class that are not isomorphic have no non-zero morphism
between them. -/
theorem isSemisimpleClass_iff_isSimple [MonoidalPreadditive C] [MonoidalLinear k C]
    (hu : ModifiedTrace.IsSimple k (𝟙_ C)) : IsSemisimpleClass k D ↔
    (∀ V : C, D V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, D (W i) ∧ ModifiedTrace.IsSimple k (W i)) ∧
    ∀ V W : C, D V → D W → ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W →
      IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 :=
  ⟨fun h => ⟨h.exists_bicone, h.eq_zero_of_isEmpty_iso⟩, fun ⟨hs, h0⟩ =>
    ⟨exists_ringEquiv_end hu, fun V hV =>
    let ⟨n, W, b, hb, hl, hW⟩ := hs V hV
    ⟨n, W, b, hb, hl, fun i => ⟨(hW i).1, (isSimple_iff_span_id_eq_top.1 (hW i).2).1⟩⟩,
    fun V W hV hW hsV hsW he f => by
      by_contra hf
      exact hf (h0 V W hV hW (isSimple_iff_span_id_eq_top.2 ⟨hsV, fun h => hf (by
        rw [← Category.id_comp f, h, zero_comp])⟩) (isSimple_iff_span_id_eq_top.2 ⟨hsW, fun h =>
        hf (by rw [← Category.comp_id f, h, comp_zero])⟩) he f)⟩⟩

end Supplements
