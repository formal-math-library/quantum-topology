/-
Labellings by weights carried from one categorification of a ring to another.
-/
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.KazhdanWenzl.BCD.Transfer
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Labelling
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Transfer of a labelling by weights

* `TensorCat.GrothendieckRing.finrank_hom_eq_of_ringEquiv`: an isomorphism of Grothendieck rings
  that matches the simple classes preserves the multiplicities of simple objects.
* `TubaWenzl.BraidedCategorification.exists_vectorLabelling`: a labelling by weights passes from one
  categorification of a ring to every other.
-/

open CategoryTheory MonoidalCategory TensorCat Module

universe w' w v u v₂ u₂

namespace TensorCat.GrothendieckRing

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C] {D : Type u₂}
  [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D] [IsMultitensor k D]
  [IsSemisimple D]

include k in
/-- Whether two simple objects are isomorphic can be seen in the Grothendieck ring. -/
theorem finrank_hom_simple {T S : C} [Simple T] [Simple S]
    [Decidable (mk T = (mk S : GrothendieckRing C))] :
    finrank k (T ⟶ S) = if mk T = (mk S : GrothendieckRing C) then 1 else 0 := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  split_ifs with h
  · obtain ⟨e⟩ := nonempty_iso_of_mk_eq k h
    rw [(Linear.homCongr k (Iso.refl T) e.symm).finrank_eq, finrank_endomorphism_simple_eq_one]
  · exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h (mk_eq_of_iso e)

include k in
/-- An isomorphism of Grothendieck rings that matches the simple classes preserves the
multiplicities of simple objects. -/
theorem finrank_hom_eq_of_ringEquiv (i : GrothendieckRing C ≃+* GrothendieckRing D)
    (hi : i '' simpleClasses C = simpleClasses D) {T A : C} {T' A' : D} [Simple T] [Simple T']
    (hT : i (mk T) = mk T') (hA : i (mk A) = mk A') :
    finrank k (T ⟶ A) = finrank k (T' ⟶ A') := by
  classical
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k T
  obtain ⟨m', hm'⟩ := exists_addMonoidHom_finrank_hom k T'
  have h : m.toIntLinearMap = (m'.comp i.toAddEquiv.toAddMonoidHom).toIntLinearMap :=
    LinearMap.ext_on (span_simpleClasses fun X => IsLocallyFinite.hasFiniteLength k X) <| by
      rintro _ ⟨S, _, rfl⟩
      obtain ⟨S', _, hS⟩ := hi.le ⟨mk S, ⟨S, inferInstance, rfl⟩, rfl⟩
      show m (mk S) = m' (i (mk S))
      rw [hm, hS, hm', finrank_hom_simple k, finrank_hom_simple k, ← hT, ← hS]
      simp only [i.injective.eq_iff]
  have h1 := LinearMap.congr_fun h (mk A)
  change m (mk A) = m' (i (mk A)) at h1
  rw [hm, hA, hm'] at h1
  exact_mod_cast h1

end TensorCat.GrothendieckRing

namespace TubaWenzl.BraidedCategorification

variable {A : Type w} [Ring A] {B : Set A} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
  (𝒞' : BraidedCategorification.{0, w, v₂, u₂} ℂ B)

/-- **Transfer of a labelling by weights.** If the simple objects of one categorification are
labelled by weights, so are those of every other, by the objects with the same elements. -/
theorem exists_vectorLabelling {n : ℕ} {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → 𝒞.C}
    {X : 𝒞.C} {X' : 𝒞'.C} (hL : IsVectorLabelling S loop L X)
    (hX : 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk X)) = GrothendieckRing.mk X') :
    ∃ L' : (Fin n → ℤ) → 𝒞'.C, IsVectorLabelling S loop L' X' ∧
      ∀ x ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) =
        GrothendieckRing.mk (L' x) := by
  classical
  let i : GrothendieckRing 𝒞.C ≃+* GrothendieckRing 𝒞'.C := 𝒞.iso.1.symm.trans 𝒞'.iso.1
  have hi : i '' GrothendieckRing.simpleClasses 𝒞.C = GrothendieckRing.simpleClasses 𝒞'.C := by
    rw [← 𝒞.iso.2, ← 𝒞'.iso.2, Set.image_image]
    exact Set.image_congr fun b _ => by simp [i]
  have hex : ∀ x, ∃ Z : 𝒞'.C, x ∈ S → Simple Z ∧ i (GrothendieckRing.mk (L x)) =
      GrothendieckRing.mk Z := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨Z, hZ, h⟩ := hi.le (Set.mem_image_of_mem i ⟨L x, hL.simple x hx, rfl⟩)
      exact ⟨Z, fun _ => ⟨hZ, h⟩⟩
    · exact ⟨𝟙_ 𝒞'.C, fun h => absurd h hx⟩
  choose L' hL' using hex
  refine ⟨L', ⟨hL.zero_mem, ?_, fun x hx => (hL' x hx).1, fun Z hZ => ?_, fun x hx y hy => ?_⟩,
    fun x hx => (hL' x hx).2⟩
  · obtain ⟨e⟩ := hL.unit
    refine GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_
    rw [← (hL' 0 hL.zero_mem).2, ← GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit,
      GrothendieckRing.mk_unit, map_one]
  · obtain ⟨_, ⟨W, hW, rfl⟩, hWZ⟩ := hi.ge ⟨Z, hZ, rfl⟩
    obtain ⟨x, ⟨hx, ⟨e⟩⟩, huniq⟩ := hL.existsUnique W hW
    refine ⟨x, ⟨hx, GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_⟩, ?_⟩
    · rw [← hWZ, GrothendieckRing.mk_eq_of_iso e, (hL' x hx).2]
    · rintro y ⟨hy, ⟨f⟩⟩
      refine huniq y ⟨hy, GrothendieckRing.nonempty_iso_of_mk_eq ℂ (i.injective ?_)⟩
      rw [hWZ, GrothendieckRing.mk_eq_of_iso f, (hL' y hy).2]
  · have := hL.simple y hy
    have := (hL' y hy).1
    rw [← hL.finrank_hom x hx y hy]
    refine (GrothendieckRing.finrank_hom_eq_of_ringEquiv ℂ i hi (hL' y hy).2 ?_).symm
    rw [GrothendieckRing.mk_tensor, GrothendieckRing.mk_tensor, map_mul, (hL' x hx).2]
    exact congrArg _ hX

end TubaWenzl.BraidedCategorification
