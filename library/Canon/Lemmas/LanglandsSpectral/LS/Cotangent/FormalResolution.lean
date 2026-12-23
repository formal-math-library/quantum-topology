import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedQuasiIso
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalFamilies
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Formality of connective complexes of vector spaces

Over a field a complex without terms in negative degrees receives a quasi-isomorphism from a
complex without differential: complements of the boundaries in the cycles.

## Main results

* `LanglandsSpectral.exists_quasiIso_connectiveFamily`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- **Connective complexes of vector spaces are formal.** -/
theorem exists_quasiIso_connectiveFamily (hR : IsField R)
    (E : ChainComplex (ModuleCat.{u} R) ℤ) (hE : ∀ n : ℕ, IsZero (E.X (Int.negSucc n))) :
    ∃ (V : ℕ → ModuleCat.{u} R) (f : zeroDiffComplex (connectiveFamily V) ⟶ E), QuasiIso f := by
  let := hR.toField
  let Z := fun n : ℕ => LinearMap.ker (E.d (n : ℤ) ((n : ℤ) - 1)).hom
  let B := fun n : ℕ => (LinearMap.range (E.d ((n : ℤ) + 1) (n : ℤ)).hom).comap (Z n).subtype
  choose C hC using fun n => (B n).exists_isCompl
  have hneg : ∀ (n : ℕ) (x : E.X (Int.negSucc n)), x = 0 := fun n x =>
    (ModuleCat.subsingleton_of_isZero (hE n)).elim _ _
  refine ⟨fun n => ModuleCat.of R (C n),
    ⟨fun i => match i with
      | Int.ofNat n => ModuleCat.ofHom ((Z n).subtype ∘ₗ (C n).subtype)
      | Int.negSucc _ => 0, fun i j hij => ?_⟩, ?_⟩
  · obtain rfl : j = i - 1 := by
      rw [ComplexShape.down_Rel] at hij
      omega
    match i with
    | Int.ofNat n =>
      refine Eq.trans (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)) zero_comp.symm
      exact ((C n).subtype x).2
    | Int.negSucc n =>
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        (map_zero (E.d (Int.negSucc n) _).hom).trans (map_zero _).symm)
  · refine ⟨fun i => ?_⟩
    match i with
    | Int.ofNat n =>
      refine quasiIsoAt_of_elementwise _ ((n : ℤ) + 1) (n : ℤ) ((n : ℤ) - 1) (by simp) (by simp)
        (fun y hy => ?_) fun x _ w hw => ?_
      · obtain ⟨b, hb, c, hc, hbc⟩ :=
          Submodule.mem_sup.1 ((hC n).sup_eq_top ▸ (Submodule.mem_top : (⟨y, hy⟩ : Z n) ∈ ⊤))
        obtain ⟨w, hw⟩ : ∃ w, (E.d ((n : ℤ) + 1) (n : ℤ)).hom w = b.1 := hb
        refine ⟨⟨c, hc⟩, rfl, -w, ?_⟩
        change c.1 - y = _
        rw [map_neg, hw]
        have hy' : b.1 + c.1 = y := congrArg Subtype.val hbc
        rw [← hy']
        abel
      · refine ⟨0, (map_zero _).trans ?_⟩
        have hx : (C n).subtype x ∈ B n ⊓ C n := ⟨⟨w, hw.symm⟩, Submodule.coe_mem _⟩
        rw [(hC n).inf_eq_bot, Submodule.mem_bot] at hx
        exact (Subtype.ext hx).symm
    | Int.negSucc n =>
      exact quasiIsoAt_of_elementwise _ (Int.negSucc n + 1) (Int.negSucc n) (Int.negSucc n - 1)
        (by simp) (by simp)
        (fun y _ => ⟨0, map_zero _, 0, ((sub_eq_zero.2 ((hneg n _).trans (hneg n y).symm))).trans
          (map_zero _).symm⟩)
        fun x _ _ _ => ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩

end LanglandsSpectral

end
