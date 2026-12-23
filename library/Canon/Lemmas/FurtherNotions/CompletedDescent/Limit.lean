/-
Complete filtrations of prefactorization algebras by inverse limits.
-/
import Canon.FieldTheory.WeissDescent.Completed

/-!
# Complete filtrations and inverse limits

A complete filtered complex is the inverse limit of its quotients by the steps of the filtration.
This is what completeness says for a filtration of a prefactorization algebra.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.isCompleteFiltration_iff_existsUnique`
-/

open TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X}
  {N : ℕ → ∀ (U : Opens X) (p : ℤ), Submodule R ((F.obj U).X p)}

/-- **Completeness by inverse limits.**  Let the submodules `N k` be a decreasing filtration of `F`
that begins with everything and that the differential and the products respect.  It is complete
exactly if on every open and in every degree `F` is the inverse limit of its quotients by the `N k`:
each compatible sequence of classes belongs to exactly one element. -/
theorem isCompleteFiltration_iff_existsUnique (h0 : ∀ U p, N 0 U p = ⊤)
    (h : ∀ k U p, N (k + 1) U p ≤ N k U p)
    (hd : ∀ k U p, ∀ a ∈ N k U p, (F.obj U).d p (p + 1) a ∈ N k U (p + 1))
    (hm : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (hUV : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) (j k : ℕ), ∀ a ∈ N j U p, ∀ b ∈ N k V q,
        F.mul hU hV hUV hr a b ∈ N (j + k) W r) :
    IsCompleteFiltration F (fun k U p => N k U p) ↔
      ∀ U p (x : ∀ k, (F.obj U).X p ⧸ N k U p),
        (∀ k, Submodule.factor (h k U p) (x (k + 1)) = x k) →
          ∃! a : (F.obj U).X p, ∀ k, Submodule.Quotient.mk a = x k := by
  refine ⟨fun H U p x hx => ?_, fun H => ⟨fun U p => ?_, h, fun k U p => ⟨N k U p, rfl⟩, hd, hm,
    fun U p a ha => ?_, fun U p a ha => ?_⟩⟩
  · choose a ha using fun k => Submodule.Quotient.mk_surjective (N k U p) (x k)
    obtain ⟨b, hb⟩ := H.exists_limit U p a fun k => (Submodule.Quotient.eq _).1 <| by
      rw [ha, ← hx, ← ha]; rfl
    have hb' k : Submodule.Quotient.mk b = x k := (ha k) ▸ (Submodule.Quotient.eq _).2 (hb k)
    exact ⟨b, hb', fun c hc => sub_eq_zero.1 (H.eq_zero U p _ fun k =>
      (Submodule.Quotient.eq _).1 ((hc k).trans (hb' k).symm))⟩
  · rw [h0]; rfl
  · exact (H U p 0 fun _ => map_zero _).unique
      (fun k => (Submodule.Quotient.mk_eq_zero _).2 (ha k)) fun _ => rfl
  · obtain ⟨b, hb, -⟩ := H U p (fun k => Submodule.Quotient.mk (a k)) fun k =>
      (Submodule.Quotient.eq _).2 (ha k)
    exact ⟨b, fun k => (Submodule.Quotient.eq _).1 (hb k)⟩

end FurtherNotions.PrefactorizationAlgebra
