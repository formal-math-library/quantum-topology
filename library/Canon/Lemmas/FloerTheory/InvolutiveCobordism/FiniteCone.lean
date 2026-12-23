/-
The homology of the cone of a minus complex with finitely many generators is finitely generated.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Cone
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite generation of the involutive homology

The minus complex of finitely many generators is generated over `F[U]` by the generators at the
top level, so the cone, and with it its homology, is finitely generated over this Noetherian ring.

## Main results

* `FloerTheory.InvolutiveCobordism.finite_cone_homology`: finite generation.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.Involutive HeegaardFloer.Involutive.Cone

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {G : Type*}

/-- Powers of `U` carry the top level down to every level of the minus flavour. -/
theorem lowerLevel_pow_top (x : G) (n : ℕ) :
    ((lowerLevel (ZMod 2) G Flavour.minus.levels) ^ n)
        (Finsupp.single (x, ⟨-1, by change _ < (0 : ℤ); norm_num⟩) 1) =
      Finsupp.single (x, ⟨-1 - (n : ℤ), by change _ < (0 : ℤ); omega⟩) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : (-1 - (n : ℤ)) - 1 ∈ Flavour.minus.levels := by change _ < (0 : ℤ); omega
    rw [pow_succ', Module.End.mul_apply, ih, lowerLevel, Finsupp.linearCombination_single,
      one_smul, dif_pos hm]
    exact congrArg (Finsupp.single · 1) (Prod.ext rfl (Subtype.ext (by push_cast; ring)))

/-- **Finite generation**: the cone of finitely many generators has finitely generated
homology. -/
theorem finite_cone_homology [Finite G]
    (δ ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)) :
    Module.Finite (ZMod 2)[X]
      (Involutive.homology (lowerLevel (ZMod 2) G Flavour.minus.levels) δ ι) := by
  set U := coneU (lowerLevel (ZMod 2) G Flavour.minus.levels)
  let top : G → G × Flavour.minus.levels := fun x => (x, ⟨-1, by change _ < (0 : ℤ); norm_num⟩)
  have : Module.Finite (ZMod 2)[X] (Module.AEval' U) := by
    refine ⟨⟨(Set.finite_range fun z : G ⊕ G =>
      Module.AEval'.of U (Finsupp.single (Sum.map top top z) 1)).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    rintro a -
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | single b r =>
      suffices h : ∃ (z : G ⊕ G) (n : ℕ), Finsupp.single b (1 : ZMod 2) =
          (U ^ n) (Finsupp.single (Sum.map top top z) 1) by
        obtain ⟨z, n, h⟩ := h
        rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp, h, map_smul,
          show Module.AEval'.of U ((U ^ n) (Finsupp.single (Sum.map top top z) 1)) =
            (X ^ n : (ZMod 2)[X]) • Module.AEval'.of U (Finsupp.single (Sum.map top top z) 1) from
            (Module.AEval'.X_pow_smul_of _ _ n).symm]
        exact Submodule.smul_of_tower_mem _ r (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩))
      obtain ⟨x, i, hi⟩ | ⟨x, i, hi⟩ := b
      · refine ⟨Sum.inl x, (-1 - i).toNat, ?_⟩
        have e : Finsupp.single (Sum.inl (top x)) (1 : ZMod 2) =
            inclFirst _ (Finsupp.single (top x) 1) + inclSecond _ 0 := by
          simp [inclFirst]
        rw [Sum.map_inl, e, coneU_pow_apply, map_zero, map_zero, lowerLevel_pow_top]
        have hi' : i < 0 := hi
        simp [inclFirst]
        congr 3
        exact Subtype.ext (by simp; omega)
      · refine ⟨Sum.inr x, (-1 - i).toNat, ?_⟩
        have e : Finsupp.single (Sum.inr (top x)) (1 : ZMod 2) =
            inclSecond _ (Finsupp.single (top x) 1) := by
          simp [inclSecond]
        rw [Sum.map_inr, e, coneU_pow_inclSecond, lowerLevel_pow_top]
        have hi' : i < 0 := hi
        simp [inclSecond]
        congr 3
        exact Subtype.ext (by simp; omega)
  unfold Involutive.homology polynomialHomology
  have hN : IsNoetherian (ZMod 2)[X] (Module.AEval' U) :=
    @isNoetherian_of_isNoetherianRing_of_finite _ _ _ (Module.AEval.instAddCommGroup _) _ _ this
  have : Module.Finite (ZMod 2)[X] (stableCycles U (Involutive.differential δ ι)) :=
    ⟨(Submodule.fg_top _).2 (hN.noetherian _)⟩
  exact Module.Finite.quotient (ZMod 2)[X] _

end FloerTheory.InvolutiveCobordism
