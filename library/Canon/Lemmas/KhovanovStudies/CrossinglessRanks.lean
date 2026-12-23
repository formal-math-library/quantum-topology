/-
The graded ranks of Khovanov–Rozansky homology of a diagram without crossings.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathHomology
import Mathlib.RingTheory.Flat.Basic

/-!
# The homology of a diagram of circles

Over a field of characteristic zero the `gl₂` Khovanov–Rozansky homology of a diagram of `N`
circles without crossings has the graded rank `(q + q⁻¹)^N` in homological degree `0`.

## Main results

* `KhovanovStudies.finrank_khRTwoPart_of_crossingless`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped TensorProduct

namespace KhovanovStudies

/-- A submodule that is, in the coordinates of a basis, spanned by the vectors in a set `s` has as
base change a space of the dimension of `s`. -/
theorem finrank_baseChange_of_support {R : Type} [CommRing R] [Nontrivial R] (k : Type) [Field k]
    [Algebra R k] [Module.Flat R k] {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module R V]
    (e : V ≃ₗ[R] (ι → R)) (M : Submodule R V) (P : ι → Prop) [DecidablePred P]
    (hM : ∀ x, x ∈ M ↔ ∀ i, e x i ≠ 0 → P i) :
    Module.finrank k (M.baseChange k) = (Finset.univ.filter P).card := by
  classical
  let f : M →ₗ[R] ({i // P i} → R) :=
    (LinearMap.funLeft R R Subtype.val).comp (e.toLinearMap.comp M.subtype)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (e.map_eq_zero_iff.1 ?_),
      fun v => ⟨⟨e.symm fun i => if h : P i then v ⟨i, h⟩ else 0, (hM _).2 fun i hi => ?_⟩, ?_⟩⟩
    · funext i
      by_contra hi
      exact hi (congrFun hx ⟨i, (hM x.1).1 x.2 i hi⟩)
    · by_contra h
      exact hi (by rw [LinearEquiv.apply_symm_apply]; exact dif_neg h)
    · funext i
      change e (e.symm _) i.1 = _
      rw [LinearEquiv.apply_symm_apply]
      exact dif_pos i.2
  let eM := LinearEquiv.ofBijective f hf
  have : Module.Free R M := Module.Free.of_equiv eM.symm
  have hinj : Function.Injective (M.subtype.baseChange k) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ M.injective_subtype
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_baseChange, eM.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]

/-- Without crossings the graded rank of `KhR₂` of a diagram of `N` circles is `(q + q⁻¹)^N`. -/
theorem finrank_khRTwoPart_of_crossingless (k : Type) [Field k] [CharZero k]
    (so : Lasagna.StateOrders) {D : OrientedTangleDiagram []} (hD : D.numCrossings = 0)
    (p : ℤ × ℤ) :
    (Module.finrank k ((Lasagna.khRTwoPart so D p).baseChange k) : ℤ) =
      if p.1 = 0 then ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^
        D.arcs.loops).coeff p.2 else 0 := by
  classical
  obtain ⟨h, q⟩ := p
  rw [Lasagna.DeathMovie.khRTwoPart_of_crossingless so hD]
  rcases eq_or_ne h 0 with rfl | hh
  · rw [if_pos rfl]
    obtain ⟨e, he⟩ := Lasagna.DeathMovie.exists_linearEquiv_part
      (T := D) hD Fin.instLinearOrder (so D)
    rw [finrank_baseChange_of_support k e _
      (fun S => (D.arcs.loops : ℤ) - 2 * S.card = -q) (he (-q))]
    have expand : ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^
        D.arcs.loops) = ∑ S : Finset (Fin D.arcs.loops),
          LaurentPolynomial.T (2 * (S.card : ℤ) - D.arcs.loops) := by
      have := Fintype.prod_add (fun _ : Fin D.arcs.loops =>
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) (fun _ => LaurentPolynomial.T (-1))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      rw [this]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.card_compl, Fintype.card_fin,
        LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
        Nat.cast_sub (by simpa using Finset.card_le_univ S)]
      congr 1
      ring
    rw [expand, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [LaurentPolynomial.T_apply, Finset.sum_boole]
    refine congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun S _ => ?_))
    show (D.arcs.loops : ℤ) - 2 * S.card = -q ↔ _
    omega
  · rw [if_neg hh, Lasagna.DeathMovie.part_eq_bot hD _ _ hh, Submodule.baseChange_bot]
    simp

end KhovanovStudies

end
