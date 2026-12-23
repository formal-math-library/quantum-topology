/-
The products of a thin unknot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UnknotRing
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MeridianProduct
import Canon.Lemmas.FurtherProofs.KnotContact.Point.OfficialTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductIntegers
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The products of a thin unknot

The ring of an unknot has maps to fields where the meridian or the longitude goes to a variable.
For some point near an unknot a product is the sum of two classes of the torus, so that not all
products vanish there.  Hence the integers in the products of a thin unknot are signs.

## Main results

* `KnotContact.LinkChoices.isPoint`: maps of the ring of data.
* `KnotContact.LinkChoices.exists_product_ne_zero`: some product is not zero.
* `KnotContact.LinkChoices.isUnit_numbers_unknot`: the products of a thin unknot.
-/

open Multiplicative NgDGA Braid

noncomputable section

namespace KnotContact.LinkChoices

variable {K K' : SpaceKnot} {D : LinkChoices K} {hD : D.HasFiniteCounts} {F : Type} [Field F]
  {φ : ChordAlgebra (PureChord K D.point 0) →+* F}

/-- Maps of the ring of data. -/
theorem isPoint (hφ : ∀ c, φ (dA hD c) = 0) : (tripleValues hD).IsPoint φ := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_cokernel hφ
  obtain ⟨hD', h⟩ := D.isWellDefined
  have key (x y) : evalProduct (tripleValues hD).product φ x y = ψ (lowestProduct hD x y) := by
    rw [lowestProduct_eq_extendProduct, hψ]
    rfl
  have hl (b) : leftClass (dA hD) (dB hD) (dB hD b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨b, rfl⟩)
  have hr (c) : rightClass (dA hD) (dC hD) (dC hD c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨c, rfl⟩)
  refine ⟨hφ, fun b y => ?_, fun x c => ?_⟩
  · refine (key _ _).trans ((congrArg ψ
      (h _ 0 _ y ((hl b).trans leftClass_zero.symm) rfl)).trans ?_)
    rw [← key, map_zero, AddMonoidHom.zero_apply]
  · refine (key _ _).trans ((congrArg ψ
      (h x x _ 0 rfl ((hr c).trans rightClass_zero.symm))).trans ?_)
    rw [← key, map_zero]

/-- Some product is not zero in a field where the meridian is not `1` or `-1`. -/
theorem exists_product_ne_zero (hφ : ∀ c, φ (dA hD c) = 0)
    (hμ : ∀ x y : ℤˣ, ((x : ℤ) : F) + (y : ℤ) * φ (Thin.classElement (ofAdd (0, 1))) ≠ 0) :
    ∃ b c, φ ((tripleValues hD).product b c) ≠ 0 := by
  obtain ⟨K', D', a, b, x, y, γ, hK', hab⟩ := exists_isSignedCount_meridian K
  obtain ⟨hD', _, f, g, h, -, -, hf, hp⟩  :=
    IsomorphicFixingTorus.of_isotopicB hK' D' D
  by_contra! h0
  obtain ⟨ψ, hψ⟩ := exists_ringHom_cokernel hφ
  obtain ⟨x', hx'⟩ := leftClass_surjective _ _ (g (leftClass _ _ (Finsupp.single a 1)))
  obtain ⟨y', hy'⟩ := rightClass_surjective _ _ (h (rightClass _ _ (Finsupp.single b 1)))
  have h1 := congrArg ψ (hp _ _ _ _ hx'.symm hy'.symm)
  have h2 : ψ (lowestProduct hD x' y') = 0 := by
    have h0 (b : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1) :
        φ (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)) = 0 := h0 b c
    rw [lowestProduct_eq_extendProduct, hψ]
    simp [extendProduct, map_finsuppSum, h0]
  have h3 : lowestProduct hD' (Finsupp.single a 1) (Finsupp.single b 1) =
      (x : ℤ) • torusClass (dA hD') γ + (y : ℤ) • torusClass (dA hD') (γ * ofAdd (0, 1)) := by
    have h4 := (hD'.count_product ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩).unique
      (hD'.count_product ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩).exists.choose_spec hab
    rw [lowestProduct_eq, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      map_one, one_mul, mul_one, product, h4, map_add, map_zsmul, map_zsmul, map_add, map_zsmul,
      map_zsmul]
    simp [toDegreeZero, wordElement, torusClass]
  have h5 (γ) : ψ (torusClass (dA hD) γ) = φ (Thin.classElement γ) := hψ _
  rw [h3, show ψ (lowestProduct _ _ _) = 0 from h2, map_add, map_zsmul, map_zsmul, hf, hf, map_add,
    map_zsmul, map_zsmul, h5, h5, Thin.map_classElement_mul, zsmul_eq_mul, zsmul_eq_mul] at h1
  refine hμ x y ((Thin.isUnit_map_classElement (φ := φ) γ).mul_left_cancel ?_)
  linear_combination h1

/-- A variable over a finite field. -/
private theorem ratFunc_eq_zero {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : RatFunc (ZMod p)) + (b : RatFunc (ZMod p)) * RatFunc.X = 0) :
    (a : RatFunc (ZMod p)) = 0 ∧ (b : RatFunc (ZMod p)) = 0 := by
  have h1 : (a : Polynomial (ZMod p)) + (b : Polynomial (ZMod p)) * Polynomial.X = 0 :=
    RatFunc.algebraMap_injective (ZMod p) (by simpa using h)
  have h2 := congrArg (Polynomial.coeff · 0) h1
  have h3 := congrArg (Polynomial.coeff · 1) h1
  simp only [← Polynomial.C_eq_intCast, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, Polynomial.coeff_X_one, mul_zero, add_zero,
    Polynomial.coeff_zero, mul_one, Polynomial.coeff_C_succ, zero_add] at h2 h3
  rw [← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p))) a,
    ← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p))) b, h2, h3, map_zero]
  exact ⟨rfl, rfl⟩

variable {n M q k : ℕ} {N : Thin.AxisNames n (M * q) (PureChord K D.point 0)
    (PureChord K D.point 1) (ToKnotChord K D.point 0) (ToKnotChord K D.point 1)
    (FromKnotChord K D.point 1) (FromKnotChord K D.point 2)} {C : Thin.AxisChoice n (M * q)}

/-- **The products of a thin unknot** are short chords up to signs: the integers in them are signs,
and the same for `1` and for the meridian. -/
theorem isUnit_numbers_unknot (hn : 2 ≤ n) (hk : 0 < k) (hM : k + n ≤ M) (hq : 0 < q)
    (hK : K.IsotopicB Knot.unknot)
    (h : Thin.IsAxisTriple N C (.ofWord k M (Thin.unknotWord n)) q (tripleValues hD))
    {x y : ZMod (2 * (M * q)) → Fin n → ℤ} {z : ZMod (2 * (M * q)) → OffDiag (Fin n) → ℤ}
    (hT : (tripleValues hD).HasShortMultiples N q x y z) (s : ZMod (2 * (M * q)))
    (hs : q ∣ s.val) : (∀ i, IsUnit (x s i) ∧ y s i = x s i) ∧ ∀ p, IsUnit (z s p) := by
  have hlen : (Thin.unknotWord n).length = n - 1 := Thin.length_unknotWord n
  have hlet : (Thin.Blocks.ofWord k M (Thin.unknotWord n)).getD k none =
      some (⟨0, by omega⟩, true) := by
    rw [Thin.Blocks.ofWord, List.getD_append_right _ _ _ _ (by simp),
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [Thin.unknotWord]
  refine h.isUnit_numbers hT ⟨Thin.Blocks.length_ofWord (by omega), Thin.Blocks.getD_ofWord
    (by omega), Thin.Blocks.getD_ofWord (by omega), by
      rw [Thin.Blocks.slot_ofWord (by omega)]
      exact Thin.sameCycle_unknotWord n⟩ (by omega) hq
    (fun _ _ => Thin.Blocks.outer_eq_slot_unknotWord (n := n) (by omega)) ⟨k, _, hlet⟩
      (fun p hp => ?_) ?_ s hs
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨φ, hφ, hc⟩ := exists_ringHom_unknot (S := RatFunc (ZMod p)) (u := -1)
      (v := Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by simp) hK hD
    have h1 : φ (Thin.classElement (ofAdd (0, 1))) = RatFunc.X := by
      refine (hc _).trans ?_
      simp
    have h2 (a b : ℤ) (hab : (a : RatFunc (ZMod p)) +
        b * φ (Thin.classElement (ofAdd (0, 1))) = 0) :
        (a : RatFunc (ZMod p)) = 0 ∧ (b : RatFunc (ZMod p)) = 0 := ratFunc_eq_zero (h1 ▸ hab)
    have := charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
    exact ⟨_, _, this, φ, isPoint hφ, exists_product_ne_zero hφ
      fun x _ hxy => Thin.ne_zero_units x (h2 _ _ hxy).1, h2⟩
  · obtain ⟨φ, hφ, hc⟩ := exists_ringHom_unknot (S := ℚ) (u := Units.mk0 2 two_ne_zero) (v := -1)
      (by simp) hK hD
    refine ⟨ℚ, _, φ, two_ne_zero, isPoint hφ, ?_, fun σ hσ => ?_⟩
    · refine (hc _).trans ?_
      simp
    · have h1 := congrArg abs ((hc _).symm.trans hσ)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_mul, abs_zpow] at h1

end KnotContact.LinkChoices

end
