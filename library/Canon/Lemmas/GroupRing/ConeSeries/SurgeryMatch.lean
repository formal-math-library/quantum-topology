import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Order.Units

/-!
# The equation of a reversed series of a surgery presentation

A series `f` on `G` which becomes, after multiplication by `∏ (gᵢ - 1)`, the translate of the
push-forward of a series `J` on a subgroup, where `∏ (hⱼ - 1) J = z`, satisfies a polynomial
equation.  Read at `-c` it is a series, finite below for the opposite level, whose product by the
factors of the negated classes is the negated translate of `z`.

* `GroupRing.seriesAction_prod_neg_of_surgery`: the equation.
* `GroupRing.apply_neg_eq_mul_coeff_of_surgery`: with a solution in the group algebra, the
  reversed series is that solution up to sign.
-/

open AddMonoidAlgebra

namespace GroupRing

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- **The polynomial equation of the reversed series.** -/
theorem seriesAction_prod_neg_of_surgery {ι κ : Type*} [Fintype ι] [Fintype κ] (incl : G' →+ G)
    (ψ : G →+ ℤ) (g : ι → G) (h : κ → G') (a : G) (ν : ℤ) (z : AddMonoidAlgebra ℤ G')
    {J : G' → ℤ} (hJfin : IsFiniteBelow (ψ.comp incl) J)
    (hJ : seriesAction (∏ j, (single (h j) 1 - 1)) J = ⇑z.coeff)
    {f : G → ℤ} (hfin : IsFiniteBelow ψ f)
    (hf : seriesAction (∏ i, (single (g i) 1 - 1)) f =
      seriesAction (single a ν) (mapSeries incl J)) :
    IsFiniteBelow (-ψ) (fun c => f (-c)) ∧
      seriesAction (∏ k : ι ⊕ κ, (single (-(Sum.elim g (incl ∘ h) k)) 1 - 1)) (fun c => f (-c)) =
        ⇑(mapDomain (fun c => -(a + incl c)) (ν • z)).coeff := by
  set N : G →+ G := -AddMonoidHom.id G with hN
  have hNψ : (-ψ).comp N = ψ := AddMonoidHom.ext fun c => by simp [hN]
  have hrev : mapSeries N f = fun c => f (-c) := funext fun c => by
    conv_lhs => rw [show c = N (-c) by simp [hN]]
    exact mapSeries_eq_apply fun b _ hb => by simpa [hN, neg_eq_iff_eq_neg] using hb
  have hfN : IsFiniteBelow ((-ψ).comp N) f := hNψ.symm ▸ hfin
  refine ⟨fun k => ((hfin k).image Neg.neg).subset fun c hc => ⟨-c, ⟨hc.1, ?_⟩, neg_neg c⟩, ?_⟩
  · simpa using hc.2
  rw [← hrev]
  -- the factors are the negatives of those of `g` and of `incl ∘ h`
  have hprod : ∏ k : ι ⊕ κ, (single (-(Sum.elim g (incl ∘ h) k)) (1 : ℤ) - 1) =
      mapDomain N ((∏ i, (single (g i) 1 - 1)) * mapDomain incl (∏ j, (single (h j) 1 - 1))) := by
    rw [Fintype.prod_sum_type]
    simp [← mapDomainRingHom_apply, map_prod, map_sub, map_mul, mapDomainRingHom, hN]
  have htr : ∀ x : AddMonoidAlgebra ℤ G', mapDomain (fun c => -(a + incl c)) (ν • x) =
      mapDomain N (single a ν * mapDomain incl x) := fun x => by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, AddMonoidAlgebra.mapDomain_add, hx, hy, mul_add]
    | single c r => simp [hN, smul_single, single_mul_single]
  rw [hprod, ← mapSeries_seriesAction hfN, htr, ← mapSeries_coeff N, ← seriesAction_coeff,
    ← mapSeries_coeff incl, ← hJ, mapSeries_seriesAction hJfin]
  congr 1
  rw [mul_comm, map_mul, Module.End.mul_apply, hf, ← Module.End.mul_apply, ← map_mul, mul_comm,
    map_mul, Module.End.mul_apply]

/-- **A solution of the equation in the group algebra is the reversed series up to sign.** -/
theorem apply_neg_eq_mul_coeff_of_surgery {ι κ : Type*} [Fintype ι] [Fintype κ] (incl : G' →+ G)
    (ψ : G →+ ℤ) (g : ι → G) (hg : ∀ i, ψ (g i) ≠ 0) (h : κ → G')
    (hh : ∀ j, ψ (incl (h j)) ≠ 0) (a : G) (ν ν' : ℤˣ) (z : AddMonoidAlgebra ℤ G')
    {J : G' → ℤ} (hJfin : IsFiniteBelow (ψ.comp incl) J)
    (hJ : seriesAction (∏ j, (single (h j) 1 - 1)) J = ⇑z.coeff)
    {f : G → ℤ} (hfin : IsFiniteBelow ψ f)
    (hf : seriesAction (∏ i, (single (g i) 1 - 1)) f =
      seriesAction (single a (ν : ℤ)) (mapSeries incl J))
    {y : AddMonoidAlgebra ℤ G}
    (hy : (∏ k : ι ⊕ κ, (single (-(Sum.elim g (incl ∘ h) k)) 1 - 1)) * y =
      (ν' : ℤ) • mapDomain (fun c => -(a + incl c)) z) (c : G) :
    f (-c) = ((ν * ν' : ℤˣ) : ℤ) * y.coeff c := by
  obtain ⟨hfneg, hfeq⟩ := seriesAction_prod_neg_of_surgery incl ψ g h a ν z hJfin hJ hfin hf
  have hne : ∀ k ∈ (Finset.univ : Finset (ι ⊕ κ)),
      (-ψ) (-(Sum.elim g (incl ∘ h) k)) ≠ 0 := by
    rintro (i | j) -
    · simpa using hg i
    · simpa using hh j
  have heq : (fun c => f (-c)) = ⇑(((ν * ν' : ℤˣ) : ℤ) • y).coeff := by
    refine eq_of_seriesAction_prod_eq Finset.univ hne hfneg
      (isFiniteBelow_of_finite (Finsupp.hasFiniteSupport _)) ?_
    rw [hfeq, seriesAction_coeff, mul_smul_comm, hy, smul_smul, ← Units.val_mul, mul_assoc,
      Int.units_mul_self, mul_one]
    exact congrArg (fun b : AddMonoidAlgebra ℤ G => ⇑b.coeff) <| map_zsmul
      (AddMonoidHom.mk' (mapDomain fun c => -(a + incl c)) (mapDomain_add _)) (ν : ℤ) z
  simpa only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    using congrFun heq c

end GroupRing
