/-
Non-zero elements of degree one in the graded space of the Y-filtration.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.Invariant
import Canon.Lemmas.FurtherTheory.SurgeryBracket.FirstStep

/-!
# Non-zero elements of degree one

If surgery along a Y-graph changes the flat bundles over the boundary of a homology cylinder, with
the integral Heisenberg group as structure group, that extend to the cylinder, then the difference
of the two cylinders is not zero in the part of degree one of the graded space of the Y-filtration.

## Main results

* `FurtherTheory.HomologyCylinders.single_sub_single_notMem`: the difference.
* `FurtherTheory.HomologyCylinders.exists_yGraded_one_ne_zero`: the element.
-/

open Set Clasper FiniteTypeFoundations
open scoped commutatorElement

noncomputable section

/-- Elements of the integral Heisenberg group with the same image in the abelianized group differ
only in the central coordinate. -/
theorem HeisenbergInt.eq_of_abelianization {x y : HeisenbergInt}
    (h : Abelianization.of x = Abelianization.of y) : x.a = y.a ∧ x.b = y.b := by
  let f : HeisenbergInt →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x => .ofAdd (x.a, x.b)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h' : f x = f y := by
    rw [← Abelianization.lift_apply_of f, h, Abelianization.lift_apply_of]
  exact Prod.ext_iff.1 (Multiplicative.ofAdd.injective h')

/-- The integral Heisenberg group is of class two. -/
theorem HeisenbergInt.commutatorElement_commutatorElement (a b c : HeisenbergInt) :
    ⁅⁅a, b⁆, c⁆ = 1 := by
  simp only [commutatorElement_def]
  ext <;> simp [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, one_a, one_b, one_c]
  ring

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ} {M₀ : LagrangianClass g g}

/-- The central coordinate is additive on central differences. -/
theorem heisenberg_mul_inv_mul_c (x y z : HeisenbergInt)
    (h : Abelianization.of x = Abelianization.of y) :
    (((x * y⁻¹ * z).c : ℤ) : ℚ) = x.c - y.c + z.c := by
  obtain ⟨ha, hb⟩ := HeisenbergInt.eq_of_abelianization h
  simp only [HeisenbergInt.mul_c, HeisenbergInt.mul_a, HeisenbergInt.inv_a, HeisenbergInt.inv_b,
    HeisenbergInt.inv_c, ha]
  push_cast
  ring

/-- **A difference of cylinders which is not zero in degree one.**  Let `N` be the result of surgery
on the homology cylinder `M` along a Y-graph.  If some representation of the boundary in the
integral Heisenberg group extends to `M` and not to `N`, then the difference of their classes does
not lie in the second step of the Y-filtration. -/
theorem single_sub_single_notMem (hg : 1 ≤ g) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hMN : M.IsYGraphSurgery N) {θ : PathTransport (modelSurface g g) HeisenbergInt}
    (h1 : ExtendsTo θ M) (h2 : ¬ ExtendsTo θ N) {a b : yGraphClass M₀} (ha : Quot.mk _ M = a.1.1)
    (hb : Quot.mk _ N = b.1.1) :
    Finsupp.single a (1 : ℚ) - Finsupp.single b 1 ∉ yFiltration M₀ 2 := by
  intro hmem
  obtain ⟨p, -, μ, -⟩ := exists_push_standardSurface hg
  have hcyl : ∀ (L : Cobordism g g) (c : yGraphClass M₀), Quot.mk _ L = c.1.1 →
      L.IsHomologyCylinder := fun L c hL => isHomologyCylinder_of_yGraphClass hM ha hL
  have hH := HeisenbergInt.commutatorElement_commutatorElement
  obtain ⟨t, rfl⟩ := h1
  obtain ⟨P, G, hY, U, κ, hκ, hS⟩ := hMN
  obtain ⟨s, r, K, -, -, hsb, -, hrt, hrs⟩ := exists_transport_of_isSurgeryAlong hY hκ hS
    (hcyl N b hb) (lowerCentralSeries_two_eq_bot hH) μ.symm t
  have key : ∀ w : Path (modelBottom g g p) (modelBottom g g p),
      s.toFun (w.map N.param.continuous) = t.toFun (w.map M.param.continuous) := fun w => by
    obtain ⟨u, hu⟩ := exists_bottomValue hcyl μ.symm (lowerCentralSeries_two_eq_bot hH)
      (t.comap M.bottom) w
    have h := (isDegreeLE_iff_vanishes M₀ 1 _).1 (isDegreeLE_one_of_bottomValue hcyl μ.symm hH
      (t.comap M.bottom) (φ := fun x => (x.c : ℚ)) heisenberg_mul_inv_mul_c hu) _ hmem
    have hc : (u a).c = (u b).c := by
      simpa [sub_eq_zero] using h
    rw [← hu a M ha t fun _ => rfl, ← hu b N hb s hsb] at hc
    have hab := HeisenbergInt.eq_of_abelianization (x := s.toFun (w.map N.param.continuous))
      (y := t.toFun (w.map M.param.continuous)) (by
        let bd : C(modelSurface g g, P.coreComplement κ) :=
          ⟨fun y => ⟨M.param y, hS.2.1 y⟩, M.param.continuous.subtype_mk _⟩
        rw [← hrs (w.map bd.continuous) w fun _ => rfl]
        exact hrt _ fun _ => P.param_notMem_image _ _)
    exact HeisenbergInt.ext hab.1 hab.2 hc.symm
  refine h2 ((extendsTo_iff (modelBottom g g p)).2 ⟨s.holonomyHom _, MonoidHom.ext fun c => ?_⟩)
  induction c using Quotient.inductionOn with
  | _ w => exact congrArg Inv.inv (key w)

/-- **A non-zero element of degree one** in the graded space of the Y-filtration. -/
theorem exists_yGraded_one_ne_zero (hg : 1 ≤ g) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hMN : M.IsYGraphSurgery N) {θ : PathTransport (modelSurface g g) HeisenbergInt}
    (h1 : ExtendsTo θ M) (h2 : ¬ ExtendsTo θ N) {a b : yGraphClass M₀} (ha : Quot.mk _ M = a.1.1)
    (hb : Quot.mk _ N = b.1.1) : ∃ x : YGraded M₀ 1, x ≠ 0 :=
  ⟨Submodule.Quotient.mk ⟨_, SurgeryBracket.single_sub_single_mem a b⟩, fun h =>
    single_sub_single_notMem hg hM hMN h1 h2 ha hb
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h))⟩

end FurtherTheory.HomologyCylinders

end
