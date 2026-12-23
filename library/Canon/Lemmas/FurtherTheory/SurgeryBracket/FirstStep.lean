/-
The first step of the Y-filtration.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YEquivalenceStep

/-!
# The first step of the Y-filtration

Surgery along a Y-graph is undone inside the Lagrangian cobordisms, so the members of a
Y-equivalence class are joined by steps between members.  Hence the first step of the Y-filtration
consists of the combinations with coefficient sum zero.

## Main results

* `FurtherTheory.SurgeryBracket.isLagrangian_of_isYGraphSurgery`: surgery and its inverse.
* `FurtherTheory.SurgeryBracket.mem_yFiltration_one_iff`: the first step.
* `FurtherTheory.SurgeryBracket.single_sub_single_mem`: differences of members.
-/

open AlgebraicTopology SingularHomology FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ}

/-- A cobordism is Lagrangian if the result of a surgery on it along a Y-graph is. -/
theorem isLagrangian_of_isYGraphSurgery {M N : Cobordism g f} (h : M.IsYGraphSurgery N)
    (hN : N.IsLagrangian) : M.IsLagrangian := by
  have hY := Cobordism.IsYGraphSurgery.isYkSurgery_one h
  have hker : ∀ c c' : integralH1 (modelSurface g f),
      integralH1.map N.param c = integralH1.map N.param c' →
        integralH1.map M.param c = integralH1.map M.param c' := fun c c' e =>
    sub_eq_zero.1 ((map_sub _ c c').symm.trans ((hY.param_eq_zero_iff (c - c')).1
      ((map_sub _ c c').trans (sub_eq_zero.2 e))))
  have hsurj : Function.Surjective (integralH1.map N.param) →
      Function.Surjective (integralH1.map M.param) :=
    (hY.param_comp_iff (ContinuousMap.id _)).2.1
  let t : integralH1 (standardSurface g) →ₗ[ℤ] integralH1 (modelSurface g f) :=
    integralH1.map (modelTop g f)
  let b : integralH1 (standardSurface f) →ₗ[ℤ] integralH1 (modelSurface g f) :=
    integralH1.map (modelBottom g f)
  have ht : ∀ (L : Cobordism g f) x, firstHomologyMap L.top x = integralH1.map L.param (t x) :=
    fun L x => integralH1.map_comp_apply L.param (modelTop g f) x
  have hb : ∀ (L : Cobordism g f) x,
      firstHomologyMap L.bottom x = integralH1.map L.param (b x) :=
    fun L x => integralH1.map_comp_apply L.param (modelBottom g f) x
  obtain ⟨h₁, h₂⟩ := hN
  have hex : ∀ y : integralH1 N.carrier, ∃ c, ∃ x ∈ surfaceLagrangian f, ∃ z,
      c = b x + t z ∧ integralH1.map N.param c = y := fun y => by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, rfl⟩, e⟩ :=
      Submodule.mem_sup.1 (h₁.ge (Submodule.mem_top (x := y)))
    exact ⟨_, x, hx, z, rfl, (map_add _ _ _).trans
      ((congrArg₂ (· + ·) (hb N x).symm (ht N z).symm).trans e)⟩
  constructor
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, rfl⟩ := hsurj (fun y => (hex y).imp fun c ⟨_, _, _, _, e⟩ => e) y
    obtain ⟨_, x, hx, z, rfl, e⟩ := hex (integralH1.map N.param c)
    exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, rfl⟩,
      (congrArg₂ (· + ·) (hb M x) (ht M z)).trans ((map_add _ _ _).symm.trans (hker _ _ e))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, e⟩ := h₂ ⟨x, hx, rfl⟩
    exact ⟨z, hz, (hb M z).trans ((hker _ _ ((hb N z).symm.trans (e.trans (ht N x)))).trans
      (ht M x).symm)⟩

/-- Classes joined by surgeries along Y-graphs are Lagrangian together, and as members of a
Y-equivalence class they differ in the first step. -/
theorem single_sub_single_mem_of_eqvGen {M₀ : LagrangianClass g f} {x y : CobordismClass g f}
    (h : Relation.EqvGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) x y) :
    ((∃ M : Cobordism g f, Quot.mk _ M = x ∧ M.IsLagrangian) ↔
      ∃ M : Cobordism g f, Quot.mk _ M = y ∧ M.IsLagrangian) ∧
    ∀ a b : yGraphClass M₀, a.1.1 = x → b.1.1 = y →
      Finsupp.single a (1 : ℚ) - Finsupp.single b 1 ∈ yFiltration M₀ 1 := by
  induction h with
  | rel x y h =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := h
    refine ⟨⟨fun ⟨M, hM, hL⟩ => ⟨B, rfl, hAB.isLagrangian
      (hL.of_equivalent (Cobordism.equivalent_of_mk_eq hM))⟩, fun ⟨M, hM, hL⟩ => ⟨A, rfl,
        isLagrangian_of_isYGraphSurgery hAB
          (hL.of_equivalent (Cobordism.equivalent_of_mk_eq hM))⟩⟩, fun a b ha hb =>
      Submodule.subset_span (single_sub_single_mem_surgeryBrackets ha.symm hb.symm hAB)⟩
  | refl x =>
    refine ⟨Iff.rfl, fun a b ha hb => ?_⟩
    rw [show a = b from Subtype.ext (Subtype.ext (ha.trans hb.symm)), sub_self]
    exact zero_mem _
  | symm x y _ ih => exact ⟨ih.1.symm, fun a b ha hb => neg_sub (Finsupp.single b (1 : ℚ)) _ ▸
      neg_mem (ih.2 b a hb ha)⟩
  | trans x y z hxy _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun a b ha hb => ?_⟩
    let m : yGraphClass M₀ := ⟨⟨y, ih.1.1 (ha ▸ a.1.2)⟩, .trans _ _ _ a.2 (ha ▸ hxy)⟩
    exact sub_add_sub_cancel (Finsupp.single a (1 : ℚ)) (Finsupp.single m 1) _ ▸
      add_mem (ih.2 a m ha rfl) (ih'.2 m b rfl hb)

variable {M₀ : LagrangianClass g f}

/-- Members of a Y-equivalence class differ in the first step. -/
theorem single_sub_single_mem (a b : yGraphClass M₀) :
    Finsupp.single a (1 : ℚ) - Finsupp.single b 1 ∈ yFiltration M₀ 1 :=
  (single_sub_single_mem_of_eqvGen (.trans _ _ _ (.symm _ _ a.2) b.2)).2 a b rfl rfl

/-- **The first step** of the filtration consists of the combinations with coefficient sum zero. -/
theorem mem_yFiltration_one_iff {x : yGraphClass M₀ →₀ ℚ} :
    x ∈ yFiltration M₀ 1 ↔ Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) x = 0 := by
  constructor
  · refine fun hx => (isDegreeLE_iff_vanishes M₀ 0 fun _ => 1).1
      (fun c M hM P G U κ R W _ _ _ => ?_) x hx
    rw [← Finset.sum_smul, ← Finset.powerset_univ,
      Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty, zero_smul]
  · intro hx
    let c : yGraphClass M₀ := ⟨M₀, .refl _⟩
    have h : x = ∑ d ∈ x.support, x d • (Finsupp.single d (1 : ℚ) - Finsupp.single c 1) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
      simp only [smul_eq_mul, mul_one] at hx
      rw [hx, zero_smul, sub_zero]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Finsupp.sum_single x).symm
    rw [h]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (single_sub_single_mem d c)

end FurtherTheory.SurgeryBracket

end
