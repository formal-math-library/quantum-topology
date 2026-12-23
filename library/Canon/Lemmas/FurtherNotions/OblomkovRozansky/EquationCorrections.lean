import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationValue
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RootDerivative

/-!
# The corrections of a push-forward

The push-forward from the zeros of an equation has two copies of the factorization.  In the first
copy its corrections are those of the factorization.  So they are in the second, for the roots that
commute with the retraction to the zeros.

## Main results

* `FurtherNotions.OblomkovRozansky.fst_koszul_diff`, `FurtherNotions.OblomkovRozansky.koszul_diff`: the
  corrections.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory
open FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : SplitEquation Z S) {F : S.Point → ℂ} (M : MixedFactorization Z fun z => F (E.toFun z))

/-- A cochain on the zeros, extended along the retraction. -/
def pullRetract {W : Type*} [AddCommGroup W] [Module ℂ W] (m : Z.cochains W) : S.cochains W :=
  ⟨fun T s => m.1 T (E.retract s), fun T =>
    comp_mem_regularMaps E.retract (fun _ => E.retract_mem) (m.2 T)⟩

/-- The Chevalley–Eilenberg differential of an extended cochain, if the retraction commutes with
the roots that occur. -/
theorem ce_pullRetract {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) (m : Z.cochains W)
    {T : Finset (Root n ℓ)} {s : S.Point}
    (h : ∀ a ∈ T, ∀ t : ℂ, m.1 (T.erase a) (E.retract ((rootSubgroup (G := G) a t)⁻¹ • s)) =
      m.1 (T.erase a) ((rootSubgroup (G := G) a t)⁻¹ • E.retract s)) :
    S.ce ρ (pullRetract E m).1 T s = Z.ce ρ m.1 T (E.retract s) := by
  rw [ce, ce, ceOn, ceOn]
  simp only [Finset.sum_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· - ·) ?_ ?_
  · rw [Forms.ext_apply, Forms.ext_apply]
    split_ifs with ha
    · refine congrArg (_ • ·) ?_
      rw [lieForm, lieForm, lie_apply hρ a ((pullRetract E m).2 _), lie_apply hρ a (m.2 _)]
      exact congrArg curveDeriv (funext fun t => congrArg _ (h a ha t))
    · rfl
  · simp only [bracketForm, Finset.sum_apply, Forms.ext_apply, Forms.int]
    rfl

/-- The extended differential, on an extended cochain. -/
theorem act_liftDiff_pullRetract (m : Z.cochains M.carrier) (T : Finset (Root n ℓ)) (s : S.Point) :
    S.act M.sign M.sign (E.liftDiff M) (pullRetract E m).1 T s =
      Z.act M.sign M.sign M.diff m.1 T (E.retract s) := by
  rw [show E.liftDiff M = fun T s => M.diff T (E.retract s) from
    funext fun T => funext (E.liftDiff_eq M T)]
  rfl

/-- On a constant the extended total operator has the value of the total operator on the zeros,
extended along the retraction. -/
theorem liftTotal_constC (v : M.carrier) :
    E.liftTotal M (constC v) = pullRetract E (cochainTotal M (constC v)) := by
  have hc : (constC v : S.cochains M.carrier) = pullRetract E (constC v) :=
    Subtype.ext (funext fun T => funext fun s => by
      by_cases hT : T = ∅ <;> simp [pullRetract, Forms.single, hT])
  refine Subtype.ext (funext fun T => funext fun s => ?_)
  refine congrArg₂ (· + ·) ((congrArg (fun m : S.cochains M.carrier => S.ce M.rep m.1 T s) hc).trans
    (ce_pullRetract E M.rational _ fun a _ t => ?_)) ?_
  · by_cases hT : T.erase a = ∅ <;> simp [Forms.single, hT]
  · exact (congrArg (fun m : S.cochains M.carrier =>
      S.act M.sign M.sign (E.liftDiff M) m.1 T s) hc).trans (act_liftDiff_pullRetract E M _ T s)

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
  {T : Finset (Root n ℓ)} (hT : T ≠ ∅)
include hT

/-- The error of the extended operator has no component on roots that commute with the
retraction. -/
theorem curvature_constC_eq_zero
    (hr : ∀ a ∈ T, ∀ (t : ℂ) (s : S.Point), E.retract (rootSubgroup (G := G) a t • s) =
      rootSubgroup (G := G) a t • E.retract s) (v : M.carrier) :
    (E.curvature M hF (constC v)).1 T = 0 := by
  have key (s : S.Point) : E.eqn s • (E.curvature M hF (constC v)).1 T s = 0 := by
    have h₁ : (E.liftTotal M (E.liftTotal M (constC v))).1 T s =
        (cochainTotal M (cochainTotal M (constC v))).1 T (E.retract s) := by
      rw [liftTotal_constC]
      refine congrArg₂ (· + ·) (ce_pullRetract E M.rational _ fun a ha t => ?_)
        (act_liftDiff_pullRetract E M _ T s)
      rw [rootSubgroup_inv, hr a ha]
    have h₂ := congrFun (congrFun (congrArg Subtype.val (E.mulC_curvature M hF (constC v))) T) s
    refine h₂.trans ?_
    show (E.liftTotal M (E.liftTotal M (constC v))).1 T s -
      F s • Forms.single ∅ (fun _ => v) T s = 0
    rw [h₁, cochainTotal_cochainTotal, Forms.single_apply_ne hT]
    show _ • Forms.single ∅ (fun _ => v) T (E.retract s) - _ = 0
    rw [Forms.single_apply_ne hT]
    simp
  have h0 : (⟨Forms.single T ((E.curvature M hF (constC v)).1 T), single_mem_cochains T
      ((E.curvature M hF (constC v)).2 T)⟩ : S.cochains M.carrier) = 0 :=
    E.mulC_fn_injective (Subtype.ext (funext fun U => funext fun s => by
      rw [map_zero]
      show E.eqn s • Forms.single T _ U s = 0
      by_cases hU : U = T
      · rw [hU, Forms.single_apply_self, key]
      · rw [Forms.single_apply_ne hU]
        exact smul_zero _))
  exact (Forms.single_apply_self T _).symm.trans (congrFun (congrArg Subtype.val h0) T)

/-- In the first copy the corrections of the push-forward are those of the factorization. -/
theorem fst_koszul_diff (s : S.Point) (w : M.carrier × M.carrier) :
    ((E.koszul M hF hF').diff T s w : M.carrier × M.carrier).1 = M.diff T (E.retract s) w.1 := by
  have e := congrFun₂ (congrArg Subtype.val (E.fst_koszulTotal_sub M hF (constC w))) T s
  rw [Equation.valueC_constC, Equation.valueC_constC, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
    E.liftTotal_sub_constC, coe_mulC, coe_signC, Forms.totalSign, coe_constC,
    Forms.single_apply_ne hT, Pi.zero_apply, map_zero, smul_zero, smul_zero, add_zero] at e
  exact e.trans (congrArg (fun L : M.carrier →ₗ[ℂ] M.carrier => L w.1) (E.liftDiff_eq M T s))

/-- The corrections of the push-forward for roots that commute with the retraction to the zeros. -/
theorem koszul_diff
    (hr : ∀ a ∈ T, ∀ (t : ℂ) (s : S.Point), E.retract (rootSubgroup (G := G) a t • s) =
      rootSubgroup (G := G) a t • E.retract s) (s : S.Point) (w : M.carrier × M.carrier) :
    (E.koszul M hF hF').diff T s w =
      (M.diff T (E.retract s) w.1, M.diff T (E.retract s) w.2) := by
  refine Prod.ext (fst_koszul_diff E M hF hF' hT s w) ?_
  have e := congrFun₂ (congrArg Subtype.val (E.snd_koszulTotal_sub M hF (constC w))) T s
  rw [Equation.valueC_constC, Equation.valueC_constC, AddSubgroupClass.coe_sub, Pi.sub_apply,
    Pi.sub_apply, E.liftTotal_sub_constC, coe_signC, Forms.totalSign,
    curvature_constC_eq_zero E M hF hT hr, Pi.zero_apply, map_zero, smul_zero, sub_zero] at e
  exact e.trans (congrArg (fun L : M.carrier →ₗ[ℂ] M.carrier => L w.2) (E.liftDiff_eq M T s))

end FurtherNotions.OblomkovRozansky

end
