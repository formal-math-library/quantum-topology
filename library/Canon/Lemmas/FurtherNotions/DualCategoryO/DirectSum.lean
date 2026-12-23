/-
The graded dual as the direct sum of the duals of the weight spaces.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.GradedDual

/-!
# The graded dual as a direct sum

## Main statement

* `FurtherNotions.GradedDual.isGradedDual_iff_directSum`: the graded dual of `V` is the direct sum of
  the duals of the weight spaces, on which the algebra acts through the inverse of the antipode.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open GarsideBaxter.Transfer DirectSum
open scoped ModuleCat

namespace FurtherNotions

namespace FiniteForms

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] {p : ι → Submodule ℂ V}

/-- The forms on `V` that vanish on all but finitely many summands are the elements of the direct
sum of the duals of the summands. -/
theorem exists_directSum (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) :
    ∃ g : (⨁ i, Dual ℂ (p i)) →ₗ[ℂ] Dual ℂ V, (∀ x i (v : p i), g x v = x i v) ∧
      Function.Injective g ∧
      ∀ l : Dual ℂ V, l ∈ LinearMap.range g ↔ {i | ∃ v ∈ p i, l v ≠ 0}.Finite := by
  classical
  let g : (⨁ i, Dual ℂ (p i)) →ₗ[ℂ] Dual ℂ V :=
    DirectSum.toModule ℂ ι _ fun i => (componentProjection p i).dualMap
  have hg : ∀ x i (v : p i), g x v = x i v := fun x i v => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j l =>
      rw [show DirectSum.of (fun i => Dual ℂ (p i)) j l = DirectSum.lof ℂ ι _ j l from rfl,
        DirectSum.toModule_lof, LinearMap.dualMap_apply]
      obtain rfl | hj := eq_or_ne i j
      · rw [DirectSum.lof_apply]
        exact congrArg l (Subtype.ext (componentProjection_apply_of_mem hind htop v.2))
      · rw [componentProjection_apply_of_ne hind htop hj v.2, map_zero, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ hj, LinearMap.zero_apply]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]; rfl
  refine ⟨g, hg, fun x y h => DFinsupp.ext fun i => LinearMap.ext fun v => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [← hg, ← hg, h]
  · rintro ⟨x, rfl⟩
    refine (DFinsupp.finite_support x).subset fun i ⟨v, hv, h⟩ h0 => h ?_
    rw [hg x i ⟨v, hv⟩, h0, LinearMap.zero_apply]
  · intro hl
    refine ⟨DirectSum.mk (fun i => Dual ℂ (p i)) hl.toFinset fun i => l.domRestrict (p i),
      ext_of_iSup htop fun i v hv => (hg _ i ⟨v, hv⟩).trans ?_⟩
    by_cases hi : i ∈ hl.toFinset
    · rw [DirectSum.mk_apply_of_mem hi]
      rfl
    · rw [DirectSum.mk_apply_of_notMem hi, LinearMap.zero_apply]
      by_contra h
      exact hi (hl.mem_toFinset.2 ⟨v, hv, Ne.symm h⟩)

end FiniteForms

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V D : ModuleCat.{0} (borel C q)}

/-- **The graded dual `V^* = ⊕_ω V_ω^*`**, with the action `(x u)(v) = u(S⁻¹(x) v)`: let `S` be the
antipode of the Borel algebra.  Then `D` is the graded dual of `V` if and only if `V` is the sum of
its weight spaces `V_ω` and `D` the direct sum of their duals, with this action. -/
theorem GradedDual.isGradedDual_iff_directSum {S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ}
    (hSk : ∀ s i, S (QuantumAffine.Borel.k C q s i) = op (QuantumAffine.Borel.k C q (-s) i))
    (hSe : ∀ i, S (QuantumAffine.Borel.e C q i) =
      op (-(QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.e C q i)))
    (hS0 : ∀ p, S (eNought C q p) =
      op (-(QuantumAffine.Borel.kZero C q (-1) * eNought C q p))) :
    IsGradedDual C q V D ↔ (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤ ∧
      ∃ (e : D ≃ₗ[ℂ] ⨁ ω : I → ℂˣ, Dual ℂ (QuantumAffine.Borel.weightSpace C q V ω))
        (φ : D →ₗ[ℂ] Dual ℂ V),
        (∀ u ω (v : QuantumAffine.Borel.weightSpace C q V ω), φ u v = e u ω v) ∧
          ∀ x u v, φ (x • u) v = φ u (S.symm (op x) • v) := by
  have hind := GarsideBaxter.Borel.iSupIndep_weightSpace C q V
  constructor
  · intro h
    obtain ⟨φ, hφ, hrange, -, hadj⟩ := exists_pairing h
    obtain ⟨g, hg, hinj, hg'⟩ := FiniteForms.exists_directSum hind h.1
    have hr : LinearMap.range φ = LinearMap.range g :=
      Submodule.ext fun l => (hrange l).trans (hg' l).symm
    refine ⟨h.1, (LinearEquiv.ofInjective φ hφ).trans
      ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g hinj).symm), φ,
      fun u ω v => ?_, fun x u v => ?_⟩
    · rw [← hg]
      exact LinearMap.congr_fun (congrArg Subtype.val ((LinearEquiv.ofInjective g hinj
        ).apply_symm_apply (LinearEquiv.ofEq _ _ hr ⟨φ u, u, rfl⟩))).symm (v : V)
    · rw [← hadj S hSk hSe hS0, AlgEquiv.apply_symm_apply, unop_op]
  · rintro ⟨htop, e, φ, he, hadj⟩
    obtain ⟨g, hg, hinj, hg'⟩ := FiniteForms.exists_directSum hind htop
    have hφ : φ = g ∘ₗ e := LinearMap.ext fun u => FiniteForms.ext_of_iSup htop fun ω v hv =>
      (he u ω ⟨v, hv⟩).trans (hg (e u) ω ⟨v, hv⟩).symm
    have hS (y x : borel C q) (h : S y = op x) (u : D) (v : V) : φ (x • u) v = φ u (y • v) := by
      rw [hadj, ← h, AlgEquiv.symm_apply_apply]
    have hk (s i) := hS _ _ ((hSk (-s) i).trans (by rw [neg_neg]))
    refine ⟨htop, φ, ?_, fun l => ?_, fun u v => ⟨fun s i => hk s i u v, fun i => ?_,
      fun l j h => ?_⟩⟩
    · rw [hφ]
      exact hinj.comp e.injective
    · rw [← hg', hφ, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    · have h : S (-(QuantumAffine.Borel.e C q i * QuantumAffine.Borel.k C q (-1) i)) =
          op (QuantumAffine.Borel.e C q i) := by
        rw [map_neg, map_mul, hSe, hSk, neg_neg, ← op_mul, ← op_neg, mul_neg, neg_neg, ← mul_assoc,
          borel_k_mul_k_neg, one_mul]
      rw [hS _ _ h, neg_smul, map_neg, mul_smul]
    · have hK : S (QuantumAffine.Borel.kZero C q (-1)) = op (QuantumAffine.Borel.kZero C q 1) := by
        simpa using kZero_induction (P := fun x y => S x = op y) (map_one S) hSk
          (fun {x y x' y'} h h' => by rw [map_mul, h, h', ← op_mul]) (-1)
      have hkk : QuantumAffine.Borel.kZero C q 1 * QuantumAffine.Borel.kZero C q (-1) = 1 :=
        kZero_induction (P := fun x y => x * y = 1) (one_mul 1) borel_k_mul_k_neg
          (fun {x y x' y'} h h' => by rw [mul_assoc, ← mul_assoc x', h', one_mul, h]) 1
      have h0 : S (-(eNought C q ⟨(l, j), h⟩ * QuantumAffine.Borel.kZero C q (-1))) =
          op (eNought C q ⟨(l, j), h⟩) := by
        rw [map_neg, map_mul, hS0, hK, ← op_mul, ← op_neg, mul_neg, neg_neg, ← mul_assoc, hkk,
          one_mul]
      refine (hS _ _ h0 u v).trans ?_
      rw [neg_smul, map_neg, mul_smul]
      rfl

end FurtherNotions
