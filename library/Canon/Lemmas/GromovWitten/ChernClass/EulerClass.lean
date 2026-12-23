/-
The Chern classes of curve bundles and of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.ChernClass.TorusQuotient
import Canon.Lemmas.GromovWitten.ChernClass.Transport
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.Hodge.ChernClass

/-!
# The Chern classes of curve bundles

The Chern classes of a curve bundle of weights one are the coefficients of its equivariant Euler
class.  For the bundle of regular differentials these are the classes `hodgeClass g n j`.

## Main results

* `GromovWitten.CurveBundle.isChernClasses_iff`.
* `GromovWitten.isChernClasses_hodgeBundle_iff`.
-/

open AlgebraicTopology Set StableMappingClass StableMappingClass.Moduli StableNodalCurve Polynomial

universe u v

noncomputable section

namespace GromovWitten

/-- The Chern classes of a bundle of rank zero. -/
theorem isChernClasses_of_rank_zero {V B : Type u} [MulAction ℂ V] [TopologicalSpace V]
    [TopologicalSpace B] {p : C(V, B)} (hp : IsComplexOrbibundle p 0)
    {c : ℕ → ComplexCohomology B} :
    IsChernClasses p 0 c ↔ (∀ j, 0 < j → c j = 0) ∧ c 0 = 1 := by
  have hV := hp.zero_smul_eq
  refine ⟨fun h => ⟨h.2.2.1, h.2.1⟩, fun h => ⟨hp, h.2, h.1, fun j => ?_,
    ⟨Quot.lift (fun q => p q.1.1) ?_, continuous_quot_lift _
      (p.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩, 0, fun _ _ _ => rfl,
    ⟨0, map_zero (ComplexCohomology.of (X := ProjectiveCompletion V) (2 * 1)),
      Submodule.zero_mem _, fun x hx => absurd (hV x) hx⟩, by simp⟩⟩
  · rcases j.eq_zero_or_pos with rfl | hj
    · exact h.2 ▸ isPureDegree_one
    · exact ⟨0, (h.1 j hj).trans (map_zero _).symm⟩
  · rintro q q' ⟨a, -, h, -⟩
    rw [← h, ← hV q.1.1, smul_smul, mul_zero]

/-- Classes carried along a homeomorphism and back. -/
theorem cohomologyRingTransport_symm {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (a : ComplexCohomology X) :
    cohomologyRingTransport ℂ (e : C(X, Y)) (cohomologyRingTransport ℂ (e.symm : C(Y, X)) a) =
      a := by
  rw [cohomologyRingTransport_cohomologyRingTransport,
    show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
      ContinuousMap.ext e.symm_apply_apply, cohomologyRingTransport_eq_map,
    singularCohomologyRingMap_id]
  rfl

variable {g n : ℕ}

/-- A curve bundle of weights one is a complex vector bundle over the orbifold of stable curves. -/
theorem CurveBundle.isComplexOrbibundle {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, w i = 1) (hg : 2 < 2 * g + n) {T : Type 1} [TopologicalSpace T] [MulAction ℂ T]
    (i : T ≃ₜ V.Total) (hi : ∀ (a : ℂ) x, i (a • x) = a • i x) {p : C(T, Moduli g n)}
    (hp : ∀ x, (i x).proj = p x) : IsComplexOrbibundle p (Fintype.card ι) := by
  have hw' (i) : 0 < w i := (hw i).symm ▸ one_pos
  obtain ⟨i', hp', hs', -⟩ := V.exists_homeomorph_small (Fintype.equivFin ι).symm hw' hg
  exact (Orbibundle.isComplexOrbibundle _ fun _ => hw _).of_homeomorph (toSmallModuli g n)
    (i.trans i') (fun a x => (congrArg i' (hi a x)).trans (hs' a (i x)).symm)
    fun x => (hp' (i x)).trans (congrArg _ (hp x))

/-- **The Chern classes of a curve bundle** of weights one, and of every bundle homeomorphic to it,
are the coefficients of its equivariant Euler class. -/
theorem CurveBundle.isChernClasses_iff {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, w i = 1) (hw' : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) {T : Type 1} [TopologicalSpace T]
    [MulAction ℂ T] (i : T ≃ₜ V.Total) (hi : ∀ (a : ℂ) x, i (a • x) = a • i x)
    {p : C(T, Moduli g n)} (hp : ∀ x, (i x).proj = p x) {c : ℕ → ComplexCohomology (Moduli g n)} :
    IsChernClasses p (Fintype.card ι) c ↔ (∀ j, Fintype.card ι < j → c j = 0) ∧
      V.eulerPolynomial hw' hg =
        ∑ j ∈ Finset.range (Fintype.card ι + 1), C (c j) * X ^ (Fintype.card ι - j) := by
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    have hV := V.isComplexOrbibundle hw hg i hi hp
    rw [h] at hV
    rw [CurveBundle.eulerPolynomial_of_isEmpty, isChernClasses_of_rank_zero hV, zero_add,
      Finset.sum_range_one, pow_zero, mul_one, ← C_1, C_inj, eq_comm (a := c 0)]
  | m + 1 =>
    have := nonempty_moduli hg
    have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
    let e := (Fintype.equivFinOfCardEq h).symm
    let E := (V.reindex e).smallOrbibundle (fun _ => hw' _) hg
    obtain ⟨i', hp', hs', -⟩ := V.exists_homeomorph_small e hw' hg
    let τ := cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))
    have hτ : Function.Injective τ := Function.LeftInverse.injective
      (cohomologyRingTransport_symm (toSmallModuli g n).symm)
    obtain ⟨c', rfl⟩ : ∃ c' : ℕ → _, c = fun j => τ (c' j) := ⟨_, funext fun j =>
      (cohomologyRingTransport_symm (toSmallModuli g n) (c j)).symm⟩
    rw [← isChernClasses_transport (toSmallModuli g n) (i.trans i') (p' := E.proj)
      (fun a x => (congrArg i' (hi a x)).trans (hs' a (i x)).symm)
      fun x => (hp' (i x)).trans (congrArg _ (hp x)), CurveBundle.eulerPolynomial_eq e]
    refine (E.isChernClasses_iff fun _ => hw _).trans (and_congr ?_ ?_)
    · exact forall₂_congr fun j _ => (map_eq_zero_iff τ hτ).symm
    · rw [← (Polynomial.map_injective τ.toRingHom hτ).eq_iff, Polynomial.map_sum]
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      rfl

/-- **The Chern classes of the Hodge bundle**, and of every bundle homeomorphic to it, are the
classes `hodgeClass g n j`. -/
theorem isChernClasses_hodgeBundle_iff (hg : 2 < 2 * g + n) {T : Type 1} [TopologicalSpace T]
    [MulAction ℂ T] (i : T ≃ₜ (hodgeBundle g n).Total) (hi : ∀ (a : ℂ) x, i (a • x) = a • i x)
    {p : C(T, Moduli g n)} (hp : ∀ x, (i x).proj = p x) {c : ℕ → ComplexCohomology (Moduli g n)} :
    IsChernClasses p g c ↔ ∀ j, c j = hodgeClass g n j := by
  have h := (hodgeBundle g n).isChernClasses_iff (fun _ => rfl) (fun _ => one_pos) hg i hi hp
    (c := c)
  rw [Fintype.card_fin] at h
  refine h.trans ⟨fun ⟨h1, h2⟩ j => ?_, fun h => ⟨fun j hj => ?_, ?_⟩⟩
  · rcases le_or_gt j g with hj | hj
    · rw [coe_hodgeClass hg hj, h2, coeff_sum_sub c hj]
    · rw [h1 j hj, hodgeClass_eq_zero hj]
      rfl
  · rw [h j, hodgeClass_eq_zero hj]
    rfl
  · ext1 k
    rcases le_or_gt k g with hk | hk
    · conv_rhs => rw [← Nat.sub_sub_self hk, coeff_sum_sub c (Nat.sub_le g k), h,
        coe_hodgeClass hg (Nat.sub_le g k), Nat.sub_sub_self hk]
    · have h1 := (hodgeBundle g n).natDegree_eulerPolynomial_le (fun _ => one_pos) hg
      rw [Fintype.card_fin] at h1
      rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hk), coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)) hk)]

end GromovWitten
