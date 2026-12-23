/-
Gauge equivalence of flat connections is an equivalence relation.
-/
import Canon.Geometry.Manifold.FlatConnection.GaugeModuli

/-!
# Classes of flat connections

Gauge equivalence of flat connections is an equivalence relation, so two flat connections have the
same class exactly when they are gauge equivalent.

## Main results

* `FlatConnection.FlatBundle.equivalence_isGaugeEquivalent`.
* `FlatConnection.FlatBundle.mk_eq_mk_iff`.
-/

open MulOpposite
open scoped Manifold ContDiff

universe w

namespace FlatConnection.FlatBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {X Y Z : FlatBundle.{w} IM I G M}

@[refl]
theorem IsGaugeEquivalent.refl (X : FlatBundle.{w} IM I G M) : X.IsGaugeEquivalent X :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl, fun p v => by
    show X.form p (mfderiv _ _ id p v) = _
    rw [mfderiv_id]
    rfl⟩

@[trans]
theorem IsGaugeEquivalent.trans (h : X.IsGaugeEquivalent Y) (h' : Y.IsGaugeEquivalent Z) :
    X.IsGaugeEquivalent Z := by
  obtain ⟨Φ, hp, hs, hf⟩ := h
  obtain ⟨Ψ, hp', hs', hf'⟩ := h'
  refine ⟨Φ.trans Ψ, fun p => (hp' _).trans (hp p), fun a p => ?_, fun p v => ?_⟩
  · show Ψ (Φ _) = _
    rw [hs, hs']
    rfl
  · have e := mfderiv_comp_apply_of_eq (g := Ψ) (f := Φ) p
      (Ψ.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp)) rfl v
    exact (congrArg (Z.form (Ψ (Φ p))) e).trans ((hf' _ _).trans (hf p v))

@[symm]
theorem IsGaugeEquivalent.symm (h : X.IsGaugeEquivalent Y) : Y.IsGaugeEquivalent X := by
  obtain ⟨Φ, hp, hs, hf⟩ := h
  refine ⟨Φ.symm, fun p => ?_, fun a p => ?_, fun p v => ?_⟩
  · rw [← hp, Φ.apply_symm_apply]
  · refine Φ.injective ?_
    show Φ (Φ.symm _) = Φ _
    rw [hs, Φ.apply_symm_apply, Φ.apply_symm_apply]
  · have e := mfderiv_comp_apply_of_eq (g := Φ) (f := Φ.symm) p
      (Φ.contMDiff.mdifferentiableAt (by simp)) (Φ.symm.contMDiff.mdifferentiableAt (by simp)) rfl v
    have key : ∀ f : Y.bundle.E → Y.bundle.E, f = id →
        Y.form (f p) (mfderiv (IM.prod I) (IM.prod I) f p v) = Y.form p v := by
      rintro _ rfl
      rw [mfderiv_id]
      rfl
    exact (hf (Φ.symm p) _).symm.trans ((congrArg (Y.form (Φ (Φ.symm p))) e.symm).trans
      (key (Φ ∘ Φ.symm) (funext Φ.apply_symm_apply)))

/-- Gauge equivalence is an equivalence relation. -/
theorem equivalence_isGaugeEquivalent :
    Equivalence (IsGaugeEquivalent (IM := IM) (I := I) (G := G) (M := M)) :=
  ⟨.refl, .symm, .trans⟩

/-- Flat connections have the same class exactly when they are gauge equivalent. -/
theorem mk_eq_mk_iff :
    (Quot.mk _ X : GaugeModuli.{w} IM I G M) = Quot.mk _ Y ↔ X.IsGaugeEquivalent Y :=
  equivalence_isGaugeEquivalent.quot_mk_eq_iff X Y

end FlatConnection.FlatBundle
