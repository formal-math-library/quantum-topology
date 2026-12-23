/-
Solutions of class `L²_1` of the equation of anti-self-duality in a slice over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.RoughTerms

/-!
# Regularity of solutions in a slice over orbifolds

A one-form of class `L²_1` on compact sets which solves the perturbed equation of anti-self-duality
together with the gauge fixing of a smooth connection is smooth.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_of_isTerm`: regularity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot (imaginary isDiracSymbol_valueSymbol valuesIn valueSymbol)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Multiples of parallel pairings. -/
theorem IsParallelPairing.const_smul {n : ℕ} {T : MetricFrame I X n} {V V' V'' : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] {F : MetricBundle T V}
    {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) (c : ℝ) : IsParallelPairing F F' F'' (c • B) :=
  InstantonKnot.IsParallelPairing.const_smul hB c

namespace QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]
  [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A a κ h : X → FormSpace} {g : X → PiLp 2 fun _ : Fin 4 => FormSpace}

/-- **Solutions of class `L²_1` in a slice are smooth.**  The term `κ` is that of the perturbation
at `A + a`. -/
theorem exists_isConnection_of_isTerm (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A) (ha : F.forms.IsLocalJet a g) (hκ : P.IsTerm (A + a) κ)
    (hh : F.values.IsSmooth h)
    (heq : ∀ᵐ x ∂T.volume, ∑ i, valueSymbol ℍ[ℝ] i (g x i) + formBracket (A x) (a x) +
      (1 / 2 : ℝ) • formBracket (a x) (a x) + κ x = h x) :
    ∃ b, F.IsConnection b ∧ a =ᵐ[T.volume] b ∧ ∀ x, F.deformation A b x +
      (1 / 2 : ℝ) • formBracket (b x) (b x) + P.toFun (A + b) x = h x := by
  have hF := F.isParallelPairing_formBracket
  obtain ⟨b, hb, hab⟩ := ha.exists_isSmooth hE F.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (Z := fun x => formBracket (A x)) (κ := fun x => h x - κ x)
    (fun x u hu => F.onCover.isParallelPairing_formBracket.isSmoothAt
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hA.1 x) hu) (hF.const_smul (1 / 2))
    (heq.mono fun x hx => eq_sub_of_add_eq hx)
    fun m hm => (hh.memLoc _).sub (hκ.memLoc hE ((hA.1.memLoc _).add hm))
  -- the values are imaginary
  have hi := F.isInvariant_imaginary.forms
  have h1 := ((MetricBundle.isParallel_subtype hi).comp
    (MetricBundle.isParallel_projection hi)).isSmooth hb
  have h2 := MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => h1.isSmoothAt x)
    (fun x _ => hb.isSmoothAt x) (by
      filter_upwards [hκ.ae_mem, hab] with x hx hx' _
      refine (valuesIn 4 imaginary).starProjection_eq_self_iff.2 ?_
      rw [← hx', ← add_sub_cancel_left (A x) (a x)]
      exact sub_mem hx (hA.2 x))
  have hbi : F.IsConnection b := ⟨hb, fun x =>
    (valuesIn 4 imaginary).starProjection_eq_self_iff.1 (h2 (mem_univ x))⟩
  -- the equation for smooth forms
  have h3 := (ha.congr hab (ae_eq_refl g)).ae_eq hb.isLocalJet
  have h4 := (hκ.congr_ae (hab.mono fun x hx => congrArg (A x + ·) hx) (ae_eq_refl κ)).ae_eq
    (Perturbation.isTerm_toFun (hA.add hbi))
  refine ⟨b, hbi, hab, fun x => MetricBundle.eqOn_of_ae_eq (F := F.values) isOpen_univ
    (fun x _ => ((isSmoothAt_deformation (hA.1.isSmoothAt x) (hb.isSmoothAt x)).add
      ((hF.const_smul (1 / 2)).isSmoothAt (hb.isSmoothAt x) (hb.isSmoothAt x))).add
        ((P.isSmooth (hA.add hbi)).isSmoothAt x)) (fun x _ => hh.isSmoothAt x) ?_ (mem_univ x)⟩
  filter_upwards [heq, hab, h3, h4] with x hx hx1 hx2 hx3 _
  rw [← hx, deformation_eq, hx1, hx2, hx3]
  rfl

end QuaternionBundle

end FurtherProofs.Orbifold
