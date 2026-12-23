/-
Forms on slices which are integrated over the solutions on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransfer

/-!
# Forms on slices

Forms on the irreducible connections over the slices of an end give forms on the connections over
the four-manifold which see one slice only.  They can be integrated over the solutions if the slices
of these are irreducible.  The constant one can always be integrated, and products with it do not
change the integral.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isIntegrand_one`: the constant one.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral_one_wedge`: products with it.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isIntegrand_comap_slice`: forms on slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of a form with the constant one. -/
theorem SectionForm.one_wedge_apply {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (Ω : SectionForm M V k) (A : M → V) (a : Fin (0 + k) → M → V) :
    SectionForm.wedge (fun _ => AlternatingMap.constOfIsEmpty ℝ (M → V) (Fin 0) (1 : ℝ)) Ω A a =
      Ω A (a ∘ Fin.natAdd 0) := by
  have h : (Fin.natAdd 0 : Fin k → Fin (0 + k)) = finCongr (zero_add k).symm :=
    funext fun i => Fin.ext (zero_add _)
  set g := (Ω A).domDomCongr (finCongr (zero_add k).symm)
  have h1 (b : Fin (0 + k) → M → V) : Ω A (b ∘ Fin.natAdd 0) = g b :=
    congrArg (fun e => Ω A (b ∘ e)) h
  have h2 (σ : Equiv.Perm (Fin (0 + k))) : ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (a ∘ σ) = g a := by
    rw [g.map_perm, Units.smul_def, zsmul_eq_mul, ← mul_assoc, WedgeAlgebra.sign_mul_sign, one_mul]
  rw [wedge_apply, WedgeAlgebra.altSum, h1]
  simp only [AlternatingMap.constOfIsEmpty_apply, const_apply, one_mul, h1, h2, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_zero,
    Nat.cast_one]
  rw [congrArg Nat.factorial (zero_add k), inv_mul_cancel_left₀ (by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace QuaternionBundle

/-- **The constant one** can be integrated. -/
theorem isIntegrand_one {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    (S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) : F.IsIntegrand S
      (fun _ => AlternatingMap.constOfIsEmpty ℝ (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (Fin 0) (1 : ℝ))
        0 where
  exists_isExtDeriv := by
    have h {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : SectionForm.pullback (fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (Fin 0) (1 : ℝ)) B =
            fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) 1 := rfl
    refine ⟨univ, ⟨fun _ _ _ => ?_, fun _ _ _ p _ => ?_⟩,
      ⟨fun _ _ _ _ => rfl, fun {_ _ _ i} => i.elim0⟩, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
      fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩⟩
    · rw [h]
      exact contDiffOn_const
    · rw [h, _root_.extDeriv, fderiv_const_apply]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)
  exists_isCompact := ⟨∅, isCompact_empty, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

namespace Ends

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **Forms on the slices of an end** can be integrated over connections with irreducible slices. -/
theorem isIntegrand_comap_slice [J.Boundaryless] {S : Set (M → FormSpace)} {t : ℝ} (ht : 0 < t)
    (h : ∀ A ∈ S, F.IsNeighbourhood (W.irreducibleOn {t}) A) {k : κ} {i : ℕ}
    {Ψ : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) i}
    {Ψ' : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (i + 1)}
    (hΨ : (N k).bundle.forms.IsExtDeriv (N k).bundle.irreducibles Ψ Ψ')
    (hΨb : (N k).bundle.IsBasic (N k).bundle.irreducibles Ψ)
    (hΨb' : (N k).bundle.IsBasic (N k).bundle.irreducibles Ψ') :
    F.IsIntegrand S (Ψ.comap (sliceForm (W.endAt k).map (ε k * t)))
      (Ψ'.comap (sliceForm (W.endAt k).map (ε k * t))) := by
  have hj := (W.endAt k).isIdentification
  have ht (y : (N k).Slice) : (ε k * t, y) ∈ (W.endAt k).map.source := by
    rw [(W.endAt k).mem_source_map, ← mul_assoc, W.sign_mul_self, one_mul]
    exact ht
  have h𝒟 : W.irreducibleOn {t} ⊆
      {A | sliceForm (W.endAt k).map (ε k * t) A ∈ (N k).bundle.irreducibles} :=
    fun A hA => hA k t rfl
  refine ⟨⟨_, hΨ.comap fun hU hB hB' => ⟨(isSmoothFamily_sliceForm hj ht hU hB).1,
    fun p hp => h𝒟 (hB' hp), (isSmoothFamily_sliceForm hj ht hU hB).2⟩,
      (hΨb.comap_slice hj ht).mono h𝒟, (hΨb'.comap_slice hj ht).mono h𝒟, h⟩,
    range fun y => (W.endAt k).map (ε k * t, y),
      isCompact_range ((W.endAt k).map.continuousOn.comp_continuous (by fun_prop) ht),
        SectionForm.SeesOnly.comap_slice Ψ _, SectionForm.SeesOnly.comap_slice Ψ' _⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Perturbation F}

/-- Equations which are regular up to a dimension are so up to smaller ones. -/
theorem IsRegularUpTo.of_le [J.Boundaryless] {d d' : ℤ} (hW : W.IsRegularUpTo P d) (h : d' ≤ d) :
    W.IsRegularUpTo P d' where
  isMorse := hW.isMorse
  isCylindrical := hW.isCylindrical
  isRegularTo x z hz L hL hL' hd := hW.isRegularTo x z hz L hL hL' (hd.trans h)
  isRegularTo_perturbation k s t z hz L hL hL' hd :=
    hW.isRegularTo_perturbation k s t z hz L hL hL' (hd.trans h)

/-- The integral of the product with the constant one. -/
theorem integral_one_wedge [BoundarylessManifold I M] [T2Space M] {x : ∀ k, (N k).CriticalClass}
    (o : (P.family Unit).Signs (W.withLimits x)) {k : ℕ} (Ω : SectionForm M FormSpace k) :
    W.integral o (SectionForm.wedge
      (fun _ => AlternatingMap.constOfIsEmpty ℝ (M → FormSpace) (Fin 0) (1 : ℝ)) Ω) =
        W.integral o Ω := by
  have h {m : ℕ} (hm : m = k) (Ω' : SectionForm M FormSpace m)
      (h : ∀ A a, Ω' A a = Ω A (a ∘ Fin.cast hm.symm)) : W.integral o Ω' = W.integral o Ω := by
    subst hm
    exact congrArg (W.integral o) (funext fun A => AlternatingMap.ext fun a => h A a)
  exact h (zero_add k) _ fun A a => (Ω.one_wedge_apply A a).trans
    (congrArg (fun e => Ω A (a ∘ e)) (funext fun i => Fin.ext (zero_add _)))

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
