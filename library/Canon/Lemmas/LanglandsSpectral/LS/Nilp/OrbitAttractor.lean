import Canon.Lemmas.LanglandsSpectral.LS.Nilp.NeutralConjugates
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicOfOrbit
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# The parabolic subgroup of a nilpotent element as an attractor

Let `e` be nilpotent with neutral element `h` in the Lie algebra of a maximal torus.  A multiple of
`h` is the derivative of a cocharacter, up to a central vector, and the subgroup that keeps the
weights at least two of `h` is the attractor of this cocharacter: a point that fixes `e` takes `h`
to the sum of `h` and an element of weight at least one, a point of the attractor brings it back to
`h`, and a point that fixes `h` lies in the attractor.

## Main results

* `LanglandsSpectral.exists_attractorIdeal_eq`: the parabolic subgroup of a nilpotent element is the
  attractor of a cocharacter.
* `LanglandsSpectral.apply_eq_zero_of_adjoint_eq`: the functions that vanish on the centraliser of a
  vector of a torus.
-/

noncomputable section

universe u v

open HopfAlgebra Module PositiveGradedBialgebra SatakeTheory.Parabolic WithConv

open scoped Coalgebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- A point that fixes a vector of the torus vanishes on the functions whose degree is not zero at
this vector. -/
theorem apply_eq_zero_of_adjoint_eq {x : PointDerivation k (AddMonoidAlgebra k X)}
    {g : WithConv (H →ₐ[k] k)}
    (hg : lieAdjointRepresentation k H g (PointDerivation.map φ x) = PointDerivation.map φ x)
    {y : X} (hy : characterDifferential y x ≠ 0) {a : H} (ha : a ∈ (innerAction φ).grading y) :
    g.ofConv a = 0 := by
  obtain ⟨c, rfl⟩ := exists_torusVector_eq x
  rw [characterDifferential_torusVector] at hy
  let ψ : WithConv (H →ₗ[k] k) :=
    toConv (PointDerivation.toForm k H (PointDerivation.map φ (torusVector k X c)))
  let g' : WithConv (H →ₗ[k] k) := toConv g.ofConv.toLinearMap
  have hψ : g' * ψ = ψ * g' := by
    have h := congrArg (· * g')
      (PointDerivation.toConv_toForm_adjoint g.ofConv (PointDerivation.map φ (torusVector k X c)))
    rw [show PointDerivation.adjoint g.ofConv (PointDerivation.map φ (torusVector k X c)) = _
      from hg] at h
    simp only [g', mul_assoc, toConv_pointInv_mul_toLinearMap, mul_one] at h
    exact h.symm
  let τ : Points k H (DualNumber k) :=
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (dualCharacter c)
  let γ : Points k H (DualNumber k) := pointsMap k H (inlAlgHom k k) (Points.ofAlgHom k H g.ofConv)
  let J (f : WithConv (H →ₗ[k] k)) : WithConv (H →ₗ[k] DualNumber k) :=
    toConv (TrivSqZeroExt.inrHom k k ∘ₗ f.ofConv)
  have hτ : τ.toConvForm = 1 + J ψ := by
    refine WithConv.ext (LinearMap.ext fun b => ?_)
    change AddMonoidAlgebra.lift k (DualNumber k) X (dualCharacter c) (φ b) =
      algebraMap k _ (Coalgebra.counit b) +
        TrivSqZeroExt.inr (PointDerivation.toForm k _ (torusVector k X c) (φ b))
    rw [← CoalgHomClass.counit_comp_apply φ]
    induction φ b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, hf, hg]
      simp only [map_add, TrivSqZeroExt.inr_add]
      abel
    | single y r =>
      have h : PointDerivation.toForm k _ (torusVector k X c) (AddMonoidAlgebra.single y r) =
          r * c y := by
        rw [← characterDifferential_torusVector, characterDifferential_apply, ← smul_eq_mul,
          ← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h]
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
  have h1 : γ.toConvForm * J ψ = J (g' * ψ) := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    refine ((ℛ k x).convMul_apply _ _).trans (Eq.trans ?_ (congrArg
      TrivSqZeroExt.inr ((ℛ k x).convMul_apply g' ψ).symm))
    rw [TrivSqZeroExt.inr_sum]
    exact Finset.sum_congr rfl fun i _ => TrivSqZeroExt.inl_mul_inr _ _
  have h2 : J ψ * γ.toConvForm = J (ψ * g') := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    refine ((ℛ k x).convMul_apply _ _).trans (Eq.trans ?_ (congrArg
      TrivSqZeroExt.inr ((ℛ k x).convMul_apply ψ g').symm))
    rw [TrivSqZeroExt.inr_sum]
    exact Finset.sum_congr rfl fun i _ => TrivSqZeroExt.inr_mul_inl _ _
  have hγτ : γ * τ = τ * γ := Points.toConvForm_injective (by
    rw [Points.toConvForm_mul, Points.toConvForm_mul, hτ, mul_add, add_mul, mul_one, one_mul, h1,
      h2, hψ])
  have h : (innerAction φ).act (dualCharacter c) γ = γ := by
    show τ * γ * τ⁻¹ = γ
    rw [← hγτ, mul_inv_cancel_right]
  have h3 := congrArg TrivSqZeroExt.snd (((innerAction φ).pointHom_act_apply _ γ a).symm.trans
    (congrArg (pointHom · a) h))
  rw [(innerAction φ).mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), show pointHom γ a = TrivSqZeroExt.inl (g.ofConv a) from rfl]
    at h3
  simpa [hy] using h3

/-- An additive map to a field of characteristic zero has a multiple which is a map to the integers,
up to a map which is zero where the values are rational. -/
theorem exists_addMonoidHom_int [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X] (c : X →+ k) :
    ∃ l : X →+ ℤ, (∀ y, l y ≠ 0 → c y ≠ 0) ∧
      ∃ m : ℤ, 0 < m ∧ ∀ y (n : ℤ), c y = n → l y = m * n := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ k).injective)
  let B := Module.Free.chooseBasis ℤ X
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun i => r (c (B i))
  choose z hz using hb
  let l : X →ₗ[ℤ] ℤ := B.constr ℤ fun i => b * z i
  have hl (y : X) : (l y : ℚ) = (b * b : ℤ) * r (c y) := by
    refine LinearMap.congr_fun (B.ext (f₁ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ l)
      (f₂ := ((b * b : ℤ) • r.toAddMonoidHom.comp c).toIntLinearMap) fun i => ?_) y
    have h : (z i : ℚ) = b * r (c (B i)) := by simpa using hz i
    simp [l, h, mul_assoc]
  have hr' (n : ℤ) : r n = n := by simpa using LinearMap.congr_fun hr (n : ℚ)
  refine ⟨l.toAddMonoidHom, fun y h h' => h ?_, b * b,
    mul_self_pos.2 (nonZeroDivisors.coe_ne_zero b), fun y n h => ?_⟩
  · have := hl y
    rw [h', map_zero, mul_zero] at this
    exact_mod_cast this
  · have := hl y
    rw [h, hr'] at this
    exact_mod_cast this

/-- **The parabolic subgroup of a nilpotent element is the attractor of a cocharacter.** -/
theorem exists_attractorIdeal_eq [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {M : FDComod k H}
    (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
    {e f : PointDerivation k H} (he : e ∈ nilpotentCone k H) (hf : ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
    [Module.Free ℤ X] {ι : Type v} [Finite ι] {R : RootDatum ι X (Module.Dual ℤ X)} [R.IsReduced]
    (F : RootDecomposition φ R) {x : PointDerivation k (AddMonoidAlgebra k X)}
    (hx : PointDerivation.map φ x = ⁅e, f⁆) :
    ∃ l : X →+ ℤ, attractorIdeal (innerAction φ) l =
      Ideal.span (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) ''
        ((LieModule.traceForm k (PointDerivation k H) M).orthogonal
          (weightAtLeast k ⁅e, f⁆ 2) : Set (PointDerivation k H))) := by
  have hnil := isNilpotent_ad_of_mem_nilpotentCone he
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    .of_surjective (φ : H →ₐ[k] AddMonoidAlgebra k X) F.surjective
  have : AddGroup.FG X := AddMonoidAlgebra.finiteType_iff_group_fg.1 this
  have : Module.Finite ℤ X := Module.Finite.iff_addGroup_fg.2 this
  obtain ⟨c, rfl⟩ := exists_torusVector_eq x
  obtain ⟨l, hl, m, hm, hlm⟩ := exists_addMonoidHom_int c
  set W := weightAtLeast k ⁅e, f⁆ 0 with hW
  have heig {z : ℤ} {ξ : PointDerivation k H} (h : ⁅⁅e, f⁆, ξ⁆ = (z : k) • ξ) :
      ξ ∈ (LieAlgebra.ad k (PointDerivation k H) ⁅e, f⁆).maxGenEigenspace (z : k) :=
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 h)
  have hWl : (idealLie k (attractorIdeal (innerAction φ) l)).toSubmodule = W := by
    have ht (b : X →+ k) : torusLie φ b ∈ W := by
      refine maxGenEigenspace_le_weightAtLeast _ le_rfl (heig ?_)
      rw [← hx, map_torusVector, lie_torusLie_torusLie, Int.cast_zero, zero_smul]
    have hR (i : ι) : F.rootVec i ∈ W ↔ 0 ≤ l (R.root i) := by
      obtain ⟨n, hn⟩ := hnil
      have h1 : ⁅⁅e, f⁆, F.rootVec i⁆ = c (R.root i) • F.rootVec i := by
        rw [← hx, F.lie_map_rootVec, characterDifferential_torusVector]
      obtain ⟨z, hz, -⟩ := exists_int_of_maxGenEigenspace_ne_bot hf hn (a := c (R.root i)) fun h0 =>
        F.rootVec_ne_zero i ((Submodule.mem_bot k).1 (h0 ▸
          Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 h1)))
      rw [hlm _ z hz, mul_nonneg_iff_of_pos_left hm]
      rw [hz] at h1
      refine ⟨fun h => not_lt.1 fun hz0 => F.rootVec_ne_zero i ?_,
        fun h => maxGenEigenspace_le_weightAtLeast _ h (heig h1)⟩
      refine Submodule.disjoint_def.1 ((Module.End.independent_maxGenEigenspace
        (LieAlgebra.ad k (PointDerivation k H) ⁅e, f⁆)) (z : k)) _ (heig h1)
          ((iSup₂_le fun w hw => le_iSup₂_of_le (w : k) ?_ le_rfl : W ≤ _) h)
      exact_mod_cast (by omega : w ≠ z)
    rw [toSubmodule_idealLie_attractor F l, F.eq_torusRootSpan (W := W) (fun b ξ hξ => by
      simpa using lie_mem_weightAtLeast ⁅e, f⁆ (ht b) hξ) ht]
    simp only [hR]
  have hA : attractorIdeal (innerAction φ) l = generatedIdeal W := by
    rw [attractorIdeal_eq_generatedIdeal, hWl]
  obtain ⟨I, hHopf, hspan, hIW, -⟩ := exists_isHopfIdeal_eq_span hnd he hf
  refine ⟨l, ?_⟩
  rw [← hspan]
  refine le_antisymm (fun a ha => mem_of_forall_point (k := k) I fun g hg => ?_) (hA ▸ hIW)
  have h1 := (forall_orthogonal_iff hnd (toConv g) e _).1 fun η hη =>
    (point_orbitFunction (LieModule.traceForm k (PointDerivation k H) M e) (toConv g) η).symm.trans
      (hg _ (hspan ▸ Ideal.subset_span (Set.mem_image_of_mem _ hη)))
  obtain ⟨p, hp, hpe⟩ := exists_point_adjoint_eq_of_finrank_ker_le hnd he hf h1 (by
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (LieAlgebra.ad k (PointDerivation k H) (lieAdjointRepresentation k H (toConv g)⁻¹ e))
    have h3 := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad k (PointDerivation k H) e)
    rw [finrank_range_ad_adjoint] at h2
    omega)
  let S : Subgroup (WithConv (H →ₐ[k] k)) :=
    { carrier := {g | ∀ a ∈ attractorIdeal (innerAction φ) l, g.ofConv a = 0}
      one_mem' := fun a ha => (isHopfIdeal_attractorIdeal _ l).counit_eq_zero ha
      mul_mem' := fun hg hh => mul_mem_points _ hg hh
      inv_mem' := fun {g} hg a ha => by
        exact hg _ ((isHopfIdeal_attractorIdeal _ l).antipode_mem ha) }
  let d := p⁻¹ * (toConv g)⁻¹
  let ρ := lieAdjointRepresentation k H
  have hd : ρ d e = e := by
    rw [map_mul, Module.End.mul_apply, ← hpe, Representation.inv_self_apply]
  have hdh : ρ d ⁅e, f⁆ = ⁅e, ρ d f⁆ :=
    ((adjointLieEquiv k H d).map_lie e f).trans (congrArg (⁅·, ρ d f⁆) hd)
  obtain ⟨q, hq, hqh⟩ := exists_adjoint_add_eq hx (y := ρ d ⁅e, f⁆ - ⁅e, f⁆)
    (mem_weightAtLeast_of_lie_eq_zero hf hnil (i := 1) ⟨ρ d f - f, by simp [hdh]⟩ (by
      have h2 : ⁅ρ d ⁅e, f⁆, e⁆ = (2 : k) • e := by
        have h3 := ((adjointLieEquiv k H d).map_lie ⁅e, f⁆ e).symm.trans (congrArg (ρ d) hf)
        rw [map_smul, hd] at h3
        exact (congrArg (⁅ρ d ⁅e, f⁆, ·⁆) hd.symm).trans h3
      rw [← lie_skew, sub_lie, h2, hf, sub_self, neg_zero]))
  rw [add_sub_cancel] at hqh
  have hqd : ρ (q * d) (PointDerivation.map φ (torusVector k X c)) =
      PointDerivation.map φ (torusVector k X c) := by
    rw [hx, map_mul, Module.End.mul_apply, hqh]
  have h2 : q * d ∈ S := by
    refine fun a ha => (Ideal.span_le.2 ?_ : attractorIdeal (innerAction φ) l ≤
      RingHom.ker (q * d).ofConv) ha
    rintro a ⟨y, hy, ha⟩
    exact apply_eq_zero_of_adjoint_eq hqd (by
      rw [characterDifferential_torusVector]
      exact hl y hy.ne) ha
  have h3 : toConv g = (q * d)⁻¹ * q * p⁻¹ := by
    simp only [d]
    group
  have hqS : q ∈ S := fun a ha => hq a (hA ▸ ha)
  have hpS : p ∈ S := fun a ha => hp a (hA ▸ ha)
  exact (h3 ▸ S.mul_mem (S.mul_mem (S.inv_mem h2) hqS) (S.inv_mem hpS) : toConv g ∈ S) a ha

end LanglandsSpectral
