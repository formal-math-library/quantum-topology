import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Subgroup
import Canon.Lemmas.LanglandsSpectral.LS.DerivationPowers
import Canon.Lemmas.LinearAlgebra.DualTensor

/-!
# Closed subgroups given by points and their tangent spaces

The functions vanishing on a group of points form a Hopf ideal.  An ideal `J` kept by the invariant
derivations of a subspace `W` of the Lie algebra, whose tangent spaces at all its points, moved
back to the unit, lie in `W`, contains every ideal `I` kept by the same derivations that vanishes
at the points of `J`.  So equations for a subgroup that have the right tangent spaces at all points
generate its ideal.

## Main results

* `LanglandsSpectral.isHopfIdeal_of_forall_mem_iff`: the ideal of a group of points.
* `LanglandsSpectral.le_of_tangent_le`: equations with the right tangent spaces.
-/

open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- **The functions vanishing on a group of points form a Hopf ideal.** -/
theorem isHopfIdeal_of_forall_mem_iff (S : Subgroup (WithConv (H →ₐ[k] k))) {I : Ideal H}
    (hI : ∀ f, f ∈ I ↔ ∀ g ∈ S, g.ofConv f = 0) : I.IsHopfIdeal k where
  counit_eq_zero f hf := by
    simpa [AlgHom.convOne_apply] using (hI f).1 hf 1 (one_mem S)
  antipode_mem f hf := (hI _).2 fun g hg => (hI f).1 hf g⁻¹ (inv_mem hg)
  map_mkQ_comul_eq_zero f hf := by
    let v : H →ₗ[k] Module.Dual k (S →₀ k) :=
      LinearMap.flip (Finsupp.linearCombination k fun g : S => g.1.ofConv.toLinearMap)
    have hv : ∀ (g : S) (x : H), v x (Finsupp.single g 1) = g.1.ofConv x := fun g x => by simp [v]
    let q : (H ⧸ I.restrictScalars k) →ₗ[k] Module.Dual k (S →₀ k) :=
      Submodule.liftQ _ v fun x hx => LinearMap.mem_ker.2 (Finsupp.lhom_ext fun g c => by
        rw [← Finsupp.smul_single_one, map_smul, hv, (hI x).1 hx g.1 g.2, smul_zero,
          LinearMap.zero_apply])
    have hq : Function.Injective q := LinearMap.ker_eq_bot.1 <| Submodule.ker_liftQ_eq_bot _ _ _
      fun x hx => (hI x).2 fun g hg => by
        rw [← hv ⟨g, hg⟩, show v x = 0 from hx, LinearMap.zero_apply]
    apply TensorProduct.dualDistrib_map_injective (K := k) (V := S →₀ k) (V' := S →₀ k) hq hq
    rw [map_zero]
    refine TensorProduct.ext (Finsupp.lhom_ext fun g c => Finsupp.lhom_ext fun g' c' => ?_)
    have key : ∀ z : H ⊗[k] H, (TensorProduct.dualDistrib k _ _ ∘ₗ TensorProduct.map q q)
        (TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ z)
          (Finsupp.single g c ⊗ₜ Finsupp.single g' c') = (c * c') *
            LinearMap.mul' k k
              (TensorProduct.map g.1.ofConv.toLinearMap g'.1.ofConv.toLinearMap z) :=
      fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
      | tmul a b =>
        simp [q, v]
        ring
    refine (key _).trans (mul_eq_zero_of_right _ ?_)
    rw [← LinearMap.convMul_apply (toConv g.1.ofConv.toLinearMap) (toConv g'.1.ofConv.toLinearMap),
      ← AlgHom.toLinearMap_convMul]
    exact (hI f).1 hf _ (mul_mem g.2 g'.2)

/-- A Hopf ideal is kept by the translations by the linear forms that kill it. -/
theorem formTranslate_mem_of_isHopfIdeal (I : Ideal H) [hI : I.IsHopfIdeal k]
    {φ : WithConv (H →ₗ[k] k)} (hφ : ∀ f ∈ I, φ.ofConv f = 0) {f : H} (hf : f ∈ I) :
    formTranslate k H φ f ∈ I := by
  let I' : Submodule k H := I.restrictScalars k
  have key : ∀ z : H ⊗[k] H, I'.mkQ (TensorProduct.rid k H (φ.ofConv.lTensor H z)) =
      TensorProduct.rid k _ ((I'.liftQ φ.ofConv hφ).lTensor _
        (TensorProduct.map I'.mkQ I'.mkQ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp [I']
      rfl
  refine (Submodule.Quotient.mk_eq_zero I').1 ?_
  rw [← Submodule.mkQ_apply]
  exact (key _).trans (by rw [hI.map_mkQ_comul_eq_zero hf, map_zero, map_zero])

variable [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
/-- Coordinates dual to a basis of a subspace of the Lie algebra compute every function to first
order modulo equations whose tangent space lies in the subspace. -/
theorem exists_forall_sum_smul_sub_mem {ι : Type*} [Fintype ι]
    {W : Submodule k (PointDerivation k H)} (b : Module.Basis ι k W) :
    ∃ x : ι → H, (∀ i, counit (R := k) (x i) = 0) ∧
      ∀ J : Ideal H, J ≤ RingHom.ker (Bialgebra.counitAlgHom k H) →
        (∀ ξ : PointDerivation k H, (∀ f ∈ J, PointDerivation.toForm k H ξ f = 0) → ξ ∈ W) →
        ∀ y ∈ RingHom.ker (Bialgebra.counitAlgHom k H),
          ∑ i, PointDerivation.toForm k H (b i) y • x i - y ∈
            J ⊔ RingHom.ker (Bialgebra.counitAlgHom k H) ^ 2 := by
  classical
  set m := RingHom.ker (Bialgebra.counitAlgHom k H)
  have hm : ∀ a : H, a ∈ m ↔ counit (R := k) a = 0 := fun a => RingHom.mem_ker
  have hcentred : ∀ a : H, a - algebraMap k H (counit (R := k) a) ∈ m := fun a => by
    rw [hm, map_sub, Bialgebra.counit_algebraMap, sub_self]
  let ev : H →ₗ[k] Module.Dual k W := W.subtype.dualMap ∘ₗ (PointDerivation.toForm k H).flip
  have hev : Function.Surjective ev := LinearMap.dualMap_injective_iff.1 <| by
    have : FiniteDimensional k W := b.finiteDimensional_of_finite
    rw [injective_iff_map_eq_zero]
    intro Ψ hΨ
    obtain ⟨ξ, rfl⟩ := (Module.evalEquiv k W).surjective Ψ
    have hξ : ξ = 0 := Subtype.ext (PointDerivation.ext fun a => by
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun hΨ a)
    rw [hξ, map_zero]
  choose a ha using fun i => hev (b.coord i)
  let x := fun i => a i - algebraMap k H (counit (R := k) (a i))
  refine ⟨x, fun i => (hm _).1 (hcentred _), fun J hJ hJW y hy => ?_⟩
  let P : Submodule k H := (J ⊔ m ^ 2).restrictScalars k
  let c : H →ₗ[k] H ⧸ P := P.mkQ ∘ₗ (LinearMap.id - Algebra.linearMap k H ∘ₗ counit)
  set z := ∑ i, PointDerivation.toForm k H (b i) y • x i - y
  have hzm : z ∈ m := sub_mem
    (sum_mem fun i _ => Submodule.smul_of_tower_mem m _ (hcentred (a i))) hy
  have hcz : c z = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
    have hmul : ∀ p q, c (p * q) = counit (R := k) p • c q + counit (R := k) q • c p :=
      fun p q => by
      simp only [c, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Algebra.linearMap_apply, ← map_smul, ← map_add]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have h2 : (p - algebraMap k H (counit p)) * (q - algebraMap k H (counit q)) ∈ J ⊔ m ^ 2 := by
        refine Submodule.mem_sup_right ?_
        rw [pow_two]
        exact Ideal.mul_mem_mul (hcentred p) (hcentred q)
      simp only [P, Submodule.restrictScalars_mem]
      convert h2 using 1
      simp only [Bialgebra.counit_mul, map_mul, Algebra.smul_def]
      ring
    let ξ : PointDerivation k H := PointDerivation.mk (φ ∘ₗ c) fun p q => by
      simp only [LinearMap.comp_apply, hmul, map_add, map_smul, smul_eq_mul]
      ring
    have hξ : ξ ∈ W := hJW ξ fun f hf => by
      change φ (c f) = 0
      have : c f = 0 := (Submodule.Quotient.mk_eq_zero P).2
        (show f - algebraMap k H (counit (R := k) f) ∈ J ⊔ m ^ 2 by
          rw [(hm f).1 (hJ hf), map_zero, sub_zero]
          exact Submodule.mem_sup_left hf)
      rw [this, map_zero]
    change PointDerivation.toForm k H ξ z = 0
    have hlin : ev z = 0 := b.ext fun j => by
      change PointDerivation.toForm k H (b j) z = 0
      have hx : ∀ i, PointDerivation.toForm k H (b j) (x i) = b.coord i (b j) := fun i => by
        rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
          smul_zero, sub_zero, ← ha i]
        rfl
      simp [z, hx, Finsupp.single_apply]
    exact LinearMap.congr_fun hlin ⟨ξ, hξ⟩
  have : P.mkQ z = 0 := by simpa [c, (hm z).1 hzm] using hcz
  exact (Submodule.Quotient.mk_eq_zero P).1 this

/-- **Equations with the right tangent spaces generate.** -/
theorem le_of_tangent_le [CharZero k] [IsAlgClosed k] {I J : Ideal H}
    (W : Submodule k (PointDerivation k H))
    (hJ : ∀ ξ ∈ W, ∀ f ∈ J, formTranslate k H (toConv (PointDerivation.toForm k H ξ)) f ∈ J)
    (hI : ∀ ξ ∈ W, ∀ f ∈ I, formTranslate k H (toConv (PointDerivation.toForm k H ξ)) f ∈ I)
    (hpt : ∀ g : H →ₐ[k] k, J ≤ RingHom.ker g → I ≤ RingHom.ker g)
    (htan : ∀ g : H →ₐ[k] k, J ≤ RingHom.ker g → ∀ ξ : PointDerivation k H,
      (∀ f ∈ J, PointDerivation.toForm k H ξ (leftShift g f) = 0) → ξ ∈ W) :
    I ≤ J := by
  let b := Module.finBasis k W
  obtain ⟨x, hx, hspan⟩ := exists_forall_sum_smul_sub_mem b
  refine le_of_forall_point_le_sup_pow (k := k) fun g hg n => ?_
  let L := leftShiftEquiv g
  have hgL : ∀ f, counit (R := k) (L f) = g f := fun f => by
    have h := apply_leftShift g (Bialgebra.counitAlgHom k H) f
    rw [show toConv (Bialgebra.counitAlgHom k H) = (1 : WithConv (H →ₐ[k] k)) from
      ofConv_injective (AlgHom.ext fun a => by simp [AlgHom.convOne_apply]), mul_one] at h
    exact h
  have hLg : ∀ f, g (L.symm f) = counit (R := k) f := fun f => by
    rw [← hgL, AlgEquiv.apply_symm_apply]
  refine le_sup_pow_of_derivations (x := fun i => L.symm (x i)) g
    (fun i => invariantDerivation k H (b i : PointDerivation k H))
    (fun i => (hLg _).trans (hx i)) (fun i f hf => hJ _ (b i).2 f hf)
    (fun i f hf => hI _ (b i).2 f hf) (hpt g hg) (fun y hy => ?_) n
  set m := RingHom.ker (Bialgebra.counitAlgHom k H)
  have h := hspan (J.map L.toRingHom) (Ideal.map_le_iff_le_comap.2 fun f hf =>
      RingHom.mem_ker.2 ((hgL f).trans (RingHom.mem_ker.1 (hg hf))))
    (fun ξ hξ => htan g hg ξ fun f hf => hξ _ (Ideal.mem_map_of_mem _ hf))
    (L y) (RingHom.mem_ker.2 ((hgL y).trans (RingHom.mem_ker.1 hy)))
  have hD : ∀ ξ : PointDerivation k H, g (invariantDerivation k H ξ y) =
      PointDerivation.toForm k H ξ (L y) := fun ξ => by
    rw [← hgL, invariantDerivation_apply]
    exact (congrArg _ (formTranslate_leftShift g _ y).symm).trans (counit_formTranslate _ _)
  have hle : (J.map L.toRingHom ⊔ m ^ 2).map L.symm.toRingHom ≤ J ⊔ RingHom.ker g ^ 2 := by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_map]
    refine sup_le_sup (Ideal.map_le_iff_le_comap.2 fun f hf => ?_)
      (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun f hf => ?_) 2)
    · change L.symm (L f) ∈ J
      rwa [AlgEquiv.symm_apply_apply]
    · have hf0 : Bialgebra.counitAlgHom k H f = 0 := RingHom.mem_ker.1 hf
      exact RingHom.mem_ker.2 ((hLg f).trans hf0)
  have h' := hle (Ideal.mem_map_of_mem L.symm.toRingHom h)
  simpa [hD, map_sum] using h'

end LanglandsSpectral
