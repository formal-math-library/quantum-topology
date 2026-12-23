/-
The exchange scalar of the fundamental label of `sl(2)` is `-1`.
-/
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Rescaling
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.VacuaExchange

/-!
# The sign of the fundamental label of `sl(2)`

The label `μ` of `sl(2)` whose weight is one is its own dual, and the invariant of two copies of the
plane `ℂ²` is antisymmetric.  So exchanging the two points of a glueing gives the sign `-1` for
this label, and no choice of the glueing isomorphisms removes it.

## Main results

* `FurtherNotions.comm_sewingElements_eq_neg`: the sewing elements are antisymmetric in degree zero.
* `FurtherNotions.exchangeScalar_eq_neg_one`: the exchange scalar of every vacua modular functor.
-/

open CFT CFT.Propagation FarTopology.ConformalBlocks LieAlgebra LieAlgebra.AffineLaurent
  LieAlgebra.SpecialLinear
open ModularFunctor (LabelSet)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherNotions

/-- The matrices of trace zero of size two in the basis of root matrices and coroot. -/
theorem sl_two_eq (x : sl (Fin 2) ℂ) :
    x = x.1 0 1 • single 0 1 zero_ne_one (1 : ℂ) + x.1 1 0 • single 1 0 one_ne_zero (1 : ℂ) +
      x.1 0 0 • singleSubSingle 0 1 (1 : ℂ) := by
  have htr : x.1 1 1 = -x.1 0 0 := by
    have h : x.1.trace = 0 := x.2
    rw [Matrix.trace_fin_two] at h
    exact eq_neg_of_add_eq_zero_right h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [htr]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The action on a highest vector of weight one and on its lowered vector. -/
theorem apply_highest_and_lowered {v : V} (hE : T (single 0 1 zero_ne_one (1 : ℂ)) v = 0)
    (hH : T (singleSubSingle 0 1 (1 : ℂ)) v = v)
    (hF : T (single 1 0 one_ne_zero (1 : ℂ)) (T (single 1 0 one_ne_zero (1 : ℂ)) v) = 0)
    (x : sl (Fin 2) ℂ) :
    T x v = x.1 0 0 • v + x.1 1 0 • T (single 1 0 one_ne_zero (1 : ℂ)) v ∧
      T x (T (single 1 0 one_ne_zero (1 : ℂ)) v) =
        x.1 0 1 • v - x.1 0 0 • T (single 1 0 one_ne_zero (1 : ℂ)) v := by
  set E : sl (Fin 2) ℂ := single 0 1 zero_ne_one (1 : ℂ)
  set F : sl (Fin 2) ℂ := single 1 0 one_ne_zero (1 : ℂ)
  set H : sl (Fin 2) ℂ := singleSubSingle 0 1 (1 : ℂ)
  have hbr : ∀ y z, T y (T z v) = T ⁅y, z⁆ v + T z (T y v) := fun y z => by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    exact (sub_add_cancel (T y (T z v)) (T z (T y v))).symm
  have hEF : T E (T F v) = v := by
    rw [hbr, hE, map_zero, add_zero, show ⁅E, F⁆ = H from single_lie_single_self zero_ne_one, hH]
  have hHF : T H (T F v) = -T F v := by
    rw [hbr, hH, show ⁅H, F⁆ = (-2 : ℂ) • F from singleSubSingle_lie_single_symm zero_ne_one,
      map_smul, LinearMap.smul_apply]
    module
  have hx := congrArg T (sl_two_eq x)
  simp only [map_add, map_smul] at hx
  rw [hx]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  constructor
  · rw [hE, hH]
    module
  · rw [hEF, hF, hHF]
    module

/-- The antisymmetric tensor of the two vectors is an invariant. -/
theorem antisymmetric_mem_diagInvariants {v : V}
    (hE : T (single 0 1 zero_ne_one (1 : ℂ)) v = 0) (hH : T (singleSubSingle 0 1 (1 : ℂ)) v = v)
    (hF : T (single 1 0 one_ne_zero (1 : ℂ)) (T (single 1 0 one_ne_zero (1 : ℂ)) v) = 0) :
    v ⊗ₜ[ℂ] T (single 1 0 one_ne_zero (1 : ℂ)) v - T (single 1 0 one_ne_zero (1 : ℂ)) v ⊗ₜ[ℂ] v ∈
      diagInvariants (n := 0) (factorsAction T T) := by
  refine mem_diagInvariants.2 fun x => ?_
  obtain ⟨h₁, h₂⟩ := apply_highest_and_lowered T hE hH hF x
  rw [map_sub, factorsAction_tmul, factorsAction_tmul, h₁, h₂]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- When the invariants form a line, they are antisymmetric. -/
theorem comm_eq_neg_of_mem_diagInvariants {v : V}
    (hE : T (single 0 1 zero_ne_one (1 : ℂ)) v = 0) (hH : T (singleSubSingle 0 1 (1 : ℂ)) v = v)
    (hF : T (single 1 0 one_ne_zero (1 : ℂ)) (T (single 1 0 one_ne_zero (1 : ℂ)) v) = 0)
    (hv : v ⊗ₜ[ℂ] v ≠ 0) {z₀ : V ⊗[ℂ] V}
    (hz₀ : ∀ w ∈ diagInvariants (n := 0) (factorsAction T T), ∃ r : ℂ, r • z₀ = w) {z : V ⊗[ℂ] V}
    (hz : z ∈ diagInvariants (n := 0) (factorsAction T T)) : TensorProduct.comm ℂ _ _ z = -z := by
  have hEF := (apply_highest_and_lowered T hE hH hF (single 0 1 zero_ne_one (1 : ℂ))).2
  have hy := antisymmetric_mem_diagInvariants T hE hH hF
  set u := T (single 1 0 one_ne_zero (1 : ℂ)) v
  have hy0 : v ⊗ₜ[ℂ] u - u ⊗ₜ[ℂ] v ≠ 0 := fun h0 => hv <| by
    simpa [hE, hEF] using congrArg ((T (single 0 1 zero_ne_one (1 : ℂ))).rTensor V) h0
  obtain ⟨r, hr⟩ := hz₀ _ hy
  obtain ⟨r', rfl⟩ := hz₀ z hz
  have hr0 : r ≠ 0 := fun e => hy0 (by rw [← hr, e, zero_smul])
  rw [← inv_smul_smul₀ hr0 z₀, hr]
  simp only [map_smul, map_sub, TensorProduct.comm_tmul, ← smul_neg, neg_sub]

/-- **Sewing elements of the fundamental label of `sl(2)` are antisymmetric** in degree zero. -/
theorem comm_sewingElements_eq_neg {K : ℕ} {hN : 2 ≤ 0 + 2} {b : Propagation.LevelLabel 0 K}
    (hb : b.1 0 = 1)
    {γ : ℤ → slModule hN (labelEquiv 0 K b) ⊗[ℂ] slModule hN (labelEquiv 0 K b)}
    (h : IsSewingElements hN (labelEquiv 0 K b) (labelEquiv 0 K b) γ) :
    TensorProduct.comm ℂ _ _ (γ 0) = -γ 0 := by
  have hρ := isIntegrableModule_slRep hN b
  have hs := isSmoothModule_slRep hN (labelEquiv 0 K b)
  obtain ⟨z, hz, hzi⟩ := exists_invariant_topInclusion hs hs h.1 fun m d x => h.2.2.2 m d x
  obtain ⟨z₀, -, -, hz₀⟩ := exists_invariant_topPair (fun _ _ => rfl) hρ hρ
    (funext fun i => congrArg b.1 (@Subsingleton.elim (Fin 1) _ i i.rev))
  have := finite_topSpace (fun _ _ => rfl) hρ
  have hv := highest_mem_highestSpace_top hρ
  obtain ⟨hup, hwt⟩ := mem_highestSpace.1 hv
  have hF := pow_succ_apply_eq_zero_of_mem_highestSpace hv 0
  rw [hb] at hF
  have hH := hwt 0
  rw [hb, Nat.cast_one, one_smul] at hH
  have hcomm := comm_eq_neg_of_mem_diagInvariants (topAction (slRep hN (labelEquiv 0 K b)))
    (hup 0 1 zero_ne_one Fin.zero_lt_one) hH hF (highest_tmul_ne_zero hρ hρ) hz₀ hzi
  rw [hz, ← map_neg, ← hcomm]
  exact (TensorProduct.map_comm _ _ _).symm

/-- The same for a weight of `sl(2)`. -/
theorem comm_eq_neg_of_weight_eq_one {K : ℕ} {hN : 2 ≤ 2} {w : Weight 2 K} (hw : w.1 0 = 1)
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w} (h : IsSewingElements hN w w γ) :
    TensorProduct.comm ℂ _ _ (γ 0) = -γ 0 := by
  obtain ⟨b, rfl⟩ := (labelEquiv 0 K).surjective w
  exact comm_sewingElements_eq_neg (Nat.cast_injective (R := ℤ) hw) h

/-- The elements of a label equal to `a`, carried to the modules of `a`. -/
theorem rTensor_lTensor_eq_lTensor {N : ℕ} {hN : 2 ≤ N} {K : ℕ} (γ : SewingFamily hN K)
    {a a' : FarTopology.ConformalBlocks.LevelLabel hN K} (h : a' = a) (e : a'.weight = a.weight)
    (e' : (LabelSet.dual a').weight = a.weight) (e'' : (LabelSet.dual a).weight = a.weight)
    (d : ℤ) :
    (moduleCast hN e).toLinearMap.rTensor _ ((moduleCast hN e').toLinearMap.lTensor _ (γ a' d)) =
      (moduleCast hN e'').toLinearMap.lTensor _ (γ a d) := by
  subst h
  exact LinearMap.congr_fun (LinearMap.rTensor_id _ _) _

/-- **The exchange scalar of the fundamental label of `sl(2)` is `-1`**, for every vacua modular
functor. -/
theorem exchangeScalar_eq_neg_one {K : ℕ} {hN : 2 ≤ 2}
    {W : BordismB.ModularFunctor (FarTopology.ConformalBlocks.LevelLabel hN K)}
    (hW : IsVacuaModularFunctor W) {r : FarTopology.ConformalBlocks.LevelLabel hN K → ℂ}
    (hr : HasExchangeScalars W r) {a : FarTopology.ConformalBlocks.LevelLabel hN K}
    (ha : a.weight.1 0 = 1) : r a = -1 := by
  obtain ⟨e, -, -, γ, hγ, hsew⟩ := hW
  obtain ⟨s, hs0, -, hs⟩ := exists_isSewingExchange hγ
  have hd : LabelSet.dual a = a :=
    Subtype.ext (funext fun i => congrArg a.weight.1 (@Subsingleton.elim (Fin 1) _ i.rev i))
  have hw : (LabelSet.dual a).weight = a.weight := congrArg LevelLabel.weight hd
  have h₁ := isSewingElements_cast hw (hγ a)
  have h₂ : TensorProduct.comm ℂ _ _ ((moduleCast hN hw).toLinearMap.lTensor _ (γ a 0)) =
      s a • (moduleCast hN hw).toLinearMap.lTensor _ (γ a 0) := by
    rw [← LinearMap.rTensor_comm, hs, map_smul, rTensor_lTensor_eq_lTensor γ hd hw _ hw]
  have h₃ := comm_eq_neg_of_weight_eq_one ha h₁
  have h₄ : s a = -1 := smul_left_injective ℂ h₁.2.1 (by
    show s a • _ = (-1 : ℂ) • _
    rw [← h₂, h₃, neg_smul, one_smul])
  have h₅ : r a = (s a)⁻¹ := congrFun (hr.unique (hasExchangeScalars_of_isSewnNear hsew hs0 hs)) a
  rw [h₅, h₄, inv_neg, inv_one]

end FurtherNotions

end
