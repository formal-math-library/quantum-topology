/-
The Frobenius–Schur indicators of the representations of a semisimple Hopf algebra.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.RefHopf.FirstFormula

/-!
# Indicators of representations of a semisimple Hopf algebra

The representations of a semisimple Hopf algebra in characteristic zero are a pivotal category.  Its
indicators are those that the normalised integral of the Hopf algebra gives.

## Main definitions

* `Hopf.FDRep.tensorPowEquiv V n`: the tensor power `V^{⊗n}` in the category of representations is
  that of vector spaces.

## Main results

* `Hopf.FDRep.rotate_apply_one`: the rotation exchanges the two tensor factors.
* `Hopf.FDRep.indicator_eq_frobeniusSchurIndicator`: the two notions of indicator agree.
-/

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur
open scoped TensorProduct

universe u v

namespace Hopf.FDRep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- The tensor powers of a representation are those of its vector space. -/
noncomputable def tensorPowEquiv (V : FDRep k H) : ∀ n, (tensorPow V n).V ≃ₗ[k] ⨂[k]^n V.V
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1 => (TensorProduct.congr (.refl k V.V) (V.tensorPowEquiv n)).trans
      (firstFactorEquiv k V.V n)

theorem isRepHom_tensorPowEquiv (V : FDRep k H) (n : ℕ) :
    IsRepHom (tensorPow V n).ρ (tensorPowerRep V.ρ n) (V.tensorPowEquiv n).toLinearMap := by
  induction n with
  | zero =>
    intro a
    refine LinearMap.ext_ring ?_
    rw [tensorPowerRep_zero_eq]
    exact map_smul (V.tensorPowEquiv 0) (Coalgebra.counit (R := k) a) (1 : k)
  | succ n ih => exact (isRepHom_firstFactorEquiv V.ρ n).comp ((IsRepHom.id V.ρ).tensor ih)

/-- The rotation exchanges the tensor factors. -/
theorem rotate_apply_one (hg : IsPivotalElem k (1 : H)) {V W : FDRep k H}
    (f : 𝟙_ (FDRep k H) ⟶ V ⊗ W) : letI := pivotalCategory hg
    (rotate f).1 (1 : k) = TensorProduct.comm k V.V W.V (f.1 (1 : k)) := by
  let _ := pivotalCategory hg
  let p := (pivotalIso hg V).inv.1
  let b := Module.Basis.ofVectorSpace k (Module.Dual k V.V)
  have hp (v : V.V) : ∑ i, b i v • p (b.coord i) = v := by
    have h : ∑ i, b i v • b.coord i = Module.Dual.eval k V.V v := LinearMap.ext fun φ => by
      refine Eq.trans ?_ (LinearMap.congr_fun (b.sum_repr φ) v)
      simp [mul_comm, -Module.Basis.sum_repr]
    simp only [← map_smul, ← map_sum, h]
    have h1 : (pivotalIso hg V).hom.1 v = Module.Dual.eval k V.V v :=
      congrArg (Module.Dual.eval k V.V) (LinearMap.congr_fun (map_one V.ρ) v)
    rw [← h1]
    exact congrArg (fun t : V ⟶ V => t.1 v) (pivotalIso hg V).hom_inv_id
  have key (x : V.V ⊗[k] W.V) :
      ∑ i, TensorProduct.lid k W.V (TensorProduct.map (b i) LinearMap.id x) ⊗ₜ[k] p (b.coord i) =
        TensorProduct.comm k V.V W.V x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    | tmul v w =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        TensorProduct.comm_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hp]
  rw [← key]
  change TensorProduct.map _ _
    (TensorProduct.map _ _ (_root_.coevaluation k (Module.Dual k V.V) 1)) = _
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.map_tmul]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] _) ?_
  change TensorProduct.lid k W.V (TensorProduct.map (TensorProduct.lift LinearMap.id) LinearMap.id
    ((TensorProduct.assoc k _ V.V W.V).symm (b i ⊗ₜ[k] f.1 (1 : k)))) = _
  generalize f.1 (1 : k) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul v w => simp

/-- A tensor power splits at both ends at once. -/
theorem _root_.Hopf.firstFactorEquiv_lastFactorEquiv {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] {n : ℕ} (v w : V) (x : ⨂[R]^n V) :
    firstFactorEquiv R V (n + 1) (v ⊗ₜ[R] lastFactorEquiv R V n (x ⊗ₜ[R] w)) =
      lastFactorEquiv R V (n + 1) (firstFactorEquiv R V n (v ⊗ₜ[R] x) ⊗ₜ[R] w) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
      firstFactorEquiv_tmul, lastFactorEquiv_tmul, Fin.cons_snoc_eq_snoc_cons]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, hx, hy]

theorem tensorPowEquiv_comp_tensorPowShift (V : FDRep k H) (n : ℕ) :
    (V.tensorPowEquiv (n + 1)).toLinearMap ∘ₗ (tensorPowShift V n).hom.1 =
      (lastFactorEquiv k V.V n).toLinearMap ∘ₗ
        TensorProduct.map (V.tensorPowEquiv n).toLinearMap LinearMap.id := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun (c : k) v => ?_
    have h : Fin.cons v isEmptyElim = (Fin.snoc isEmptyElim v : Fin 1 → V.V) := by
      ext i
      fin_cases i
      rfl
    change firstFactorEquiv k V.V 0
        ((c • v) ⊗ₜ[k] ((1 : k) • PiTensorProduct.tprod k isEmptyElim)) =
      lastFactorEquiv k V.V 0 ((c • PiTensorProduct.tprod k isEmptyElim) ⊗ₜ[k] v)
    simp only [one_smul, ← TensorProduct.smul_tmul', map_smul, firstFactorEquiv_tmul,
      lastFactorEquiv_tmul, h]
  | succ n ih =>
    refine TensorProduct.ext_threefold fun w x v => ?_
    refine Eq.trans ?_ (firstFactorEquiv_lastFactorEquiv w v (V.tensorPowEquiv n x))
    exact congrArg (fun t => firstFactorEquiv k V.V (n + 1) (w ⊗ₜ[k] t))
      (LinearMap.congr_fun ih (x ⊗ₜ[k] v))

/-- **The two notions of Frobenius–Schur indicator agree** on the representations of a semisimple
Hopf algebra. -/
theorem indicator_eq_frobeniusSchurIndicator [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] :
    ∃ hg : IsPivotalElem k (1 : H), ∀ (V : FDRep k H) (m : ℕ), 1 ≤ m →
      @indicator k _ (FDRep k H) _ _ _ _ _ _ _ (pivotalCategory hg) m V =
        frobeniusSchurIndicator m V.ρ := by
  have := finiteDimensional_of_isSemisimpleRing k H
  have hg : IsPivotalElem k (1 : H) :=
    isPivotalElem_one_iff.2 (isInvolutory_of_isSemisimpleRing k H)
  refine ⟨hg, fun V m hm => ?_⟩
  let _ := pivotalCategory hg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let W : Submodule k (⨂[k]^(n + 1) V.V) :=
    ⨅ h : H, LinearMap.ker (tensorPowerRep V.ρ (n + 1) h - Coalgebra.counit (R := k) h • 1)
  have hW (x) : x ∈ W ↔ ∀ h, tensorPowerRep V.ρ (n + 1) h x = Coalgebra.counit (R := k) h • x := by
    simp [W, sub_eq_zero]
  obtain ⟨h, e⟩ := frobeniusSchurIndicator_eq_trace_restrict V.ρ hm
    (cyclicShift k V.V (n + 1)).toLinearMap cyclicShift_tprod W hW
  let T := V.tensorPowEquiv (n + 1)
  have hT := V.isRepHom_tensorPowEquiv (n + 1)
  let φ : (𝟙_ (FDRep k H) ⟶ tensorPow V (n + 1)) →ₗ[k] W :=
    { toFun f := ⟨T (f.1 (1 : k)), (hW _).2 fun a => (hT.apply a _).symm.trans
        ((congrArg T ((f.2.apply a (1 : k)).symm.trans
          (map_smul f.1 (Coalgebra.counit (R := k) a) (1 : k)))).trans (map_smul T _ _))⟩
      map_add' f g := Subtype.ext (map_add T _ _)
      map_smul' c f := Subtype.ext (map_smul T _ _) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun f g hfg => hom_ext (LinearMap.ext_ring (T.injective (congrArg Subtype.val hfg))),
      fun x => ⟨⟨LinearMap.toSpanSingleton k _ (T.symm x), fun a => LinearMap.ext_ring ?_⟩,
        Subtype.ext ((congrArg T (one_smul k _)).trans (T.apply_symm_apply x.1))⟩⟩
    have h := (IsRepHom.symm hT).apply a x.1
    rw [(hW x).1 x.2] at h
    exact (congrArg (· • T.symm x.1) (mul_one _)).trans
      (((map_smul T.symm _ _).symm.trans h).trans (congrArg _ (one_smul k _).symm))
  rw [e, indicator, ← LinearMap.trace_conj' _ (LinearEquiv.ofBijective φ hφ)]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  obtain ⟨f, rfl⟩ := (LinearEquiv.ofBijective φ hφ).surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine Subtype.ext ((congrArg (fun t => T ((tensorPowShift V n).hom.1 t))
    (rotate_apply_one hg (W := tensorPow V n) f)).trans ?_)
  refine ((LinearMap.congr_fun (V.tensorPowEquiv_comp_tensorPowShift n) _).trans ?_).trans
    ((cyclicShift k V.V (n + 1)).apply_symm_apply _).symm
  exact congrArg (lastFactorEquiv k V.V n) (TensorProduct.map_comm _ _ _)

end Hopf.FDRep
