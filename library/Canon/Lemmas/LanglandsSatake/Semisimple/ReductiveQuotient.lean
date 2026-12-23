/-
The quotient of a connected affine group through which its simple representations factor.
-/
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.Lemmas.SatakeCategory.Connected
import Canon.Lemmas.SatakeCategory.ConnectedLie
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# The linearly reductive quotient

Let `H` be the coordinate algebra of an affine group scheme over an algebraically closed field of
characteristic zero with no idempotents but `0` and `1`. By Chevalley's theorem the span of the
matrix coefficients of the simple comodules is closed under products, and it is closed under the
antipode as duals of simple comodules are simple. So it is a Hopf subalgebra, whose comodules are
all semisimple and which carries every simple comodule of `H`: the functions on the quotient by
the unipotent radical.

## Main results

* `LanglandsSatake.exists_semisimple_quotient`: the Hopf subalgebra.
* `LanglandsSatake.exists_lift_of_coeffSpan_le`: comodules with coefficients in it descend.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory Limits HopfAlgebra

universe u v

namespace LanglandsSatake

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The span of the matrix coefficients of all simple comodules. -/
private def simpleSpan (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H] :
    Submodule k H :=
  ⨆ Z : {Z : FDComod k H // Simple Z}, FDComod.coeffSpan Z.1

private theorem coeffSpan_le_simpleSpan (Z : FDComod k H) [hZ : Simple Z] :
    FDComod.coeffSpan Z ≤ simpleSpan k H :=
  le_iSup (fun Z : {Z : FDComod k H // Simple Z} => FDComod.coeffSpan Z.1) ⟨Z, hZ⟩

/-- The coefficients of an act-semisimple comodule are combinations of those of simple ones. -/
theorem coeffSpan_le_of_isActSemisimple {M : FDComod k H} (hM : FDComod.IsActSemisimple M) :
    FDComod.coeffSpan M ≤ ⨆ Z : {Z : FDComod k H // Simple Z}, FDComod.coeffSpan Z.1 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hM.isSemisimpleObject
  refine (SatakeCategory.coeffSpan_le_of_injective_hopf e.hom
    (FDComod.injective_of_mono e.hom)).trans (iSup_le fun ξ => ?_)
  rintro _ ⟨v, rfl⟩
  have htot : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := IsBilimit.total hb
  have hv : v = ∑ i, FDComod.Hom.toLinearMap (b.ι i) (FDComod.Hom.toLinearMap (b.π i) v) := by
    have h := congrArg (fun g : b.pt ⟶ b.pt => FDComod.homSubmodule b.pt b.pt |>.subtype g) htot
    simp only [map_sum] at h
    refine (LinearMap.congr_fun h v).symm.trans ?_
    rw [LinearMap.sum_apply]
    rfl
  rw [hv, map_sum]
  refine sum_mem fun i _ => ?_
  have := hS i
  rw [FDComod.coeffMap_apply, FDComod.Hom.comm_apply, ← LinearMap.rTensor_comp_apply,
    ← FDComod.coeffMap_apply]
  exact coeffSpan_le_simpleSpan (S i) (FDComod.coeffMap_mem_coeffSpan _ _ _)

/-- The product of two matrix coefficients is one of the tensor product. -/
theorem coeffMap_mul_mem (V W : FDComod k H) (ξ : V →ₗ[k] k) (η : W →ₗ[k] k) (v : V) (w : W) :
    FDComod.coeffMap V ξ v * FDComod.coeffMap W η w ∈
      FDComod.coeffSpan (FDComod.tensorObj V W) := by
  let ζ : V ⊗[k] W →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η
  have h : ∀ (s : V ⊗[k] H) (t : W ⊗[k] H), TensorProduct.lid k H (ζ.rTensor H
      (FDComod.mulTensor k V W H (s ⊗ₜ[k] t))) =
      TensorProduct.lid k H (ξ.rTensor H s) * TensorProduct.lid k H (η.rTensor H t) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
    | tmul a x =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd, mul_add]
      | tmul c y => simp [ζ, smul_smul, mul_comm]
  rw [FDComod.coeffMap_apply, FDComod.coeffMap_apply, ← h]
  exact FDComod.coeffMap_mem_coeffSpan (FDComod.tensorObj V W) ζ (v ⊗ₜ[k] w)

variable [CharZero k] [IsAlgClosed k]

private theorem mul_mem_simpleSpan (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1) {x y : H}
    (hx : x ∈ simpleSpan k H) (hy : y ∈ simpleSpan k H) : x * y ∈ simpleSpan k H := by
  refine Submodule.iSup_induction _ (motive := (· * y ∈ simpleSpan k H)) hx (fun V x hx => ?_)
    (by simp) fun a b ha hb => by simpa only [add_mul] using add_mem ha hb
  refine Submodule.iSup_induction _ (motive := (x * · ∈ simpleSpan k H)) hy (fun W y hy => ?_)
    (by simp) fun a b ha hb => by simpa only [mul_add] using add_mem ha hb
  refine Submodule.iSup_induction _ (motive := (· * y ∈ simpleSpan k H)) hx (fun ξ a ha => ?_)
    (by simp) fun a b ha hb => by simpa only [add_mul] using add_mem ha hb
  refine Submodule.iSup_induction _ (motive := (a * · ∈ simpleSpan k H)) hy (fun η b hb => ?_)
    (by simp) fun p q hp hq => by simpa only [mul_add] using add_mem hp hq
  obtain ⟨v, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  have := V.2
  have := W.2
  exact coeffSpan_le_of_isActSemisimple
    (SatakeCategory.isActSemisimple_tensor_of_simple hH V.1 W.1) (coeffMap_mul_mem _ _ ξ η v w)

omit [CharZero k] [IsAlgClosed k] in
private theorem one_mem_simpleSpan : (1 : H) ∈ simpleSpan k H := by
  have hfr : Module.finrank k (FDComod.unitObj k H) = 1 := Module.finrank_self k
  have : Nontrivial (FDComod.unitObj k H) := inferInstanceAs (Nontrivial k)
  have := FDComod.simple_of_forall_act_stable (FDComod.unitObj k H) fun W _ => by
    rcases eq_or_ne W ⊥ with h | h
    · exact Or.inl h
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (by
        have h1 := Submodule.finrank_le W
        have h2 := Submodule.one_le_finrank_iff.2 h
        omega))
  have h1 := coeffSpan_le_simpleSpan (FDComod.unitObj k H)
    (FDComod.coeffMap_mem_coeffSpan _ LinearMap.id (1 : k))
  rw [FDComod.coeffMap_apply, FDComod.unitObj_coact_apply] at h1
  simpa using h1

omit [CharZero k] [IsAlgClosed k] in
private theorem antipode_mem_simpleSpan {x : H} (hx : x ∈ simpleSpan k H) :
    antipode k x ∈ simpleSpan k H := by
  refine Submodule.iSup_induction _ (motive := (antipode k · ∈ simpleSpan k H)) hx ?_
    (by simp) fun a b ha hb => by simpa only [map_add] using add_mem ha hb
  intro Z x hx
  have := Z.2
  obtain ⟨_⟩ := FDComod.nonempty_rigidCategory
    (show FDComod.IsCoopAntipode (antipode k (A := H)) from
      { comul_apply := Hopf.comul_antipode (R := k)
        counit_apply := HopfAlgebra.counit_antipode
        mul_left := fun a => by
          have h : LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap =
              LinearMap.mul' k H := TensorProduct.ext' fun p q => by simp [mul_comm]
          have h' : ∀ t : H ⊗[k] H, (antipode k).rTensor H (TensorProduct.comm k H H t) =
              TensorProduct.comm k H H ((antipode k).lTensor H t) := fun t => by
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul p q => simp
            | add p q hp hq => simp only [map_add, hp, hq]
          rw [h', show LinearMap.mul' k H (TensorProduct.comm k H H _) = _ from
            LinearMap.congr_fun h _, HopfAlgebra.mul_antipode_lTensor_comul_apply]
        mul_right := fun a => by
          have h : LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap =
              LinearMap.mul' k H := TensorProduct.ext' fun p q => by simp [mul_comm]
          have h' : ∀ t : H ⊗[k] H, (antipode k).lTensor H (TensorProduct.comm k H H t) =
              TensorProduct.comm k H H ((antipode k).rTensor H t) := fun t => by
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul p q => simp
            | add p q hp hq => simp only [map_add, hp, hq]
          rw [h', show LinearMap.mul' k H (TensorProduct.comm k H H _) = _ from
            LinearMap.congr_fun h _, HopfAlgebra.mul_antipode_rTensor_comul_apply] })
  let b := Module.finBasis k Z.1
  have hc := FDComod.isComatrix_coeff Z.1 b
  let D := FDComod.ofMatrix _ hc.transpose_antipode
  have hd := hc.transpose_antipode
  let p' : ExactPairing D (FDComod.ofMatrix
      (fun i j => antipode k (antipode k (FDComod.coeff Z.1 b i j))) hd.transpose_antipode) :=
    FDComod.exactPairingOfMatrix _ _ hd hd.transpose_antipode hd.sum_mul_antipode
      hd.sum_antipode_mul
  have heq : FDComod.ofMatrix
      (fun i j => antipode k (antipode k (FDComod.coeff Z.1 b i j))) hd.transpose_antipode =
      FDComod.ofMatrix (FDComod.coeff Z.1 b) hc := by
    congr 1
    exact funext fun i => funext fun j => Hopf.antipode_antipode_of_comm _
  have : ExactPairing D Z.1 :=
    exactPairingCongrRight (FDComod.isoOfMatrix Z.1 b ≪≫ eqToIso heq.symm)
  have : Simple D := TensorCat.simple_of_simple_rightDual D Z.1
    (fun M => ⟨Mᘁ, ⟨inferInstance⟩⟩) fun M => ⟨(ᘁM : FDComod k H), ⟨inferInstance⟩⟩
  rw [FDComod.coeffSpan_eq_span_of_basis Z.1 b _ (FDComod.coact_basis Z.1 b)] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul c a _ ha => simpa only [map_smul] using Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨⟨i, j⟩, rfl⟩ := ha
    refine coeffSpan_le_simpleSpan D ?_
    rw [FDComod.coeffSpan_eq_span_of_basis D (Pi.basisFun k _)
      (fun p q => antipode k (FDComod.coeff Z.1 b q p)) fun q => by
        rw [show Pi.basisFun k (Fin (Module.finrank k Z.1)) q = Pi.single q 1 from
          Pi.basisFun_apply ..]
        refine (FDComod.ofMatrix_coact_single _ hc.transpose_antipode q).trans
          (Finset.sum_congr rfl fun p _ => ?_)
        exact congrArg (· ⊗ₜ[k] _) (Pi.basisFun_apply ..).symm]
    exact Submodule.subset_span ⟨(j, i), rfl⟩

omit [CharZero k] [IsAlgClosed k] in
/-- The comodules of a Hopf algebra mapping injectively into the combinations of the coefficients
of the simple comodules are semisimple. -/
private theorem isActSemisimple_of_range_le {K : Type v} [CommRing K] [HopfAlgebra k K]
    (f : K →ₐc[k] H) (hf : Function.Injective f) (hK : ∀ y, f y ∈ simpleSpan k H)
    (M : FDComod k K) : FDComod.IsActSemisimple M := by
  have hN := FDComod.IsActSemisimple.of_coeffSpan_le
    (fun Z : {Z : FDComod k H // Simple Z} => Z.1)
    (fun Z => by
      have := Z.2
      intro W hW
      rcases FDComod.eq_bot_or_eq_top_of_simple Z.1 W hW with h | h
      · exact ⟨⊤, h ▸ isCompl_bot_top, fun _ _ _ => trivial⟩
      · exact ⟨⊥, h ▸ isCompl_top_bot, fun φ w hw => by
          rw [Submodule.mem_bot] at hw ⊢
          simp [hw]⟩)
    (FDComod.corestrictObj (f : K →ₗc[k] H) M) (iSup_le fun ξ => by
      rintro _ ⟨v, rfl⟩
      have h : FDComod.coeffMap (FDComod.corestrictObj (f : K →ₗc[k] H) M) ξ v =
          f (FDComod.coeffMap M ξ v) := by
        simp only [FDComod.coeffMap_apply, LinearMap.comp_apply]
        generalize M.coact v = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a y => simp
        | add a c ha hc => simp only [map_add, ha, hc]
      rw [h]
      exact hK _)
  intro W hW
  obtain ⟨W', hc, hst⟩ := hN W fun ψ w hw => by
    rw [FDComod.act_corestrictObj]
    exact hW _ w hw
  refine ⟨W', hc, fun ψ w hw => ?_⟩
  obtain ⟨p, hp⟩ := (f : K →ₐ[k] H).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hf)
  have h := hst (ψ ∘ₗ p) w hw
  rwa [FDComod.act_corestrictObj, LinearMap.comp_assoc,
    show p ∘ₗ (f : K →ₗc[k] H).toLinearMap = LinearMap.id from hp, LinearMap.comp_id] at h

/-- **The reductive quotient.** If `H` has no idempotents but `0` and `1`, the coefficients of
its simple comodules are the functions of a quotient group all whose comodules are semisimple. -/
theorem exists_semisimple_quotient (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ (K : Type v) (_ : CommRing K) (_ : HopfAlgebra k K) (f : K →ₐc[k] H),
      Function.Injective f ∧ (∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
        (∀ M : FDComod k K, FDComod.IsActSemisimple M) ∧
        ∀ Z : FDComod k H, Simple Z → ∀ x ∈ FDComod.coeffSpan Z, ∃ y, f y = x := by
  classical
  let P : Subalgebra k H := (simpleSpan k H).toSubalgebra one_mem_simpleSpan
    fun _ _ => mul_mem_simpleSpan hH
  have hP : IsHopfSubalgebra P := by
    refine ⟨fun x hx => ?_, fun x hx => antipode_mem_simpleSpan hx⟩
    let g := (Algebra.TensorProduct.map P.val P.val).range.toSubmodule
    refine Submodule.iSup_induction _ (motive := fun x => comul (R := k) x ∈ g)
      (show x ∈ simpleSpan k H from hx) ?_ (by simp)
      fun a b ha hb => by simpa only [map_add] using add_mem ha hb
    intro Z x hx
    have := Z.2
    let b := Module.finBasis k Z.1
    rw [FDComod.coeffSpan_eq_span_of_basis Z.1 b _ (FDComod.coact_basis Z.1 b)] at hx
    have hc : ∀ i j, FDComod.coeff Z.1 b i j ∈ simpleSpan k H := fun i j =>
      coeffSpan_le_simpleSpan Z.1 <| by
        rw [FDComod.coeffSpan_eq_span_of_basis Z.1 b _ (FDComod.coact_basis Z.1 b)]
        exact Submodule.subset_span ⟨(i, j), rfl⟩
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
    | smul c a _ ha => simpa only [map_smul] using Submodule.smul_mem _ c ha
    | mem a ha =>
      obtain ⟨⟨i, j⟩, rfl⟩ := ha
      rw [(FDComod.isComatrix_coeff Z.1 b).1]
      exact sum_mem fun l _ => ⟨(⟨_, hc i l⟩ : P) ⊗ₜ[k] (⟨_, hc l j⟩ : P), rfl⟩
  obtain ⟨inst, f, hf⟩ := hP.exists_hopfAlgebra_bialgHom
  have hinj : Function.Injective f := fun x y h => Subtype.ext (by rw [← (hf x).1, ← (hf y).1, h])
  refine ⟨P, inferInstance, inst, f, hinj, fun e he => ?_,
    @isActSemisimple_of_range_le k _ H _ _ P _ inst f hinj fun y => by rw [(hf y).1]; exact y.2,
    fun Z hZ x hx => ⟨⟨x, coeffSpan_le_simpleSpan Z hx⟩, (hf _).1⟩⟩
  rcases hH e (he.map P.val) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

omit [CharZero k] [IsAlgClosed k] in
/-- A comodule with coefficients in a bialgebra mapping injectively comes from it. -/
theorem exists_lift_of_coeffSpan_le {K : Type v} [CommRing K] [HopfAlgebra k K]
    (f : K →ₐc[k] H) (hf : Function.Injective f) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) :
    ∃ N : FDComod k K, Nonempty (FDComod.corestrictObj (f : K →ₗc[k] H) N ≅ M) := by
  let b := Module.finBasis k M
  have hc := FDComod.isComatrix_coeff M b
  choose c' hc' using fun i j => hM (FDComod.coeff M b i j) <| by
    rw [FDComod.coeffSpan_eq_span_of_basis M b _ (FDComod.coact_basis M b)]
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  have hmap : Function.Injective
      (TensorProduct.map (f : K →ₐ[k] H).toLinearMap (f : K →ₐ[k] H).toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat _ _ hf hf
  have hK : FDComod.IsComatrix (k := k) c' := by
    constructor
    · intro i j
      apply hmap
      have h := hc.1 i j
      rw [← hc'] at h
      simp only [map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom,
        hc']
      exact (CoalgHomClass.map_comp_comul_apply f (c' i j)).trans h
    · intro i j
      rw [← CoalgHomClass.counit_comp_apply f, hc']
      exact hc.2 i j
  refine ⟨FDComod.ofMatrix c' hK, ⟨FDComod.isoOfLinearEquiv
    (M := FDComod.corestrictObj (f : K →ₗc[k] H) (FDComod.ofMatrix c' hK)) b.equivFun.symm
    ((Pi.basisFun k _).ext fun j => ?_)⟩⟩
  have hb : ∀ i, b.equivFun.symm (Pi.single i (1 : k)) = b i := fun i => by
    rw [LinearEquiv.symm_apply_eq]
    ext l
    rw [b.equivFun_self, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hb, FDComod.coact_basis M b]
  have h := congrArg (LinearMap.rTensor H b.equivFun.symm.toLinearMap)
    (congrArg ((f : K →ₗc[k] H).toLinearMap.lTensor (Fin (Module.finrank k M) → k))
      (FDComod.ofMatrix_coact_single c' hK j))
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hb] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ => by rw [← hc']; rfl

end LanglandsSatake

end
