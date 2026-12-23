/-
Vanishing of higher Tor along isomorphisms of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic

/-!
# Higher Tor and isomorphisms of rings

An isomorphism of rings `φ : A → B` with semilinear bijections of a right and of a left module
identifies the balanced tensor products and the free covers, hence carries the vanishing of higher
`Tor` over `B` to that over `A`.

## Main definitions

* `FloerLinks.Webster.tensorTransport`: the map of the balanced tensor products.

## Main results

* `FloerLinks.Webster.IsTorAcyclic.of_ringEquiv`: the vanishing is carried along.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Covers

variable {R R' : Type u} [Ring R] [Ring R'] (φ : R ≃+* R') {N N' : Type u} [AddCommGroup N]
  [Module R N] [AddCommGroup N'] [Module R' N'] (e : N ≃+ N')

/-- The free covers of semilinearly isomorphic modules. -/
def coverTransport : (N →₀ R) ≃+ (N' →₀ R') :=
  (Finsupp.domCongr e.toEquiv).trans (Finsupp.mapRange.addEquiv φ.toAddEquiv)

omit [Module R N] [Module R' N'] in
/-- The value on one term. -/
theorem coverTransport_single (n : N) (r : R) :
    coverTransport φ e (Finsupp.single n r) = Finsupp.single (e n) (φ r) := by
  simp [coverTransport, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

omit [Module R N] [Module R' N'] in
/-- The map of the covers is semilinear. -/
theorem coverTransport_smul (r : R) (x : N →₀ R) :
    coverTransport φ e (r • x) = φ r • coverTransport φ e x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | single n s =>
    rw [Finsupp.smul_single, coverTransport_single, coverTransport_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, map_mul]

variable {e} (he : ∀ (r : R) n, e (r • n) = φ r • e n)

include he in
/-- The maps to the modules commute with it. -/
theorem cover_coverTransport (x : N →₀ R) :
    cover R' N' (coverTransport φ e x) = e (cover R N x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single n r =>
    rw [coverTransport_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact (he r n).symm

/-- The relations of the covers. -/
def syzygyTransport (he : ∀ (r : R) n, e (r • n) = φ r • e n) :
    ↥(syzygy R N) ≃+ ↥(syzygy R' N') where
  toFun x := ⟨coverTransport φ e x.1, LinearMap.mem_ker.2 <| by
    rw [cover_coverTransport φ he, LinearMap.mem_ker.1 x.2, map_zero]⟩
  invFun y := ⟨(coverTransport φ e).symm y.1, LinearMap.mem_ker.2 <| e.injective <| by
    rw [map_zero, ← cover_coverTransport φ he, AddEquiv.apply_symm_apply,
      LinearMap.mem_ker.1 y.2]⟩
  left_inv x := Subtype.ext ((coverTransport φ e).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((coverTransport φ e).apply_symm_apply y.1)
  map_add' a b := Subtype.ext ((coverTransport φ e).map_add a.1 b.1)

/-- The map of the relations is semilinear. -/
theorem syzygyTransport_smul (r : R) (x : syzygy R N) :
    syzygyTransport φ he (r • x) = φ r • syzygyTransport φ he x :=
  Subtype.ext (coverTransport_smul φ e r x.1)

end Covers

variable {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* B) {M M' : Type u} [AddCommGroup M]
  [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module Bᵐᵒᵖ M'] (eM : M ≃+ M')
  (hM : ∀ (a : A) m, eM (op a • m) = op (φ a) • eM m)

section Tensor

variable {N N' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module B N']
  (eN : N ≃+ N') (hN : ∀ (a : A) n, eN (a • n) = φ a • eN n)

/-- The tensor products over the two rings. -/
def tensorTransport : BalancedTensorProduct A M N →+ BalancedTensorProduct B M' N' :=
  lift (((tmulHom B M' N').compl₂ eN.toAddMonoidHom).comp eM.toAddMonoidHom) fun m a n => by
    simp [hM, hN, tmulHom_balanced]

/-- The value on an elementary tensor. -/
@[simp]
theorem tensorTransport_tmul (m : M) (n : N) :
    tensorTransport φ eM hM eN hN (tmulHom A M N m n) = tmulHom B M' N' (eM m) (eN n) :=
  rfl

/-- It is one to one. -/
theorem tensorTransport_injective : Function.Injective (tensorTransport φ eM hM eN hN) := by
  have hM' : ∀ (b : B) m, eM.symm (op b • m) = op (φ.symm b) • eM.symm m := fun b m =>
    eM.injective (by rw [eM.apply_symm_apply, hM, φ.apply_symm_apply, eM.apply_symm_apply])
  have hN' : ∀ (b : B) n, eN.symm (b • n) = φ.symm b • eN.symm n := fun b n =>
    eN.injective (by rw [eN.apply_symm_apply, hN, φ.apply_symm_apply, eN.apply_symm_apply])
  refine Function.LeftInverse.injective (g := tensorTransport φ.symm eM.symm hM' eN.symm hN')
    fun z => ?_
  exact DFunLike.congr_fun (addHom_ext (φ := (tensorTransport φ.symm eM.symm hM' eN.symm hN').comp
    (tensorTransport φ eM hM eN hN)) (ψ := AddMonoidHom.id _) fun m n => by simp) z

include hM hN in
/-- `Tor_1` is carried along. -/
theorem TorOneVanishes.of_ringEquiv (h : TorOneVanishes B M' N') : TorOneVanishes A M N := by
  have hop : ∀ (r : Aᵐᵒᵖ) m, eM (r • m) = φ.op r • eM m := fun r m => hM r.unop m
  refine (injective_iff_map_eq_zero _).2 fun z hz =>
    tensorTransport_injective (M := ↥(syzygy Aᵐᵒᵖ M)) (M' := ↥(syzygy Bᵐᵒᵖ M')) φ
      (syzygyTransport φ.op hop) (fun a x => syzygyTransport_smul φ.op hop (op a) x) eN hN ?_
  rw [map_zero]
  refine h ?_
  rw [map_zero, ← map_zero (tensorTransport φ (coverTransport φ.op eM)
    (fun a x => coverTransport_smul φ.op eM (op a) x) eN hN), ← hz]
  clear hz
  induction z using tmul_induction with
  | zero => simp
  | tmul m n => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end Tensor

include hM in
/-- The vanishing of one higher `Tor` is carried along. -/
theorem TorVanishes.of_ringEquiv {n : ℕ} {N N' : Type u} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module B N'] (eN : N ≃+ N') (hN : ∀ (a : A) x, eN (a • x) = φ a • eN x)
    (h : TorVanishes B M' n N') : TorVanishes A M n N := by
  induction n generalizing N N' with
  | zero => exact TorOneVanishes.of_ringEquiv φ eM hM eN hN h
  | succ n ih =>
    exact ih (syzygyTransport φ hN) (fun a x => syzygyTransport_smul φ hN a x) h

include hM in
/-- **The vanishing of higher `Tor` is carried along an isomorphism of rings.** -/
theorem IsTorAcyclic.of_ringEquiv {N N' : Type u} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module B N'] (eN : N ≃+ N') (hN : ∀ (a : A) x, eN (a • x) = φ a • eN x)
    (h : IsTorAcyclic B M' N') : IsTorAcyclic A M N := fun n =>
  TorVanishes.of_ringEquiv φ eM hM eN hN (h n)

end FloerLinks.Webster

end
