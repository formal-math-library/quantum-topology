/-
Twisted equivariant K-theory on the quotient groupoid.
-/
import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.KTheory.GroupoidTwist

/-!
# Twistings descend to the quotient groupoid

A twisting `τ` of the library is given by an extension of a group `G` that acts on a space `X` and
by the phases with which a normal subgroup `N` acts on the twisted bundles, as the translations of a
crystal do over the Brillouin torus.  Freed and Moore read these data as a twisting of the groupoid
`X // (G / N)`, with a line for each arrow.  Both have the same twisted bundles and K-group.

## Main definitions

* `KTheory.EquivariantTwist.quotientTwist`: the twisting of the quotient groupoid.

## Main results

* `KTheory.TwistedBundle.exists_equiv_groupoidTwist`: the twisted bundles and gradations agree.
* `KTheory.exists_karoubiK_addEquiv_groupoidTwist`: the K-groups agree.
-/

noncomputable section

open Bundle AltlandZirnbauer Topology

/-- Scalar multiplication is continuous on a complex vector bundle. -/
theorem Bundle.ComplexVectorBundle.continuous_smul {X : Type} [TopologicalSpace X]
    (V : ComplexVectorBundle X) : Continuous fun w : ℂ × TotalSpace ℂ V.E =>
      (⟨w.2.proj, w.1 • w.2.snd⟩ : TotalSpace ℂ V.E) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, -, c, c'⟩ := V.locallyTrivial w.2.proj
  have hs : IsOpen {w : ℂ × TotalSpace ℂ V.E | w.2.proj ∈ U} :=
    hU.preimage (V.continuous_proj.comp continuous_snd)
  refine ContinuousOn.continuousAt ?_ (hs.mem_nhds hx)
  have h2 : ContinuousOn (fun w : ℂ × TotalSpace ℂ V.E => (w.2.proj, φ w.2.proj w.2.snd))
      {w | w.2.proj ∈ U} := c.comp continuous_snd.continuousOn fun _ h => h
  refine (c'.comp (h2.fst.prodMk (continuous_fst.continuousOn.smul h2.snd)) fun q hq =>
    ⟨hq, Set.mem_univ _⟩).congr fun q hq => ?_
  simp [map_smul, h₁ _ hq]

namespace KTheory

/-- Two signs act one after the other. -/
lemma signConj_signConj (s t : ℤˣ) (z : ℂ) : signConj s (signConj t z) = signConj (s * t) z := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [signConj]

/-- A sign acts continuously. -/
lemma continuous_signConj (s : ℤˣ) : Continuous (signConj s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact continuous_id
  · exact Complex.continuous_conj

/-- A sign keeps the absolute value. -/
lemma norm_signConj (s : ℤˣ) (z : ℂ) : ‖signConj s z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signConj]

variable (τ : EquivariantTwist)

namespace EquivariantTwist

/-- The quotient group acts on the space. -/
instance quotientAction : MulAction (τ.sym ⧸ τ.kernel) τ.space where
  smul q x := Quotient.liftOn' q (fun g => τ.act g x) fun g h hgh => by
    have h1 := τ.act_kernel _ (QuotientGroup.leftRel_apply.1 hgh) x
    rw [τ.act_mul] at h1
    rw [show h = g * (g⁻¹ * h) by group, τ.act_mul, τ.act_mul, h1]
  one_smul x := τ.act_one x
  mul_smul p q x := by
    induction p using QuotientGroup.induction_on with | H g => ?_
    induction q using QuotientGroup.induction_on with | H h => exact τ.act_mul g h x

/-- The sign `φ` on the quotient group. -/
def quotientSign : τ.sym ⧸ τ.kernel →* ℤˣ :=
  QuotientGroup.lift τ.kernel τ.antilinearSign fun n hn => τ.antilinearSign_kernel n hn

/-- The sign `c` on the quotient group. -/
def quotientParity : τ.sym ⧸ τ.kernel →* ℤˣ :=
  QuotientGroup.lift τ.kernel τ.paritySign fun n hn => τ.paritySign_kernel n hn

end EquivariantTwist

/-- The coset of a lift acts as the lift. -/
lemma coset_smul (e : τ.extension.carrier) (x : τ.space) : coset τ e • x = τ.liftAct e x := rfl

/-- The chosen lift of an element of the quotient group acts as this element. -/
lemma act_cosetSec (p : τ.sym ⧸ τ.kernel) (x : τ.space) : τ.liftAct (cosetSec τ p) x = p • x := by
  rw [← coset_smul, coset_cosetSec]

/-! ### The phases of the elements of a coset -/

/-- The phases are compatible with conjugation. -/
lemma kernelPhase_conj (e : τ.extension.carrier) {h : τ.extension.carrier}
    (hk : τ.extension.ext.rightHom h ∈ τ.kernel) (x : τ.space) :
    kernelPhase τ (e * h * e⁻¹) (τ.liftAct e x) =
      signConj (τ.quotientSign (coset τ e)) (kernelPhase τ h x) := by
  obtain ⟨n, z, rfl⟩ := exists_lift_mul_inl τ hk
  rw [show e * (τ.lift n * τ.extension.ext.inl z) * e⁻¹ =
    e * τ.lift n * e⁻¹ * (e * τ.extension.ext.inl z * e⁻¹) by group, τ.conj_lift,
    τ.extension.conj_inl, kernelPhase_eq, kernelPhase_eq, map_mul, signConj_coe_circle,
    signConj_coe_circle]
  exact congrArg₂ _ (congrArg _ (τ.scalar_conj _ n x)) rfl

/-- An element and the chosen element of its coset differ by an element over the kernel. -/
lemma rightHom_inv_mul_mem {e s : τ.extension.carrier} (h : coset τ e = coset τ s) :
    τ.extension.ext.rightHom (s⁻¹ * e) ∈ τ.kernel := by
  rw [← QuotientGroup.eq_one_iff]
  show coset τ (s⁻¹ * e) = 1
  rw [coset_mul, h, ← coset_mul, inv_mul_cancel]
  simp [coset]

/-- The phase of `e` against the chosen element of its coset. -/
def liftPhase (e : τ.extension.carrier) (x : τ.space) : ℂ :=
  signConj (τ.quotientSign (coset τ e)) (kernelPhase τ ((cosetSec τ (coset τ e))⁻¹ * e) x)

/-- The phases of a product. -/
lemma liftPhase_mul (e e' : τ.extension.carrier) (x : τ.space) :
    liftPhase τ (e * e') x = liftPhase τ e (τ.liftAct e' x) *
      signConj (τ.quotientSign (coset τ e)) (liftPhase τ e' x) *
        liftPhase τ (cosetSec τ (coset τ e) * cosetSec τ (coset τ e')) x := by
  set s := cosetSec τ (coset τ e) with hs
  set s' := cosetSec τ (coset τ e') with hs'
  have hc : coset τ (s * s') = coset τ (e * e') := by
    rw [coset_mul, coset_mul, coset_cosetSec, coset_cosetSec]
  set t := cosetSec τ (coset τ (e * e')) with ht
  have h1 := rightHom_inv_mul_mem τ (coset_cosetSec τ (coset τ e)).symm
  have h2 := rightHom_inv_mul_mem τ (coset_cosetSec τ (coset τ e')).symm
  have h3 : τ.extension.ext.rightHom (t⁻¹ * (s * s')) ∈ τ.kernel :=
    rightHom_inv_mul_mem τ (hc.trans (coset_cosetSec τ _).symm)
  have h4 : τ.extension.ext.rightHom (s'⁻¹ * (s⁻¹ * e) * s') ∈ τ.kernel := by
    rw [map_mul, map_mul, map_inv]
    simpa using τ.normal.conj_mem _ h1 (τ.extension.ext.rightHom s')⁻¹
  have h5 := kernelPhase_conj τ s' h4 x
  rw [show s' * (s'⁻¹ * (s⁻¹ * e) * s') * s'⁻¹ = s⁻¹ * e by group] at h5
  have h6 : τ.liftAct s' x = τ.liftAct e' x :=
    congrArg (fun q : τ.sym ⧸ τ.kernel => q • x) (coset_cosetSec τ (coset τ e'))
  rw [h6, hs', coset_cosetSec] at h5
  rw [liftPhase, liftPhase, liftPhase, liftPhase, hc, ← ht, ← hs, ← hs', h5,
    show t⁻¹ * (e * e') = t⁻¹ * (s * s') * (s'⁻¹ * (s⁻¹ * e) * s') * (s'⁻¹ * e') by group,
    kernelPhase_mul τ (by rw [map_mul]; exact τ.kernel.mul_mem h3 h4) h2, kernelPhase_mul τ h3 h4]
  simp only [map_mul, coset_mul, signConj_signConj]
  ring

/-- The phase of an element over the kernel. -/
lemma liftPhase_of_mem {k : τ.extension.carrier} (hk : τ.extension.ext.rightHom k ∈ τ.kernel)
    (x : τ.space) : coset τ k = coset τ 1 ∧
      liftPhase τ k x = liftPhase τ 1 x * kernelPhase τ k x := by
  have h1 : coset τ k = coset τ 1 := by
    simpa [coset] using (QuotientGroup.eq_one_iff _).2 hk
  have h2 : τ.quotientSign (coset τ 1) = 1 := by
    rw [show coset τ 1 = 1 by simp [coset], map_one]
  refine ⟨h1, ?_⟩
  have h3 := rightHom_inv_mul_mem τ (coset_cosetSec τ (coset τ 1)).symm
  rw [liftPhase, liftPhase, h1, h2, show (cosetSec τ (coset τ 1))⁻¹ * k =
    (cosetSec τ (coset τ 1))⁻¹ * 1 * k by group, kernelPhase_mul τ h3 hk]
  simp [signConj]

/-- The phases are continuous. -/
lemma continuous_liftPhase (e : τ.extension.carrier) : Continuous (liftPhase τ e) :=
  (continuous_signConj _).comp (kernelPhase τ _).continuous

/-- The phases have absolute value one. -/
lemma norm_liftPhase (e : τ.extension.carrier) (x : τ.space) : ‖liftPhase τ e x‖ = 1 := by
  have h := congrArg norm (conj_kernelPhase_mul τ ((cosetSec τ (coset τ e))⁻¹ * e) x)
  rw [norm_mul, RCLike.norm_conj, norm_one] at h
  rw [liftPhase, norm_signConj]
  nlinarith [norm_nonneg (kernelPhase τ ((cosetSec τ (coset τ e))⁻¹ * e) x)]

/-- The chosen elements have phase one. -/
lemma liftPhase_cosetSec (p : τ.sym ⧸ τ.kernel) (x : τ.space) :
    liftPhase τ (cosetSec τ p) x = 1 := by
  rw [liftPhase, coset_cosetSec, inv_mul_cancel]
  have h := kernelPhase_eq τ 1 1 x
  rw [map_one, map_one, mul_one] at h
  have h1 : τ.scalar 1 x = 1 := mul_eq_left.1 ((τ.scalar_mul 1 1 _).symm.trans (by rw [one_mul]))
  rw [h, h1]
  simp

/-! ### The twisting of the quotient groupoid -/

/-- The trivial line bundle. -/
def trivialLine (X : Type) [TopologicalSpace X] : ComplexVectorBundle X :=
  .ofVectorBundle ℂ (Trivial X ℂ)

/-- The topology of the trivial line bundle. -/
lemma isInducing_trivialLine (X : Type) [TopologicalSpace X] :
    IsInducing fun w : TotalSpace ℂ (trivialLine X).E => (w.proj, (w.snd : ℂ)) :=
  (Trivial.isInducing_toProd X ℂ).comp (IsInducing.induced
    fun w : TotalSpace ℂ (trivialLine X).E => (⟨w.1, w.2⟩ : TotalSpace ℂ (Trivial X ℂ)))

/-- The product of two numbers with a third one, antilinear in the second for the sign `-1`. -/
def twistedMul (s : ℤˣ) (z : ℂ) : ℂ →ₗ[ℂ] ℂ →ₛₗ[signConj s] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (signConj s) (fun a b => a * signConj s b * z)
    (fun a a' b => by simp [add_mul]) (fun c a b => by simp [mul_assoc])
    (fun a b b' => by simp [mul_add, add_mul]) (fun c a b => by simp; ring)

/-- The formula of the product. -/
lemma twistedMul_apply (s : ℤˣ) (z a b : ℂ) : twistedMul s z a b = a * signConj s b * z := rfl

/-- The products are associative if the third numbers are a cocycle. -/
lemma twistedMul_twistedMul (s t : ℤˣ) {u v u' v' : ℂ} (h : u * v = signConj s u' * v')
    (a b d : ℂ) : twistedMul (s * t) v (twistedMul s u a b) d =
      twistedMul s v' a (twistedMul t u' b d) := by
  simp only [twistedMul_apply, map_mul, signConj_signConj]
  linear_combination (a * signConj s b * signConj (s * t) d) * h

/-- The twisting of the quotient groupoid: the line of an arrow has the chosen lift as its basis. -/
def EquivariantTwist.quotientTwist : GroupoidTwist (τ.sym ⧸ τ.kernel) τ.space where
  antilinearSign := τ.quotientSign
  paritySign := τ.quotientParity
  line _ := trivialLine τ.space
  finrank_line _ _ := Module.finrank_self ℂ
  norm _ w := ‖(show ℂ from w.snd)‖
  continuous_norm _ := (continuous_snd.comp (isInducing_trivialLine τ.space).continuous).norm
  norm_smul _ _ z a := norm_mul z (show ℂ from a)
  norm_pos _ _ a ha := norm_pos_iff.2 (show (show ℂ from a) ≠ 0 from ha)
  mul {p q _} _ {x _} _ :=
    twistedMul (τ.quotientSign p) (liftPhase τ (cosetSec τ p * cosetSec τ q) x)
  continuous_mul p q := by
    refine (isInducing_trivialLine τ.space).continuous_iff.2 ?_
    have h1 := (isInducing_trivialLine τ.space).continuous
    refine ((continuous_fst.comp h1).comp (continuous_snd.comp continuous_subtype_val)).prodMk ?_
    exact ((continuous_snd.comp h1).comp (continuous_fst.comp continuous_subtype_val)).mul
      ((continuous_signConj _).comp ((continuous_snd.comp h1).comp
        (continuous_snd.comp continuous_subtype_val))) |>.mul
      ((continuous_liftPhase τ _).comp ((continuous_fst.comp h1).comp
        (continuous_snd.comp continuous_subtype_val)))
  norm_mul {p q r} h x y hy a b := by
    show ‖(show ℂ from a) * signConj _ (show ℂ from b) * _‖ = _
    rw [norm_mul, norm_mul, norm_signConj, norm_liftPhase, mul_one]
  mul_assoc {p q r pq qr s} hpq hqr h h' x y z hy hz hz' a b d := by
    subst hpq hqr hy
    have h1 := liftPhase_mul τ (cosetSec τ p * cosetSec τ q) (cosetSec τ r) x
    have h2 := liftPhase_mul τ (cosetSec τ p) (cosetSec τ q * cosetSec τ r) x
    rw [mul_assoc] at h1
    have h3 := h1.symm.trans h2
    simp only [coset_mul, coset_cosetSec, liftPhase_cosetSec, one_mul, mul_one, map_one] at h3
    rw [act_cosetSec] at h3
    have h5 := twistedMul_twistedMul (τ.quotientSign p) (τ.quotientSign q) h3 a b d
    rw [← map_mul] at h5
    exact h5

variable {τ}

/-- The sign of the chosen lift. -/
lemma quotientSign_eq (p : τ.sym ⧸ τ.kernel) : τ.quotientSign p =
    τ.antilinearSign (τ.extension.ext.rightHom (cosetSec τ p)) :=
  congrArg τ.quotientSign (coset_cosetSec τ p).symm

/-- An element acts on a twisted bundle as its phase times the chosen element of its coset. -/
lemma op_eq_liftPhase_smul (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) (h' : y = τ.liftAct (cosetSec τ (coset τ e)) x) (v : E.bundle.E x) :
    E.op e h v = liftPhase τ e x • E.op (cosetSec τ (coset τ e)) h' v := by
  obtain ⟨n, z, hk⟩ := exists_lift_mul_inl τ
    (rightHom_inv_mul_mem τ (coset_cosetSec τ (coset τ e)).symm)
  have hx : x = τ.liftAct (τ.lift n * τ.extension.ext.inl z) x := by
    rw [τ.liftAct_mul, τ.liftAct_inl, τ.liftAct_lift]
  have h1 : E.op (τ.lift n * τ.extension.ext.inl z) hx v =
      kernelPhase τ ((cosetSec τ (coset τ e))⁻¹ * e) x • v := by
    rw [hk, kernelPhase_eq, E.op_mul _ _ (τ.liftAct_inl z x).symm (τ.liftAct_lift n x).symm,
      E.op_lift, E.op_inl, smul_smul]
  rw [op_eq_of_eq E (e' := cosetSec τ (coset τ e) * (τ.lift n * τ.extension.ext.inl z))
    (by rw [← hk]; group) h (by rw [τ.liftAct_mul, ← hx, h']), E.op_mul _ _ hx h', h1,
    LinearMap.map_smulₛₗ, liftPhase, quotientSign_eq]

/-! ### Twisted bundles -/

/-- The action of the line of an arrow on a twisted bundle. -/
def quotientOp (E : TwistedBundle τ) (p : τ.sym ⧸ τ.kernel) {x y : τ.space} (h : y = p • x) :
    ℂ →ₗ[ℂ] E.bundle.E x →ₛₗ[signConj (τ.quotientSign p)] E.bundle.E y :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (signConj (τ.quotientSign p))
    (fun a v => a • E.op (cosetSec τ p) (h.trans (act_cosetSec τ p x).symm) v)
    (fun a a' v => add_smul _ _ _) (fun c a v => mul_smul _ _ _)
    (fun a v v' => by rw [map_add, smul_add])
    (fun c a v => by rw [LinearMap.map_smulₛₗ, smul_comm, quotientSign_eq])

/-- The point of the total space does not depend on the name of the target. -/
lemma mk_smul_op (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) (a : ℂ) (v : E.bundle.E x) :
    (⟨τ.liftAct e x, a • E.op e rfl v⟩ : TotalSpace ℂ E.bundle.E) = ⟨y, a • E.op e h v⟩ := by
  subst h
  rfl

/-- A twisted bundle as one of the quotient groupoid. -/
def toQuotientBundle (E : TwistedBundle τ) : τ.quotientTwist.TwistedBundle where
  bundle := E.bundle
  op p {_ _} h := quotientOp E p h
  continuous_op p := by
    have h1 : IsInducing fun w : TotalSpace ℂ ((trivialLine τ.space).whitneySum E.bundle).E =>
        ((⟨w.1, w.2.1⟩ : TotalSpace ℂ (trivialLine τ.space).E),
          (⟨w.1, w.2.2⟩ : TotalSpace ℂ E.bundle.E)) := IsInducing.induced _
    have h2 := (continuous_snd.comp (isInducing_trivialLine τ.space).continuous).comp
      (continuous_fst.comp h1.continuous)
    have h3 := (E.continuous_op (cosetSec τ p)).comp (continuous_snd.comp h1.continuous)
    exact (E.bundle.continuous_smul.comp (h2.prodMk h3)).congr fun w =>
      mk_smul_op E (cosetSec τ p) (act_cosetSec τ p w.proj).symm w.snd.1 w.snd.2
  bijective_op p {x y} h {a} ha :=
    (MulAction.bijective (Units.mk0 (show ℂ from a) ha)).comp
      (op_bijective E (cosetSec τ p) (h.trans (act_cosetSec τ p x).symm))
  op_mul {p q r} h {x y z} hy hz hz' a b v := by
    subst h
    have hy' := hy.trans (act_cosetSec τ q x).symm
    have hz'' := hz.trans (act_cosetSec τ p y).symm
    have h1 : z = τ.liftAct (cosetSec τ p * cosetSec τ q) x := by
      rw [τ.liftAct_mul, ← hy', ← hz'']
    have h2 : coset τ (cosetSec τ p * cosetSec τ q) = p * q := by
      rw [coset_mul, coset_cosetSec, coset_cosetSec]
    have h3 : z = τ.liftAct (cosetSec τ (coset τ (cosetSec τ p * cosetSec τ q))) x := by
      rw [h2, act_cosetSec, hz']
    have h4 := op_eq_liftPhase_smul E (cosetSec τ p * cosetSec τ q) h1 h3 v
    rw [E.op_mul _ _ hy' hz'', op_eq_of_eq E (congrArg (cosetSec τ) h2) h3
      (hz'.trans (act_cosetSec τ (p * q) x).symm)] at h4
    change twistedMul _ _ (show ℂ from a) (show ℂ from b) • E.op (cosetSec τ (p * q)) _ v =
      (show ℂ from a) • E.op (cosetSec τ p) hz'' ((show ℂ from b) • E.op (cosetSec τ q) hy' v)
    rw [LinearMap.map_smulₛₗ, h4, twistedMul_apply, quotientSign_eq, mul_smul, mul_smul]

/-- The action of an element on a twisted bundle of the quotient groupoid. -/
def liftOp (F : τ.quotientTwist.TwistedBundle) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) :
    F.bundle.E x →ₛₗ[signConj (τ.quotientSign (coset τ e))] F.bundle.E y :=
  F.op (coset τ e) h (show ℂ from liftPhase τ e x)

/-- The actions of elements multiply. -/
lemma liftOp_mul (F : τ.quotientTwist.TwistedBundle) (e e' : τ.extension.carrier) {x y z : τ.space}
    (h : y = τ.liftAct e' x) (h' : z = τ.liftAct e y) (h'' : z = τ.liftAct (e * e') x)
    (v : F.bundle.E x) : liftOp F (e * e') h'' v = liftOp F e h' (liftOp F e' h v) := by
  refine Eq.trans ?_ (F.op_mul (coset_mul τ e e') h h' h'' (show ℂ from liftPhase τ e y)
    (show ℂ from liftPhase τ e' x) v)
  have h1 := liftPhase_mul τ e e' x
  rw [← h] at h1
  exact congrArg (fun a : ℂ => F.op (coset τ (e * e')) h'' a v) h1

/-- The unit acts as the identity. -/
lemma liftOp_one (F : τ.quotientTwist.TwistedBundle) {x : τ.space} (h : x = τ.liftAct 1 x)
    (v : F.bundle.E x) : liftOp F 1 h v = v := by
  have h0 : (show ℂ from liftPhase τ 1 x) ≠ 0 := fun h0 => by
    have h1 := norm_liftPhase τ 1 x
    rw [show liftPhase τ 1 x = 0 from h0, norm_zero] at h1
    exact zero_ne_one h1
  refine (F.bijective_op (coset τ 1) h (a := liftPhase τ 1 x) h0).1 ?_
  have key : ∀ e, e = (1 : τ.extension.carrier) → ∀ h' : x = τ.liftAct e x,
      liftOp F e h' v = liftOp F 1 h v := by
    rintro _ rfl h'
    rfl
  exact (liftOp_mul F 1 1 h h (by rw [mul_one]; exact h) v).symm.trans (key _ (mul_one 1) _)

/-- An element over the kernel acts by its phase. -/
lemma liftOp_of_mem (F : τ.quotientTwist.TwistedBundle) {k : τ.extension.carrier}
    (hk : τ.extension.ext.rightHom k ∈ τ.kernel) {x : τ.space} (h : x = τ.liftAct k x)
    (v : F.bundle.E x) : liftOp F k h v = kernelPhase τ k x • v := by
  obtain ⟨h1, h2⟩ := liftPhase_of_mem τ hk x
  have h3 : x = τ.liftAct 1 x := by
    rw [← coset_smul, ← h1]
    exact h
  have key : ∀ q, q = coset τ 1 → ∀ h' : x = q • x, F.op q h' (show ℂ from liftPhase τ k x) v =
      F.op (coset τ 1) h3 (show ℂ from liftPhase τ k x) v := by
    rintro _ rfl h'
    rfl
  refine (key _ h1 h).trans ?_
  rw [h2, mul_comm]
  have h4 := (F.op (coset τ 1) h3).map_smul (kernelPhase τ k x) (show ℂ from liftPhase τ 1 x)
  exact (congrArg (fun f => f v) h4).trans
    (congrArg (fun w => kernelPhase τ k x • w) (liftOp_one F h3 v))

/-- A twisted bundle of the quotient groupoid as one of the twisting. -/
def ofQuotientBundle (F : τ.quotientTwist.TwistedBundle) : TwistedBundle τ where
  bundle := F.bundle
  op e {_ _} h := liftOp F e h
  op_mul e e' {_ _ _} h h' h'' v := liftOp_mul F e e' h h' h'' v
  op_inl z {x} h v := by
    have h1 : τ.extension.ext.rightHom (τ.extension.ext.inl z) ∈ τ.kernel := by
      rw [τ.extension.ext.rightHom_inl]
      exact τ.kernel.one_mem
    have h2 := kernelPhase_eq τ 1 z x
    have h3 : τ.scalar 1 x = 1 :=
      mul_eq_left.1 ((τ.scalar_mul 1 1 _).symm.trans (by rw [one_mul]))
    rw [map_one, one_mul, h3, Circle.coe_one, one_mul] at h2
    exact (liftOp_of_mem F h1 h v).trans (by rw [h2])
  op_lift n {x} h v := by
    have h1 : τ.extension.ext.rightHom (τ.lift n) ∈ τ.kernel := by
      rw [τ.rightHom_lift]
      exact n.2
    have h2 := kernelPhase_eq τ n 1 x
    rw [map_one, mul_one, Circle.coe_one, mul_one] at h2
    exact (liftOp_of_mem F h1 h v).trans (by rw [h2])
  continuous_op e := by
    have h1 : IsInducing fun w : TotalSpace ℂ ((trivialLine τ.space).whitneySum F.bundle).E =>
        ((⟨w.1, w.2.1⟩ : TotalSpace ℂ (trivialLine τ.space).E),
          (⟨w.1, w.2.2⟩ : TotalSpace ℂ F.bundle.E)) := IsInducing.induced _
    refine (F.continuous_op (coset τ e)).comp (f := fun w : TotalSpace ℂ F.bundle.E =>
      (⟨w.proj, (show ℂ from liftPhase τ e w.proj), w.snd⟩ :
        TotalSpace ℂ ((trivialLine τ.space).whitneySum F.bundle).E)) (h1.continuous_iff.2 ?_)
    refine ((isInducing_trivialLine τ.space).continuous_iff.2 ?_).prodMk continuous_id
    exact F.bundle.continuous_proj.prodMk
      ((continuous_liftPhase τ e).comp F.bundle.continuous_proj)

/-- Going to the quotient groupoid and back changes nothing. -/
lemma liftOp_toQuotientBundle (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) (v : E.bundle.E x) : liftOp (toQuotientBundle E) e h v = E.op e h v :=
  (op_eq_liftPhase_smul E e h (h.trans (act_cosetSec τ (coset τ e) x).symm) v).symm

/-- Going to the twisting and back changes nothing. -/
lemma quotientOp_ofQuotientBundle (F : τ.quotientTwist.TwistedBundle) (p : τ.sym ⧸ τ.kernel)
    {x y : τ.space} (h : y = p • x) (a : ℂ) (v : F.bundle.E x) :
    quotientOp (ofQuotientBundle F) p h a v = F.op p h a v := by
  have key : ∀ q, q = p → ∀ (h' : y = q • x) (b : ℂ), b = 1 →
      a • F.op q h' (show ℂ from b) v = F.op p h (show ℂ from a) v := by
    intro q hq h' b hb
    subst hq hb
    have h1 := (F.op q h).map_smul a (show ℂ from 1)
    refine ((congrArg (fun f => f v) h1).symm.trans ?_)
    exact congrArg (fun b : ℂ => F.op q h b v) (mul_one a)
  exact key _ (coset_cosetSec τ p) _ _ (liftPhase_cosetSec τ p x)

/-- A gradation as one of the quotient groupoid. -/
def toQuotientGradation {E : TwistedBundle τ} (η : E.Gradation) :
    GroupoidTwist.Gradation (toQuotientBundle E) where
  toFun := η.toFun
  toFun_toFun := η.toFun_toFun
  continuous_toFun := η.continuous_toFun
  op_toFun p {x y} h a v := by
    have h1 := η.op_toFun (cosetSec τ p) (h.trans (act_cosetSec τ p x).symm) v
    have h2 : τ.paritySign (τ.extension.ext.rightHom (cosetSec τ p)) = τ.quotientParity p :=
      congrArg τ.quotientParity (coset_cosetSec τ p)
    rw [h2] at h1
    change (show ℂ from a) • E.op (cosetSec τ p) _ (η.toFun x v) =
      ((τ.quotientParity p : ℤ) : ℂ) • η.toFun y ((show ℂ from a) • E.op (cosetSec τ p) _ v)
    rw [h1, map_smul, smul_comm]

/-- A gradation for the quotient groupoid as one for the twisting. -/
def ofQuotientGradation {F : τ.quotientTwist.TwistedBundle} (η : GroupoidTwist.Gradation F) :
    (ofQuotientBundle F).Gradation where
  toFun := η.toFun
  toFun_toFun := η.toFun_toFun
  continuous_toFun := η.continuous_toFun
  op_toFun e {_ _} h v := η.op_toFun (coset τ e) h (show ℂ from liftPhase τ e _) v

/-- A triple as one for the quotient groupoid. -/
def toQuotientTriple (P : GradationTriple τ) : τ.quotientTwist.Triple :=
  ⟨toQuotientBundle P.toTwistedBundle, toQuotientGradation P.first, toQuotientGradation P.second⟩

/-- A triple for the quotient groupoid as one for the twisting. -/
def ofQuotientTriple (Q : τ.quotientTwist.Triple) : GradationTriple τ :=
  ⟨ofQuotientBundle Q.toTwistedBundle, ofQuotientGradation Q.first, ofQuotientGradation Q.second⟩

/-- Going to the twisting and back changes nothing. -/
lemma toQuotientBundle_ofQuotientBundle (F : τ.quotientTwist.TwistedBundle) :
    toQuotientBundle (ofQuotientBundle F) = F := by
  obtain ⟨V, op, hc, hb, hm⟩ := F
  have h : @quotientOp τ (ofQuotientBundle ⟨V, op, hc, hb, hm⟩) = @op := by
    funext p x y h
    exact LinearMap.ext fun a => LinearMap.ext fun v =>
      quotientOp_ofQuotientBundle ⟨V, op, hc, hb, hm⟩ p h a v
  unfold toQuotientBundle
  congr 1

/-- Going to the twisting and back changes nothing. -/
lemma toQuotientTriple_ofQuotientTriple (Q : τ.quotientTwist.Triple) :
    toQuotientTriple (ofQuotientTriple Q) = Q := by
  obtain ⟨F, η, θ⟩ := Q
  have key : ∀ G, G = F → ∀ η' θ' : GroupoidTwist.Gradation G, HEq η'.toFun η.toFun →
      HEq θ'.toFun θ.toFun → (⟨G, η', θ'⟩ : τ.quotientTwist.Triple) = ⟨F, η, θ⟩ := by
    rintro _ rfl ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h h'
    cases h
    cases h'
    rfl
  exact key _ (toQuotientBundle_ofQuotientBundle F) _ _ .rfl .rfl

/-- Going to the quotient groupoid and back changes nothing. -/
lemma ofQuotientBundle_toQuotientBundle (E : TwistedBundle τ) :
    ofQuotientBundle (toQuotientBundle E) = E := by
  obtain ⟨V, op, h₁, h₂, h₃, h₄⟩ := E
  have h : @liftOp τ (toQuotientBundle ⟨V, op, h₁, h₂, h₃, h₄⟩) = @op := by
    funext e x y h
    exact LinearMap.ext fun v => liftOp_toQuotientBundle ⟨V, op, h₁, h₂, h₃, h₄⟩ e h v
  unfold ofQuotientBundle
  congr 1

variable (τ) in
/-- The twisted bundles are those of the quotient groupoid. -/
def quotientBundleEquiv : TwistedBundle τ ≃ τ.quotientTwist.TwistedBundle :=
  ⟨toQuotientBundle, ofQuotientBundle, ofQuotientBundle_toQuotientBundle,
    toQuotientBundle_ofQuotientBundle⟩

/-- The gradations of a twisted bundle are those for the quotient groupoid. -/
def quotientGradationEquiv (E : TwistedBundle τ) :
    E.Gradation ≃ GroupoidTwist.Gradation (toQuotientBundle E) where
  toFun := toQuotientGradation
  invFun η :=
    { toFun := η.toFun
      toFun_toFun := η.toFun_toFun
      continuous_toFun := η.continuous_toFun
      op_toFun := fun e x y h v => by
        rw [← liftOp_toQuotientBundle, ← liftOp_toQuotientBundle]
        exact η.op_toFun (coset τ e) h (show ℂ from liftPhase τ e x) v }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The phase of an element over the kernel, in the product of the lines. -/
lemma liftPhase_mul_of_mem {k : τ.extension.carrier} (hk : τ.extension.ext.rightHom k ∈ τ.kernel)
    (p : τ.sym ⧸ τ.kernel) (x : τ.space) : liftPhase τ k (p • x) *
      liftPhase τ (cosetSec τ (coset τ k) * cosetSec τ p) x = kernelPhase τ k (p • x) := by
  have h1 := liftPhase_mul τ k (cosetSec τ p) x
  rw [coset_cosetSec, liftPhase_cosetSec, map_one, mul_one, act_cosetSec] at h1
  have h2 : τ.extension.ext.rightHom ((cosetSec τ p)⁻¹ * k * cosetSec τ p) ∈ τ.kernel := by
    rw [map_mul, map_mul, map_inv]
    simpa using τ.normal.conj_mem _ hk (τ.extension.ext.rightHom (cosetSec τ p))⁻¹
  have h3 := kernelPhase_conj τ (cosetSec τ p) h2 x
  have h4 : coset τ (k * cosetSec τ p) = p := by
    rw [coset_mul, coset_cosetSec, show coset τ k = 1 from (QuotientGroup.eq_one_iff _).2 hk,
      one_mul]
  rw [show cosetSec τ p * ((cosetSec τ p)⁻¹ * k * cosetSec τ p) * (cosetSec τ p)⁻¹ = k by group,
    act_cosetSec, coset_cosetSec] at h3
  rw [← h1, h3, liftPhase, h4, ← mul_assoc]

variable (τ) in
/-- An element of the extension as a family of elements of the lines of its arrows. -/
def lineUnit (e : τ.extension.carrier) (x : τ.space) :
    (τ.quotientTwist.line (QuotientGroup.mk (τ.extension.ext.rightHom e))).E x :=
  (show ℂ from liftPhase τ e x)

lemma continuous_lineUnit (e : τ.extension.carrier) :
    Continuous fun x => (⟨x, lineUnit τ e x⟩ : TotalSpace ℂ (τ.quotientTwist.line _).E) :=
  (isInducing_trivialLine τ.space).continuous_iff.2
    (continuous_id.prodMk (continuous_liftPhase τ e))

/-- The elements of the lines multiply as those of the extension. -/
lemma mul_lineUnit (e e' : τ.extension.carrier) (h) {x y : τ.space}
    (hy : y = τ.act (τ.extension.ext.rightHom e') x) :
    τ.quotientTwist.mul h hy (lineUnit τ e y) (lineUnit τ e' x) = lineUnit τ (e * e') x := by
  subst hy
  exact (liftPhase_mul τ e e' x).symm

/-- An element over the kernel multiplies by its phase. -/
lemma mul_lineUnit_lift (n : τ.kernel) (z : Circle) (p : τ.sym ⧸ τ.kernel) (h) {x y : τ.space}
    (hy : y = p • x) (a : (τ.quotientTwist.line p).E x) :
    τ.quotientTwist.mul h hy (lineUnit τ (τ.lift n * τ.extension.ext.inl z) y) a =
      (τ.scalar n y * z : ℂ) • a := by
  subst hy
  have hk : τ.extension.ext.rightHom (τ.lift n * τ.extension.ext.inl z) ∈ τ.kernel := by
    simp [τ.rightHom_lift]
  have h1 := liftPhase_mul_of_mem hk p x
  have h2 : τ.quotientSign (coset τ (τ.lift n * τ.extension.ext.inl z)) = 1 := by
    rw [show coset τ _ = 1 from (QuotientGroup.eq_one_iff _).2 hk, map_one]
  rw [kernelPhase_eq] at h1
  have h3 (b : ℂ) : twistedMul (τ.quotientSign (coset τ (τ.lift n * τ.extension.ext.inl z)))
      (liftPhase τ (cosetSec τ (coset τ (τ.lift n * τ.extension.ext.inl z)) * cosetSec τ p) x)
      (liftPhase τ (τ.lift n * τ.extension.ext.inl z) (p • x)) b =
        (τ.scalar n (p • x) * z : ℂ) * b := by
    rw [twistedMul_apply, h2, ← h1]
    simp [signConj]
    ring
  exact h3 a

/-- **The twisted bundles are those of the quotient groupoid.**  Let `τ` be a twisting for the group
`G` acting on `X`, with the normal subgroup `N` whose lifts act by phases.  There is a twisting `T`
of the groupoid `X // (G / N)`, as Freed and Moore define it, with the same twisted bundles, by a
bijection `Φ`, and the same gradations of every twisted bundle `E`, by a bijection `Γ E`:

* the signs `φ` and `c` of `T` are those of `τ`;
* every element `e` of the extension `G^τ` is a continuous family `u e` of elements of length one of
  the lines of its arrows, these multiply as in `G^τ`, and an element over `N` is its phase;
* up to an isomorphism of vector bundles, `e` acts on `E` as `u e` acts on `Φ E`, and the
  involutions are the same. -/
theorem TwistedBundle.exists_equiv_groupoidTwist (τ : EquivariantTwist) :
    ∃ (T : GroupoidTwist (τ.sym ⧸ τ.kernel) τ.space) (Φ : TwistedBundle τ ≃ T.TwistedBundle)
      (Γ : ∀ E : TwistedBundle τ, E.Gradation ≃ GroupoidTwist.Gradation (Φ E))
      (u : ∀ (e : τ.extension.carrier) (x : τ.space),
        (T.line (QuotientGroup.mk (τ.extension.ext.rightHom e))).E x),
      (∀ g : τ.sym, T.antilinearSign g = τ.antilinearSign g ∧ T.paritySign g = τ.paritySign g) ∧
      (∀ e, Continuous fun x => (⟨x, u e x⟩ : TotalSpace ℂ (T.line _).E)) ∧
      (∀ e x, T.norm _ ⟨x, u e x⟩ = 1) ∧
      (∀ e e' h {x y : τ.space} (hy : y = τ.act (τ.extension.ext.rightHom e') x),
        T.mul h hy (u e y) (u e' x) = u (e * e') x) ∧
      (∀ (n : τ.kernel) (z : Circle) p h {x y : τ.space} (hy : y = p • x) (a : (T.line p).E x),
        T.mul h hy (u (τ.lift n * τ.extension.ext.inl z) y) a = (τ.scalar n y * z : ℂ) • a) ∧
      ∀ E : TwistedBundle τ, ∃ f : ∀ x, E.bundle.E x ≃ₗ[ℂ] (Φ E).bundle.E x,
        Continuous (fun w : TotalSpace ℂ E.bundle.E =>
          (⟨w.proj, f w.proj w.snd⟩ : TotalSpace ℂ (Φ E).bundle.E)) ∧
        Continuous (fun w : TotalSpace ℂ (Φ E).bundle.E =>
          (⟨w.proj, (f w.proj).symm w.snd⟩ : TotalSpace ℂ E.bundle.E)) ∧
        (∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) (v),
          f y (E.op e h v) = (Φ E).op _ h (u e x) (f x v)) ∧
        ∀ (η : E.Gradation) x v, f x (η.toFun x v) = (Γ E η).toFun x (f x v) :=
  ⟨τ.quotientTwist, quotientBundleEquiv τ, quotientGradationEquiv, lineUnit τ,
    fun _ => ⟨rfl, rfl⟩, continuous_lineUnit, norm_liftPhase τ, mul_lineUnit, mul_lineUnit_lift,
    fun E => ⟨fun _ => .refl ℂ _, continuous_id, continuous_id,
      fun e _ _ h v => (liftOp_toQuotientBundle E e h v).symm, fun _ _ _ => rfl⟩⟩

/-- A triple `P` for the twisting `τ` and a triple `Q` for a twisting `T` of the quotient groupoid
are the same: an isomorphism of the vector bundles keeps the gradations, and a lift `e` acts on `P`
as the element `u e` of the lines of `T` acts on `Q`. -/
def IsQuotientTriple (T : GroupoidTwist (τ.sym ⧸ τ.kernel) τ.space)
    (u : ∀ (e : τ.extension.carrier) (x : τ.space),
      (T.line (QuotientGroup.mk (τ.extension.ext.rightHom e))).E x)
    (P : GradationTriple τ) (Q : T.Triple) : Prop :=
  ∃ f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] Q.toTwistedBundle.bundle.E x,
    Continuous (fun w : TotalSpace ℂ P.toTwistedBundle.bundle.E =>
      (⟨w.proj, f w.proj w.snd⟩ : TotalSpace ℂ Q.toTwistedBundle.bundle.E)) ∧
    Continuous (fun w : TotalSpace ℂ Q.toTwistedBundle.bundle.E =>
      (⟨w.proj, (f w.proj).symm w.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
    (∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) (v),
      f y (P.toTwistedBundle.op e h v) = Q.toTwistedBundle.op _ h (u e x) (f x v)) ∧
    (∀ x v, f x (P.first.toFun x v) = Q.first.toFun x (f x v)) ∧
    ∀ x v, f x (P.second.toFun x v) = Q.second.toFun x (f x v)

/-- **The twisted K-group is that of the quotient groupoid.**  Let `τ` be a twisting for the group
`G` acting on `X`, with the normal subgroup `N` whose lifts act by phases.  There is a twisting `T`
of the groupoid `X // (G / N)`, as Freed and Moore define it, with an isomorphism `Φ` of the
K-groups:

* the signs `φ` and `c` of `T` are those of `τ`;
* every element `e` of the extension `G^τ` is a continuous family `u e` of elements of length one of
  the lines of its arrows, these multiply as in `G^τ`, and an element over `N` is its phase;
* the twisted bundles of `τ` and of `T` with two gradations are the same, and `Φ` keeps their
  classes. -/
theorem exists_karoubiK_addEquiv_groupoidTwist (τ : EquivariantTwist) :
    ∃ (T : GroupoidTwist (τ.sym ⧸ τ.kernel) τ.space)
      (u : ∀ (e : τ.extension.carrier) (x : τ.space),
        (T.line (QuotientGroup.mk (τ.extension.ext.rightHom e))).E x)
      (Φ : KaroubiK τ ≃+ T.K),
      (∀ g : τ.sym, T.antilinearSign g = τ.antilinearSign g ∧ T.paritySign g = τ.paritySign g) ∧
      (∀ e, Continuous fun x => (⟨x, u e x⟩ : TotalSpace ℂ (T.line _).E)) ∧
      (∀ e x, T.norm _ ⟨x, u e x⟩ = 1) ∧
      (∀ e e' h {x y : τ.space} (hy : y = τ.act (τ.extension.ext.rightHom e') x),
        T.mul h hy (u e y) (u e' x) = u (e * e') x) ∧
      (∀ (n : τ.kernel) (z : Circle) p h {x y : τ.space} (hy : y = p • x) (a : (T.line p).E x),
        T.mul h hy (u (τ.lift n * τ.extension.ext.inl z) y) a = (τ.scalar n y * z : ℂ) • a) ∧
      (∀ P, ∃ Q, IsQuotientTriple T u P Q) ∧ (∀ Q, ∃ P, IsQuotientTriple T u P Q) ∧
      ∀ P Q, IsQuotientTriple T u P Q → Φ (.mk P) = .mk Q := by
  let F : KaroubiK τ →+ τ.quotientTwist.K :=
    KaroubiK.liftHom (fun P => .mk (toQuotientTriple P))
      (fun P Q R ⟨f, hf, h₁, h₂⟩ => GroupoidTwist.K.mk_of_isDirectSum
        ⟨f, hf.1, hf.2.1, fun p x y h a v => by
          have h3 := hf.2.2 (cosetSec τ p) (h.trans (act_cosetSec τ p x).symm) v
          exact ((f y).map_smul (show ℂ from a) _).trans (congrArg _ h3), h₁, h₂⟩)
      fun P ⟨a, ha, h₀, h₁⟩ => GroupoidTwist.K.mk_eq_zero
        ⟨fun t => toQuotientGradation (a t), ha, congrArg _ h₀, congrArg _ h₁⟩
  let G : τ.quotientTwist.K →+ KaroubiK τ :=
    GroupoidTwist.K.liftHom (fun Q => .mk (ofQuotientTriple Q))
      (fun P Q R ⟨f, hf, hf', ho, h₁, h₂⟩ => KaroubiK.mk_of_isDirectSum
        ⟨f, ⟨hf, hf', fun e x y h v => ho _ h _ v⟩, h₁, h₂⟩)
      fun P ⟨a, ha, h₀, h₁⟩ => KaroubiK.mk_eq_zero
        ⟨fun t => ofQuotientGradation (a t), ha, congrArg _ h₀, congrArg _ h₁⟩
  have hF (P) : F (.mk P) = .mk (toQuotientTriple P) := KaroubiK.liftHom_mk _ _ _ _
  have hG (Q) : G (.mk Q) = .mk (ofQuotientTriple Q) := GroupoidTwist.K.liftHom_mk _ _ _ _
  have hi (P : GradationTriple τ) : KaroubiK.mk (ofQuotientTriple (toQuotientTriple P)) = .mk P :=
    KaroubiK.mk_iso ⟨fun _ => .refl ℂ _, ⟨continuous_id, continuous_id, fun e x y h v =>
      liftOp_toQuotientBundle P.toTwistedBundle e h v⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨τ.quotientTwist, lineUnit τ,
    F.toAddEquiv G (KaroubiK.hom_ext fun P => ?_) (GroupoidTwist.K.hom_ext fun Q => ?_),
    fun g => ⟨rfl, rfl⟩, continuous_lineUnit, norm_liftPhase τ, mul_lineUnit, mul_lineUnit_lift,
    fun P => ⟨toQuotientTriple P, fun _ => .refl ℂ _, continuous_id, continuous_id,
      fun e x y h v => (liftOp_toQuotientBundle P.toTwistedBundle e h v).symm,
      fun _ _ => rfl, fun _ _ => rfl⟩,
    fun Q => ⟨ofQuotientTriple Q, fun _ => .refl ℂ _, continuous_id,
      continuous_id, fun e x y h v => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun P Q ⟨f, hf, hf', ho, h₁, h₂⟩ => ?_⟩
  · rw [AddMonoidHom.comp_apply, hF, hG, hi]
    rfl
  · rw [AddMonoidHom.comp_apply, hG, hF, toQuotientTriple_ofQuotientTriple]
    rfl
  · have h1 : KaroubiK.mk P = .mk (ofQuotientTriple Q) :=
      KaroubiK.mk_iso ⟨f, ⟨hf, hf', fun e x y h v => ho e h v⟩, h₁, h₂⟩
    refine (congrArg F h1).trans ?_
    rw [hF, toQuotientTriple_ofQuotientTriple]

end KTheory
end
