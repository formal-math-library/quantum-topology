/-
Inflation along a quotient map without higher Tor.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.StandardDimension

/-!
# Inflation along a quotient map

A surjection `π : A → A'` such that `A'` has no higher `Tor` with itself over `A` keeps the
vanishing of extensions of right modules; if moreover `A'` has finite projective dimension over
`A`, it keeps finite projective dimensions.

## Main results

* `FloerLinks.Webster.isTorAcyclic_inflation`: inflated modules have no higher `Tor` with `A'`.
* `FloerLinks.Webster.isExtOrthogonal_inflation`: inflation keeps orthogonality.
* `FloerLinks.Webster.IsRedSweep.isExtFullStrip`: the strip under a red last strand.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory

namespace FloerLinks.Webster

attribute [local instance] tensorRightModule homRightModule

variable {A A' : Type u} [Ring A] [Ring A'] {π : A →+* A'} (hπ : Function.Surjective π)
  [Module A A'] (hl : ∀ (a : A) (x : A'), a • x = π a * x)

section Unit

variable {M : Type u} [AddCommGroup M] [Module A'ᵐᵒᵖ M] [Module Aᵐᵒᵖ M]
  (hM : ∀ (a : A) (m : M), op a • m = op (π a) • m)

include hl hM

/-- The action `M ⊗ A' → M` of the quotient on an inflated module. -/
def inflationAction : BalancedTensorProduct A M A' →+ M :=
  lift (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun x => op x • m)
      fun x y => add_smul (op x) (op y) m)
    fun m m' => AddMonoidHom.ext fun x => smul_add (op x) m m')
    fun m a x => by
      show op x • op a • m = op (a • x) • m
      rw [hM, hl, ← mul_smul, ← op_mul]

include hπ

theorem inflationAction_bijective : Function.Bijective (inflationAction hl hM) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun m => tmulHom A M A' m 1, fun z => ?_, fun m => one_smul _ m⟩
  induction z using tmul_induction with
  | zero => simp
  | tmul m x =>
    obtain ⟨a, rfl⟩ := hπ x
    show tmulHom A M A' (op (π a) • m) 1 = tmulHom A M A' m (π a)
    rw [← hM, tmulHom_balanced, hl, mul_one]
  | add z z' hz hz' => simp only [map_add, AddMonoidHom.add_apply, hz, hz']

end Unit

section Cover

variable (A') (M : Type u) [AddCommGroup M] [Module A'ᵐᵒᵖ M]

omit [Module A A'] in
/-- A ring is projective as a right module over itself. -/
theorem projective_self_op : Module.Projective A'ᵐᵒᵖ A' :=
  Module.Projective.of_equiv'
    ({ opAddEquiv.symm with map_smul' := fun _ _ => rfl } : A'ᵐᵒᵖ ≃ₗ[A'ᵐᵒᵖ] A')

/-- The free right module on the elements of `M`, onto `M`. -/
def rightCover : (M →₀ A') →ₗ[A'ᵐᵒᵖ] M :=
  Finsupp.lsum ℕ fun m =>
    { toFun := fun x => op x • m
      map_add' := fun x y => add_smul (op x) (op y) m
      map_smul' := fun b x => mul_smul b (op x) m }

theorem rightCover_surjective : Function.Surjective (rightCover A' M) := fun m =>
  ⟨Finsupp.single m 1, by simp [rightCover]⟩

end Cover

omit [Module A A'] in
variable (π) in
/-- A module over the quotient as a module over the ring. -/
@[implicit_reducible] def inflateModule (X : Type u) [AddCommGroup X] [Module A'ᵐᵒᵖ X] :
    Module Aᵐᵒᵖ X :=
  Module.compHom X π.op

omit [Module A A'] in
/-- A map of modules over the quotient, between the inflated modules. -/
def inflateMap {X Y : Type u} [AddCommGroup X] [Module A'ᵐᵒᵖ X] [Module Aᵐᵒᵖ X] [AddCommGroup Y]
    [Module A'ᵐᵒᵖ Y] [Module Aᵐᵒᵖ Y] (hX : ∀ (a : A) (x : X), op a • x = op (π a) • x)
    (hY : ∀ (a : A) (y : Y), op a • y = op (π a) • y) (φ : X →ₗ[A'ᵐᵒᵖ] Y) : X →ₗ[Aᵐᵒᵖ] Y where
  toFun := φ
  map_add' := map_add φ
  map_smul' a x := by
    rw [RingHom.id_apply, ← op_unop a, hX, hY, map_smul]

omit [Module A A'] in
@[simp] theorem inflateMap_apply {X Y : Type u} [AddCommGroup X] [Module A'ᵐᵒᵖ X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module A'ᵐᵒᵖ Y] [Module Aᵐᵒᵖ Y]
    (hX : ∀ (a : A) (x : X), op a • x = op (π a) • x)
    (hY : ∀ (a : A) (y : Y), op a • y = op (π a) • y) (φ : X →ₗ[A'ᵐᵒᵖ] Y) (x : X) :
    inflateMap hX hY φ x = φ x := rfl

variable [Module Aᵐᵒᵖ A'] (hr : ∀ (a : A) (x : A'), op a • x = x * π a)
include hπ hl hr

/-- Inflated modules have no higher `Tor` with the quotient, if this has none with itself. -/
theorem isTorAcyclic_inflation (hTor : IsTorAcyclic A A' A') {M : Type u} [AddCommGroup M]
    [Module A'ᵐᵒᵖ M] [Module Aᵐᵒᵖ M] (hM : ∀ (a : A) (m : M), op a • m = op (π a) • m) :
    IsTorAcyclic A M A' := by
  intro n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  let K := LinearMap.ker (rightCover A' M)
  let := inflateModule π K
  have hF : ∀ (a : A) (x : M →₀ A'), op a • x = op (π a) • x := fun a x =>
    Finsupp.ext fun m => hr a (x m)
  let f : K →ₗ[Aᵐᵒᵖ] (M →₀ A') := inflateMap (fun _ _ => rfl) hF K.subtype
  let g : (M →₀ A') →ₗ[Aᵐᵒᵖ] M := inflateMap hF hM (rightCover A' M)
  have hg : Function.Surjective g := rightCover_surjective A' M
  have hfg : Function.Exact f g := fun y =>
    ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
  rcases n with _ | n
  · refine torOneVanishes_of_injective hfg hg ?_
      ((hTor 0).finsupp_left M)
    have key : ∀ z, inflationAction hl (M := M →₀ A') hF (map f LinearMap.id z) =
        K.subtype (inflationAction hl (M := K) (fun _ _ => rfl) z) := fun z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x => rfl
      | add z z' hz hz' => simp only [map_add, hz, hz']
    intro x y e
    refine (inflationAction_bijective hπ hl (M := K) fun _ _ => rfl).1 (Subtype.val_injective ?_)
    exact ((key x).symm.trans (congrArg (inflationAction hl (M := M →₀ A') hF) e)).trans (key y)
  · exact TorVanishes.of_shortExact_right (f := f) (g := g) Subtype.val_injective hfg
      (rightCover_surjective A' M) (ih n n.lt_succ_self (M := K) fun _ _ => rfl)
      ((hTor (n + 1)).finsupp_left M)

omit hπ hl in
/-- Inflation keeps finite projective dimension. -/
theorem hasProjectiveDimensionLT_inflation {d : ℕ}
    (hd : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ A') (d + 1)) (e : ℕ) {M : Type u}
    [AddCommGroup M] [Module A'ᵐᵒᵖ M] [Module Aᵐᵒᵖ M]
    (hM : ∀ (a : A) (m : M), op a • m = op (π a) • m)
    (he : HasProjectiveDimensionLT (ModuleCat.of A'ᵐᵒᵖ M) (e + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ M) (e + d + 1) := by
  induction e generalizing M with
  | zero =>
    have : Module.Projective A'ᵐᵒᵖ M := (IsProjective.iff_projective (R := A'ᵐᵒᵖ) M).2
      (projective_iff_hasProjectiveDimensionLT_one.2 he)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (rightCover A' M) LinearMap.id
      (rightCover_surjective A' M)
    have hF : ∀ (a : A) (x : M →₀ A'), op a • x = op (π a) • x := fun a x =>
      Finsupp.ext fun m => hr a (x m)
    refine hasProjectiveDimensionLT_of_retract (inflateMap hM hF s)
      (inflateMap hF hM (rightCover A' M)) (fun x => LinearMap.congr_fun hs x) _ ?_
    rw [zero_add]
    exact hasProjectiveDimensionLT_finsupp M (d + 1) A' hd
  | succ e ih =>
    have : Module.Projective A'ᵐᵒᵖ A' := projective_self_op A'
    have := projective_finsupp (A := A'ᵐᵒᵖ) M A'
    let K := LinearMap.ker (rightCover A' M)
    let := inflateModule π K
    have hK := ih (M := K) (fun _ _ => rfl)
      ((LinearMap.shortExact_shortComplexKer (rightCover_surjective A' M)).hasProjectiveDimensionLT_X₁
        (e + 1) (hasProjectiveDimensionLT_succ_of_projective (M →₀ A') e) he)
    have hF : ∀ (a : A) (x : M →₀ A'), op a • x = op (π a) • x := fun a x =>
      Finsupp.ext fun m => hr a (x m)
    let g : (M →₀ A') →ₗ[Aᵐᵒᵖ] M := inflateMap hF hM (rightCover A' M)
    have hg : Function.Surjective g := rightCover_surjective A' M
    let f : K →ₗ[Aᵐᵒᵖ] (M →₀ A') := inflateMap (fun _ _ => rfl) hF K.subtype
    let e' : K ≃ₗ[Aᵐᵒᵖ] LinearMap.ker g :=
      LinearEquiv.ofBijective (f.codRestrict (LinearMap.ker g) fun x => x.2)
        ⟨fun x y h => Subtype.ext (congrArg Subtype.val h), fun y => ⟨⟨y.1, y.2⟩, rfl⟩⟩
    rw [show e + 1 + d + 1 = (e + d + 1) + 1 by omega]
    refine hasProjectiveDimensionLT_of_surjective g hg (e + d + 1)
      (hasProjectiveDimensionLT_of_retract e'.symm.toLinearMap e'.toLinearMap e'.apply_symm_apply
        _ hK) ?_
    have := hasProjectiveDimensionLT_finsupp M (d + 1) A' hd
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of Aᵐᵒᵖ (M →₀ A')) (d + 1) _ (by omega)

/-- Inflation keeps the vanishing of extensions. -/
theorem isExtOrthogonal_inflation (hTor : IsTorAcyclic A A' A') {M N : Type u} [AddCommGroup M]
    [Module A'ᵐᵒᵖ M] [Module Aᵐᵒᵖ M] (hM : ∀ (a : A) (m : M), op a • m = op (π a) • m)
    [AddCommGroup N] [Module A'ᵐᵒᵖ N] [Module Aᵐᵒᵖ N]
    (hN : ∀ (a : A) (m : N), op a • m = op (π a) • m)
    (h : IsExtOrthogonal (ModuleCat.of A'ᵐᵒᵖ M) (ModuleCat.of A'ᵐᵒᵖ N)) :
    IsExtOrthogonal (ModuleCat.of Aᵐᵒᵖ M) (ModuleCat.of Aᵐᵒᵖ N) := by
  have : SMulCommClass A A'ᵐᵒᵖ A' := ⟨fun a b x => by
    rw [hl, hl]
    exact (mul_assoc (π a) x b.unop).symm⟩
  have : Module.Projective A'ᵐᵒᵖ A' := projective_self_op A'
  let u : BalancedTensorProduct A M A' ≃ₗ[A'ᵐᵒᵖ] M :=
    LinearEquiv.ofBijective
      { toFun := inflationAction hl hM
        map_add' := map_add _
        map_smul' := fun b z => by
          induction z using tmul_induction with
          | zero => simp
          | tmul m x => exact (mul_smul b (op x) m :)
          | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
      (inflationAction_bijective hπ hl hM)
  let v : (A' →ₗ[A'ᵐᵒᵖ] N) ≃ₗ[Aᵐᵒᵖ] N :=
    { toFun := fun g => g 1
      map_add' := fun _ _ => rfl
      map_smul' := fun a g => by
        show g (a.unop • 1) = a • g 1
        rw [hl, mul_one, show a • g 1 = op (π a.unop) • g 1 from hN a.unop (g 1), ← map_smul]
        exact congrArg g (one_mul _).symm
      invFun := fun n =>
        { toFun := fun x => op x • n
          map_add' := fun x y => add_smul (op x) (op y) n
          map_smul' := fun b x => mul_smul b (op x) n }
      left_inv := fun g => LinearMap.ext fun x => by
        show op x • g 1 = g x
        rw [← map_smul]
        exact congrArg g (one_mul x)
      right_inv := fun n => one_smul _ n }
  exact ((isExtOrthogonal_tensor_iff (A := A) (B := A') (W := A')
    (M := ModuleCat.of Aᵐᵒᵖ M) (isTorAcyclic_inflation hπ hl hr hTor hM)
    (ModuleCat.of A'ᵐᵒᵖ N)).1 (h.of_retract (Retract.ofIso u.toModuleIso)
      (Retract.refl _))).of_retract (Retract.refl _) (Retract.ofIso v.toModuleIso.symm)

omit hπ hl hr

variable {R R' : Type u} [Ring R] [Ring R'] {q : R} {p' q' : R'} {hp' : IsIdempotentElem p'}
  {hq : IsIdempotentElem q} {hq' : IsIdempotentElem q'} {j : R' →ₙ+* R}

/-- The strip under a red last strand has no higher self-extensions, finite projective dimension
and full endomorphisms, if the smaller strip has and the quotient map has no higher `Tor`. -/
theorem IsRedSweep.isExtFullStrip {π : hq.Corner →+* hq'.Corner}
    {Φ : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' →+
      Strip j hp' (NonUnitalRingHom.id R) hq}
    (h : IsRedSweep j hp' hq hq' π Φ) (h' : IsExtFullStrip hp' hq')
    (hTor : letI := Module.compHom hq'.Corner π
      letI := Module.compHom hq'.Corner π.op
      IsTorAcyclic hq.Corner hq'.Corner hq'.Corner)
    (hdim : letI := Module.compHom hq'.Corner π.op
      ∃ d, HasProjectiveDimensionLT (ModuleCat.of hq.Cornerᵐᵒᵖ hq'.Corner) d)
    {hpb : IsIdempotentElem (j p')} : IsExtFullStrip hpb hq := by
  let : Module hq.Corner hq'.Corner := Module.compHom _ π
  let : Module hq.Cornerᵐᵒᵖ hq'.Corner := Module.compHom _ π.op
  let : Module hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq') :=
    Module.compHom _ π.op
  let Ψ : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' ≃ₗ[hq.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hpb (NonUnitalRingHom.id R) hq :=
    (LinearEquiv.ofBijective
      { toFun := Φ, map_add' := map_add Φ, map_smul' := fun b x => h.map_smul_right b.unop x }
      h.bijective).trans (Strip.congrLeft rfl)
  refine ⟨?_, ⟨fun a₁ a₂ e => ?_, fun g => ?_⟩, ?_⟩
  · exact (isExtOrthogonal_inflation h.surjective (fun _ _ => rfl) (fun _ _ => rfl) hTor
      (fun _ _ => rfl) (fun _ _ => rfl) h'.ext).of_retract
        (Retract.ofIso Ψ.symm.toModuleIso) (Retract.ofIso Ψ.symm.toModuleIso)
  · obtain ⟨α, hα⟩ := h.exists_of_corner (cornerVal (a₁ - a₂)) (mul_cornerVal _)
      (cornerVal_mul_self _)
    have h0 : α = 0 := h'.full.1 (LinearMap.ext fun x => h.bijective.1 (by
      show Φ (α • x) = Φ ((0 : hp'.Corner) • x)
      refine Eq.trans ?_ ((congrArg Φ (zero_smul hp'.Corner x)).trans (map_zero Φ)).symm
      rw [h.map_smul_left]
      refine Strip.ext ?_
      show j (cornerVal α) * (Φ x).val = 0
      rw [hα]
      show (cornerVal a₁ - cornerVal a₂) * (Φ x).val = 0
      rw [sub_mul, sub_eq_zero]
      exact congrArg Strip.val (LinearMap.congr_fun e (Ψ x))))
    refine sub_eq_zero.1 (cornerVal_injective ?_)
    rw [← hα, h0, cornerVal_zero, map_zero]
    rfl
  · let g' : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' →ₗ[hq'.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' :=
      { toFun := fun x => Ψ.symm (g (Ψ x))
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun b x => by
          obtain ⟨a, ha⟩ := h.surjective b.unop
          rw [RingHom.id_apply, show b = π.op (op a) from (congrArg op ha).symm]
          show Ψ.symm (g (Ψ (op a • x))) = op a • Ψ.symm (g (Ψ x))
          rw [map_smul, map_smul, map_smul] }
    obtain ⟨α, hα⟩ := h'.full.2 g'
    refine ⟨toCorner hpb (j (cornerVal α)) (by rw [← map_mul, mul_cornerVal])
      (by rw [← map_mul, cornerVal_mul_self]), LinearMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    refine Eq.trans ?_ (Ψ.apply_symm_apply (g (Ψ x)))
    rw [show Ψ.symm (g (Ψ x)) = α • x from (LinearMap.congr_fun hα x).symm]
    refine Strip.ext ?_
    show j (cornerVal α) * (Φ x).val = (Φ (α • x)).val
    rw [h.map_smul_left]
    rfl
  · obtain ⟨d, hd⟩ := hdim
    obtain ⟨e, he⟩ := h'.dimension
    have := hasProjectiveDimensionLT_inflation (π := π) (fun _ _ => rfl)
      (hasProjectiveDimensionLT_of_ge _ d (d + 1) d.le_succ) e (fun _ _ => rfl)
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of hq'.Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')) e (e + 1) e.le_succ)
    exact ⟨e + d + 1, hasProjectiveDimensionLT_of_retract Ψ.symm.toLinearMap Ψ.toLinearMap
      Ψ.apply_symm_apply _ this⟩

end FloerLinks.Webster

end
