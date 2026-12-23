/-
The equivariant classes of the coordinate hyperplanes in the space of divisors.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CharacterPower
import Canon.Lemmas.GromovWitten.VirtualClass.FormSpace
import Canon.Lemmas.GromovWitten.VirtualClass.Parameter

/-!
# The hyperplane class of the space of divisors

The effective divisors of degree `r` on the sphere are the polynomials `∑ a_j z^j` up to a factor.
So their homotopy quotient by the multiplicative group consists of the orbits of the pairs of a
polynomial and a family of sequences under a group `(ℂˣ)²`, which also multiplies the polynomials
by numbers.  The coefficient `a_k` changes by a character of this group, and the Euler class of its
line bundle is the equivariant class of the hyperplane `a_k = 0`.  For `k = 0` this is the first
Chern class of `𝒪(1)`.

## Main definitions

* `GromovWitten.coeffFrame`: the line bundle of a coefficient.
* `GromovWitten.formHomeomorph`: the homotopy quotient as a space of orbits of polynomials.
* `GromovWitten.coeffClass`: the class of the hyperplane `a_k = 0`.
* `GromovWitten.hyperplaneClass`: the hyperplane class.

## Main results

* `GromovWitten.coeffClass_eq`: the class of the hyperplane `a_k = 0` is the hyperplane class minus
  `k` times the parameter.
* `GromovWitten.pullback_coeffClass`: this class is zero off the hyperplane.
* `GromovWitten.pullback_hyperplaneClass`: the hyperplane class at the fixed divisors.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction nonzeroFormAction

/-- The pairs `(t, s)` act on the sequences by `t`. -/
@[instance_reducible]
def pairSeqAction : MulAction ((Unit → ℂˣ) × ℂˣ) (Unit → NonzeroSeq) :=
  MulAction.compHom _ (MonoidHom.fst (Unit → ℂˣ) ℂˣ)

attribute [local instance] pairSeqAction

/-- The action of the pairs on the sequences is continuous. -/
theorem continuousSMul_pairSeqAction :
    ContinuousSMul ((Unit → ℂˣ) × ℂˣ) (Unit → NonzeroSeq) :=
  ⟨(continuous_fst.comp continuous_fst).smul continuous_snd⟩

attribute [local instance] continuousSMul_pairSeqAction

/-- The polynomials with a family of sequences. -/
abbrev FormPair (r : ℕ) : Type :=
  NonzeroForm r × (Unit → NonzeroSeq)

/-- The character by which the coefficient `k` changes. -/
def coeffCharacter (k : ℕ) : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) →* ℂˣ where
  toFun g := g.1.2 * (g.1.1 ())⁻¹ ^ k
  map_one' := by simp
  map_mul' g g' := by
    change g.1.2 * g'.1.2 * (g.1.1 () * g'.1.1 ())⁻¹ ^ k = _
    rw [mul_inv, mul_pow, mul_mul_mul_comm]

variable (r : ℕ)

/-- The coefficient in a frame. -/
def frameCoeff (m : ℕ) : C(FormPair r, ℂ) :=
  ⟨fun x => x.1.1 (Fin.ofNat (r + 1) m), (continuous_apply _).comp
    (continuous_subtype_val.comp continuous_fst)⟩

/-- The value of the sequence in a frame. -/
def frameValue (m : ℕ) : C(FormPair r, ℂ) :=
  ⟨fun x => (x.2 ()).1 (m / (r + 1)), (continuous_eval_const _).comp
    (continuous_subtype_val.comp ((continuous_apply ()).comp continuous_snd))⟩

/-- The coefficient of a moved pair. -/
theorem frameCoeff_smul (m : ℕ) (g : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ))) (x : FormPair r) :
    frameCoeff r m (g • x) =
      (g.1.2 * (g.1.1 ())⁻¹ ^ (Fin.ofNat (r + 1) m : ℕ)) • frameCoeff r m x :=
  rfl

/-- The value of a moved pair. -/
theorem frameValue_smul (m : ℕ) (g : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ))) (x : FormPair r) :
    frameValue r m (g • x) = g.1.1 () • frameValue r m x :=
  rfl

variable {r} in
/-- Some coefficient and some value are not zero. -/
theorem exists_frame_ne_zero (x : FormPair r) :
    ∃ m, frameCoeff r m x ≠ 0 ∧ frameValue r m x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.1.2
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 (x.2 ()).2
  refine ⟨i + n * (r + 1), ?_, ?_⟩
  · change x.1.1 (Fin.ofNat (r + 1) (i + n * (r + 1))) ≠ 0
    rwa [show (Fin.ofNat (r + 1) (i + n * (r + 1))) = i from Fin.ext (by
      simp [Nat.mod_eq_of_lt i.2])]
  · change (x.2 ()).1 ((i + n * (r + 1)) / (r + 1)) ≠ 0
    rwa [Nat.add_mul_div_right _ _ r.succ_pos, Nat.div_eq_of_lt i.2, zero_add]

/-- The frame of the coefficient `k`. -/
def coeffFrame (k : ℕ) : CharacterFrame (FormPair r) ⊤ (coeffCharacter k) where
  domain m := {x | frameCoeff r m x ≠ 0 ∧ frameValue r m x ≠ 0}
  isOpen m := (isOpen_ne.preimage (frameCoeff r m).continuous).inter
    (isOpen_ne.preimage (frameValue r m).continuous)
  cover := eq_univ_of_forall fun x => mem_iUnion.2 (exists_frame_ne_zero x)
  smul_mem m g x hx := by
    rw [mem_ofPred_eq, frameCoeff_smul, frameValue_smul]
    exact ⟨smul_ne_zero_iff_ne _ |>.2 hx.1, smul_ne_zero_iff_ne _ |>.2 hx.2⟩
  toFun m x := frameCoeff r m x * frameValue r m x ^ (((Fin.ofNat (r + 1) m : ℕ) : ℤ) - k)
  continuousOn m := (frameCoeff r m).continuous.continuousOn.mul
    ((frameValue r m).continuous.continuousOn.zpow₀ _ fun x hx => Or.inl hx.2)
  ne_zero m x hx := mul_ne_zero hx.1 (zpow_ne_zero _ hx.2)
  smul_eq m g x hx := by
    have h0 := (g.1.1 ()).ne_zero
    rw [frameCoeff_smul, frameValue_smul, coeffCharacter, Units.smul_def, Units.smul_def,
      smul_eq_mul, smul_eq_mul, mul_zpow, zpow_sub₀ h0, zpow_natCast, zpow_natCast]
    change _ = ((g.1.2 * (g.1.1 ())⁻¹ ^ k : ℂˣ) : ℂ) * _
    push_cast
    rw [inv_pow, inv_pow]
    field_simp

/-- The sequence which is one on the frames of a coefficient and zero on the others. -/
def coeffMask (i : Fin (r + 1)) : BoundedContinuousFunction ℕ ℂ :=
  .ofNormedAddCommGroupDiscrete (fun m => if Fin.ofNat (r + 1) m = i then 1 else 0) 1
    fun m => by split_ifs <;> simp

/-- The products of the coefficients `a_i` with the powers `i` of the values, as a sequence. -/
def coeffSum (x : FormPair r) : BoundedContinuousFunction ℕ ℂ :=
  ∑ i, x.1.1 i • (coeffMask r i * (x.2 ()).1.compContinuous
    ⟨fun m => m / (r + 1), continuous_of_discreteTopology⟩ ^ (i : ℕ))

/-- The values of this sequence. -/
theorem coeffSum_apply (x : FormPair r) (m : ℕ) : coeffSum r x m =
    frameCoeff r m x * frameValue r m x ^ (Fin.ofNat (r + 1) m : ℕ) := by
  rw [coeffSum, BoundedContinuousFunction.sum_apply, Finset.sum_eq_single (Fin.ofNat (r + 1) m)]
  · simp [coeffMask, frameCoeff, frameValue]
  · intro i _ hi
    have h : coeffMask r i m = 0 := if_neg hi.symm
    change x.1.1 i * (coeffMask r i m * _) = 0
    rw [h, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A sequence that changes by the character of the coefficient `0`. -/
def coeffSeq : C(FormPair r, NonzeroSeq) where
  toFun x := ⟨coeffSum r x, fun h => by
    obtain ⟨m, h1, h2⟩ := exists_frame_ne_zero x
    have h3 := (coeffSum_apply r x m).symm.trans (DFunLike.congr_fun h m)
    exact mul_ne_zero h1 (pow_ne_zero _ h2) h3⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_const.mul (((BoundedContinuousFunction.continuous_compContinuous _).comp
        (continuous_subtype_val.comp ((continuous_apply ()).comp continuous_snd))).pow _))

/-- The sequence changes by the character of the coefficient `0`. -/
theorem coeffSeq_smul (g : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ))) (x : FormPair r) :
    coeffSeq r (g • x) = coeffCharacter 0 g • coeffSeq r x := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun m => ?_)
  refine (coeffSum_apply r _ m).trans (Eq.trans ?_
    (congrArg (coeffCharacter 0 g • ·) (coeffSum_apply r x m)).symm)
  have h : coeffCharacter 0 g = g.1.2 := (congrArg (g.1.2 * ·) (pow_zero _)).trans (mul_one _)
  rw [frameCoeff_smul, frameValue_smul, smul_pow, smul_mul_smul_comm, mul_assoc, ← mul_pow,
    inv_mul_cancel, one_pow, mul_one, h]

/-- The sequence of a pair. -/
def pairSeq : C(FormPair r, NonzeroSeq) :=
  ⟨fun x => x.2 (), (continuous_apply ()).comp continuous_snd⟩

/-- For every coefficient there is a sequence that changes by its character. -/
theorem exists_coeffSeq (k : ℕ) : ∃ σ : C(FormPair r, NonzeroSeq),
    ∀ (g : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ))) x, σ (g • x) = coeffCharacter k g • σ x := by
  induction k with
  | zero => exact ⟨coeffSeq r, coeffSeq_smul r⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨seqMul.comp (σ.prodMk (seqInv.comp (pairSeq r))), fun g x => ?_⟩
    have h : coeffCharacter (k + 1) g = coeffCharacter k g * (g.1.1 ())⁻¹ := by
      change g.1.2 * (g.1.1 ())⁻¹ ^ (k + 1) = g.1.2 * (g.1.1 ())⁻¹ ^ k * (g.1.1 ())⁻¹
      rw [pow_succ, mul_assoc]
    rw [h, ← zpow_neg_one]
    exact (congrArg seqMul (Prod.ext (hσ g x) (seqInv_smul (g.1.1 ()) (x.2 ())))).trans
      (seqMul_smul _ _ _ _)

/-- The character by which the sequences change. -/
def pairCharacter : (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) →* ℂˣ :=
  (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
    ((MonoidHom.fst (Unit → ℂˣ) ℂˣ).comp (Subgroup.subtype ⊤))

/-- The frame of the sequences. -/
def pairFrame : CharacterFrame (FormPair r) ⊤ pairCharacter where
  domain m := {x | (pairSeq r x).1 m ≠ 0}
  isOpen m := isOpen_ne.preimage ((continuous_eval_const m).comp
    (continuous_subtype_val.comp (pairSeq r).continuous))
  cover := eq_univ_of_forall fun x => by
    obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 (x.2 ()).2
    exact mem_iUnion.2 ⟨n, hn⟩
  smul_mem m g x hx := mul_ne_zero (g.1.1 ()).ne_zero hx
  toFun m x := (pairSeq r x).1 m
  continuousOn m := ((continuous_eval_const m).comp
    (continuous_subtype_val.comp (pairSeq r).continuous)).continuousOn
  ne_zero m x hx := hx
  smul_eq m g x _ := smul_nonzeroSeq_apply (g.1.1 ()) (x.2 ()) m

/-- **The Euler classes of the coefficients.** -/
theorem euler_coeffFrame (k : ℕ) : (coeffFrame r k).euler ℂ =
    (coeffFrame r 0).euler ℂ - (k : ℂ) • (pairFrame r).euler ℂ := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_smul, sub_zero]
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := exists_coeffSeq r (k + 1)
    have h := euler_mul (coeffFrame r (k + 1)) (pairFrame r) (coeffFrame r k) (fun g => by
      change g.1.2 * (g.1.1 ())⁻¹ ^ k = g.1.2 * (g.1.1 ())⁻¹ ^ (k + 1) * g.1.1 ()
      rw [pow_succ, mul_assoc, inv_mul_cancel_right]) hσ (σ₂ := pairSeq r) fun _ _ => rfl
    rw [Nat.cast_succ, add_smul, one_smul, ← sub_sub, ← ih, h, add_sub_cancel_right]

/-- The map from the orbits of the pairs to the homotopy quotient of the divisors. -/
def formQuotientMap : C(OrbitSpace (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) (FormPair r),
    HomotopyQuotient Unit (FormSpace r)) :=
  CharacterFrame.orbitSpaceLift
    { toFun := fun g => (⟨g.1.1, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Unit → ℂˣ)))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    (FormSpace.mk.prodMap (ContinuousMap.id _)) fun g x =>
      Prod.ext (FormSpace.smul_mk g.1 x.1).symm rfl

/-- It is a homeomorphism. -/
theorem isHomeomorph_formQuotientMap : IsHomeomorph (formQuotientMap r) := by
  refine ⟨(formQuotientMap r).continuous, fun O hO => ?_, fun u v h => ?_, fun u => ?_⟩
  · have h : formQuotientMap r '' O = toHomotopyQuotient ''
        (Prod.map (FormSpace.mk (r := r)) (id : (Unit → NonzeroSeq) → _) ''
          (toOrbitSpace (Q := FormPair r) ⊤ ⁻¹' O)) := by
      rw [image_image]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        exact ⟨x, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [h]
    exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
      ((FormSpace.isOpenQuotientMap_mk.isOpenMap.prodMap IsOpenMap.id) _
        (hO.preimage (ContinuousMap.continuous _)))
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective v
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 h
    have h1 := (FormSpace.smul_mk (t.1, 1) y.1).symm.trans (congrArg Prod.fst ht)
    have h2 : t.1 • y.2 = x.2 := congrArg Prod.snd ht
    obtain ⟨s, hs⟩ := FormSpace.mk_eq_mk_iff.1 h1.symm
    refine toOrbitSpace_eq_iff.2 ⟨⟨(t.1, s), Subgroup.mem_top _⟩, Prod.ext ?_ h2⟩
    refine Eq.trans ?_ hs
    rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
    rfl
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨a, ha⟩ := FormSpace.isOpenQuotientMap_mk.surjective x.1
    exact ⟨toOrbitSpace ⊤ (a, x.2), congrArg (fun b => toHomotopyQuotient (b, x.2)) ha⟩

/-- The homotopy quotient of the divisors as a space of orbits of polynomials. -/
def formHomeomorph : OrbitSpace (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) (FormPair r) ≃ₜ
    HomotopyQuotient Unit (FormSpace r) :=
  (isHomeomorph_formQuotientMap r).homeomorph _

/-- The class of the hyperplane `a_k = 0`. -/
def coeffClass (k : ℕ) : ComplexCohomology (HomotopyQuotient Unit (FormSpace r)) :=
  ComplexCohomology.of 2 (singularCohomologyB.map ℂ ℂ 2 (formHomeomorph r).symm
    ((coeffFrame r k).euler ℂ))

/-- **The hyperplane class**: the equivariant first Chern class of `𝒪(1)`, with the invariant
section `a_0`. -/
def hyperplaneClass : ComplexCohomology (HomotopyQuotient Unit (FormSpace r)) :=
  coeffClass r 0

/-- **The class of the hyperplane** `a_k = 0`. -/
theorem coeffClass_eq (k : ℕ) :
    coeffClass r k = hyperplaneClass r - (k : ℂ) • borelParameter (FormSpace r) := by
  have h : singularCohomologyB.map ℂ ℂ 2 (formHomeomorph r).symm ((pairFrame r).euler ℂ) =
      coordinateClass Unit (FormSpace r) ℂ () := by
    have h1 : singularCohomologyB.map ℂ ℂ 2 (formQuotientMap r)
        (coordinateClass Unit (FormSpace r) ℂ ()) = (pairFrame r).euler ℂ :=
      CharacterFrame.map_euler _ _ ℂ _ (fun _ => rfl) _ _
    have h2 : (formQuotientMap r).comp (formHomeomorph r).symm = ContinuousMap.id _ :=
      ContinuousMap.ext (formHomeomorph r).apply_symm_apply
    rw [← h1, singularCohomologyB.map_map, h2, singularCohomologyB.map_id, LinearMap.id_apply]
  rw [hyperplaneClass, coeffClass, coeffClass, borelParameter, euler_coeffFrame, map_sub, map_smul,
    h, map_sub, map_smul]

/-- The frame of the trivial character. -/
def trivialCharacterFrame (Q : Type) [TopologicalSpace Q] {G : Type} [Group G] [MulAction G Q]
    (K : Subgroup G) : CharacterFrame Q K 1 where
  domain _ := univ
  isOpen _ := isOpen_univ
  cover := eq_univ_of_forall fun _ => mem_iUnion.2 ⟨0, mem_univ _⟩
  smul_mem _ _ _ _ := mem_univ _
  toFun _ _ := 1
  continuousOn _ := continuousOn_const
  ne_zero _ _ _ := one_ne_zero
  smul_eq _ _ _ _ := (one_mul _).symm

variable {r}

/-- The coefficients of a polynomial divided by the coefficient `j`. -/
def normalForm (j : Fin (r + 1)) (x : FormSpace r) : Fin (r + 1) → ℂ :=
  (Projectivization.rep x j)⁻¹ • Projectivization.rep x

/-- The normal form of the zeros of a polynomial. -/
theorem normalForm_mk (j : Fin (r + 1)) (a : NonzeroForm r) :
    normalForm j (FormSpace.mk a) = (a.1 j)⁻¹ • a.1 := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℂ a.1 a.2
  rw [normalForm, show Projectivization.rep (FormSpace.mk a) = s • a.1 from hs.symm]
  refine funext fun i => ?_
  change ((s : ℂ) * a.1 j)⁻¹ * ((s : ℂ) * a.1 i) = (a.1 j)⁻¹ * a.1 i
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ s.ne_zero, one_mul]

/-- The normal form is continuous off the hyperplane. -/
theorem continuousAt_normalForm {j : Fin (r + 1)} {a : NonzeroForm r} (ha : a.1 j ≠ 0) :
    ContinuousAt (normalForm j) (FormSpace.mk a) := by
  refine FormSpace.isOpenQuotientMap_mk.continuousAt_comp_iff.1 ?_
  rw [show normalForm j ∘ FormSpace.mk = fun a : NonzeroForm r => (a.1 j)⁻¹ • a.1 from
    funext (normalForm_mk j)]
  exact (((continuous_apply j).comp continuous_subtype_val).continuousAt.inv₀ ha).smul
    continuous_subtype_val.continuousAt

variable {X : Type} [TopologicalSpace X] [MulAction (Unit → ℂˣ) X]
  [ContinuousSMul (Unit → ℂˣ) X] {g : C(X, FormSpace r)}
  (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) {j : Fin (r + 1)}

/-- **The hyperplane** `a_j = 0` has the class zero off itself. -/
theorem pullback_coeffClass (h : ∀ x, ∃ a : NonzeroForm r, a.1 j ≠ 0 ∧ FormSpace.mk a = g x) :
    ComplexCohomology.pullback (homotopyQuotientMap id g hg) (coeffClass r j) = 0 := by
  let φ : (⊤ : Subgroup (Unit → ℂˣ)) →* (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) :=
    { toFun := fun t => ⟨(t.1, t.1 () ^ (j : ℕ)), Subgroup.mem_top _⟩
      map_one' := Subtype.ext (Prod.ext rfl (one_pow _))
      map_mul' := fun t t' => Subtype.ext (Prod.ext rfl (mul_pow _ _ _)) }
  have hφ : ∀ t, coeffCharacter j (φ t) = 1 := fun t => by
    change t.1 () ^ (j : ℕ) * (t.1 ())⁻¹ ^ (j : ℕ) = 1
    rw [← mul_pow, mul_inv_cancel, one_pow]
  have hn : ∀ x, normalForm j (g x) ≠ 0 := fun x => by
    obtain ⟨a, ha, hx⟩ := h x
    rw [← hx, normalForm_mk]
    exact smul_ne_zero (inv_ne_zero ha) a.2
  have hc : Continuous fun x => normalForm j (g x) := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨a, ha, hx⟩ := h x
    exact ContinuousAt.comp (f := g) (hx ▸ continuousAt_normalForm ha) g.continuous.continuousAt
  let G : C(X × (Unit → NonzeroSeq), FormPair r) :=
    ⟨fun x => (⟨normalForm j (g x.1), hn x.1⟩, x.2),
      ((hc.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
  have hG : ∀ (t : (⊤ : Subgroup (Unit → ℂˣ))) x, G (t • x) = φ t • G x := fun t x => by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
    obtain ⟨a, ha, hx⟩ := h x.1
    change normalForm j (g (t.1 • x.1)) i =
      (t.1 () ^ (j : ℕ) * (t.1 ())⁻¹ ^ (i : ℕ)) • normalForm j (g x.1) i
    rw [hg, ← hx, FormSpace.smul_mk (t.1, 1), normalForm_mk, normalForm_mk]
    change (((1 * (t.1 ())⁻¹ ^ (j : ℕ) : ℂˣ) : ℂ) * a.1 j)⁻¹ *
      (((1 * (t.1 ())⁻¹ ^ (i : ℕ) : ℂˣ) : ℂ) * a.1 i) =
        ((t.1 () ^ (j : ℕ) * (t.1 ())⁻¹ ^ (i : ℕ) : ℂˣ) : ℂ) * ((a.1 j)⁻¹ * a.1 i)
    push_cast
    rw [one_mul, one_mul, inv_pow, mul_inv, inv_inv, mul_mul_mul_comm]
  have h1 : ((formHomeomorph r).symm : C(_, _)).comp (homotopyQuotientMap id g hg) =
      CharacterFrame.orbitSpaceLift φ G hG := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    refine (formHomeomorph r).symm_apply_eq.2 ?_
    refine congrArg (fun y => toHomotopyQuotient (ι := Unit) (y, x.2)) ?_
    obtain ⟨a, ha, hx⟩ := h x.1
    refine hx.symm.trans (FormSpace.mk_eq_mk_iff.2 ⟨Units.mk0 (a.1 j) ha,
      Subtype.ext (funext fun i => ?_)⟩)
    change ((Units.mk0 (a.1 j) ha * 1⁻¹ ^ (i : ℕ) : ℂˣ) : ℂ) * normalForm j (g x.1) i = a.1 i
    rw [inv_one, one_pow, mul_one, ← hx, normalForm_mk]
    exact mul_inv_cancel_left₀ ha (a.1 i)
  have h2 : singularCohomologyB.map ℂ ℂ 2 (homotopyQuotientMap id g hg)
      (singularCohomologyB.map ℂ ℂ 2 (formHomeomorph r).symm ((coeffFrame r j).euler ℂ)) = 0 := by
    rw [singularCohomologyB.map_map, h1,
      CharacterFrame.map_euler _ (trivialCharacterFrame _ _) ℂ φ hφ]
    exact euler_eq_zero _ fun _ => rfl
  rw [coeffClass, ComplexCohomology.of, DirectSum.lof_eq_of]
  exact (singularCohomologyRingMap_of _ _ _ _).trans ((congrArg _ h2).trans (map_zero _))

/-- **The hyperplane class at a fixed point** `j [0] + (r - j) [∞]` is `j` times the parameter. -/
theorem pullback_hyperplaneClass (h : ∀ x, g x = FormSpace.point j) :
    ComplexCohomology.pullback (homotopyQuotientMap id g hg) (hyperplaneClass r) =
      (j : ℂ) • borelParameter X := by
  have h1 := pullback_coeffClass (j := j) hg fun x =>
    ⟨⟨Pi.single j 1, by simp⟩, by simp, (h x).symm⟩
  rw [coeffClass_eq, map_sub, map_smul, pullback_borelParameter] at h1
  exact sub_eq_zero.1 h1

end GromovWitten
