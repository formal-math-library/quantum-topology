/-
The signature on the classes fixed by a subgroup.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.Cut
import Mathlib.Data.Rat.Star
import Mathlib.RepresentationTheory.Invariants

/-!
# The signature on the fixed part of a subgroup

If all even invertible weights see the same signature, as for a free action on a closed
4-manifold, the order of a subgroup times the signature on its fixed part is the whole signature.
The proof uses the weight `1 - 2 e`, `e` the average over the subgroup: it is its own inverse, it
is `-1` on the fixed part and `1` on the orthogonal complement.

## Main results

* `LinearMap.BilinForm.signatureOn_weighted_reflection`.
* `LinearMap.BilinForm.card_mul_signatureOn_fixed`.
-/

open Module MonoidAlgebra FurtherProofs.RationalSurgery.MonoidAlgebra

noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G] (K : Subgroup G) [Fintype K]

namespace FurtherProofs.RationalSurgery.MonoidAlgebra

/-- The average over a subgroup. -/
def subgroupAverage : ℚ[G] :=
  (Nat.card K : ℚ)⁻¹ • ∑ h : K, MonoidAlgebra.single (h : G) 1

omit [Fintype G] in
/-- The average is fixed by the elements of the subgroup. -/
theorem single_mul_subgroupAverage (h : K) :
    MonoidAlgebra.single (h : G) 1 * subgroupAverage K = subgroupAverage K := by
  rw [subgroupAverage, mul_smul_comm, Finset.mul_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun l => ?_)
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

/-- The average is idempotent. -/
theorem subgroupAverage_mul_self : subgroupAverage K * subgroupAverage K = subgroupAverage K := by
  conv_lhs => rw [subgroupAverage, smul_mul_assoc, Finset.sum_mul]
  rw [← subgroupAverage, Finset.sum_congr rfl fun h _ => single_mul_subgroupAverage K h,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

omit [Fintype G] in
/-- The average is even. -/
theorem mapDomain_inv_subgroupAverage :
    (subgroupAverage K).mapDomain (·⁻¹) = subgroupAverage K := by
  classical
  ext g
  show Finsupp.mapDomain (·⁻¹) (subgroupAverage K).coeff g = _
  conv_lhs => rw [← inv_inv g, Finsupp.mapDomain_apply inv_injective]
  simp only [subgroupAverage, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum,
    Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_single]
  refine congrArg _ (Fintype.sum_equiv (Equiv.inv K) _ _ fun l => ?_)
  simp only [Finsupp.single_apply, Equiv.inv_apply, Subgroup.coe_inv]
  exact if_congr ⟨fun h => by rw [h, inv_inv], fun h => by rw [← h, inv_inv]⟩ rfl rfl

/-- The reflection in the fixed part of a subgroup. -/
def subgroupReflection : ℚ[G] := 1 - (2 : ℚ) • subgroupAverage K

/-- The reflection is an involution. -/
theorem isUnit_subgroupReflection : IsUnit (subgroupReflection K) :=
  IsUnit.of_mul_eq_one (subgroupReflection K) (by
    simp only [subgroupReflection, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, subgroupAverage_mul_self]
    module)

omit [Fintype G] in
/-- The reflection is even. -/
theorem mapDomain_inv_subgroupReflection :
    (subgroupReflection K).mapDomain (·⁻¹) = subgroupReflection K := by
  have h : ∀ x y : ℚ[G], (x - y).mapDomain (·⁻¹) = x.mapDomain (·⁻¹) - y.mapDomain (·⁻¹) :=
    fun x y => eq_sub_of_add_eq (by rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel])
  rw [subgroupReflection, h, MonoidAlgebra.mapDomain_smul, mapDomain_inv_subgroupAverage]
  simp [MonoidAlgebra.one_def]

/-- The circulant form of the weight `1` is the standard one. -/
theorem circulantForm_one_apply (x y : G → ℚ) :
    circulantForm (1 : ℚ[G]) x y = ∑ g, x g * y g := by
  classical
  rw [circulantForm_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  · intro h _ hne
    have : g⁻¹ * h ≠ 1 := fun e => hne (inv_mul_eq_one.1 e).symm
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, this]
  · exact fun h => absurd (Finset.mem_univ g) h

/-- The standard form is symmetric. -/
theorem circulantForm_one_isSymm : (circulantForm (1 : ℚ[G])).IsSymm :=
  ⟨fun x y => by simp only [circulantForm_one_apply, mul_comm]⟩

end FurtherProofs.RationalSurgery.MonoidAlgebra

namespace FurtherProofs.RationalSurgery.LinearMap.BilinForm

open _root_.LinearMap.BilinForm

variable {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
  {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H}

/-- The classes fixed by the subgroup. -/
def fixedPart (ρ : Representation ℚ G H) : Submodule ℚ H :=
  Representation.invariants (ρ.comp K.subtype : Representation ℚ K H)

/-- The classes with average zero over the subgroup. -/
def movingPart (ρ : Representation ℚ G H) : Submodule ℚ H :=
  LinearMap.ker (ρ.asAlgebraHom (subgroupAverage K))

omit [FiniteDimensional ℚ H] in
/-- A fixed class is its own average. -/
theorem asAlgebraHom_average_of_mem {x : H} (hx : x ∈ fixedPart K ρ) :
    ρ.asAlgebraHom (subgroupAverage K) x = x := by
  simp only [subgroupAverage, map_smul, map_sum, ρ.asAlgebraHom_single_one, LinearMap.smul_apply,
    LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun (l : K) _ => show ρ (l : G) x = x from hx l, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Nat.card_eq_fintype_card,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

omit [Fintype G] [FiniteDimensional ℚ H] in
/-- An average is fixed. -/
theorem asAlgebraHom_average_mem (x : H) :
    ρ.asAlgebraHom (subgroupAverage K) x ∈ fixedPart K ρ := fun l => by
  show ρ (l : G) _ = _
  rw [← ρ.asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul, single_mul_subgroupAverage]

omit [FiniteDimensional ℚ H] in
/-- The two parts span everything. -/
theorem fixedPart_sup_movingPart : fixedPart K ρ ⊔ movingPart K ρ = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2
    ⟨_, asAlgebraHom_average_mem K x, x - ρ.asAlgebraHom (subgroupAverage K) x, ?_,
      add_sub_cancel _ x⟩
  show ρ.asAlgebraHom (subgroupAverage K) _ = 0
  rw [map_sub, asAlgebraHom_average_of_mem K (asAlgebraHom_average_mem K x), sub_self]

omit [FiniteDimensional ℚ H] in
/-- The two parts are orthogonal. -/
theorem apply_eq_zero_of_fixed_of_moving (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {x y : H}
    (hx : x ∈ fixedPart K ρ) (hy : y ∈ movingPart K ρ) : B x y = 0 := by
  rw [← asAlgebraHom_average_of_mem K hx, ← mapDomain_inv_subgroupAverage K,
    ← apply_asAlgebraHom hρ, show ρ.asAlgebraHom (subgroupAverage K) y = 0 from hy, map_zero]

/-- The signature splits over the two parts. -/
theorem signatureOn_fixed_add_moving (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    B.signatureOn (fixedPart K ρ) + B.signatureOn (movingPart K ρ) = B.signatureOn ⊤ := by
  rw [← fixedPart_sup_movingPart K (ρ := ρ)]
  exact (signatureOn_sup hB fun x hx y hy =>
    apply_eq_zero_of_fixed_of_moving K hρ hx hy).symm

/-- The reflection changes the sign on the fixed part. -/
theorem signatureOn_weighted_reflection (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    (B.weighted ρ (subgroupReflection K)).signatureOn ⊤ =
      B.signatureOn ⊤ - 2 * B.signatureOn (fixedPart K ρ) := by
  have hw := weighted_isSymm hB hρ (mapDomain_inv_subgroupReflection K)
  have hval : ∀ x y, B.weighted ρ (subgroupReflection K) x y =
      B x y - 2 * B x (ρ.asAlgebraHom (subgroupAverage K) y) := fun x y => by
    simp [weighted_apply, subgroupReflection]
  have h0 : ∀ y ∈ movingPart K ρ, ρ.asAlgebraHom (subgroupAverage K) y = 0 := fun y hy => hy
  have hfix : (B.weighted ρ (subgroupReflection K)).signatureOn (fixedPart K ρ) =
      (-B).signatureOn (fixedPart K ρ) :=
    signatureOn_eq_of_pullback _ _ (p := (fixedPart K ρ).subtype) (p' := (fixedPart K ρ).subtype)
      (Submodule.range_subtype _) (Submodule.range_subtype _) fun x => by
        rw [hval, Submodule.subtype_apply, asAlgebraHom_average_of_mem K x.2]
        simp
        ring
  have hmov : (B.weighted ρ (subgroupReflection K)).signatureOn (movingPart K ρ) =
      B.signatureOn (movingPart K ρ) :=
    signatureOn_eq_of_pullback _ _ (p := (movingPart K ρ).subtype) (p' := (movingPart K ρ).subtype)
      (Submodule.range_subtype _) (Submodule.range_subtype _) fun x => by
        rw [hval, Submodule.subtype_apply, h0 _ x.2]
        simp
  rw [← fixedPart_sup_movingPart K (ρ := ρ), signatureOn_sup hw fun x hx y hy => by
      rw [hval, h0 y hy, apply_eq_zero_of_fixed_of_moving K hρ hx hy]
      simp,
    hfix, hmov, signatureOn_neg, fixedPart_sup_movingPart,
    ← signatureOn_fixed_add_moving K hB hρ]
  ring

/-- The regular representation on functions. -/
def regularFunctions : Representation ℚ G (G → ℚ) where
  toFun g := LinearMap.funLeft ℚ ℚ fun l => g⁻¹ * l
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc, mul_comm h⁻¹]

/-- For the standard form the weighted forms of the regular representation are the circulant
forms of the even weights. -/
theorem weighted_regularFunctions {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) :
    (circulantForm (1 : ℚ[G])).weighted regularFunctions w = circulantForm w := by
  classical
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [weighted_apply, circulantForm_one_apply, circulantForm_apply]
  conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
  simp only [map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight l)) _ _ fun g => ?_
  have hwg : w.coeff g⁻¹ = w.coeff g := by
    conv_lhs => rw [← hw]
    show Finsupp.mapDomain (·⁻¹) w.coeff g⁻¹ = _
    rw [Finsupp.mapDomain_apply inv_injective]
  show x l * (w.coeff g * y (g⁻¹ * l)) = w.coeff (l⁻¹ * (g⁻¹ * l)) * (x l * y (g⁻¹ * l))
  rw [show l⁻¹ * (g⁻¹ * l) = g⁻¹ by rw [mul_comm g⁻¹, inv_mul_cancel_left], hwg]
  ring

/-- The functions fixed by a subgroup are those on its cosets: their number times the order of
the subgroup is the order of the group. -/
theorem card_mul_signatureOn_fixed_regular :
    (Nat.card K : ℤ) * (circulantForm (1 : ℚ[G])).signatureOn
      (fixedPart K (regularFunctions (G := G))) = Fintype.card G := by
  classical
  let q : G → G ⧸ K := QuotientGroup.mk
  let Φ : (G ⧸ K → ℚ) →ₗ[ℚ] G → ℚ := LinearMap.funLeft ℚ ℚ q
  have hrange : LinearMap.range Φ = fixedPart K (regularFunctions (G := G)) := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨f, rfl⟩ l
      funext a
      show f (q ((l : G)⁻¹ * a)) = f (q a)
      refine congrArg f (QuotientGroup.eq.2 ?_)
      rw [mul_inv_rev, inv_inv, mul_right_comm, inv_mul_cancel, one_mul]
      exact l.2
    · refine ⟨fun c => x c.out, funext fun a => ?_⟩
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul K a
      show x (q a).out = x a
      rw [show (q a).out = a * l from hl]
      have := congrFun (hx l⁻¹) a
      change x (((l⁻¹ : K) : G)⁻¹ * a) = x a at this
      rwa [Subgroup.coe_inv, inv_inv, mul_comm] at this
  have hval : ∀ a b : G ⧸ K, a ≠ b →
      circulantForm (1 : ℚ[G]) (Φ (Pi.single a 1)) (Φ (Pi.single b 1)) = 0 := by
    intro a b hab
    rw [circulantForm_one_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    show (Pi.single a (1 : ℚ) : G ⧸ K → ℚ) (q g) * (Pi.single b 1 : G ⧸ K → ℚ) (q g) = 0
    rcases eq_or_ne (q g) a with e | e
    · simp [e, hab]
    · simp [Pi.single_eq_of_ne e]
  have hpos : ∀ a : G ⧸ K,
      0 < circulantForm (1 : ℚ[G]) (Φ (Pi.single a 1)) (Φ (Pi.single a 1)) := by
    intro a
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective a
    rw [circulantForm_one_apply]
    exact Finset.sum_pos' (fun g _ => mul_self_nonneg _) ⟨g₀, Finset.mem_univ _, by simp [Φ, q]⟩
  rw [signatureOn_eq_sum_sign _ circulantForm_one_isSymm
    (fun a : G ⧸ K => (⟨Φ (Pi.single a 1), hrange ▸ ⟨_, rfl⟩⟩ :
      fixedPart K (regularFunctions (G := G)))) (fun a b hab => hval a b hab) fun x => ?_,
    Finset.sum_congr rfl fun a _ => by rw [sign_pos (hpos a)]]
  · rw [← Nat.card_eq_fintype_card (α := G), Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      Nat.card_eq_fintype_card (α := G ⧸ K)]
    simp [Finset.card_univ, mul_comm]
  · obtain ⟨f, hf⟩ := hrange.ge x.2
    refine ⟨f, Subtype.ext ?_⟩
    rw [Submodule.coe_sum, ← hf]
    simp only [Submodule.coe_smul, ← map_smul, ← map_sum]
    exact congrArg Φ (pi_eq_sum_univ' f).symm

/-- **The signature of a fixed part.**  If all even invertible weights see the same signature,
the order of a subgroup times the signature on its fixed part is the whole signature. -/
theorem card_mul_signatureOn_fixed (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hall : ∀ w : ℚ[G], IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) * (B.weighted ρ w).signatureOn ⊤ =
        (circulantForm w).signatureOn ⊤ * B.signatureOn ⊤) :
    (Nat.card K : ℤ) * B.signatureOn (fixedPart K ρ) = B.signatureOn ⊤ := by
  classical
  have hw := mapDomain_inv_subgroupReflection K
  have hinv : ∀ g x y, circulantForm (1 : ℚ[G]) (regularFunctions g x) (regularFunctions g y) =
      circulantForm (1 : ℚ[G]) x y := fun g x y => by
    rw [circulantForm_one_apply, circulantForm_one_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun a => rfl
  have h1 := hall _ (isUnit_subgroupReflection K) hw
  rw [signatureOn_weighted_reflection K hB hρ, ← weighted_regularFunctions hw,
    signatureOn_weighted_reflection K circulantForm_one_isSymm hinv,
      signatureOn_circulantForm_one] at h1
  have h2 := card_mul_signatureOn_fixed_regular K
  have hG : (2 : ℤ) * Fintype.card G ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_pos.ne')
  refine mul_left_cancel₀ hG ?_
  linear_combination -(Nat.card K : ℤ) * h1 + 2 * B.signatureOn ⊤ * h2

end FurtherProofs.RationalSurgery.LinearMap.BilinForm
