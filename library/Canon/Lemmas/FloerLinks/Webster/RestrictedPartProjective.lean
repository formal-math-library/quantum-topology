import Canon.Lemmas.FloerLinks.Webster.RestrictionBimodule
import Mathlib.Algebra.Ring.Opposite

/-!
# Projectivity of restricted parts

The part `φ(1) N` of a module is projective over the source of `φ` if it is so for each summand
of an orthogonal sum of maps, and projectivity is carried along a change of both rings, for
example along an antiautomorphism that turns right modules into left modules.

## Main results

* `FloerLinks.Webster.projective_restrictedPart_sum`: orthogonal sums.
* `FloerLinks.Webster.projective_restrictedPart_of_semilinear`: change of rings.
* `FloerLinks.Webster.projective_restrictedPart_self`: the ring itself gives the bimodule.
* `FloerLinks.Webster.projective_restrictedPart_op`: the same on the other side, through an
  antiautomorphism.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

variable {A B : Type u} [Ring A] [Ring B] {φ : B →ₙ+* A} {N : Type u} [AddCommGroup N] [Module A N]

section Scalars

variable {k : Type v} [CommRing k] [Module k N] [SMulCommClass k A N]

/-- The restricted part is a subspace if the scalars commute with `A`. -/
instance : Module k (restrictedPart φ N) where
  smul c n := ⟨c • n.1, show φ 1 • c • n.1 = c • n.1 by
    rw [← smul_comm, show φ 1 • n.1 = n.1 from n.2]⟩
  one_smul n := Subtype.ext (one_smul k n.1)
  mul_smul c d n := Subtype.ext (mul_smul c d n.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c m n := Subtype.ext (smul_add c m.1 n.1)
  add_smul c d n := Subtype.ext (add_smul c d n.1)
  zero_smul n := Subtype.ext (zero_smul k n.1)

/-- Scalars act on the restricted part through the module. -/
@[simp]
theorem val_scalar_smul_restrictedPart (c : k) (n : restrictedPart φ N) : (c • n).1 = c • n.1 :=
  rfl

instance : SMulCommClass k B (restrictedPart φ N) :=
  ⟨fun c b n => Subtype.ext (smul_comm c (φ b) n.1)⟩

end Scalars

/-- The part `φ(1) A` of the ring is the bimodule of `φ`. -/
theorem projective_restrictedPart_self [Module.Projective B (restrictionBimodule φ)] :
    Module.Projective B (restrictedPart φ A) :=
  Module.Projective.of_equiv'
    ({ toFun := fun y => ⟨y.1, y.2⟩
       invFun := fun y => ⟨y.1, y.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : restrictionBimodule φ ≃ₗ[B] restrictedPart φ A)

/-- The restricted part of an orthogonal sum of maps is projective if each summand's is. -/
theorem projective_restrictedPart_sum {ι : Type v} [Fintype ι] (χ : ι → B →ₙ+* A)
    [∀ i, Module.Projective B (restrictedPart (χ i) N)]
    (h : ∀ b, φ b = ∑ i, χ i b) (hχ : ∀ i i', i ≠ i' → χ i 1 * χ i' 1 = 0) :
    Module.Projective B (restrictedPart φ N) := by
  classical
  have hmul : ∀ i b, χ i 1 * φ b = χ i b ∧ φ b * χ i 1 = χ i b := fun i b => by
    rw [h, Finset.mul_sum, Finset.sum_mul]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i, ← map_mul, one_mul]
      · intro i' _ hi
        rw [← one_mul b, map_mul, ← mul_assoc, hχ i i' hi.symm, zero_mul]
      · simp
    · rw [Finset.sum_eq_single i, ← map_mul, mul_one]
      · intro i' _ hi
        rw [← mul_one b, map_mul, mul_assoc, hχ i' i hi, mul_zero]
      · simp
  let S : restrictedPart φ N →ₗ[B] Π₀ i, restrictedPart (χ i) N :=
    { toFun := fun y => DFinsupp.equivFunOnFintype.symm fun i =>
        (⟨χ i 1 • y.1, map_smul_mem_restrictedPart 1 y.1⟩ : restrictedPart (χ i) N)
      map_add' := fun y y' => DFinsupp.ext fun i => Subtype.ext (smul_add _ _ _)
      map_smul' := fun b y => DFinsupp.ext fun i => Subtype.ext (by
        show χ i 1 • φ b • y.1 = χ i b • χ i 1 • y.1
        rw [← mul_smul, (hmul i b).1, ← mul_smul, ← map_mul, mul_one]) }
  let R : (Π₀ i, restrictedPart (χ i) N) →ₗ[B] restrictedPart φ N :=
    DFinsupp.lsum ℕ fun i =>
      { toFun := fun y => ⟨y.1, by
          show φ 1 • y.1 = y.1
          conv_lhs => rw [← show χ i 1 • y.1 = y.1 from y.2]
          rw [← mul_smul, (hmul i 1).2]
          exact y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun b y => Subtype.ext (by
          show χ i b • y.1 = φ b • y.1
          conv_rhs => rw [← show χ i 1 • y.1 = y.1 from y.2]
          rw [← mul_smul, (hmul i b).2]) }
  refine Module.Projective.of_split S R (LinearMap.ext fun y => Subtype.ext ?_)
  rw [LinearMap.comp_apply, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
    AddSubmonoidClass.coe_finsetSum]
  refine ((Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans ?_)
  · rw [DFinsupp.notMem_support_iff.1 hi]; rfl
  · refine Eq.trans ?_ (show φ 1 • y.1 = y.1 from y.2)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((congrArg (· • y.1) (h 1)).trans Finset.sum_smul).symm
    rfl

/-- Projectivity of the restricted part is carried along a change of both rings. -/
theorem projective_restrictedPart_of_semilinear {A' B' : Type u} [Ring A'] [Ring B']
    {φ' : B' →ₙ+* A'} {N' : Type u} [AddCommGroup N'] [Module A' N'] (σ : A ≃+* A')
    (τ : B ≃+* B') (h : ∀ b, σ (φ b) = φ' (τ b)) (e : N ≃+ N')
    (he : ∀ a n, e (a • n) = σ a • e n) [Module.Projective B (restrictedPart φ N)] :
    Module.Projective B' (restrictedPart φ' N') := by
  have := RingHomInvPair.of_ringEquiv τ
  have := RingHomInvPair.of_ringEquiv τ.symm
  have h1 : σ (φ 1) = φ' 1 := by rw [h, map_one]
  have hmem : ∀ n, n ∈ restrictedPart φ N ↔ e n ∈ restrictedPart φ' N' := fun n => by
    show φ 1 • n = n ↔ φ' 1 • e n = e n
    rw [← h1, ← he, e.injective.eq_iff]
  let E : restrictedPart φ N ≃ₛₗ[(τ : B →+* B')] restrictedPart φ' N' :=
    { toFun := fun n => ⟨e n.1, (hmem _).1 n.2⟩
      invFun := fun n => ⟨e.symm n.1, (hmem _).2 (by rw [e.apply_symm_apply]; exact n.2)⟩
      left_inv := fun n => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun n => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun b n => Subtype.ext (by
        show e (φ b • n.1) = φ' (τ b) • e n.1
        rw [he, h]) }
  exact Module.Projective.of_equiv E

/-- An antiautomorphism that commutes with `φ` turns the bimodule of `φ` into the part of the
opposite ring at the opposite of `φ`. -/
theorem projective_restrictedPart_op (σ : A ≃+* Aᵐᵒᵖ) (τ : B ≃+* Bᵐᵒᵖ)
    (h : ∀ b, σ (φ b) = NonUnitalRingHom.op φ (τ b))
    [Module.Projective B (restrictionBimodule φ)] :
    Module.Projective Bᵐᵒᵖ (restrictedPart (NonUnitalRingHom.op φ) Aᵐᵒᵖ) :=
  have := projective_restrictedPart_self (φ := φ)
  projective_restrictedPart_of_semilinear (N := A) σ τ h σ.toAddEquiv (map_mul σ)

end FloerLinks.Webster

end
