import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Entries
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Locus
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquivariantSection
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Contraction

/-!
# The adjoints of the restriction to a block

The points of the reduced space where `g` is upper triangular but for a block are reached by one
equation at a time.  So the restriction of factorizations to them has both adjoints.

## Main results

* `FurtherTheory.isRightAdjoint_parabolicInclusion`: the restriction has a left adjoint.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}

/-- A twist, shifted, then twisted back and shifted. -/
def twistBack {F : S.Point → ℂ} (X : MixedFactorization S F) {χ ψ : EquivGroup G n ℓ →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (h : ψ * χ = 1) (p : ℕ) :
    ConstantIso X ((shiftParity p).obj ((characterTwist ψ hψ).obj
      ((shiftParity p).obj ((characterTwist χ hχ).obj X)))) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun g v => by
        show X.rep g v = (ψ g : ℂ) • (χ g : ℂ) • X.rep g v
        rw [smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, h, MonoidHom.one_apply,
          Units.val_one, one_smul]
      map_sign := fun v => by
        show X.sign v = (-1 : ℂ) ^ p • (-1 : ℂ) ^ p • X.sign v
        rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      map_total := fun v T z => by
        have h := (total_twistShift (hχ := hψ) (p := p) ((shiftParity p).obj
          ((characterTwist χ hχ).obj X)) (Forms.single ∅ fun _ => v)).trans
            (total_twistShift (hχ := hχ) (p := p) X (Forms.single ∅ fun _ => v))
        exact (congrFun (congrFun h T) z).symm }

theorem natural_twistBack {F : S.Point → ℂ} {X Y : MixedFactorization S F} (f : X ⟶ Y)
    {χ ψ : EquivGroup G n ℓ →* ℂˣ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (h : ψ * χ = 1) (p : ℕ) :
    (twistBack X hχ hψ h p).Natural (twistBack Y hχ hψ h p) f
      ((shiftParity p).map ((characterTwist ψ hψ).map ((shiftParity p).map
        ((characterTwist χ hχ).map f)))) :=
  BorelSpace.Intertwines.refl f.field

/-- The twist by a character, shifted, is an equivalence. -/
def twistEquivalence (F : S.Point → ℂ) {χ : EquivGroup G n ℓ →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hχ' : (fun h => (χ⁻¹ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (p : ℕ) :
    LargeHomotopyCategory S F (split := false) ≌ LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Equivalence.mk (characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p)
    (characterTwistHomotopy χ⁻¹ hχ' ⋙ shiftParityHomotopy p)
    (CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := 𝟭 _)
      (B := (characterTwist χ hχ ⋙ shiftParity p) ⋙ characterTwist χ⁻¹ hχ' ⋙ shiftParity p)
      (fun X => twistBack X hχ hχ' (inv_mul_cancel χ) p)
      fun f => natural_twistBack f hχ hχ' (inv_mul_cancel χ) p))
    (CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
      (A := (characterTwist χ⁻¹ hχ' ⋙ shiftParity p) ⋙ characterTwist χ hχ ⋙ shiftParity p)
      (B := 𝟭 _) (fun X => (twistBack X hχ' hχ (mul_inv_cancel χ) p).symm)
      fun f => (natural_twistBack f hχ' hχ (mul_inv_cancel χ) p).symm))

/-- The pullback along a map with twisted adjoints has a left adjoint. -/
theorem HasTwistedAdjoints.isRightAdjoint {i : Morphism Z S} {χ : EquivGroup G n ℓ →* ℂˣ} {p : ℕ}
    (h : HasTwistedAdjoints i χ p) (hχ' : (fun h => (χ⁻¹ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    {F : S.Point → ℂ} (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    (i.pullbackHomotopy (F := F)).IsRightAdjoint := by
  obtain ⟨hχ, h⟩ := h
  obtain ⟨R, -, ⟨b⟩⟩ := h F hF hF'
  let E := twistEquivalence (fun z => F (i.toFun z)) hχ hχ' p
  exact ((E.toAdjunction.comp b).ofNatIsoRight
    (Functor.isoWhiskerLeft i.pullbackHomotopy E.unitIso.symm)).isRightAdjoint

end Twist

variable {n : ℕ}

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))

/-- One more entry vanishes, with an extension of functions. -/
def lowerStep (lift : (lowerSpace A hA).ring →ₗ[ℂ] (lowerSpace (A.erase a) hB).ring)
    (lift_smul : ∀ (s : StrongGroup Unit n 2) (a b : (lowerSpace A hA).ring),
      (∀ z, b.1 z = a.1 (strongIncl Unit n 2 s • z)) →
        ∀ z, (lift b).1 z = (lift a).1 (strongIncl Unit n 2 s • z))
    (lift_toFun : ∀ a z, (lift a).1 (lowerIncl A hA hB z) = a.1 z) :
    Equation (lowerSpace A hA) (lowerSpace (A.erase a) hB) where
  toFun := lowerIncl A hA hB
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl
  eqn z := lowerG a z.1
  eqn_mem := ⟨lowerG a, g_mem_reducedRing _ _, rfl⟩
  character := lowerCharacter a
  character_mem := lowerCharacter_mem a
  eqn_smul h z :=
    lowerG_smul (fun b h₁ h₂ hb => z.2 b (Finset.mem_erase.2 ⟨hb, hA a ha b h₁ h₂⟩)) h
  eqn_toFun z := z.2 a ha
  lift := lift
  lift_smul := lift_smul
  lift_toFun := lift_toFun
  exists_eq_mul _ := exists_eq_lowerG_mul ha hB
  eq_zero _ := eq_zero_of_lowerG_mul hB

end Step

theorem exists_hasTwistedAdjoints_lowerLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    ∃ χ p, HasTwistedAdjoints ((reducedSpace n).inclusion (lowerLocus A hA)) χ p := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 0, hasTwistedAdjoints_inclusion _ fun z a ha => absurd ha (Finset.notMem_empty a)⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      obtain ⟨χ, p, h⟩ := ih _ (Finset.erase_ssubset ha) hB
      obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerIncl A hA hB)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hb, rfl⟩)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
        (fun k => k.elim) linearIndependent_empty_type
      exact ⟨_, _, (lowerStep ha hB lift h₁ h₂).hasTwistedAdjoints.comp h⟩

/-- The positions above the diagonal blocks. -/
def outerRoots (b : Fin n → ℕ) : Finset (Root n 1) :=
  Finset.univ.filter fun k => b k.row < b k.col

theorem isWideClosed_outerRoots {b : Fin n → ℕ} (hb : Monotone b) : IsWideClosed (outerRoots b) :=
  fun _ hk _ h₁ h₂ => Finset.mem_filter.2
    ⟨Finset.mem_univ _, (hb h₁).trans_lt ((Finset.mem_filter.1 hk).2.trans_le (hb h₂))⟩

theorem lowerLocus_outerRoots {b : Fin n → ℕ} (hb : Monotone b) :
    lowerLocus (outerRoots b) (isWideClosed_outerRoots hb) = parabolicLocus b hb :=
  SetLike.ext fun z => ⟨fun (h : ∀ k ∈ outerRoots b, lowerG k z = 0) i j hij =>
    h ⟨0, j, i, hb.reflect_lt hij⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩),
      fun (h : BlockTriangular _ _) _ hk => h (Finset.mem_filter.1 hk).2⟩

theorem mem_outerRoots_blockLabel {a r : ℕ} {k : Root n 1} :
    k ∈ outerRoots (blockLabel a r) ↔ ¬(a ≤ k.row ∧ (k.col : ℕ) < a + r) := by
  have h : (k.row : ℕ) < k.col := k.row_lt_col
  refine (Finset.mem_filter_univ k).trans ?_
  unfold blockLabel
  split_ifs <;> omega

/-- The potential is invariant under `B²` and has weight `t²`. -/
theorem neg_reducedPotential_smul (s : EquivGroup Unit n 2) (z : (reducedSpace n).Point) :
    -reducedPotential n (s • z) = (s.2.2.2 : ℂ) ^ 2 * -reducedPotential n z := by
  have key : ∀ (b c g : GL (Fin n) ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) (l m : ℂˣ),
      ((((l⁻¹ ^ 2 : ℂˣ) : ℂ) • (b.val * X * (b⁻¹).val)) * ((b * g * c⁻¹).val *
        (((l ^ 2 * m ^ 2 : ℂˣ) : ℂ) • (c.val * Y * (c⁻¹).val)) * ((b * g * c⁻¹)⁻¹).val)).trace =
          (m : ℂ) ^ 2 * (X * (g.val * Y * (g⁻¹).val)).trace := fun b c g X Y l m => by
    have h : b.val * X * (b⁻¹).val * ((b * g * c⁻¹).val * (c.val * Y * (c⁻¹).val) *
        ((b * g * c⁻¹)⁻¹).val) = b.val * (X * (g.val * Y * (g⁻¹).val)) * (b⁻¹).val := by
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
        Units.inv_mul_cancel_left]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h, Matrix.trace_smul, Matrix.trace_units_conj,
      smul_smul, smul_eq_mul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  rw [mul_neg]
  exact congrArg Neg.neg (key (s.2.1 0) (s.2.1 1) (ReducedPoint.g z) _ _ s.2.2.1 s.2.2.2)

/-- The restriction of factorizations to the points with `g` in a parabolic subgroup has a left
adjoint. -/
instance isRightAdjoint_parabolicInclusion {b : Fin n → ℕ} (hb : Monotone b) :
    ((parabolicInclusion b hb).pullbackHomotopy
      (F := fun z => -reducedPotential n z)).IsRightAdjoint := by
  obtain ⟨χ, p, h⟩ := exists_hasTwistedAdjoints_lowerLocus _ (isWideClosed_outerRoots hb)
  replace h := h.of_eq (lowerLocus_outerRoots hb)
  refine h.isRightAdjoint ?_ neg_reducedPotential_mem neg_reducedPotential_smul
  obtain ⟨hχ, -⟩ := h
  simpa using inv_mem_equivGroupRing (fun _ _ => Algebra.mem_top) hχ

end FurtherTheory
