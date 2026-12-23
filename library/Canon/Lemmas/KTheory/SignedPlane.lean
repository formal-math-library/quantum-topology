/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.MovedFrameCharacters
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.UnitalRestriction
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero

/-!
# An automorphism of a twisting that moves classes

The group of two elements acts on the plane by signs, and this gives a twisting of a point.  The
exchange of the coordinates commutes with the group up to signs, so it is an automorphism of the
twisting.  It takes the class of one line to that of the other, and these classes differ.

## Main definitions

* `KTheory.SignedPlane.twisting`: the twisting.
* `KTheory.SignedPlane.lineClass`: the classes of the two lines.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isProduct_of_sections`: products of classes of sections.
* `KTheory.SignedPlane.isBundleMap_exchange`: the automorphism.
* `KTheory.SignedPlane.lineClass_ne`: the classes of the two lines differ.
-/

noncomputable section

open Matrix Topology

namespace KTheory

namespace CompactOperatorBundle

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- The exterior product of the classes of two sections is the class of their tensor product. -/
theorem Pairing.isProduct_of_sections (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {e₁ : τ₁.sectionAlgebra} (he₁ : e₁ * e₁ = e₁) (hi₁ : ∀ g, τ₁.translate g e₁ = e₁)
    {e₂ : τ₂.sectionAlgebra} (he₂ : e₂ * e₂ = e₂) (hi₂ : ∀ g, τ₂.translate g e₂ = e₂)
    {e : τ.sectionAlgebra} (he : e * e = e) (hi : ∀ g, τ.translate g e = e)
    (h : ∀ p q, e.1 (μ.frame p q) = μ.left (e₁.1 p) * μ.right (e₂.1 q)) :
    μ.IsProduct (equivariantK0.of (τ₁.idempotentOfSection e₁ he₁ hi₁))
      (equivariantK0.of (τ₂.idempotentOfSection e₂ he₂ hi₂))
      (equivariantK0.of (τ.idempotentOfSection e he hi)) := by
  refine ⟨hf, FurtherNotions.TwistedPairing.augmentation_idempotentOfSection _ _ _ _,
    FurtherNotions.TwistedPairing.augmentation_idempotentOfSection _ _ _ _,
    FurtherNotions.TwistedPairing.augmentation_idempotentOfSection _ _ _ _, ?_⟩
  refine equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (P := (τ.idempotentOfSection e he hi).map μ.targetMap μ.targetMap_action)
    (Q := μ.commutingMaps.prod (τ₁.idempotentOfSection e₁ he₁ hi₁)
      (τ₂.idempotentOfSection e₂ he₂ hi₂)) (Equiv.refl (Fin 1))
    (Matrix.ext fun _ _ => Subtype.ext ?_) fun g => ?_)
  · change (μ.commutingMaps.left (e₁ : Unitization ℂ τ₁.sectionAlgebra) *
      μ.commutingMaps.right (e₂ : Unitization ℂ τ₂.sectionAlgebra)).1 =
        (μ.targetMap (e : Unitization ℂ τ.sectionAlgebra)).1
    simp [Pairing.targetMap, Pairing.commutingMaps, Unitization.lift_apply, Pairing.ofTarget,
      Pairing.ofLeft, Pairing.ofRight, Prod.ext_iff, h]
    rfl
  · simp [CommutingMaps.prod, CommutingMaps.prodRep, idempotentOfSection]
    rfl

end CompactOperatorBundle

namespace SignedPlane

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The plane. -/
abbrev E2 : Type :=
  EuclideanSpace ℂ (Fin 2)

/-- The operators of matrices. -/
abbrev op : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (E2 →L[ℂ] E2) :=
  toEuclideanCLM

/-- The group of two elements, acting on the plane by signs. -/
def signs : ProjectiveRep ℤˣ E2 :=
  ⟨fun ε => pauliUnitary (1, ε), pauliProjectiveRep.2.1, fun g h =>
    pauliProjectiveRep.2.2 (1, g) (1, h)⟩

/-- The twisting of a point that this gives. -/
def twisting : CompactOperatorBundle ℤˣ PUnit.{1} E2 (signs.Frames PUnit.{1}) :=
  signs.twisting signs.continuous_conj_of_discreteTopology

theorem signs_one : ((signs.1 1 : unitary (E2 →L[ℂ] E2)) : E2 →L[ℂ] E2) = 1 := by
  change op (signPower pauliX 1 * signPower pauliZ 1) = 1
  rw [signPower_one, signPower_one, mul_one, map_one]

theorem signs_neg_one : ((signs.1 (-1) : unitary (E2 →L[ℂ] E2)) : E2 →L[ℂ] E2) = op pauliZ := by
  change op (signPower pauliX 1 * signPower pauliZ (-1)) = _
  rw [signPower_one, signPower_neg_one, one_mul]

/-- The projection to a line. -/
def line (i : Fin 2) : E2 →L[ℂ] E2 :=
  op (diagonal (Pi.single i 1))

theorem line_mul_line (i : Fin 2) : line i * line i = line i := by
  rw [line, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext j
  by_cases h : j = i <;> simp [h]

theorem pauliZ_line : op pauliZ * line 0 = line 0 ∧ op pauliZ * line 1 = -line 1 ∧
    line 0 * op pauliZ = line 0 ∧ line 1 * op pauliZ = -line 1 := by
  simp only [line, ← map_mul, ← map_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZ]

theorem commute_line (i : Fin 2) (g : ℤˣ) : Commute ((signs.1 g : unitary _) : E2 →L[ℂ] E2)
    (line i) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := pauliZ_line
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [signs_one]
    exact Commute.one_left _
  · rw [signs_neg_one]
    fin_cases i
    exacts [h₀.trans h₂.symm, h₁.trans h₃.symm]

/-- The section of the projections to a line. -/
def lineSection (i : Fin 2) : twisting.sectionAlgebra :=
  ⟨fun p => p.2.1 (line i), signs.function_mem_sectionAlgebra _ (f₀ := fun _ => line i)
    continuous_const (fun _ => isCompactOperator_of_locallyCompactSpace_dom _)
    fun _ _ => ⟨Set.univ, isCompact_univ, fun _ h => absurd (Set.mem_univ _) h⟩⟩

theorem lineSection_mul_self (i : Fin 2) : lineSection i * lineSection i = lineSection i :=
  Subtype.ext (funext fun p => (p.2.map_mul _ _).symm.trans (congrArg p.2.1 (line_mul_line i)))

theorem translate_lineSection (i : Fin 2) (g : ℤˣ) :
    twisting.translate g (lineSection i) = lineSection i :=
  Subtype.ext (funext fun p => by
    change p.2.1 (star ((signs.1 g⁻¹ : unitary _) : E2 →L[ℂ] E2) * line i *
      ((signs.1 g⁻¹ : unitary _) : E2 →L[ℂ] E2)) = p.2.1 (line i)
    rw [mul_assoc, ← (commute_line i g⁻¹).eq, ← mul_assoc,
      Unitary.star_mul_self_of_mem (signs.1 g⁻¹).2, one_mul])

/-- The exchange of the coordinates. -/
def exchange : unitary (E2 →L[ℂ] E2) :=
  pauliUnitary (-1, 1)

theorem coe_exchange : (exchange : E2 →L[ℂ] E2) = op pauliX := by
  change op (signPower pauliX (-1) * signPower pauliZ 1) = _
  rw [signPower_one, signPower_neg_one, mul_one]

theorem exchange_line : star (exchange : E2 →L[ℂ] E2) * line 0 * exchange = line 1 := by
  rw [coe_exchange, line, line, ← map_star, ← map_mul, ← map_mul]
  congr 1
  ext j k
  fin_cases j <;> fin_cases k <;> simp [pauliX, Matrix.star_apply, Matrix.mul_apply]

/-- The exchange commutes with the group up to scalars. -/
theorem exists_exchange_mul (g : ℤˣ) :
    ∃ z : ℂ, ((exchange * signs.1 g : unitary (E2 →L[ℂ] E2)) : E2 →L[ℂ] E2) =
      z • ((signs.1 g * exchange : unitary (E2 →L[ℂ] E2)) : E2 →L[ℂ] E2) := by
  simp only [Submonoid.coe_mul, coe_exchange]
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨1, by rw [signs_one, mul_one, one_mul, one_smul]⟩
  · refine ⟨-1, ?_⟩
    rw [signs_neg_one, ← map_mul, ← map_mul, ← map_smul]
    congr 1
    ext j k
    fin_cases j <;> fin_cases k <;> simp [pauliX, pauliZ]

theorem continuous_conj_exchange : Continuous fun ψ : Frame E2 => ψ.conj exchange :=
  Frame.continuous_iff_apply.2 fun _ _ =>
    Frame.continuous_apply (isCompactOperator_of_locallyCompactSpace_dom _)

/-- **The exchange of the coordinates** is an automorphism of the twisting. -/
theorem isBundleMap_exchange :
    IsBundleMap twisting twisting id fun p => (p.1, p.2.conj exchange) where
  continuous_map := continuous_fst.prodMk (continuous_conj_exchange.comp continuous_snd)
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := by
    obtain ⟨z, hz⟩ := exists_exchange_mul g
    refine Prod.ext rfl (Subtype.ext (funext fun T => congrArg p.2.1 ?_))
    have h := star_mul_mul_eq_of_eq_smul hz T
    simpa only [Submonoid.coe_mul, star_mul, mul_assoc] using h

variable {Y : Type*} [TopologicalSpace Y] [MulAction ℤˣ Y] [ContinuousSMul ℤˣ Y] [CompactSpace Y]
  (a : EquivariantMap ℤˣ Y PUnit.{1})

/-- The section of the projections to a line over a compact space. -/
def lineSectionOver (i : Fin 2) : (twisting.pullback a).sectionAlgebra :=
  twisting.pullbackSection a a.1.continuous.isProperMap (lineSection i)

/-- **The class of a line** over a compact space. -/
def lineClass (i : Fin 2) : equivariantK0 (twisting.pullback a).action :=
  equivariantK0.of ((twisting.pullback a).idempotentOfSection (lineSectionOver a i)
    ((map_mul _ _ _).symm.trans (congrArg _ (lineSection_mul_self i)))
    fun g => congrArg (twisting.pullbackSection a a.1.continuous.isProperMap)
      (translate_lineSection i g))

/-- **The classes of the two lines differ** over a space with a fixed point. -/
theorem lineClass_ne {y : Y} (hy : (-1 : ℤˣ) • y = y) : lineClass a 0 ≠ lineClass a 1 := fun h => by
  have hq : (-1 : ℤˣ) • (⟨(y, (a.1 y, Frame.one)), rfl⟩ : twisting.PullbackFrames a) =
      (twisting.pullback a).act ⟨(y, (a.1 y, Frame.one)), rfl⟩ (signs.1 (-1)) :=
    Subtype.ext (Prod.ext hy rfl)
  have e := (movedCharacter_of_idempotentOfSection hq _ _ _).symm.trans
    ((congrArg (movedCharacter hq) h).trans (movedCharacter_of_idempotentOfSection hq _ _ _))
  rw [signs_neg_one] at e
  change operatorTrace E2 (op pauliZ * line 0) = operatorTrace E2 (op pauliZ * line 1) at e
  rw [pauliZ_line.1, pauliZ_line.2.1, map_neg, ← sub_eq_zero, sub_neg_eq_add, ← map_add] at e
  have h₁ : line 0 + line 1 = 1 := by
    rw [line, line, ← map_add, diagonal_add, ← map_one op, ← diagonal_one]
    congr 2
    ext i
    fin_cases i <;> simp
  have h₂ : operatorTrace E2 1 = 2 := (LinearMap.trace_one ℂ E2).trans (by simp)
  rw [h₁, h₂] at e
  exact two_ne_zero e

end SignedPlane

end KTheory
