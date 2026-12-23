/-
Actions of the mapping class group of the torus from two elements of a group.
-/
import Canon.Lemmas.FurtherTheory.TorusAction.Twist
import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Homomorphisms from the mapping class group of the torus

The action on the classes of loops maps the mapping class group of the torus to `SL(2, ℤ)`.  So two
elements of a group which satisfy the braid relation and whose product has sixth power one give a
homomorphism from the mapping class group, with known values at the Dehn twists.

## Main results

* `FurtherTheory.exists_monoidHom_of_transvections`
* `FurtherTheory.exists_monoidHom_mod_torus`
-/

open scoped Manifold ContDiff MatrixGroups
open Set Surface Manifold Matrix Torus

noncomputable section

namespace FurtherTheory

variable {H : Type*} [Group H] {A B : H}

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def upperShear : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp⟩

/-- The matrix with rows `(1, 0)` and `(-1, 1)`. -/
def lowerShear : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp⟩

/-- Two elements which satisfy the braid relation and whose product has sixth power one are the
images of the two shears under a homomorphism from `SL(2, ℤ)`. -/
theorem exists_monoidHom_of_transvections (h : A * B * A = B * A * B) (h6 : (A * B) ^ 6 = 1) :
    ∃ φ : SL(2, ℤ) →* H, φ upperShear = A ∧ φ lowerShear = B := by
  let π : FreeGroup (Fin 2) →* SL(2, ℤ) := FreeGroup.lift ![upperShear, lowerShear]
  let ψ : FreeGroup (Fin 2) →* H := FreeGroup.lift ![A, B]
  have h₀ : π (FreeGroup.of 0) = upperShear := FreeGroup.lift_apply_of
  have h₁ : π (FreeGroup.of 1) = lowerShear := FreeGroup.lift_apply_of
  have hs := SpecialLinearGroup.surjective_of_transvections (congrArg Subtype.val h₀)
    (congrArg Subtype.val h₁)
  have hk : π.ker ≤ ψ.ker := by
    rw [SpecialLinearGroup.ker_eq_normalClosure_of_transvections (congrArg Subtype.val h₀)
      (congrArg Subtype.val h₁)]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl) <;> simp [ψ, MonoidHom.mem_ker, h, h6]
  refine ⟨π.liftOfSurjective hs ⟨ψ, hk⟩, ?_, ?_⟩
  · rw [← h₀]
    exact (π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hk⟩ _).trans FreeGroup.lift_apply_of
  · rw [← h₁]
    exact (π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hk⟩ _).trans FreeGroup.lift_apply_of

/-- The action of the mapping classes of the torus on the classes of loops. -/
def torusAction : Mod torusOrientation (∅ : Set (Circle × Circle)) →* SL(2, ℤ) :=
  QuotientGroup.lift _
    { toFun f := ⟨loopMatrix (f : Circle × Circle ≃ₜ Circle × Circle),
        homeomorphPreserves_iff.1 (diffeoGroup_le_homeoGroup _ f.2).1⟩
      map_one' := Subtype.ext loopMatrix_id
      map_mul' _ _ := Subtype.ext (loopMatrix_trans _ _) } fun _ hf =>
    Subtype.ext ((loopMatrix_eq_iff.2 hf.homotopic).trans loopMatrix_id)

variable {s : Mod torusOrientation (∅ : Set (Circle × Circle))} {c : Set (Circle × Circle)}

/-- A twist about a curve which a homeomorphism of determinant one carries onto `Circle × {1}`. -/
theorem mul_torusAction_of_isDehnTwist (hs : IsDehnTwist torusOrientation ∅ c s)
    {h : Circle × Circle ≃ₜ Circle × Circle} {N : SL(2, ℤ)} (hN : loopMatrix h = N)
    (hc : h '' c = range loopFst) : N * torusAction s = upperShear * N := by
  obtain ⟨e, f, he, hsm, hor, -, rfl, hf, hf', rfl⟩ := hs
  have := loopMatrix_of_homeomorph_twist (hN ▸ N.2) hsm he.injective hor hc hf hf'
  rw [hN] at this
  exact Subtype.ext this

/-- A twist acts trivially or by a conjugate of the shear. -/
theorem torusAction_of_isDehnTwist (hs : IsDehnTwist torusOrientation ∅ c s) :
    torusAction s = 1 ∨ ∃ N : SL(2, ℤ), N * torusAction s = upperShear * N := by
  obtain ⟨e, f, he, hsm, hor, -, rfl, hf, hf', rfl⟩ := hs
  exact (loopMatrix_twist he hsm hor hf hf').imp (fun h => Subtype.ext h)
    fun ⟨N, hN, h⟩ => ⟨⟨N, hN⟩, Subtype.ext h⟩

/-- The matrix of the quarter turn `(z, w) ↦ (w, z⁻¹)`. -/
theorem loopMatrix_quarterTurn :
    loopMatrix ((Homeomorph.prodComm Circle Circle).trans
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))) = !![0, 1; -1, 0] := by
  rw [← loopMatrix_monomialMap !![0, 1; -1, 0]]
  refine congrArg _ (ContinuousMap.ext fun x => Prod.ext ?_ ?_) <;> simp [monomialMap_apply]

/-- Two elements of a group which satisfy the braid relation and whose product has sixth power one
give a homomorphism from the mapping class group of the torus.  It carries the inverses of the
right-handed twists about the two kinds of coordinate circles to the two elements, and the inverse
of every right-handed twist to one or to a conjugate of the first element. -/
theorem exists_monoidHom_mod_torus (h : A * B * A = B * A * B) (h6 : (A * B) ^ 6 = 1) :
    ∃ W : Mod torusOrientation (∅ : Set (Circle × Circle)) →* H,
      (∀ (w : Circle) s, IsDehnTwist torusOrientation ∅ {p | p.2 = w} s → W s⁻¹ = A) ∧
      (∀ (z : Circle) s, IsDehnTwist torusOrientation ∅ {p | p.1 = z} s → W s⁻¹ = B) ∧
      ∀ c s, IsDehnTwist torusOrientation ∅ c s → W s = 1 ∨ ∃ x, W s⁻¹ = x * A * x⁻¹ := by
  have h6' : (A⁻¹ * B⁻¹) ^ 6 = 1 := by
    rw [← _root_.mul_inv_rev, inv_pow, show B * A = A⁻¹ * (A * B) * A⁻¹⁻¹ by group, conj_pow, h6]
    group
  obtain ⟨φ, hA, hB⟩ := exists_monoidHom_of_transvections (A := A⁻¹) (B := B⁻¹)
    (by simpa [mul_assoc] using congrArg Inv.inv h) h6'
  refine ⟨φ.comp torusAction, fun w s hs => ?_, fun z s hs => ?_, fun c s hs => ?_⟩
  · have hs' := mul_torusAction_of_isDehnTwist (N := 1)
      (h := (Homeomorph.refl _).trans (Homeomorph.mulLeft (1, w⁻¹))) hs
      ((loopMatrix_trans_mulLeft _ _).trans loopMatrix_id) ?_
    · rw [one_mul, mul_one] at hs'
      rw [map_inv, MonoidHom.comp_apply, hs', hA, inv_inv]
    · ext p
      constructor
      · rintro ⟨q, rfl, rfl⟩
        exact ⟨q.1, Prod.ext (one_mul _).symm (inv_mul_cancel _).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, w), rfl, Prod.ext (one_mul _) (inv_mul_cancel _)⟩
  · let N : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by simp⟩
    have hs' := mul_torusAction_of_isDehnTwist (N := N) hs
      ((loopMatrix_trans_mulLeft _ (1, z)).trans loopMatrix_quarterTurn) ?_
    · have : N * lowerShear = upperShear * N :=
        Subtype.ext (show N.1 * lowerShear.1 = upperShear.1 * N.1 by
          simp [N, lowerShear, upperShear])
      rw [map_inv, MonoidHom.comp_apply, mul_left_cancel (hs'.trans this.symm), hB, inv_inv]
    · ext p
      constructor
      · rintro ⟨q, rfl, rfl⟩
        exact ⟨q.2, Prod.ext (one_mul _).symm (mul_inv_cancel _).symm⟩
      · rintro ⟨w, rfl⟩
        exact ⟨(z, w), rfl, Prod.ext (one_mul _) (mul_inv_cancel _)⟩
  · refine (torusAction_of_isDehnTwist hs).imp (fun h => ?_) fun ⟨N, hN⟩ => ⟨(φ N)⁻¹, ?_⟩
    · rw [MonoidHom.comp_apply, h, map_one]
    · have := congrArg φ hN
      rw [map_mul, map_mul, hA] at this
      rw [map_inv, MonoidHom.comp_apply, eq_inv_mul_of_mul_eq this]
      group

end FurtherTheory
