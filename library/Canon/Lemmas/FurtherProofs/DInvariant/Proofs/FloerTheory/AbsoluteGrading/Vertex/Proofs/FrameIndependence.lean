import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.TetherIdentity

/-!
# Independence of the frame

Let a monoid `G`, read by planar elements, act on the tether of the standard system, adding a
cycle of class `z s` with number `γ s`, the two composing as changes of tether do.  When on the
elements whose reading fixes every side these are the class and number of some framing, the change
of the centred value under `s` is, at every frame `φ`, the change of the term from `φ` to the
product with the reading of `s`: the two cancel in the degree.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsTetherAction ρ z γ`: the data.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsTetherAction.tetherTerm_eq`: the
  independence. -/

open Braid FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- Classes `z` and numbers `γ` of changes of the standard tether by the elements of `G`, read in
the stabiliser by `ρ`. -/
structure IsTetherAction {G : Type*} [Monoid G] (ρ : G →* wordStabilizer g) (z : G → Vec g)
    (γ : G → ℚ) : Prop where
  /-- The readings are planar. -/
  mem_planar : ∀ s, ρ s ∈ planarStabilizer g
  /-- The class of a product. -/
  class_mul : ∀ s t, z (s * t) = z s + classMatrix (ρ s : Aut g) *ᵥ z t
  /-- The number of a product. -/
  number_mul : ∀ s t, γ (s * t) = γ s + γ t +
    (omega (classMatrix (ρ s : Aut g) *ᵥ z t) (z s) : ℤ) -
    (omega (windingCrossed (ρ s)) (classMatrix (ρ s : Aut g) *ᵥ z t) : ℤ)
  /-- The winding vector moves by twice the class, up to the span of the first generators. -/
  winding_mem : ∀ s, ∀ i,
    (frameWinding (ρ s) + fieldShift g - (2 : ℤ) • z s) (.inr i) = 0
  /-- The elements whose reading fixes every side move the tether by a framing. -/
  pure_eq : ∀ (x : planarStabilizer g) (s : G), ρ s = x → planarPerm g x = 1 →
    ∃ U, IsFraming x U ∧ z s = tetherClass U ∧ γ s = (tetherNumber U : ℤ)

/-- The change of the winding vector when the frame changes. -/
theorem frameWinding_mul_sub (φ s : wordStabilizer g) :
    frameWinding (φ * s) - frameWinding φ =
      classMatrix (φ : Aut g) *ᵥ (frameWinding s + fieldShift g) := by
  rw [frameWinding_mul, mulVec_add]
  simp only [frameWinding]
  abel

variable {G : Type*} [Monoid G] {ρ : G →* wordStabilizer g} {z : G → Vec g} {γ : G → ℚ}
  {d : wordStabilizer g → ℚ}

variable (ρ d z γ) in
/-- The change of the centred value less that of the term, at the standard frame. -/
private def discrepancy (s : G) : ℚ :=
  tetherTerm (-fieldShift g) (frameWinding (ρ s) + fieldShift g) (z s) (γ s) - frameTerm d (ρ s)

private theorem discrepancy_mul (hA : IsTetherAction ρ z γ) (hd : IsCoreFun 3 d) (s t : G) :
    discrepancy ρ z γ d (s * t) = discrepancy ρ z γ d s + discrepancy ρ z γ d t := by
  have hsV : ρ s ∈ vertexStabilizer g :=
    mem_vertexStabilizer_of_planar ⟨ρ s, hA.mem_planar s⟩
  have hδ : frameWinding (ρ s * ρ t) + fieldShift g = (frameWinding (ρ s) + fieldShift g) +
      classMatrix (ρ s : Aut g) *ᵥ (frameWinding (ρ t) + fieldShift g) := by
    rw [← frameWinding_mul_sub]
    abel
  have hiso : omega (frameWinding (ρ s) + fieldShift g - (2 : ℤ) • z s)
      (classMatrix (ρ s : Aut g) *ᵥ (frameWinding (ρ t) + fieldShift g) -
        (2 : ℤ) • (classMatrix (ρ s : Aut g) *ᵥ z t)) = 0 := by
    rw [← mulVec_smul, ← mulVec_sub, ← @Int.cast_eq_zero ℝ, cast_omega]
    refine isLagrangianB_meridianSpace.1 _ (fun i => ?_) _ ?_
    · simp only [realVec, hA.winding_mem s i, Int.cast_zero]
    · rw [realVec_mulVec]
      refine hsV.1.le (Submodule.mem_map_of_mem fun i => ?_)
      simp only [realVec, hA.winding_mem t i, Int.cast_zero]
  have hκ : -fieldShift g + (frameWinding (ρ s) + fieldShift g) =
      classMatrix (ρ s : Aut g) *ᵥ (-fieldShift g) - windingCrossed (ρ s) := by
    simp only [frameWinding, mulVec_neg]
    abel
  simp only [discrepancy, map_mul]
  rw [hδ, hA.class_mul s t, hA.number_mul s t,
    show γ s + γ t + ((omega (classMatrix (ρ s : Aut g) *ᵥ z t) (z s) : ℤ) : ℚ) -
        ((omega (windingCrossed (ρ s)) (classMatrix (ρ s : Aut g) *ᵥ z t) : ℤ) : ℚ) =
      γ s + (γ t - ((omega (windingCrossed (ρ s)) (classMatrix (ρ s : Aut g) *ᵥ z t) : ℤ) : ℚ)) +
        ((omega (classMatrix (ρ s : Aut g) *ᵥ z t) (z s) : ℤ) : ℚ) by ring,
    tetherTerm_add _ _ hiso, hκ, tetherTerm_mulVec, frameTerm_mul_of_mem hd (ρ s)
      (mem_vertexStabilizer_of_planar ⟨ρ t, hA.mem_planar t⟩)]
  ring

/-- **Independence of the frame**: at every frame, the change of the centred value by the change
of tether is the change of the term. -/
theorem IsTetherAction.tetherTerm_eq (hA : IsTetherAction ρ z γ) (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))
    (φ : wordStabilizer g) (s : G) :
    tetherTerm (frameWinding φ) (frameWinding (φ * ρ s) - frameWinding φ)
        (classMatrix (φ : Aut g) *ᵥ z s)
        (γ s - (omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ z s) : ℤ)) =
      frameTerm d (φ * ρ s) - frameTerm d φ := by
  have hpow : ∀ m : ℕ,
      discrepancy ρ z γ d (s ^ (m + 1)) = ((m + 1 : ℕ) : ℚ) * discrepancy ρ z γ d s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ _ (m + 1), discrepancy_mul hA hd, ih]
      push_cast
      ring
  have h0 : discrepancy ρ z γ d s = 0 := by
    set x : planarStabilizer g := ⟨ρ s, hA.mem_planar s⟩
    set N := Fintype.card (Equiv.Perm (Fin (g * 2)))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : N ≠ 0)
    have hperm : planarPerm g (x ^ N) = 1 := by rw [map_pow, pow_card_eq_one]
    have hρ : ρ (s ^ N) = (x ^ N : planarStabilizer g) := by rw [map_pow, SubgroupClass.coe_pow]
    obtain ⟨U, hU, hz, hγ⟩ := hA.pure_eq (x ^ N) (s ^ N) hρ hperm
    have h := frameTerm_eq_tetherTerm hd hd₀ hperm hU
    rw [← hz, ← hγ, ← hρ] at h
    have h' : discrepancy ρ z γ d (s ^ (m + 1)) = 0 := by
      rw [← Nat.succ_eq_add_one, ← hm, discrepancy]
      exact sub_eq_zero.2 h.symm
    rw [hpow m] at h'
    exact (mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 m.succ_ne_zero)
  have hsV : ρ s ∈ vertexStabilizer g := mem_vertexStabilizer_of_planar ⟨ρ s, hA.mem_planar s⟩
  have hκ : frameWinding φ =
      classMatrix (φ : Aut g) *ᵥ (-fieldShift g) - windingCrossed φ := by
    simp only [frameWinding, mulVec_neg]
    abel
  rw [discrepancy, sub_eq_zero] at h0
  rw [frameWinding_mul_sub, frameTerm_mul_of_mem hd φ hsV, hκ, tetherTerm_mulVec, h0]
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
