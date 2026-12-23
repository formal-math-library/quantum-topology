/-
Horoballs about the cusps of a basis of the cusps of a complete hyperbolic structure are
concentric with the horoballs of the basis and have compact complement.
-/
import Canon.Hyperbolic.CuspBasis
import Canon.Lemmas.Hyperbolic.ClosedHoroballs

/-!
# Horoballs about the cusps of a basis

Let `m i`, `l i` be a basis of the cusps of a complete hyperbolic structure `S`.

* `Hyperbolic.image_smul_setOf_one_lt_t`: an upper triangular matrix with upper left entry `a`
  maps the open horoball of height one about the point at infinity onto the open horoball of
  height `|a|²`.
* `Hyperbolic.exists_horoball_eq_of_translation`: two coordinates in which one isometry is a
  translation, by a nonzero vector in the first, have concentric horoballs.
* `Hyperbolic.CompleteStructure.IsCuspBasis.exists_isCompact_forall_exists_mem_horoball`: for
  any coordinates `g i` in which the meridian and the longitude of the `i`-th cusp are linearly
  independent translations, the translates of a compact set and of the open horoballs with
  coordinates `g i` cover `H³`. So, for horoballs about the cusps of a basis, compactness of the
  complement is automatic.
-/

open Matrix Set

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The Poincaré extension of an upper triangular matrix with upper left entry `a` maps the open
horoball `{(z, t) | 1 < t}` onto the open horoball `{(z, t) | |a|² < t}`. -/
theorem image_smul_setOf_one_lt_t (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t} = {p | Complex.normSq (g 0 0) < p.t} := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hn : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← Complex.normSq_mul, h, Complex.normSq_one]
  have ha : 0 < Complex.normSq (g 0 0) := by
    apply Complex.normSq_pos.2
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have hb : 0 < Complex.normSq (g 1 1) := by
    apply Complex.normSq_pos.2
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Complex.normSq (g 0 0) < (g • p).t
    rw [smul_t_of_lower_left_eq_zero g hc]
    have hp' : 1 < p.t := hp
    nlinarith
  · intro hq
    have hq' : Complex.normSq (g 0 0) < q.t := hq
    refine ⟨g⁻¹ • q, ?_, by simp⟩
    change 1 < (g⁻¹ • q).t
    rw [smul_t_of_lower_left_eq_zero _ (inv_lower_left_eq_zero g hc), inv_upper_left]
    nlinarith

/-- Two coordinates in which one isometry is a translation have concentric horoballs: if `γ` is
the translation by a nonzero vector `a` in the coordinate `g` and a translation in the
coordinate `g'`, then the open horoball with coordinate `g` is the set of the points of height
greater than some `c > 0` in the coordinate `g'`. -/
theorem exists_horoball_eq_of_translation {g g' : SpecialLinearGroup (Fin 2) ℂ} {a a' : ℂ}
    (ha : a ≠ 0) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift a p)
    (h' : ∀ p, γ (g' • p) = g' • UpperHalfSpace.shift a' p) :
    ∃ c : ℝ, 0 < c ∧ horoball g = (fun p : UpperHalfSpace => g' • p) '' {p | c < p.t} := by
  have hsm : ∀ p : UpperHalfSpace, g • p = g' • ((g'⁻¹ * g) • p) := fun p => by
    rw [mul_smul, smul_inv_smul]
  have key : ∀ p : UpperHalfSpace,
      ((g'⁻¹ * g) • UpperHalfSpace.mk (p.z + a) p.t p.t_pos).t = ((g'⁻¹ * g) • p).t := by
    intro p
    have h1 := h p
    rw [hsm p, h', hsm (UpperHalfSpace.shift a p)] at h1
    have h2 := smul_left_cancel g' h1
    have h3 := congrArg UpperHalfSpace.t h2
    exact h3.symm
  have hc := lower_left_eq_zero_of_forall_smul_t_eq _ ha key
  have hd := diag_mul_eq_one_of_lower_left_eq_zero _ hc
  refine ⟨Complex.normSq ((g'⁻¹ * g) 0 0), Complex.normSq_pos.2 fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  · unfold horoball
    rw [← image_smul_setOf_one_lt_t _ hc, image_image]
    exact image_congr fun p _ => hsm p

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **Horoballs about the cusps of a basis have compact complement.** Let `m i`, `l i` be a
basis of the cusps and let `g i` be any coordinates in which `m i` and `l i` are translations by
two complex numbers that are linearly independent over `ℝ`. Then the translates of a compact set
and of the open horoballs with coordinates `g i` cover `H³`: these horoballs are concentric with
the horoballs of the basis, and the part of a cusp between two heights is compact. -/
theorem IsCuspBasis.exists_isCompact_forall_exists_mem_horoball {k : ℕ} {m l : Fin k → S.Γ}
    (hB : S.IsCuspBasis m l) {g : Fin k → SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ i, ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧
      (∀ p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift a p) ∧
      ∀ p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift b p) :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧ ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i) := by
  obtain ⟨g', a', b', hab', hm', hl', -, K, hK, hcov⟩ := hB
  have hex : ∀ i, ∃ c : ℝ, 0 < c ∧
      horoball (g i) = (fun p : UpperHalfSpace => g' i • p) '' {p | c < p.t} := by
    intro i
    obtain ⟨a, b, hab, hm, -⟩ := hg i
    exact exists_horoball_eq_of_translation (hab.ne_zero 0) hm (hm' i)
  choose c hc hball using hex
  obtain ⟨K', hK', hcov'⟩ :=
    S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab' hm' hl' hK hcov c hc
  refine ⟨K', hK', fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov' p
  refine ⟨γ, hγ, hp.imp_right fun hp => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  rw [horoball_mul_dilationMatrix, ← hball i] at hi
  exact mem_iUnion.2 ⟨i, hi⟩

end CompleteStructure

end Hyperbolic
