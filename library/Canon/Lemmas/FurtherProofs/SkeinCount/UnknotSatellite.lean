/-
Satellites of the unknot by the closed idempotents of rows.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.Homfly.SymmetricColoured.WritheScaling
import Canon.Lemmas.QuiverSeries.SkeinModel.RowIdempotent
import Canon.Lemmas.FurtherProofs.SkeinCount.IdempotentUnique

/-!
# Satellites of the unknot

## Main results

* `SkeinCount.isIdempotentClosure_cell_iff`: that of a single cell.
* `SkeinCount.eq_of_mul_self_row`: the square of the symmetriser of a row of two cells.
* `SkeinCount.exists_unknot_row`: the satellites of the unknot by rows.
-/

noncomputable section

namespace SkeinCount

open Set Homfly

section

variable {R : Type*} [CommRing R] {x v s : Rˣ} {μ : YoungDiagram}
  {W W' : ClosedSkein Annulus.region x v ((s : R) - ((s⁻¹ : Rˣ) : R))}

/-- The closed idempotent of a single cell is the core of the annulus. -/
theorem isIdempotentClosure_cell_iff (hμ : μ.cells.card = 1) :
    Annulus.IsIdempotentClosure x v s μ W ↔
      W = Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1) := by
  have hc : Annulus.IsIdempotentClosure x v s μ
      (Annulus.braidClosure x v ((s : R) - ((s⁻¹ : Rˣ) : R)) (1 : Braid.BraidGroup 1)) :=
    ⟨1, by rw [aistonMortonElement_of_card_eq_one x s μ hμ, mul_one, Units.val_one, one_smul], by
      rw [Annulus.closure_aistonMortonElement_of_card_eq_one x v s μ hμ, Units.val_one, one_smul]⟩
  exact ⟨fun h => isIdempotentClosure_unique h hc, fun h => h ▸ hc⟩

/-- In the skein of space a multiple of the empty link determines the factor. -/
theorem smul_empty_injective {z : R} (hz : IsUnit z) {c c' : R}
    (h : c • ClosedSkein.mk x v z (ClosedLink.empty (univ : Set ℂ)) =
      c' • ClosedSkein.mk x v z (ClosedLink.empty univ)) : c = c' := by
  have h1 := congrArg (planeValue x v hz) h
  rwa [map_smul, map_smul, planeValue_empty, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

end

/-- A polynomial that vanishes in `ℚ(a, q)` vanishes at all numbers. -/
theorem eval_eq_zero {p : MvPolynomial (Fin 2) ℚ} (h : algebraMap _ AQField p = 0)
    (f : Fin 2 → ℚ) : MvPolynomial.eval f p = 0 := by
  rw [(map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField)).1 h, map_zero]

/-- The variable `q` is not its own inverse. -/
theorem q_sub_inv_ne_zero :
    (AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField) ≠ 0 := by
  simpa using SymColour.sub_inv_ne_zero_of_transcendental SymColour.transcendental_q

/-- **The satellite of the unknot by a row**, with framing zero. -/
theorem exists_unknot_row (r : ℕ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
      (E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hE : IsTubularFamily K E)
      (W : ClosedSkein Annulus.region 1 AQField.a⁻¹
        ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField))),
      K.toLink = Knot.unknot ∧ K.IsSelfLinkingNumber 0 ∧
      Annulus.IsIdempotentClosure 1 AQField.a⁻¹ AQField.q (symmetricColour r) W ∧
      ClosedSkein.pushMap hE.isEmbeddingFamily 1 AQField.a⁻¹ _ (fun _ => W) =
        symmetricUnknotValue r • ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty univ) := by
  obtain ⟨K, hK, hf, E, hE, W, X, hW, hX, e⟩ := SymColour.isSymmetricColouredHomfly_unknot r
  refine ⟨K, E, hE, W, hK, hf 0 K rfl rfl, hW, ?_⟩
  have hz := q_sub_inv_ne_zero.isUnit
  obtain ⟨I, hI, -⟩ := exists_planeEquiv_of_linearMap 1 AQField.a⁻¹ hz hz.val_inv_mul
    (planeValue 1 AQField.a⁻¹ hz) (planeValue_mk 1 AQField.a⁻¹ hz)
  have he : I (ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty univ)) = 1 := by
    rw [hI, planeInvariant_empty]
  have h : ∀ b, b = I b • ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty univ) := fun b =>
    I.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  have h1 := h (ClosedSkein.pushMap hE.isEmbeddingFamily 1 AQField.a⁻¹ _ fun _ => W)
  refine h1.trans (congrArg (· • _) ?_)
  exact Eq.trans (by rw [map_smul, hX, smul_eq_mul, mul_one]) ((congrArg X h1).symm.trans e)

/-- The symmetriser of a row of two cells is `1 + s²` times an idempotent. -/
theorem eq_of_mul_self_row {K : Type*} [Field K] {s : Kˣ} (hs : 1 + (s : K) ^ 2 ≠ 0) {α : K}
    (h : aistonMortonElement 1 s (symmetricColour 2) * aistonMortonElement 1 s (symmetricColour 2) =
      α • aistonMortonElement 1 s (symmetricColour 2)) : α = 1 + (s : K) ^ 2 := by
  classical
  have hμ : ∀ p ∈ symmetricColour 2, p.1 = 0 := fun p hp => by
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 (show (p.1, p.2) ∈ symmetricColour 2 from hp)
    rw [SymColour.rowLen_symmetricColour] at h1
    by_contra h2
    simp [h2] at h1
  let f : Braid.BraidGroup (symmetricColour 2).cells.card →* K :=
    (Units.coeHom K).comp ((zpowersHom Kˣ s).comp (Braid.BraidGroup.exponentSum _))
  have hf : ∀ β, f β = ((s ^ SymColour.braidExp β : Kˣ) : K) := fun β => rfl
  let φ := SkeinAlgebra.lift (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) f fun i => by
    simp only [hf, SymColour.braidExp_inv, SymColour.braidExp_σ]
    simp
  have hφ : φ (aistonMortonElement 1 s (symmetricColour 2)) = 1 + (s : K) ^ 2 := by
    have hsum : ∀ n : ℕ, n = 2 → ∑ π : Equiv.Perm (Fin n),
        ((s : K) ^ 2) ^ Garside.Perm.invCount π = 1 + (s : K) ^ 2 := by
      rintro _ rfl
      rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide), Garside.Perm.invCount_one, pow_zero,
        show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one]
    have hE : aistonMortonElement 1 s (symmetricColour 2) =
        ∑ π, ((s : K) ^ Garside.Perm.invCount π) •
          SkeinAlgebra.ofBraid (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K))
            (Hecke.positivePermBraid π) := by
      have hrow : ∀ a, (ofLex ((symmetricColour 2).readingEquiv rfl a : ℕ ×ₗ ℕ)).1 = 0 := fun a =>
        hμ _ (by simpa using ((symmetricColour 2).readingEquiv rfl a).2)
      rw [aistonMortonElement_eq_skeinClass,
        QuiverSeries.SkeinModel.aistonMortonSum_of_oneRow 1 s hμ, rowSum, map_sum,
        Finset.filter_true_of_mem fun π _ a => (hrow _).trans (hrow _).symm]
      exact Finset.sum_congr rfl fun π _ => by rw [braidSkeinClass_single, inv_one, one_mul]
    rw [hE, map_sum, ← hsum _ (QuiverSeries.SkeinModel.card_symmetricColour 2)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_smul, SkeinAlgebra.lift_ofBraid, hf, SymColour.braidExp_positivePermBraid,
      zpow_natCast, smul_eq_mul, Units.val_pow_eq_pow_val, ← mul_pow, sq]
  have h1 := congrArg φ h
  rw [map_mul, map_smul, hφ, smul_eq_mul] at h1
  exact (mul_right_cancel₀ hs h1).symm

end SkeinCount
