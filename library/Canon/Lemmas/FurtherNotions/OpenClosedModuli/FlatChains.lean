/-
Chains of strips and annuli of any length.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatAnnuli
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceCounts
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# Chains of strips and annuli

Over an interval the thinnest strips and annuli become strips and annuli of any length, whose chain
is different.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_flatChain`
* `FurtherNotions.OpenClosedModuli.exists_boundary_eq_sub_thin`
-/

open CategoryTheory ChainFactorization Function Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions SurfaceChains PairOrientation
open FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily (inPoint outPoint)

variable {L K : Type u} [CommRing K] {d e : ℤ} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The members of `X` are strips and annuli of length `log l`, for `1 ≤ l`: the incoming collars of
the boundaries are their outgoing collars, dilated by `l`. The thinnest ones have `l = 1`. -/
def IsFlat (l : ℝ) (X : OpenClosedFamily α α n) : Prop :=
  ∀ k k' b z w, X.incoming k b z = X.outgoing k' b w ↔
    k = k' ∧ z.1.1 - collarCentre k = l • (w.1.1 - collarCentre k')

/-- Over an interval the thinnest strips and annuli become strips and annuli of any length. -/
theorem exists_isFlat (α : OpenClosedBoundary L) {l : ℝ} (hl : 1 ≤ l) :
    ∃ X : OpenClosedFamily α α 1, (X.comap (Fin.succAbove 1)).IsThin (.refl α) ∧
      IsFlat l (X.comap (Fin.succAbove 0)) := by
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun b : ExtendedSimplex 1 => √(l - 1) * b.1 1 :=
    (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).contMDiff.comp contMDiff_simplexVal
  obtain ⟨X, hX, hX'⟩ := exists_flat α hq
  have h0 : ∀ b : ExtendedSimplex 0,
      √(l - 1) * (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b).1 1 = 0 :=
    fun b => by simp [SurfaceFamily.simplexMap_succAbove_one]
  refine ⟨X, ⟨fun b p => ?_, fun b x => ?_⟩, fun k k' b z w => (hX k k' _ z w).trans ?_⟩
  · rw [EndPoint.map_refl]
    refine ((hX p.1 p.1 _ p.2 p.2).2 ⟨rfl, ?_⟩).symm
    rw [h0]
    simp
  · obtain ⟨k, z, h⟩ := hX' _ (h0 b) x
    exact ⟨⟨k, z⟩, h⟩
  · rw [(SurfaceFamily.simplexMap_succAbove_zero b).2, mul_one, Real.sq_sqrt (by linarith),
      add_sub_cancel]

variable (K d) in
/-- A family over an interval that starts with the thinnest strips and annuli and ends with those of
any length, with a section of its determinant lines. -/
theorem exists_flatChain [Nontrivial K] (α : OpenClosedBoundary L) {l : ℝ} (hl : 1 ≤ l) :
    ∃ x : TwistedSimplex (det K d α α) 1 0,
      surfaceChain (x.comap (Fin.succAbove 1)) = thin K d (.refl α) ∧
      IsFlat l (x.comap (Fin.succAbove 0)).1 ∧ (Nonempty (EndPoint α) → l ≠ 1 →
        surfaceChain (x.comap (Fin.succAbove 0)) ≠ thin K d (.refl α)) := by
  obtain ⟨X, hX, hX'⟩ := exists_isFlat α hl
  obtain ⟨p, hp⟩ := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hX)
  obtain ⟨o, ho⟩ := PairOrientation.exists_pull_eq
    (bijective_total (ModuliSimplex.proj (Fin.succAbove 1) X)) p
  let x : OrientedFamily α α 1 := ⟨X, o⟩
  have hx : OrientedFamily.IsThin (.refl α) (x.comap (Fin.succAbove 1)) :=
    ⟨hX, (congrArg PairOrientation.IsOne ho).mpr hp⟩
  have hd : X.degree = 0 := (x.degree_comap _).symm.trans hx.degree_eq
  let y : TwistedSimplex (det K d α α) 1 0 :=
    ⟨X, (⟨(endEquiv X).symm (o.power K d), fun h => absurd (by rw [hd, mul_zero]) h⟩ :
      X.detSections K d 0)⟩
  have hy : line y = (1 : K) • o.power K d :=
    ((endEquiv X).apply_symm_apply _).trans (one_smul K _).symm
  have hc : ∀ θ : Fin (0 + 1) → Fin (1 + 1),
      surfaceChain (y.comap θ) = surfaceChain (ofOriented (x.comap θ)) := fun θ =>
    (surfaceChain_eq_smul (y.comap θ) (line_comap θ hy)).trans (one_smul K _)
  have hc1 : surfaceChain (y.comap (Fin.succAbove 1)) = thin K d (.refl α) :=
    (hc _).trans (surfaceChain_ofOriented_of_isThin hx)
  refine ⟨y, hc1, hX', fun ⟨k, z⟩ hl' h => ?_⟩
  refine surfaceChain_ne_thin (x := x.comap (Fin.succAbove 0)) (b := Classical.arbitrary _)
    (p := ⟨k, z⟩) (fun H => hl' ?_) ((hc _).symm.trans h)
  have h2 := congrArg norm ((hX' k k (Classical.arbitrary _) z z).1 H.symm).2
  rw [norm_smul, ← collarRadius_eq, Real.norm_of_nonneg (zero_le_one.trans hl)] at h2
  exact (mul_eq_right₀ (one_pos.trans z.2.1).ne').1 h2.symm

variable (K d) in
/-- Strips and annuli of any length are homologous to the thinnest ones, but different from them. -/
theorem exists_boundary_eq_sub_thin [Nontrivial K] (α : OpenClosedBoundary L) {l : ℝ}
    (hl : 1 ≤ l) : ∃ (x : TwistedSimplex (det K d α α) 0 0) (c : SurfaceChains (det K d α α)),
      IsFlat l x.1 ∧
      SurfaceChains.boundary (det K d α α) c = surfaceChain x - thin K d (.refl α) ∧
        (Nonempty (EndPoint α) → l ≠ 1 → surfaceChain x ≠ thin K d (.refl α)) := by
  obtain ⟨x, h1, h0, hne⟩ := exists_flatChain K d α hl
  exact ⟨x.comap (Fin.succAbove 0), surfaceChain x, h0, h1 ▸ boundary_surfaceChain_one x, hne⟩

end FurtherNotions.OpenClosedModuli

end
