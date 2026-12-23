/-
Matrices that carry one gauge to another along a bijection of colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenamedLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdividedLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRational
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTransition

/-!
# Carrying gauges

A bijection of the colourings of two webs with a gauge on either gives the matrix whose entry at
corresponding colourings is the quotient of the gauges.  Renamings and subdivisions of webs give
matrices of degree zero of this kind.

* `GlFoam.gaugeMatrix`, `GlFoam.gaugeMatrix_mul`: the matrices and their products.
* `GlFoam.PlaneWeb.IsRenaming.isMatrixOfDegree_gaugeMatrix`: renamings.
* `GlFoam.IsSubdivision.isMatrixOfDegree_gaugeMatrix`: subdivisions, both ways.
-/

namespace GlFoam

open FoamBetween

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

open Classical in
/-- The matrix of the quotients of two gauges at corresponding colourings. -/
noncomputable def gaugeMatrix (e : {γ // γ ∈ Γ.colourings N} ≃ {γ // γ ∈ Γ'.colourings N})
    (g : ColouringFunction N Γ) (g' : ColouringFunction N Γ') :
    Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ)) :=
  fun γ γ' => if e γ = γ' then g' γ' / g γ else 0

variable {e : {γ // γ ∈ Γ.colourings N} ≃ {γ // γ ∈ Γ'.colourings N}}
  {e' : {γ // γ ∈ Γ'.colourings N} ≃ {γ // γ ∈ Γ''.colourings N}}
  {g : ColouringFunction N Γ} {g' : ColouringFunction N Γ'} {g'' : ColouringFunction N Γ''}

open Classical in
/-- An entry times the gauge. -/
theorem gaugeMatrix_mul_gauge (hg : ∀ γ, g γ ≠ 0) (γ : {γ // γ ∈ Γ.colourings N})
    (γ' : {γ // γ ∈ Γ'.colourings N}) :
    gaugeMatrix e g g' γ γ' * g γ = if e γ = γ' then g' γ' else 0 := by
  unfold gaugeMatrix
  split_ifs <;> simp [hg γ]

/-- Quotients of gauges multiply. -/
theorem gaugeMatrix_mul (hg' : ∀ γ, g' γ ≠ 0) :
    gaugeMatrix e g g' * gaugeMatrix e' g' g'' = gaugeMatrix (e.trans e') g g'' := by
  classical
  ext γ γ''
  rw [Matrix.mul_apply, Finset.sum_eq_single (e γ)
    (fun b _ hb => by simp [gaugeMatrix, Ne.symm hb]) (by simp)]
  unfold gaugeMatrix
  rw [if_pos rfl]
  by_cases h : e' (e γ) = γ''
  · rw [if_pos h, if_pos (show (e.trans e') γ = γ'' from h)]
    field_simp [hg' (e γ)]
  · rw [if_neg h, if_neg (show ¬ (e.trans e') γ = γ'' from h), mul_zero]

/-- The quotients of a gauge by itself make the identity. -/
theorem gaugeMatrix_refl (hg : ∀ γ, g γ ≠ 0) : gaugeMatrix (Equiv.refl _) g g = 1 := by
  classical
  ext γ γ'
  by_cases h : γ = γ'
  · subst h
    simp [gaugeMatrix, hg γ]
  · simp [gaugeMatrix, h]

/-- A right inverse of a matrix of quotients is that of the inverse quotients. -/
theorem eq_gaugeMatrix_symm (hg : ∀ γ, g γ ≠ 0) (hg' : ∀ γ, g' γ ≠ 0)
    {V : Matrix {γ // γ ∈ Γ'.colourings N} {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))}
    (hV : gaugeMatrix e g g' * V = 1) : V = gaugeMatrix e.symm g' g := by
  have h : gaugeMatrix e.symm g' g * gaugeMatrix e g g' = 1 := by
    rw [gaugeMatrix_mul hg, Equiv.symm_trans_self, gaugeMatrix_refl hg']
  rw [← Matrix.one_mul V, ← h, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- Blocks of rational matrices multiply. -/
theorem rationalMatrix_mul
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : ∀ γ γ', Γ.IsColouring γ → ¬ Γ'.IsColouring γ' → M γ γ' = 0)
    (M' : Matrix (Fin Γ'.numEdges → Finset (Fin N)) (Fin Γ''.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))) :
    rationalMatrix (M * M') = rationalMatrix M * rationalMatrix M' := by
  classical
  ext γ γ''
  simp only [rationalMatrix, Matrix.mul_apply, map_sum, map_mul]
  exact sum_labelling_eq_sum_colourings (N := N)
    (fun γ' => ratFunMap N ℚ (M γ.1 γ') * ratFunMap N ℚ (M' γ' γ''.1)) fun γ' h => by
      rw [hM _ _ (Finset.mem_filter.1 γ.2).2 h, map_zero, zero_mul]

namespace PlaneWeb.IsRenaming

variable {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- **Renamings carry gauges.** -/
theorem isMatrixOfDegree_gaugeMatrix (hπ : IsRenaming π Γ Γ') (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges)
    (ht : ∀ a, Γ'.tail (σ a) = π (Γ.tail a)) (hh : ∀ a, Γ'.head (σ a) = π (Γ.head a))
    (L : (Fin Γ.numEdges → Finset (Fin N)) → LevelData N)
    (hL : ∀ γ, Γ.IsColouring γ → (L γ).Fits γ ∧ ((L γ).moved π).Fits (γ ∘ σ.symm))
    (e : {γ // γ ∈ Γ.colourings N} ≃ {γ // γ ∈ Γ'.colourings N})
    (he : ∀ γ, (e γ).1 ∘ σ = γ.1) :
    IsMatrixOfDegree 0 (gaugeMatrix e
      (fun γ => ratFunMap N ℚ (SlabFoam.levelGauge (L γ.1) γ.1))
      fun γ' => ratFunMap N ℚ (SlabFoam.levelGauge ((L (γ'.1 ∘ σ)).moved π) γ'.1)) := by
  classical
  let M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)) := fun γ γ' =>
    if γ' ∘ σ = γ then SlabFoam.levelGauge ((L (γ' ∘ σ)).moved π) γ' /
      SlabFoam.levelGauge (L (γ' ∘ σ)) (γ' ∘ σ) else 0
  suffices h : IsMatrixOfDegree 0 (rationalMatrix M) by
    convert h using 1
    ext γ γ'
    have hiff : e γ = γ' ↔ γ'.1 ∘ σ = γ.1 := ⟨fun h => h ▸ he γ, fun h => Subtype.ext <|
      σ.surjective.injective_comp_right ((he γ).trans h.symm)⟩
    simp only [gaugeMatrix, rationalMatrix, M, hiff]
    split_ifs with h
    · rw [h, map_div₀]
    · rw [map_zero]
  refine isMatrixOfDegree_rationalMatrix fun F G hF hG => ?_
  have hvec : Matrix.vecMul (colourVector N F) M =
      SlabFoam.colourVector N (renameInto hπ F) := by
    funext γ'
    rw [hπ.colourVector_renameInto hΓ hΓ' σ ht hh L hL F γ', Matrix.vecMul, dotProduct,
      Finset.sum_eq_single (γ' ∘ σ) (fun b _ hb => by simp [M, Ne.symm hb]) (by simp)]
    simp [M, mul_comm]
  rw [add_zero]
  refine ⟨_, ?_, SlabFoam.isSymDegree_integralValue (SlabFoam.HasWeightDegree.stack
    ((hΓ.hasWeightDegree_lower F hF).of_isRenamed (W' := renameInto hπ F)
      (isRenamed_mapVertices _)) (hΓ'.hasWeightDegree_upper G hG))⟩
  rw [hΓ'.algebraMap_integralValue_stack, hvec, SlabFoam.colourCovector_toSlab]

end PlaneWeb.IsRenaming

namespace IsSubdivision

variable {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)

/-- The colourings of a subdivision are those of the web, pulled back. -/
noncomputable def colouringsEquiv (N : ℕ) :
    {γ // γ ∈ Γ.colourings N} ≃ {γ // γ ∈ Γ'.colourings N} where
  toFun γ := ⟨γ.1 ∘ parent, by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.isColouring_comp (Finset.mem_filter.1 γ.2).2⟩⟩
  invFun γ' := ⟨h.pushforward γ'.1, by
    classical
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, h.isColouring_pushforward (Finset.mem_filter.1 γ'.2).2⟩⟩
  left_inv γ := Subtype.ext (h.pushforward_pullback γ.1)
  right_inv γ' := Subtype.ext (h.pullback_pushforward (by
    classical
    exact (Finset.mem_filter.1 γ'.2).2))

/-- A colouring carried along a subdivision is read through the parent segments. -/
@[simp]
theorem colouringsEquiv_apply (γ : {γ // γ ∈ Γ.colourings N}) :
    (h.colouringsEquiv N γ).1 = γ.1 ∘ parent :=
  rfl

/-- **Subdivisions carry gauges**, both ways. -/
theorem isMatrixOfDegree_gaugeMatrix (hd : HasDualFamilies N Γ) (hd' : HasDualFamilies N Γ')
    (L : {γ // γ ∈ Γ.colourings N} → LevelData N)
    (hL : ∀ γ, (L γ).Fits γ.1 ∧ (L γ).Fits (γ.1 ∘ parent)) :
    let g : ColouringFunction N Γ := fun γ =>
      ratFunMap N ℚ (SlabFoam.levelGauge (L γ) γ.1)
    let g' : ColouringFunction N Γ' := fun γ' =>
      ratFunMap N ℚ (SlabFoam.levelGauge (L ((h.colouringsEquiv N).symm γ')) γ'.1)
    IsMatrixOfDegree 0 (gaugeMatrix (h.colouringsEquiv N) g g') ∧
      IsMatrixOfDegree 0 (gaugeMatrix (h.colouringsEquiv N).symm g' g) := by
  classical
  intro g g'
  have mem : ∀ {Δ : PlaneWeb} (γ : {γ // γ ∈ Δ.colourings N}), Δ.IsColouring γ.1 := fun γ =>
    (Finset.mem_filter.1 γ.2).2
  have hW := h.carriesColourings_down (N := N)
  have hU := h.carriesColourings_up (N := N)
  have hf : ∀ γ : {γ // γ ∈ Γ.colourings N}, IsFillable γ.1 := fun γ => hd.isFillable (mem γ)
  have hf' : ∀ γ : {γ // γ ∈ Γ'.colourings N}, IsFillable γ.1 := fun γ => hd'.isFillable (mem γ)
  have hg : ∀ γ, g γ ≠ 0 := fun γ =>
    (map_ne_zero_iff _ (ratFunMap N ℚ).injective).2 (SlabFoam.levelGauge_ne_zero (hf γ))
  have hg' : ∀ γ', g' γ' ≠ 0 := fun γ' =>
    (map_ne_zero_iff _ (ratFunMap N ℚ).injective).2 (SlabFoam.levelGauge_ne_zero (hf' γ'))
  set D := rationalMatrix (colourMatrix N h.downFoam) with hD
  set U := rationalMatrix (colourMatrix N h.upFoam) with hUdef
  have hdeg : ∀ {Δ Δ' : PlaneWeb} (W : FoamBetween Δ Δ'), HasDualFamilies N Δ →
      HasDualFamilies N Δ' → W.toDecoratedFoam.IsHomogeneous →
      (∀ γ γ', IsFillable γ → IsFillable γ' → colourMatrix N W γ γ' ≠ 0 →
        W.toDecoratedFoam.degree N = 0) →
      IsMatrixOfDegree 0 (rationalMatrix (colourMatrix N W)) := by
    intro Δ Δ' W hΔ hΔ' hW h0
    by_cases hz : rationalMatrix (colourMatrix N W) = 0
    · rw [hz]
      exact fun j u _ e v _ => ⟨0, .zero _, by simp⟩
    obtain ⟨γ, γ', hne⟩ : ∃ γ γ', rationalMatrix (colourMatrix N W) γ γ' ≠ 0 := by
      by_contra hcon
      exact hz (Matrix.ext fun a b => not_not.1 fun hab => hcon ⟨a, b, hab⟩)
    have e0 := h0 γ.1 γ'.1 (hΔ.isFillable (mem γ)) (hΔ'.isFillable (mem γ'))
      fun e => hne (by simp [rationalMatrix, e])
    have hcm : combinationMatrix N (Finsupp.single W (1 : SymPoly N ℚ)) =
        rationalMatrix (colourMatrix N W) := by
      rw [combinationMatrix_single]
      ext a b
      simp [rationalMatrix]
    rw [← hcm]
    refine isMatrixOfDegree_combinationMatrix (Submodule.subset_span
      ⟨1, 0, W, MvPolynomial.isHomogeneous_one _ _, hW, ?_, rfl⟩)
    rw [e0]
    rfl
  have hdD : IsMatrixOfDegree 0 D := hdeg _ hd hd' hW.isHomogeneous fun γ γ' a b hne => by
    obtain rfl : γ' = γ ∘ parent := by_contra fun e => hne (hW.colourMatrix_eq_zero e)
    exact hW.degree_eq_zero a b
  have hdU : IsMatrixOfDegree 0 U := hdeg _ hd' hd hU.isHomogeneous fun γ' γ a b hne => by
    obtain rfl : γ = h.pushforward γ' := by_contra fun e => hne (hU.colourMatrix_eq_zero e)
    exact hU.degree_eq_zero a b
  have hDg : D = gaugeMatrix (h.colouringsEquiv N) g g' := by
    ext γ γ'
    by_cases he : h.colouringsEquiv N γ = γ'
    · subst he
      have k := congrArg (ratFunMap N ℚ) (h.colourMatrix_downFoam_mul_levelGauge (hf γ)
        (hf' (h.colouringsEquiv N γ)) (hL γ).1 (hL γ).2)
      rw [map_mul] at k
      simp only [gaugeMatrix, if_true, eq_div_iff (hg γ)]
      simp only [g', Equiv.symm_apply_apply]
      rw [mul_comm]
      exact k
    · rw [gaugeMatrix, if_neg he]
      show ratFunMap N ℚ _ = 0
      rw [hW.colourMatrix_eq_zero fun e => he (Subtype.ext e.symm), map_zero]
  refine ⟨hDg ▸ hdD, ?_⟩
  have hsq : D * U * (D * U) = 1 := by
    have hDU : D * U = rationalMatrix (colourMatrix N h.downFoam *
        colourMatrix N h.upFoam) :=
      (rationalMatrix_mul (fun γ γ' hγ hγ' => hW.colourMatrix_eq_zero fun e =>
        hγ' (e ▸ h.isColouring_comp hγ)) _).symm
    ext γ γ''
    obtain ⟨ε, hε, hrow⟩ := hW.exists_sign hU (fun γ _ => h.pushforward_pullback γ) (hf γ)
    rw [hDU, Matrix.mul_apply, Finset.sum_eq_single γ]
    · simp only [rationalMatrix, hrow, if_true]
      by_cases e : γ = γ''
      · subst e
        rw [if_pos rfl, Matrix.one_apply_eq, ← map_mul, hε, map_one]
      · rw [if_neg fun e' => e (Subtype.ext e'.symm), map_zero, mul_zero,
          Matrix.one_apply_ne e]
    · exact fun b _ hb => by
        simp only [rationalMatrix, hrow, if_neg fun e : b.1 = γ.1 => hb (Subtype.ext e), map_zero,
          zero_mul]
    · simp
  have hV : gaugeMatrix (h.colouringsEquiv N).symm g' g = U * D * U :=
    (eq_gaugeMatrix_symm hg hg' (by simpa only [← hDg, Matrix.mul_assoc] using hsq)).symm
  rw [hV, show (0 : ℤ) = 0 + 0 + 0 by ring]
  exact (hdU.mul hdD hd).mul hdU hd'

end IsSubdivision

end GlFoam
