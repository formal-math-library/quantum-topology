/-
S-equivalence of the matrices of Seifert surfaces that meet in the knot only.
-/
import Canon.Lemmas.Knot.Signature.ChainSignature
import Canon.Lemmas.SEquivalence.BlockProjection

/-!
# Seifert surfaces that meet in the knot only and S-equivalence

Two Seifert surfaces of a knot that meet in it only cut space into two sides, into which their
normals point oppositely, so the block linking matrix has a projection and their Seifert matrices
are related by every relation closed under congruences and enlargements.  Hence so are the
matrices of the two ends of a chain of such surfaces.

## Main results

* `Knot.rel_of_inter_eq_carrier`: two surfaces that meet in the knot only.
* `Knot.rel_of_reflTransGen`: the ends of a chain.
-/

open scoped Manifold ContDiff Matrix
open Set

namespace Knot

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F F' : Set (EuclideanSpace ℝ (Fin 3))}
  {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Two Seifert surfaces that meet in the knot only have related matrices.** -/
theorem rel_of_inter_eq_carrier (hR : Matrix.IsSEquivClosed R)
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) (h' : IsSeifertMatrix.IsOrientedSurface K F' ν')
    (hcap : F ∩ F' = K.carrier) {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hS' : IsSeifertMatrix.OnSurface F' ν' S') : R S S' := by
  obtain ⟨W, O, hW, hO, hWO, hcov, hside, hside'⟩ := exists_sides_of_inter_eq_carrier h h' hcap
  obtain ⟨x₀, a, g, b, S₁, hsm, haK, hrep, hb, hS₁, ⟨P, hP, hSP⟩, -⟩ :=
    IsSeifertMatrix.exists_curves_off_knot h hS
  obtain ⟨x₀', a', g', b', S₁', hsm', haK', hrep', hb', hS₁', ⟨P', hP', hSP'⟩, -⟩ :=
    IsSeifertMatrix.exists_curves_off_knot h' hS'
  obtain ⟨hType, hint, hedge, hν, hunit, ho⟩ := id h
  obtain ⟨hType', hint', hedge', hν', hunit', ho'⟩ := id h'
  have ho₁ := fun γ w h1 h2 => (ho γ w h1 h2).1
  have ho₁' := fun γ w h1 h2 => (ho' γ w h1 h2).1
  have hdet : ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ}, IsSeifertMatrix K N →
      IsUnit (N - Nᵀ).det := fun {n N} hN => by
    obtain ⟨k, -, hk⟩ := hN.exists_eq_two_mul_and_det_sub_transpose
    rw [hk]
    exact isUnit_one
  have hd := hdet ⟨F, ν, h, x₀, a, b, hsm, fun i => ⟨g i, hrep i, hb i⟩, hS₁⟩
  have hd' := hdet ⟨F', ν', h', x₀', a', b', hsm', fun i => ⟨g' i, hrep' i, hb' i⟩, hS₁'⟩
  have hF'c : IsCompact F' := by
    obtain ⟨k, hk⟩ := hType'
    exact isCompact_iff_compactSpace.2 hk.compactSpace
  have hS₂ : IsSeifertMatrix.OfCurves (fun p => -ν' p)
      (fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S₁'ᵀ := by
    filter_upwards [eventually_curveLinkingNumber_sub_smul hF'c hint' hedge' hν' hunit' ho₁'
      (c := fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm'
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a' i (Circle.exp t)).2)
      hS₁'] with ε hε i j
    rw [Matrix.transpose_apply, hε i j]
    unfold IsSeifertMatrix.pushOff
    simp [sub_eq_add_neg]
  obtain ⟨X, Y, h1, h2⟩ := exists_block_projection_of_sides ⟨hType, hint, hedge⟩
    ⟨hType', hint', hedge'⟩ hν hunit ho₁ hν'.neg (fun p hp => by rw [norm_neg, hunit' p hp])
    (fun γ w h1 h2 => by rw [inner_neg_left, ho₁' γ w h1 h2, neg_zero]) hcap hW hO hWO hcov
    hside (fun p hp => by simpa [sub_eq_add_neg] using hside' p hp)
    a hsm haK g hrep b hb hS₁ a' hsm' haK' g' hrep' b' hb' hS₂
  have hrel := hR.rel_of_block_projection h1 h2 hd (by
    rwa [Matrix.transpose_transpose, ← neg_sub, Matrix.det_neg, IsUnit.mul_iff,
      and_iff_right (isUnit_one.neg.pow _)])
  rw [Matrix.transpose_transpose, hSP, hSP'] at hrel
  have hcongr : ∀ {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℤ), IsUnit Q.det → R A (Qᵀ * A * Q) :=
    fun A Q hQ => hR.congr A Q Q⁻¹ (Matrix.mul_nonsing_inv _ hQ) (Matrix.nonsing_inv_mul _ hQ)
  exact hR.trans (hcongr S P hP) (hR.trans hrel (hR.symm (hcongr S' P' hP')))

/-- **Matrices along a chain of Seifert surfaces.**  If a chain of oriented surfaces of a knot,
neighbours of which meet in the knot only, leads from `F` to `F'`, then `F'` has a matrix of its
Seifert form related to any given one of `F`. -/
theorem rel_of_reflTransGen (hR : Matrix.IsSEquivClosed R)
    (hchain : Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
      (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F F')
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r' : ℕ)
      (T : Matrix (Fin r') (Fin r') ℤ), IsSeifertMatrix.IsOrientedSurface K F' μ ∧
      IsSeifertMatrix.OnSurface F' μ T ∧ R S T := by
  induction hchain with
  | refl => exact ⟨ν, r, S, h, hS, hR.refl S⟩
  | tail _ hlast ih =>
    obtain ⟨μ, r', T, hA, hT, hrel⟩ := ih
    obtain ⟨-, ⟨μ', hB⟩, hcap⟩ := hlast
    obtain ⟨g, hg⟩ := hB.1
    have hBc : IsCompact _ := isCompact_iff_compactSpace.2 hg.compactSpace
    obtain ⟨rB, x₀, a, b, hsm, hrep⟩ := hB.exists_basis_smooth_loops (m := 0)
    obtain ⟨T', hT'⟩ := exists_isSeifertMatrixOfCurves hBc hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1
      (fun γ v h1 h2 => (hB.2.2.2.2.2 γ v h1 h2).1)
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
    exact ⟨μ', _, T', hB, ⟨x₀, a, b, hsm, hrep, hT'⟩,
      hR.trans hrel (rel_of_inter_eq_carrier hR hA hB hcap hT ⟨x₀, a, b, hsm, hrep, hT'⟩)⟩

end Knot
