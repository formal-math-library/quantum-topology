/-
The type D invariant read from parametrisations by the surface of the torus circle.
-/
import Canon.BorderedFloer.BorderedDiagram.Proofs.HolomorphicCurves
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.Parametrisations
import Canon.Lemmas.FurtherNotions.TorusPlaneMap

/-!
# The type D invariant from the cores of the handles

A parametrisation of the boundary of a three-manifold by the surface of the torus circle is one by
the plane modulo the lattice, read on the polygon.  So the type D invariant that counts holomorphic
curves depends only on where the parametrisation takes the closed up cores of the handles, and it is
the one that counts polygons in nice diagrams.

## Main results

* `FurtherNotions.BorderedCurves.agreeOnCores_torusParametrisation`: the cores run along the axes.
* `FurtherNotions.BorderedCurves.exists_isTorusPart`: structures over the torus algebra.
* `FurtherNotions.BorderedCurves.isTorusCFD_iff_isCFD`: **the two invariants agree**.
-/

open scoped Manifold ContDiff Real
open Set Topology BorderedFloer BorderedFloer.PointedMatchedCircle BorderedFloer.TorusPart
  BorderedFloer.TorusSurface FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FurtherNotions.BorderedCurves

/-- The plane under the diagonals of the disc. -/
theorem torusCoord_diagonal {r t σ τ : ℝ} (hr : 0 ≤ r) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hc : Real.cos (2 * π * t) = σ * (√2 / 2)) (hs : Real.sin (2 * π * t) = τ * (√2 / 2)) :
    torusCoord ((r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) =
      (r * (τ - σ) / 4, -(r * (σ + τ)) / 4) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [torusCoord, squareCoord, toSquare]
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  generalize 2 * π * t = θ at hc hs ⊢
  have hn : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]
  rw [torusCoord, squareCoord, toSquare, hn]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, hc, hs, abs_mul, abs_of_pos hr, hσ, hτ, abs_of_pos (half_pos h2)]
  rw [show r / (r * (1 * (√2 / 2)) + r * (1 * (√2 / 2))) = 1 / √2 by field_simp; ring]
  ext <;> simp only <;> field_simp <;> ring

section Cores

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ φ' : ℝ × ℝ → M}

/-- **The closed up cores of the handles run along the axes**, the first one backwards. -/
theorem agreeOnCores_torusParametrisation [ChartedSpace (EuclideanHalfSpace 3) M]
    (hφ : IsBorderedStructure bd φ) : AgreeOnCores φ (torusParametrisation φ) := by
  intro r hr
  have key : ∀ {t σ τ : ℝ}, |σ| = 1 → |τ| = 1 → Real.cos (2 * π * t) = σ * (√2 / 2) →
      Real.sin (2 * π * t) = τ * (√2 / 2) →
      torusParametrisation φ (Surface.polar torusCircle r t) =
        φ (r * (τ - σ) / 4, -(r * (σ + τ)) / 4) := fun {t σ τ} hσ hτ hc hs => by
    have hn : ‖(r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.1]
      exact hr.2
    rw [torusCircle.polar_eq_planePoint hr, torusParametrisation_planePoint hφ hn,
      torusCoord_diagonal hr.1 hσ hτ hc hs]
  have h1 : 2 * π * (1 / 8) = π / 4 := by ring
  have h3 : 2 * π * (3 / 8) = π - π / 4 := by ring
  have h5 : 2 * π * (5 / 8) = π / 4 + π := by ring
  have h7 : 2 * π * (7 / 8) = 2 * π - π / 4 := by ring
  refine ⟨(key (σ := 1) (τ := 1) (by simp) (by simp) (by rw [h1]; simp)
      (by rw [h1]; simp)).trans ?_,
    (key (σ := -1) (τ := 1) (by simp) (by simp) (by simp [h3, Real.cos_pi_sub])
      (by simp [h3, Real.sin_pi_sub])).trans ?_,
    (key (σ := -1) (τ := -1) (by simp) (by simp) (by simp [h5, Real.cos_add_pi])
      (by simp [h5, Real.sin_add_pi])).trans ?_,
    (key (σ := 1) (τ := -1) (by simp) (by simp) (by simp [h7, Real.cos_two_pi_sub])
      (by simp [h7, Real.sin_two_pi_sub])).trans ?_⟩ <;> congr 1 <;> ext <;> simp only <;> ring

/-- Parametrisations by the plane agree on the axes if the cores run along them. -/
theorem eqOn_axes_of_agreeOnCores [ChartedSpace (EuclideanHalfSpace 3) M]
    (hφ' : IsBorderedStructure bd φ') (h : AgreeOnCores φ (torusParametrisation φ')) (s : Fin 2)
    (t : ℝ) (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : φ' (axisPoint s t) = φ (axisPoint s t) := by
  have hr : 2 * |t| ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith [abs_le.2 ht]⟩
  obtain ⟨h1, h3, h5, h7⟩ := h _ hr
  obtain ⟨h1', h3', h5', h7'⟩ := agreeOnCores_torusParametrisation hφ' _ hr
  rcases le_total 0 t with h0 | h0 <;> fin_cases s
  · simpa [axisPoint, abs_of_nonneg h0] using h5'.symm.trans h5
  · simpa [axisPoint, abs_of_nonneg h0] using h3'.symm.trans h3
  · simpa [axisPoint, abs_of_nonpos h0] using h1'.symm.trans h1
  · simpa [axisPoint, abs_of_nonpos h0] using h7'.symm.trans h7

end Cores

section TypeD

variable {N : TypeDStructure (borderedDGA torusCircle.reverse)}

/-- A structure whose generators are in the idempotents of one pair is one over the torus
algebra. -/
theorem exists_isTorusPart (hc : ∀ x, (N.idem x).card = 1) : ∃ X, IsTorusPart N X := by
  let e : PartGen N ≃ N.Gen := Equiv.subtypeUnivEquiv hc
  refine ⟨{ idem := fun x => partIdem (N.idem x)
            δ := (typeDPart N).δ.submatrix e.symm e.symm
            idem_mul_δ_mul_idem := fun x y =>
              (typeDPart N).idem_mul_δ_mul_idem (e.symm x) (e.symm y)
            δ_mul_δ := by rw [Matrix.submatrix_mul_equiv, (typeDPart N).δ_mul_δ]; rfl },
    fun x => ⟨?_, fun y i j => ?_⟩⟩
  · have key : ∀ s : Finset (Fin 2), s.card = 1 →
        s = if (if s = {1} then (0 : ZMod 2) else 1) = 0 then {1} else {0} := by decide
    exact key _ (hc x)
  · refine (algebraPart_apply (N.δ x y) i j).trans ?_
    split_ifs with h
    · rfl
    · have h0 : (oneStrand i j).source = ∅ := by
        ext m
        simp [Strand.mem_source, oneStrand_apply, h]
      rw [← N.idem_mul_δ_mul_idem x y, mul_assoc]
      refine ((MatchedAlgebra.idempotent_mul_apply _ _ _).trans (if_neg fun e => ?_)).symm
      have := hc x
      rw [← e, h0, Finset.image_empty] at this
      exact absurd this (by simp)

/-- A structure over the torus algebra is the part with one strand. -/
theorem isHomotopyEquivalent_of_isTorusPart {X : TypeD N.Gen} (h : IsTorusPart N X) :
    (typeDPart N).IsHomotopyEquivalent X := by
  refine typeDPart_isHomotopyEquivalent (Equiv.refl _) (fun x => ?_) (fun x => ?_) fun x y =>
    Subtype.ext (Matrix.ext fun i j => ?_)
  · rw [(h x).1]
    split_ifs <;> rfl
  · have key : ∀ a : ZMod 2,
        a = if (if a = 0 then {1} else {0} : Finset (Fin 2)) = {1} then 0 else 1 := by decide
    rw [(h x).1]
    exact key _
  · rw [algebraPart_apply]
    split_ifs with hij
    · exact (h x).2 y i j
    · exact (X.δ x y).2.1 i j (not_le.1 hij)

end TypeD

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {ψ : torusCircle.Surface → M} {N : TypeDStructure (borderedDGA torusCircle.reverse)}

/-- Every representative is equivalent to one with its generators in the idempotents of one pair. -/
theorem exists_isTypeDRepresentative_card (h : IsTypeDRepresentative o ψ N) :
    ∃ N', IsTypeDRepresentative o ψ N' ∧ N.IsHomotopyEquivalent N' ∧
      ∀ x, (N'.idem x).card = 1 := by
  obtain ⟨H, hR, hP, hg⟩ := h
  obtain ⟨-, -, -, -, J, -, N', hN', e⟩ := exists_of_holdsForGenericStructure H hg
  refine ⟨N', ⟨H, hR, hP, fun V h₁ h₂ h₃ => ?_⟩, e, fun x => ?_⟩
  · obtain ⟨G, hG, hGd, hGJ⟩ := hg V h₁ h₂ h₃
    refine ⟨G, hG, hGd, fun J' hJ' => ?_⟩
    obtain ⟨N₁, hN₁, e₁⟩ := hGJ J' hJ'
    exact ⟨N₁, hN₁, e.symm.trans e₁⟩
  · obtain ⟨-, e', hi, -⟩ := hN'
    rw [hi, Finset.card_compl, CurveArcs.card_occupied, Fintype.card_fin]

/-- A parametrisation by the surface of the torus circle is one by the plane. -/
theorem exists_torusParametrisation_eq (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hψ : IsBorderedManifold torusCircle o ψ) :
    ∃ φ', IsBorderedStructure ((𝓡∂ 3).boundary M) φ' ∧ torusParametrisation φ' = ψ := by
  obtain ⟨φ', hc, hr, hf, hx⟩ := exists_planeMap hψ.isEmbedding_boundary.1
  have hφ' : IsBorderedStructure ((𝓡∂ 3).boundary M) φ' :=
    { hφ with
      continuous := hc
      range_eq := hr.trans hψ.isEmbedding_boundary.2
      apply_eq_iff := hf }
  refine ⟨φ', hφ', funext fun y => ?_⟩
  induction y using Quot.ind with
  | mk x => exact (torusParametrisation_mk hφ' x).trans (hx x)

/-- **The two invariants agree**: a type D structure counts holomorphic curves in the diagrams of a
parametrised manifold with torus boundary exactly when it counts polygons in the nice ones. -/
theorem isTorusCFD_iff_isCFD (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {G : Type*} [Fintype G]
    [DecidableEq G] (X : TypeD G) : IsTorusCFD φ X ↔ IsCFD ((𝓡∂ 3).boundary M) φ X := by
  constructor
  · rintro ⟨hφ, o, ψ, N, X', hM, hψ, hN, hX', e⟩
    obtain ⟨φ', hφ', rfl⟩ := exists_torusParametrisation_eq hφ hM
    exact (isCFD_iff_of_eqOn_axes hφ hφ' (eqOn_axes_of_agreeOnCores hφ' hψ) X).1
      ((isCFD_iff_isTypeDRepresentative ho hφ' X).2
        ⟨o, N, hN, CurveExistence.isHomotopyEquivalent_trans e
          (CurveExistence.isHomotopyEquivalent_symm (isHomotopyEquivalent_of_isTorusPart hX'))⟩)
  · intro h
    obtain ⟨o, N₀, hN₀, e₀⟩ := (isCFD_iff_isTypeDRepresentative ho h.1 X).1 h
    obtain ⟨N, hN, e, hc⟩ := exists_isTypeDRepresentative_card hN₀
    obtain ⟨X', hX'⟩ := exists_isTorusPart hc
    exact ⟨h.1, o, _, N, X', hN.choose_spec.1.1, agreeOnCores_torusParametrisation h.1, hN, hX',
      CurveExistence.isHomotopyEquivalent_trans e₀ (CurveExistence.isHomotopyEquivalent_trans
        (isHomotopyEquivalent_typeDPart e) (isHomotopyEquivalent_of_isTorusPart hX'))⟩

end FurtherNotions.BorderedCurves
