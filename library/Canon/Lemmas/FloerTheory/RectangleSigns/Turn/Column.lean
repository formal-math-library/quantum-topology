/-
The height column of the turned rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnValue
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Tail
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange

/-!
# The height column under the turn

A map of right-hand sides that acts at each point as the change between two readings carries the
height column of a rectangle to a multiple of that of the turned one, up to a value of the
linearisation at a fixed height: the difference is the value at the velocity of the displacement,
whose tail is small, so it lies in the closed range.

## Main results

* `FloerTheory.RectangleSigns.fderiv_bandExpr_scaleJet`: the stored derivative is the scaled one.
* `FloerTheory.RectangleSigns.fderiv_bandExpr_derivatives`: its values on derivatives.
* `FloerTheory.RectangleSigns.exists_column`: the height column under a change of bands.
* `FloerTheory.RectangleSigns.exists_column_turn`: **the height column**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open Punctured (IsPuncturedCoeff scaledZero scaleJet scale)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

section Expr

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {C : Finset ℝ} {U : Set (P × ℝ)}
  {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)} {b : TR.ZeroCoeff d (P × ℝ)} {w : ℝ → ℝ}

/-- The derivative of the stored expression on scaled jets is the scaled one of the classical
expression, also in the parameters. -/
theorem fderiv_bandExpr_scaleJet (hab : IsPuncturedCoeff C U ρ R a b) {x : ℝ × ℝ}
    (hx : x ∈ Punctured.puncturedStrip C) {c : P × ℝ} (hc : c ∈ U) {j : TR.Jet d}
    (hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ) (dz : P × ℝ) (v : TR.Jet d) :
    fderiv ℝ (bandExpr w a (scaledZero C b) x) (c, scaleJet (scale C x) j)
        (dz, scaleJet (scale C x) v) =
      scale C x • fderiv ℝ (bandExpr w a b x) (c, j) (dz, v) := by
  set σ := scale C x
  set L := (ContinuousLinearMap.id ℝ (P × ℝ)).prodMap (scaleJet (d := d) σ)
  have hs := (hasFDerivAt_bandExpr (w := w) hab hx (z := (c, scaleJet σ j)) hc hj).1
  have he : (fun z => σ⁻¹ • bandExpr w a (scaledZero C b) x (L z)) = bandExpr w a b x :=
    funext fun z => by
      show σ⁻¹ • bandExpr w a (scaledZero C b) x (z.1, scaleJet σ z.2) = _
      rw [bandExpr_scaleJet, inv_smul_smul₀ (Punctured.scale_spec C x).1.ne']
  have hd := (hs.hasFDerivAt.comp (c, j) L.hasFDerivAt).const_smul σ⁻¹
  rw [← he]
  rw [show fderiv ℝ (fun z => σ⁻¹ • bandExpr w a (scaledZero C b) x (L z)) (c, j) = _
    from hd.fderiv]
  simp [L, σ, smul_smul, mul_inv_cancel₀ (Punctured.scale_spec C x).1.ne']

/-- At the height itself the stored derivative on derivatives is their expression with the
coefficient there. -/
theorem fderiv_bandExpr_derivatives (hab : IsPuncturedCoeff C U ρ R a b) {x : ℝ × ℝ}
    (hx : x ∈ Punctured.puncturedStrip C) {c : P} (hc : (c, (0 : ℝ)) ∈ U) {j : TR.Jet d}
    (hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ) (q q' : Fin d → ℂ) :
    fderiv ℝ (bandExpr w a (scaledZero C b) x) ((c, 0), j) (0, (0, q, q')) =
      q + a x ((c, 0), j.1) q' := by
  obtain ⟨hd, -⟩ := hasFDerivAt_bandExpr (w := w) hab hx (z := ((c, (0 : ℝ)), j)) hc hj
  have hl : HasDerivAt (fun s : ℝ => ((c, (0 : ℝ)), j) + s • ((0 : P × ℝ), ((0, q, q') : TR.Jet d)))
      ((0 : P × ℝ), ((0, q, q') : TR.Jet d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0 : P × ℝ), ((0, q, q') : TR.Jet d))).const_add ((c, (0 : ℝ)), j)
  have hv : (fun s : ℝ => bandExpr w a (scaledZero C b) x
      (((c, (0 : ℝ)), j) + s • ((0 : P × ℝ), ((0, q, q') : TR.Jet d)))) =
      fun s => bandExpr w a (scaledZero C b) x ((c, 0), j) + s • (q + a x ((c, 0), j.1) q') :=
    funext fun s => by
      simp [bandExpr, TR.jetExpr, smul_add, Prod.smul_def]
      abel
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simp only [Function.comp_def] at h
  rw [hv] at h
  simpa using h.unique (((hasDerivAt_id (0 : ℝ)).smul_const (q + a x ((c, 0), j.1) q')).const_add
    (bandExpr w a (scaledZero C b) x ((c, 0), j)))

/-- A real multiple of the factor. -/
theorem conjAction_mul_ofReal (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) (r : ℝ)
    (v : Fin d → ℂ) : conjAction L (c * r) v = r • conjAction L c v := by
  simp [conjAction_apply, smul_sub, smul_smul, mul_comm r]

end Expr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {J : RectangleFields S d} {k : ℝ}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
  {U U' : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} {ρ ρ' R R' : ℝ}

section General

variable {J' : RectangleFields S d} {h : ℝ} {T T' : ℂ → ℂ} {κ : ℝ}

/-- The identity of the columns at a point, on stored jets. -/
theorem stored_column
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J'))
    (hU : (0, 0) ∈ U) (hU' : (0, 0) ∈ U') {ξ ξ' Δ : ℝ × ℝ → Fin d → ℂ}
    (hball : ∀ y, ξ y ∈ ball (0 : Fin d → ℂ) ρ) (hball' : ∀ y, ξ' y ∈ ball (0 : Fin d → ℂ) ρ')
    {x : ℝ × ℝ} (hxs : x ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ))
    (hys : holoMap T x ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ))
    (key : fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J') x)
        ((0, 0), classicalJet ξ' x) ((0, 1), classicalJet Δ x) =
      turnField Φ Ψ' ((x, holoMap T x), ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), ξ (holoMap T x)))
          (T' (Complex.equivRealProdCLM.symm x))
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h))
              (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (holoMap T x))
            ((0, 0), classicalJet ξ (holoMap T x)) ((0, κ), 0)))) :
    κ • turnField Φ Ψ' ((x, holoMap T x), ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), ξ (holoMap T x)))
          (changeFactor ({0, k} : Finset ℝ) ({0, h} : Finset ℝ) T T' x)
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h))
              (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (scaledZero ({0, h} : Finset ℝ)
                (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (holoMap T x))
            ((0, 0), scaleJet (scale ({0, h} : Finset ℝ) (holoMap T x))
              (classicalJet ξ (holoMap T x))) ((0, 1), 0))) -
      fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (scaledZero ({0, k} : Finset ℝ)
            (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')) x)
        ((0, 0), scaleJet (scale ({0, k} : Finset ℝ) x) (classicalJet ξ' x)) ((0, 1), 0) =
      fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (scaledZero ({0, k} : Finset ℝ)
            (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')) x)
        ((0, 0), scaleJet (scale ({0, k} : Finset ℝ) x) (classicalJet ξ' x))
        (0, (Δ x, scale ({0, k} : Finset ℝ) x • fderiv ℝ Δ x (1, 0),
          scale ({0, k} : Finset ℝ) x • fderiv ℝ Δ x (0, 1))) := by
  set σ := scale ({0, k} : Finset ℝ) x
  set σ₀ := scale ({0, h} : Finset ℝ) (holoMap T x)
  have e₁ := fderiv_bandExpr_scaleJet (w := deriv (rectangleBandWeight h)) hab hys hU
    (hball _) ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) (0 : TR.Jet d)
    (j := classicalJet ξ (holoMap T x))
  have e₂ := fderiv_bandExpr_scaleJet (w := deriv (rectangleBandWeight k)) hab' hxs hU'
    (hball' x) ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) (0 : TR.Jet d) (j := classicalJet ξ' x)
  have e₃ := fderiv_bandExpr_scaleJet (w := deriv (rectangleBandWeight k)) hab' hxs hU'
    (hball' x) (0 : EuclideanSpace ℝ (Fin 0) × ℝ) (classicalJet Δ x) (j := classicalJet ξ' x)
  rw [map_zero] at e₁ e₂
  rw [show ((Δ x, σ • fderiv ℝ Δ x (1, 0), σ • fderiv ℝ Δ x (0, 1)) : TR.Jet d) =
    scaleJet σ (classicalJet Δ x) from rfl, e₁, e₂, e₃, changeFactor, conjAction_mul_ofReal]
  have hspl : (((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)), classicalJet Δ x) =
      (((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)), (0 : TR.Jet d)) +
        ((0 : EuclideanSpace ℝ (Fin 0) × ℝ), classicalJet Δ x) := by simp
  have hκ : (((0 : EuclideanSpace ℝ (Fin 0)), κ), (0 : TR.Jet d)) =
      κ • (((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)), (0 : TR.Jet d)) := by simp
  rw [hspl, map_add, hκ, map_smul, map_smul, map_smul] at key
  have hσ : κ * (σ * Punctured.unscale ({0, h} : Finset ℝ) (holoMap T x)) * σ₀ = σ * κ := by
    linear_combination (κ * σ) *
      (Punctured.scale_spec ({0, h} : Finset ℝ) (holoMap T x)).2.2
  rw [map_smul, map_smul, map_smul, smul_smul, smul_smul, hσ, mul_smul, ← smul_sub, ← key,
    add_sub_cancel_left]

end General

/-- A zero satisfies the classical equation almost everywhere. -/
theorem ae_bandExpr_classical {h : ℝ} {hh : 1 / 5 ≤ h}
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hU : (0, 0) ∈ U) {ξ : RectangleW d hh} (hξ : ∃ r < ρ, ∀ y, ‖Punctured.rep ξ y‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (h0 : rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) = 0) :
    ∀ᵐ y ∂puncturedMeasure ({0, h} : Finset ℝ),
      bandExpr (deriv (rectangleBandWeight h))
        (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) y
        ((0, 0), classicalJet (Punctured.rep ξ) y) = 0 := by
  obtain ⟨hval, -⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) (pos_of_fifth_le hh) hab hU (ξ := ξ) hξ
  have hjet := Punctured.jet_ae_eq_fderiv ξ (hsm.of_le (by simp))
  rw [h0] at hval
  filter_upwards [hval, Lp.coeFn_zero (Fin d → ℂ) 4
    (puncturedMeasure ({0, h} : Finset ℝ)), hjet] with y h₁ h₂ h₃
  have hz := h₁.symm.trans h₂
  have h₃' : (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) y =
    scaleJet (scale ({0, h} : Finset ℝ) y) (classicalJet (Punctured.rep ξ) y) := h₃
  rw [h₃', bandExpr_scaleJet, Pi.zero_apply, smul_eq_zero] at hz
  exact hz.resolve_left (Punctured.scale_spec _ y).1.ne'

/-- The stored derivative is bounded on derivatives. -/
theorem exists_bound_derivatives {hk : 1 / 5 ≤ k}
    (hab' : IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hU' : (0, 0) ∈ U') {ξ' : RectangleW d hk}
    (hξ' : ∃ r < ρ', ∀ y, ‖Punctured.rep ξ' y‖ ≤ r) :
    ∃ M : ℝ, ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ), ∀ q q' : Fin d → ℂ,
      ‖(fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
        (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (scaledZero ({0, k} : Finset ℝ)
          (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)) x)
      ((0, 0), (ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x))
        (0, (0, q, q'))‖ ≤ M * (‖q‖ + ‖q'‖) := by
  obtain ⟨r₁, hr₁, hle'⟩ := hξ'
  have hball' : ∀ y, Punctured.rep ξ' y ∈ ball (0 : Fin d → ℂ) ρ' := fun y =>
    mem_ball_zero_iff.2 ((hle' y).trans_lt hr₁)
  obtain ⟨B, hB⟩ := hab'.bounded_lead {((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ)}
    (singleton_subset_iff.2 hU') isCompact_singleton r₁ hr₁ 0
  refine ⟨max 1 B, ?_⟩
  filter_upwards [Punctured.ae_mem_puncturedStrip ({0, k} : Finset ℝ),
    Punctured.rep_ae_eq ξ'] with x hx hr q q'
  have hj : ((ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x).1 ∈
      ball (0 : Fin d → ℂ) ρ' := hr.symm ▸ hball' x
  rw [fderiv_bandExpr_derivatives hab' hx hU' hj q q']
  have hA := hB x hx ((0, 0), Punctured.rep ξ' x)
    ⟨rfl, mem_closedBall_zero_iff.2 (hle' x)⟩
  rw [norm_iteratedFDeriv_zero] at hA
  rw [hr]
  refine (norm_add_le _ _).trans ?_
  nlinarith [ContinuousLinearMap.le_opNorm (rectangleLead k Φ'
      (fun _ : EuclideanSpace ℝ (Fin 0) => J) x ((0, 0), Punctured.rep ξ' x)) q',
    norm_nonneg q, norm_nonneg q', le_max_left (1 : ℝ) B, le_max_right (1 : ℝ) B,
    mul_le_mul_of_nonneg_right hA (norm_nonneg q')]

section General

variable {J' : RectangleFields S d} {h : ℝ} {T T' : ℂ → ℂ} {κ : ℝ}

/-- The difference of the columns is the value at the velocity. -/
theorem ae_column (hk : 1 / 5 ≤ k) (hh : 1 / 5 ≤ h)
    (hT : IsWeightChange ({0, k} : Finset ℝ) ({0, h} : Finset ℝ) T T')
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J'))
    (hU : (0, 0) ∈ U) (hU' : (0, 0) ∈ U') {ξ : RectangleW d hh} {ξ' : RectangleW d hk}
    (hξ : ∃ r < ρ, ∀ y, ‖Punctured.rep ξ y‖ ≤ r) (hξ' : ∃ r < ρ', ∀ y, ‖Punctured.rep ξ' y‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') openStrip)
    (Q : RectangleE d h →L[ℝ] RectangleE d k)
    (hQ : ∀ f : RectangleE d h, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)]
      fun x => turnField Φ Ψ' ((x, holoMap T x), Punctured.rep ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), Punctured.rep ξ (holoMap T x)))
          (changeFactor ({0, k} : Finset ℝ) ({0, h} : Finset ℝ) T T' x) (f (holoMap T x))))
    {Δ : ℝ × ℝ → Fin d → ℂ}
    (key : ∀ x ∈ openStrip, fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J') x)
        ((0, 0), classicalJet (Punctured.rep ξ') x) ((0, 1), classicalJet Δ x) =
      turnField Φ Ψ' ((x, holoMap T x), Punctured.rep ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), Punctured.rep ξ (holoMap T x)))
          (T' (Complex.equivRealProdCLM.symm x))
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h))
              (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (holoMap T x))
            ((0, 0), classicalJet (Punctured.rep ξ) (holoMap T x)) ((0, κ), 0)))) :
    ⇑(κ • Q (heightLinearization J hh Φ 0 ξ (1, 0)) -
        heightLinearization J' hk Φ' 0 ξ' (1, 0))
      =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
        (fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (scaledZero ({0, k} : Finset ℝ)
            (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')) x)
        ((0, 0), (ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x))
          (0, (Δ x, scale ({0, k} : Finset ℝ) x • fderiv ℝ Δ x (1, 0),
            scale ({0, k} : Finset ℝ) x • fderiv ℝ Δ x (0, 1))) := by
  obtain ⟨r₀, hr₀, hle⟩ := hξ
  obtain ⟨r₁, hr₁, hle'⟩ := hξ'
  have hball : ∀ y, Punctured.rep ξ y ∈ ball (0 : Fin d → ℂ) ρ := fun y =>
    mem_ball_zero_iff.2 ((hle y).trans_lt hr₀)
  have hball' : ∀ y, Punctured.rep ξ' y ∈ ball (0 : Fin d → ℂ) ρ' := fun y =>
    mem_ball_zero_iff.2 ((hle' y).trans_lt hr₁)
  obtain ⟨-, hder⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) (pos_of_fifth_le hh) hab hU (ξ := ξ) ⟨r₀, hr₀, hle⟩
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hk) (p := 4)
    (by norm_num) (by norm_num) (pos_of_fifth_le hk) hab' hU' (ξ := ξ') ⟨r₁, hr₁, hle'⟩
  have hjet := Punctured.jet_ae_eq_fderiv ξ (hsm.of_le (by simp))
  have hjet' := Punctured.jet_ae_eq_fderiv ξ' (hsm'.of_le (by simp))
  set col := heightLinearization J hh Φ 0 ξ (1, 0)
  set col' := heightLinearization J' hk Φ' 0 ξ' (1, 0)
  filter_upwards [Lp.coeFn_sub (κ • Q col) col',
    Lp.coeFn_smul κ (Q col), hQ col, hT.ae_comp (hder (0, 1) 0),
    hder' (0, 1) 0, hT.ae_comp hjet, hjet', hT.ae_comp (Lp.coeFn_zero (TR.Jet d) 4
      (puncturedMeasure ({0, h} : Finset ℝ))),
    Lp.coeFn_zero (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ)),
    Punctured.ae_mem_interior ({0, k} : Finset ℝ)] with x e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hx
  have hxo : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hx
  have ej : (ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x =
    scaleJet (scale ({0, k} : Finset ℝ) x) (classicalJet (Punctured.rep ξ') x) := e₇
  have ej₀ : (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) (holoMap T x) =
    scaleJet (scale ({0, h} : Finset ℝ) (holoMap T x))
      (classicalJet (Punctured.rep ξ) (holoMap T x)) := e₆
  have ec : col (holoMap T x) = _ := e₄
  have ec' : col' x = _ := e₅
  have hy : holoMap T x ∈ interior strip := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact hT.mapsTo (mem_interior_strip_iff.1 hx)
  have h' := stored_column hab hab' hU hU' hball hball' (Punctured.interior_strip_subset hx)
    (Punctured.interior_strip_subset hy) (key x hxo)
  rw [← ej, ← ej₀] at h'
  rw [e₁, Pi.sub_apply, e₂, Pi.smul_apply, e₃, ec, ec']
  rw [show ((0 : RectangleW d hh) : Lp (TR.Jet d) 4
      (puncturedMeasure ({0, h} : Finset ℝ))) (holoMap T x) = 0 from e₈,
    show ((0 : RectangleW d hk) : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x = 0
      from e₉]
  exact h'

/-- **The height column under a change of bands.**  The column at one height, carried along, is
the column at the other times the inverse rate, up to a value of the linearisation at the fixed
height. -/
theorem exists_column (hk : 1 / 5 ≤ k) (hh : 1 / 5 ≤ h)
    (hT : IsWeightChange ({0, k} : Finset ℝ) ({0, h} : Finset ℝ) T T')
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J'))
    (hU : (0, 0) ∈ U) (hU' : (0, 0) ∈ U') {ξ : RectangleW d hh} {ξ' : RectangleW d hk}
    (hξ : ∃ r < ρ, ∀ y, ‖Punctured.rep ξ y‖ ≤ r) (hξ' : ∃ r < ρ', ∀ y, ‖Punctured.rep ξ' y‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') openStrip)
    (hclosed : IsClosed (range (sliceLinearization J' hk Φ' 0 ξ')))
    (Q : RectangleE d h →L[ℝ] RectangleE d k)
    (hQ : ∀ f : RectangleE d h, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)]
      fun x => turnField Φ Ψ' ((x, holoMap T x), Punctured.rep ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), Punctured.rep ξ (holoMap T x)))
          (changeFactor ({0, k} : Finset ℝ) ({0, h} : Finset ℝ) T T' x) (f (holoMap T x))))
    {Δ : ℝ × ℝ → Fin d → ℂ}
    (hΔ : ContDiffOn ℝ 1 Δ (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hedge : ∀ x ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ), x.1 = 0 ∨ x.1 = 1 →
      Δ x ∈ CR.realSubspace d)
    (hκ : κ ≠ 0)
    (key : ∀ x ∈ openStrip, fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
          (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J') x)
        ((0, 0), classicalJet (Punctured.rep ξ') x) ((0, 1), classicalJet Δ x) =
      turnField Φ Ψ' ((x, holoMap T x), Punctured.rep ξ (holoMap T x))
        (conjAction (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap T x) ((0, 0), Punctured.rep ξ (holoMap T x)))
          (T' (Complex.equivRealProdCLM.symm x))
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h))
              (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (holoMap T x))
            ((0, 0), classicalJet (Punctured.rep ξ) (holoMap T x)) ((0, κ), 0))))
    {g : ℝ × ℝ → ℝ} (hg : MemLp g 4 (puncturedMeasure ({0, k} : Finset ℝ))) {N₀ : ℝ}
    (hg' : ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ), (N₀ ≤ |x.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ),
      cornerSize c (Complex.equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * N₀))) → ‖Δ x‖ ≤ g x) :
    ∃ w : RectangleW d hk, Q (heightLinearization J hh Φ 0 ξ (1, 0)) =
      heightLinearization J' hk Φ' 0 ξ' (κ⁻¹, w) := by
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hk) (p := 4)
    (by norm_num) (by norm_num) (pos_of_fifth_le hk) hab' hU' (ξ := ξ') hξ'
  obtain ⟨M, hM⟩ := exists_bound_derivatives hab' hU' hξ'
  have hr := ae_column hk hh hT hab hab' hU hU' hξ hξ' hsm hsm' Q hQ key
  set F : ℝ × ℝ → TR.Jet d →L[ℝ] (Fin d → ℂ) := fun x =>
    (fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
        (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
        (scaledZero ({0, k} : Finset ℝ)
          (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')) x)
      ((0, 0), (ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) (TR.Jet d))
  obtain ⟨w, hw⟩ := mem_range_of_tail (by norm_num)
    (sliceLinearization J' hk Φ' 0 ξ') hclosed (F := fun x => (F x).toLinearMap)
    (fun η => hder' (0, 0) η) hM hΔ hedge hr hg hg'
  refine ⟨κ⁻¹ • w, ?_⟩
  rw [show ((κ⁻¹, κ⁻¹ • w) : ℝ × RectangleW d hk) =
      κ⁻¹ • ((1 : ℝ), (0 : RectangleW d hk)) + κ⁻¹ • ((0 : ℝ), w) by
    simp, map_add, map_smul, map_smul]
  rw [show heightLinearization J' hk Φ' 0 ξ' (0, w) =
      _ from hw, smul_sub, smul_smul]
  simp [hκ]

end General

/-- **The height column under the turn.**  The column at the dual height, carried along, is the
column of the turned reading times minus the inverse rate, up to a value of the linearisation at
the fixed height. -/
theorem exists_column_turn (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff ({0, dualHeight k} : Finset ℝ) U ρ R
      (rectangleLead (dualHeight k) Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero (dualHeight k) Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => turnedFamily J)
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => turnedFamily J))
    (hU : (0, 0) ∈ U) (hU' : (0, 0) ∈ U') {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}
    (hξ : ∃ r < ρ, ∀ y, ‖Punctured.rep ξ y‖ ≤ r) (hξ' : ∃ r < ρ', ∀ y, ‖Punctured.rep ξ' y‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') openStrip)
    (hV : ∀ y ∈ openStrip, (y, Punctured.rep ξ y) ∈ V)
    (hV' : ∀ y ∈ openStrip, (y, Punctured.rep ξ' y) ∈ V')
    (heq : ∀ y ∈ openStrip, Φ' (y, Punctured.rep ξ' y) =
      Φ (holoMap (turnStrip k) y, Punctured.rep ξ (holoMap (turnStrip k) y)))
    (h0 : rectangleEquation (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, 0), ξ) = 0)
    (hclosed : IsClosed (range (sliceLinearization (turnedFamily J) hk Φ' 0 ξ')))
    (Q : RectangleE d (dualHeight k) →L[ℝ] RectangleE d k)
    (hQ : ∀ f : RectangleE d (dualHeight k), ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)]
      fun x => turnField Φ Ψ'
        ((x, holoMap (turnStrip k) x), Punctured.rep ξ (holoMap (turnStrip k) x))
        (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap (turnStrip k) x) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) x)))
          (changeFactor ({0, k} : Finset ℝ) ({0, dualHeight k} : Finset ℝ) (turnStrip k)
            (turnDeriv k) x) (f (holoMap (turnStrip k) x))))
    {Δ : ℝ × ℝ → Fin d → ℂ}
    (hΔ : ContDiffOn ℝ 1 Δ (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hedge : ∀ x ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ), x.1 = 0 ∨ x.1 = 1 →
      Δ x ∈ CR.realSubspace d)
    (hvel : EqOn Δ (fun z => fderiv ℝ
      (fun z' => turnTransition Φ' Ψ' ((z, z'), Punctured.rep ξ' z')) z (turnShift k z)) openStrip)
    {g : ℝ × ℝ → ℝ} (hg : MemLp g 4 (puncturedMeasure ({0, k} : Finset ℝ))) {N₀ : ℝ}
    (hg' : ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ), (N₀ ≤ |x.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ),
      cornerSize c (Complex.equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * N₀))) → ‖Δ x‖ ≤ g x) :
    ∃ w : RectangleW d hk, Q (heightLinearization J hk' Φ 0 ξ (1, 0)) =
      heightLinearization (turnedFamily J) hk Φ' 0 ξ' (-(turnRate k)⁻¹, w) := by
  obtain ⟨r₀, hr₀, hle⟩ := hξ
  obtain ⟨r₁, hr₁, hle'⟩ := hξ'
  have hball : ∀ y, Punctured.rep ξ y ∈ ball (0 : Fin d → ℂ) ρ := fun y =>
    mem_ball_zero_iff.2 ((hle y).trans_lt hr₀)
  have h0' := fun y hy => bandExpr_eq_zero_of_ae hab hU hsm (fun y _ => hball y)
    (ae_bandExpr_classical hab hU ⟨r₀, hr₀, hle⟩ hsm h0) (y := y) hy
  have hk0 := pos_of_fifth_le hk
  rw [← inv_neg]
  refine exists_column hk hk' (isWeightChange_turnStrip hk0) hab hab' hU hU' ⟨r₀, hr₀, hle⟩
    ⟨r₁, hr₁, hle'⟩ hsm hsm' hclosed Q hQ hΔ hedge (neg_ne_zero.2 (turnRate_pos hk0).ne')
    (fun x hx => ?_) hg hg'
  have key := fderiv_bandExpr_turned hk0 hf hf' (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
    hab hab' hU hU' hsm (fun y _ => hball y)
    (fun y _ => mem_ball_zero_iff.2 ((hle' y).trans_lt hr₁))
    hV hV' heq h0' hx
  have e := hvel.eventuallyEq_of_mem (isOpen_openStrip.mem_nhds hx)
  rw [classicalJet, classicalJet, ← e.eq_of_nhds, ← e.fderiv_eq] at key
  exact key

end FloerTheory.RectangleSigns

end
