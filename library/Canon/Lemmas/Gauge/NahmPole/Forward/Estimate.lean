/-
The forward estimate of the linearisation at a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.Localise
import Canon.Lemmas.Gauge.NahmPole.Forward.Global
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole

/-!
# The forward estimate at a Nahm pole

Below suitable bounds on the normal coordinate in the boxes of a pole cover, the linearisation on
an adapted atlas and a compact operator bound the norm of `y^λ H¹₀` for `λ` in `(-1/2, 3/2)`: at
the pole by the collar inequality, in the interior by that of a system of Dirac type.

## Main results

* `KapustinWitten.exists_forward_estimate_of_model`: the estimate from the pole model.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {t : Fin 3 → 𝔸} {lam : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {cl : Fin 3 → V →ₗ[ℝ] V}

omit [CompactSpace W] [CompleteSpace 𝔸] in
/-- The coefficients of a gauged coframe are bounded on compact sets of coordinates in the chart,
with the derivatives of the reading. -/
theorem IsGaugedCoframe.exists_bound {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸} (h : IsGaugedCoframe g φ G e u v)
    (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) {L : Set Coord} (hL : IsCompact L)
    (hLd : L ∩ {z | 0 ≤ z 3} ⊆ domain φ) :
    ∃ B, ∀ z ∈ L ∩ {z | 0 < z 3}, ‖frameReading e u v proj z‖ ≤ B ∧
      ‖frameField e u v inc z‖ ≤ B ∧ ‖frameValueInv e u v proj z‖ ≤ B ∧
      ∀ μ : Fin 4, ‖frameSymbol (V := V) e μ z‖ ≤ B ∧
        ‖fderiv ℝ (frameReading e u v proj) z (Pi.single μ 1)‖ ≤ B := by
  obtain ⟨hM, hN, -, hI⟩ := h.contDiffOn_frame inc proj
  have hK : IsCompact (L ∩ {z | 0 ≤ z 3}) :=
    hL.inter_right (isClosed_le continuous_const (continuous_apply 3))
  obtain ⟨B₁, h₁⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hLd)
  obtain ⟨B₂, h₂⟩ := hK.exists_bound_of_continuousOn (hM.continuousOn.mono hLd)
  obtain ⟨B₃, h₃⟩ := hK.exists_bound_of_continuousOn (hI.continuousOn.mono hLd)
  obtain ⟨B₄, h₄⟩ := hK.exists_bound_of_continuousOn (f := fun z μ => frameSymbol (V := V) e μ z)
    (continuousOn_pi.2 fun μ => (h.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono hLd)
  obtain ⟨B₅, h₅⟩ := hK.exists_bound_of_continuousOn
    (f := fun z (μ : Fin 4) =>
      fderivWithin ℝ (frameReading e u v proj) (domain φ) z (Pi.single μ 1))
    (continuousOn_pi.2 fun μ => ((hN.continuousOn_fderivWithin (uniqueDiffOn_domain φ)
      (by simp)).clm_apply continuousOn_const).mono hLd)
  refine ⟨max (max B₁ B₂) (max B₃ (max B₄ B₅)), fun z hz => ?_⟩
  have hzK : z ∈ L ∩ {z | 0 ≤ z 3} := ⟨hz.1, show (0 : ℝ) ≤ z 3 from le_of_lt hz.2⟩
  refine ⟨(h₁ z hzK).trans (le_max_of_le_left (le_max_left _ _)),
    (h₂ z hzK).trans (le_max_of_le_left (le_max_right _ _)),
    (h₃ z hzK).trans (le_max_of_le_right (le_max_left _ _)), fun μ => ⟨?_, ?_⟩⟩
  · exact ((norm_le_pi_norm (fun μ => frameSymbol (V := V) e μ z) μ).trans (h₄ z hzK)).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · rw [← fderivWithin_of_mem_nhds (mem_of_superset
      ((isOpen_domain_inter_pos φ).mem_nhds ⟨hLd hzK, hz.2⟩) inter_subset_left)]
    exact ((norm_le_pi_norm (fun μ : Fin 4 =>
      fderivWithin ℝ (frameReading e u v proj) (domain φ) z (Pi.single μ 1)) μ).trans
      (h₅ z hzK)).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-- **The forward estimate from the pole model.**  The weight is free where no chart meets the
boundary. -/
theorem exists_forward_estimate_of_model
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) ≃L[ℝ] H)
    (Q : PoleCover g o t F) (hlam : Fin Q.size → lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    ∃ δ₀ : Fin Q.size → ℝ, (∀ j, 0 < δ₀ j) ∧ ∀ δ : Fin Q.size → ℝ, (∀ j, δ j ≤ δ₀ j) →
      ∀ (A : AdaptedAtlas Q δ) (T : EdgeSobolev A.atlas lam →L[ℝ] EdgeLebesgue A.atlas (lam - 1)),
        IsLinearisationOn g F T →
        ∃ K : EdgeSobolev A.atlas lam →L[ℝ] (Fin A.atlas.size → Lp H 2 (volume : Measure Coord)),
          IsCompactOperator K ∧ ∃ C : ℝ, ∀ f, ‖f‖ ≤ C * (‖T f‖ + ‖K f‖) := by
  have hlam' : ∀ _ : Fin Q.size, |lam - 1 / 2| < 1 := fun j =>
    abs_lt.2 ⟨by linarith [(hlam j).1], by linarith [(hlam j).2]⟩
  choose e u v he a Γ c₀ C hd _ _ hc₀ hpos hsys using fun j =>
    (Q.isPoleChart j).exists_poleSystem (inc := inc) (proj := proj) (Q.isCompact_box j)
      (Q.box_subset j) (Q.init_box_subset j) hproj hcl hskew htr hC
  choose δ₁ hδ₁ η hη hcollar using fun j => IsBlockSystem.exists_collar_estimate
    (o := o) (g := g) (Fl := F) (lam := lam) (hd j) (Q.isCompact_box j) (hc₀ j) (hpos j) (hlam' j)
  choose δ₂ hδ₂ hrem using fun j => exists_remainder_le_div Q.pos (C j) (hη j)
  refine ⟨fun j => min (δ₁ j) (δ₂ j), fun j => lt_min (hδ₁ j) (hδ₂ j), fun δ hδ A T hT => ?_⟩
  set S : Fin A.atlas.size → Set Coord := fun c =>
    coords (A.atlas.chart c) '' closure (A.smallCore c)
  have hS : ∀ c, IsCompact (S c) := fun c =>
    isClosed_closure.isCompact.image_of_continuousOn ((continuousOn_coords _).mono
      ((A.closure_smallCore_subset c).trans
        (subset_closure.trans (A.atlas.closure_core_subset c))))
  have hSW : ∀ c, S c ⊆ A.window c := fun c => by
    rintro _ ⟨x, hx, rfl⟩
    exact ((A.core_eq c) ▸ A.closure_smallCore_subset c hx).2
  refine EdgeSobolev.exists_norm_le_of_hasLocalEstimate L (fun c => (hS c).measurableSet)
    (fun d z hz => ?_) fun c => ?_
  · obtain ⟨c, hc⟩ := A.exists_mem_smallCore (param (A.atlas.chart d) z)
    exact ⟨c, A.closure_smallCore_subset c (subset_closure hc),
      ⟨_, subset_closure hc, rfl⟩⟩
  have hwin : A.window c ∩ {z | 0 < z 3} ⊆ A.atlas.region c := (A.region_eq c).ge
  have hRd : A.atlas.region c ⊆ domain (A.atlas.chart c) := fun z hz => hz.1.1
  rcases A.pole_or_interior c with ⟨j, hch, htv, hbox, hwj⟩ | ⟨hbd, hdpos, -, -⟩
  · have hj := he j
    have hj' := hsys j
    rw [← hch] at hj
    rw [← hch, ← htv, ← hbox] at hj'
    have hbj : A.window c ⊆ A.box c := (A.window_subset c).trans interior_subset
    refine hcollar j (hj.isBlockSystem F hinc hproj hlie) hT (A.window c) (A.isOpen_window c)
      (hbox ▸ hbj) (fun z hz => lt_of_lt_of_le (show z 3 < δ j from hwj hz)
        ((hδ j).trans (min_le_left _ _))) hwin ?_ (fun z hz => ?_) (S c) (hSW c) (hS c)
    · exact fun K hK hKc => hj.exists_bound inc proj hKc fun z hz =>
        A.mem_domain_of_mem_window (hK hz.1) hz.2
    · obtain ⟨h3, hi, hz'⟩ := hj' z (hbj hz.1) hz.2
      exact ⟨h3, hi, hz'.trans (hrem j _ hz.2 (lt_of_lt_of_le (show z 3 < δ j from hwj hz.1)
        ((hδ j).trans (min_le_right _ _))))⟩
  · obtain ⟨e', he'⟩ := exists_isGaugedCoframe (G := G) g (A.atlas.isOrientedChart c)
    exact (he'.isBlockSystem F hinc hproj hlie).exists_interior_estimate hT
      (Γ := fun μ ν z => (gram g (A.atlas.chart c) z)⁻¹ μ ν)
      (fun μ ν => (contDiffOn_gram_inv g (A.atlas.isOrientedChart c) μ ν).mono hRd)
      (fun μ ν z hz p q => he'.inner_frameSymbol_add (hRd hz) μ ν p q)
      (fun z hz p hp => he'.sum_gram_inv_pos (hRd hz) hp) (hS c)
      fun z hz => hwin ⟨hSW c hz,
        hdpos z (hbd (interior_subset (A.window_subset c (hSW c hz))))⟩

end KapustinWitten

end
