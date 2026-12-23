/-
Connected sums with a decreasing parameter, marked by the surface of a model.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingMarking
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.StretchFlow

/-!
# Marked connected sums

The connected sums of a surface with a torus along discs of decreasing size are marked by the
surface of one model: the disc of the first summand is stretched, and the torus is mapped by one
diffeomorphism.  They are a smooth family of surfaces.

## Main result

* `FurtherProofs.FloerNaturality.exists_markedSums`: the smooth family.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {R : Ioo (0 : ℝ) (1 / 4) → Type}
  [∀ ε, TopologicalSpace (R ε)] [∀ ε, ChartedSpace ℂ (R ε)] [∀ ε, RiemannSurface (R ε)]
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ}
  {e₁ : ∀ ε, OpenPartialHomeomorph S (R ε)} {e₂ : ∀ ε, OpenPartialHomeomorph T (R ε)}

/-- **The connected sums with parameters between `l / 48` and `ε`** are a smooth family of surfaces
marked by the model of size `l`. -/
theorem exists_markedSums (hp : ∀ ε : Ioo (0 : ℝ) (1 / 4), IsPlumbing z w ε (e₁ ε) (e₂ ε))
    (hz : closedBall 0 1 ⊆ z.target) (hw : closedBall 0 1 ⊆ w.target)
    {c c₀ : BoundaryCoordinates S 1} {l : ℝ} (hc : IsShrunkCoordinate c c₀ l)
    (hs₀ : (c₀.coord 0).source = z.symm '' ball 0 1)
    (hc₀ : ∀ x ∈ (c₀.coord 0).source, c₀.coord 0 x = 4 * z x)
    {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} (hψ : IsOrientationPreservingOn ψ univ)
    (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = w.symm ζ)
    {ε : Ioo (0 : ℝ) (1 / 4)} (hl : l ≤ 48 * ε) :
    ∃ (ε' : ℝ → Ioo (0 : ℝ) (1 / 4))
      (h : ∀ t, ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R (ε' t)),
      (ε' 0 : ℝ) = l / 48 ∧ ε' 1 = ε ∧ (∀ t, ε' t ≤ ε) ∧
      (∀ t, IsOrientationPreservingOn (h t) univ) ∧ IsSurfaceFamily univ h ∧
      (∀ t, ∀ x ∉ z.symm '' ball 0 1, h t (oldMap c x) = e₁ (ε' t) x) ∧
      (∀ t y, 3 / 4 < ‖centredLift y‖ →
        ψ y ∈ (e₂ (ε' t)).source ∧ h t (newMap c y) = e₂ (ε' t) (ψ y)) ∧
      ∀ x ∈ (oldMap c).source, x ∈ (e₁ (ε' 0)).source ∧ h 0 (oldMap c x) = e₁ (ε' 0) x := by
  obtain ⟨ε, hε0, hε4⟩ := ε
  simp only at hl
  have hl0 := hc.pos
  -- the factors
  set κ := Real.log (48 * ε / l) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg ((one_le_div hl0).2 hl)
  set τ : ℝ → ℝ := fun t => Real.smoothTransition t * κ with hτ
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => mul_nonneg (Real.smoothTransition.nonneg t) hκ0
  have hτ00 : τ 0 = 0 := by rw [hτ]; simp
  have hτκ : ∀ t, τ t ≤ κ := fun t =>
    mul_le_of_le_one_left hκ0 (Real.smoothTransition.le_one t)
  have hexp : Real.exp κ = 48 * ε / l := Real.exp_log (by positivity)
  have hle : ∀ t, l * Real.exp (τ t) / 48 ≤ ε := fun t => by
    have h1 := Real.exp_le_exp.2 (hτκ t)
    rw [hexp, le_div_iff₀ hl0] at h1
    linarith
  set ε' : ℝ → Ioo (0 : ℝ) (1 / 4) := fun t =>
    ⟨l * Real.exp (τ t) / 48, by positivity, (hle t).trans_lt hε4⟩ with hε'
  -- the stretches
  obtain ⟨φ, r, hadd, hφs, hfix, -, hmem, hφa, hφo⟩ := exists_stretchFlow c₀ hc.target₀
    (a := 8 * ε + 2) (b := 4 * ε + 3) (by linarith) (by linarith) (by linarith)
  have hφ0 : ∀ x, φ 0 x = x := fun x => (φ 0).injective (by
    have := hadd 0 0 x
    rw [add_zero] at this
    exact this.symm)
  have hz4 : ∀ u ∈ ball (0 : ℂ) 1, z.symm u ∈ (c₀.coord 0).source ∧
      c₀.coord 0 (z.symm u) = 4 * u := fun u hu => by
    have h1 : z.symm u ∈ (c₀.coord 0).source := hs₀ ▸ mem_image_of_mem _ hu
    exact ⟨h1, by rw [hc₀ _ h1, z.right_inv (hz (ball_subset_closedBall hu))]⟩
  have hsz : ∀ t, ∀ v ∈ closedBall (0 : ℂ) (l / 12),
      φ (-τ t) (z.symm v) = z.symm (Real.exp (τ t) * v) := fun t v hv => by
    have hv' := mem_closedBall_zero_iff.1 hv
    have hn : ‖(Real.exp (τ t) : ℂ) * v‖ ≤ 4 * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hle t, Real.exp_pos (τ t)]
    obtain ⟨h1, h2⟩ := hz4 _ (mem_ball_zero_iff.2 (hn.trans_lt (by linarith)))
    have h3 := hφa (τ t) (hτ0 t) _ h1 (by
      rw [h2, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      linarith)
    obtain ⟨u, hu, hu'⟩ : φ (τ t) (z.symm (Real.exp (τ t) * v)) ∈ z.symm '' ball 0 1 :=
      hs₀ ▸ (hmem (τ t) _ h1).1
    have h4 : u = v := by
      rw [← hu', (hz4 u hu).2, h2, Real.exp_neg, Complex.ofReal_inv] at h3
      have h5 : (Real.exp (τ t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      field_simp at h3
      exact h3
    rw [← h4, hu', ← hadd, neg_add_cancel, hφ0, h4]
  choose h ho hold hnew using fun t => exists_plumbingMarking (hp (ε' t)) hz hw (ε' t).2
    (Real.one_le_exp (hτ0 t)) (by rw [hε']; ring) hc hs₀ hc₀ hψ hψw (hφo (-τ t)) (hsz t)
  have hss : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => φ (-τ p.1) p.2 :=
    hφs.comp ((((Real.smoothTransition.contDiff.mul contDiff_const).neg.contMDiff).comp
      contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨ε', h, ?_, ?_, hle, ho, isSurfaceFamily_of_parts hc.target (fun t => (hp (ε' t)).2.2.1)
    (fun t => (hp (ε' t)).2.2.2.1) ((MarkedSurface.isSurfaceFamily_refl univ).precomp
      hss.contMDiffOn fun t _ => hφo _) hψ ho hold hnew, fun t x hx => ?_, hnew, fun x hx => ?_⟩
  · show l * Real.exp (τ 0) / 48 = l / 48
    rw [hτ00, Real.exp_zero, mul_one]
  · refine Subtype.ext ?_
    show l * Real.exp (Real.smoothTransition 1 * κ) / 48 = ε
    rw [Real.smoothTransition.one, one_mul, hexp]
    field_simp
  · have h1 : x ∈ (oldMap c).source := by
      rw [oldMap_source_of_shrunk hz hc hs₀ hc₀]
      exact fun hn => hx (image_mono (closedBall_subset_ball (by linarith [hc.le_one])) hn)
    rw [(hold t x h1).2, hfix _ x (Or.inl (hs₀ ▸ hx))]
  · have h1 := hold 0 x hx
    rwa [hτ00, neg_zero, hφ0] at h1

end FurtherProofs.FloerNaturality
