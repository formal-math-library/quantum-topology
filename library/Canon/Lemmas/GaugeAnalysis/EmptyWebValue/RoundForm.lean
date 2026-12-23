/-
The contact form of the round metric on the bifold of the empty web.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ContactForm
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves

/-!
# The contact form of the round metric

The group which acts on the unit sphere of the pairs of complex numbers changes signs, so the
contact form of the Hopf fibration descends to the bifold of the empty web.

## Main result

* `GaugeAnalysis.EmptyWebValue.exists_isContactForm_roundMetric`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold Module InstantonWeb GaugeAnalysis.WebAtlas GaugeAnalysis.EmptyWebFlat
open FurtherProofs
open FurtherProofs.Orbifold (IsContactForm isContactForm_of_skew)
open FurtherProofs.Orbifold.Official (Bifold Over exists_isLift_move metricFrame)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [FurtherProofs.Orbifold.OrbifoldSpace I X] {n : ℕ} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {J : W →ₗ[ℝ] W}

/-- The form of a map to a sphere is invariant under moves which change the map by an isometry. -/
theorem hopfForm_move {T : FurtherProofs.Orbifold.MetricFrame I X n} {f : Cover I X → W}
    (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) {m : Move I X} {y : Cover I X} (h : IsMatched m y)
    {L : W ≃ₗᵢ[ℝ] W} (hL : f ∘ move m =ᶠ[𝓝 y] L ∘ f) (hJ : ∀ p, J (L p) = L (J p)) :
    hopfForm T.cover J f (move m y) = hopfForm T.cover J f y := by
  have hd (i : Fin n) : frameDeriv T.cover.frame i f (move m y) =
      L (frameDeriv T.cover.frame i f y) := by
    have h1 := mfderiv_comp y (hf.mdifferentiable (by simp) (move m y))
      (((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds h.1)).mdifferentiableAt (by simp))
    have h2 := ((hasMFDerivAt_iff_hasFDerivAt.2
      L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp y
        (hf.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv
    have h3 := (h1.symm.trans hL.mfderiv_eq).trans h2
    rw [frameDeriv, ← T.mfderiv_frame i h]
    exact congrArg (fun l : TangentSpace I y →L[ℝ] W => l (T.cover.frame i y)) h3
  have h0 : f (move m y) = L (f y) := hL.self_of_nhds
  refine PiLp.ext fun i => ?_
  show ⟪J (f (move m y)), frameDeriv T.cover.frame i f (move m y)⟫ = _
  rw [hd, h0, hJ, L.inner_map_map]
  rfl

/-- **The form of a map to the three-sphere** which moves change by isometries descends to a contact
form of the orbifold. -/
theorem exists_isContactForm [I.Boundaryless]
    {T : FurtherProofs.Orbifold.MetricFrame I X 3} [FiniteDimensional ℝ W] (hW : finrank ℝ W = 4)
    {f : Cover I X → W} (hf : IsSphereImmersion T.cover f) (hJ : ∀ p, ⟪J p, p⟫ = 0)
    (hn : ∀ p, ‖J p‖ = ‖p‖) (hm : ∀ m, ∀ y ∈ (move m : OpenPartialHomeomorph (Cover I X) _).source,
      ∃ L : W ≃ₗᵢ[ℝ] W, f ∘ move m =ᶠ[𝓝 y] L ∘ f ∧ ∀ p, J (L p) = L (J p)) :
    ∃ v s, IsContactForm T v s := by
  set v : X → PiLp 2 fun _ : Fin 3 => ℝ := fun x => hopfForm T.cover J f (lift x)
  have hv : v ∘ proj = hopfForm T.cover J f := funext fun y => by
    obtain ⟨L, hL, hJL⟩ := hm (base y) _ (isMatched_base y).1
    have h1 := hopfForm_move (T := T) hf.contMDiff (isMatched_base y) hL hJL
    rw [move_base] at h1
    exact h1.symm
  have hs (p q : W) : ⟪J p, q⟫ = -⟪J q, p⟫ := by
    have h1 := hJ (p + q)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hJ, hJ] at h1
    linarith
  have hd (i j : Fin 3) (x : X) : (Orbifold.MetricBundle.trivial T ℝ).forms.deriv i v x j =
      ⟪J (frameDeriv T.cover.frame i f (lift x)), frameDeriv T.cover.frame j f (lift x)⟫ := by
    refine Eq.trans ?_ (hf.deriv_hopfForm hW hJ i j (lift x))
    rw [← hv]
    rfl
  refine ⟨v, _, isContactForm_of_skew ?_ (fun x => hf.norm_hopfForm hW hJ hn _) fun i j x => ?_⟩
  · show (InstantonKnot.MetricBundle.trivial T.cover ℝ).forms.IsSmooth (v ∘ proj)
    rw [hv]
    exact hf.isSmooth_hopfForm J
  · rw [hd, hd, hs]

end Descent

/-- The multiplication of pairs by the imaginary unit. -/
def turnPair : Pairs →ₗ[ℝ] Pairs where
  toFun p := Complex.I • p
  map_add' := smul_add _
  map_smul' _ _ := smul_comm _ _ _

theorem inner_turnPair (p : Pairs) : ⟪turnPair p, p⟫ = 0 := by
  have h (z : ℂ) : ⟪Complex.I * z, z⟫ = 0 := by
    rw [Complex.inner]
    simp
    ring
  exact (WithLp.prod_inner_apply _ _).trans
    ((congrArg₂ (· + ·) (h p.fst) (h p.snd)).trans (add_zero 0))

theorem norm_turnPair (p : Pairs) : ‖turnPair p‖ = ‖p‖ :=
  (norm_smul _ _).trans (by simp)

theorem turnPair_signPair (a b : Bool) (p : Pairs) :
    turnPair (signPair a b p) = signPair a b (turnPair p) := by
  have h (a : Bool) (z : ℂ) : Complex.I * signLine a z = signLine a (Complex.I * z) := by
    cases a <;> simp [signLine]
  exact WithLp.ofLp_injective 2 (Prod.ext (h a _) (h b _))

variable {r : ℝ} {hr : 0 < r}

/-- Moves change the map to the sphere by signs. -/
theorem exists_spherePoint_move (m : Move 𝓘(ℝ, Coord 3) (Bifold (flatAtlas hr)))
    {y : Over (flatAtlas hr)} (hy : y ∈ (move m).source) :
    ∃ a b, spherePoint ∘ move m =ᶠ[𝓝 y] signPair a b ∘ spherePoint := by
  obtain ⟨U, ψ, hl, hyU, hψ⟩ := exists_isLift_move hy
  obtain ⟨a, b, h⟩ := exists_signPair hr hl hyU
  refine ⟨a, b, ?_⟩
  have hc := (Over.contMDiff_coord (A := flatAtlas hr)).continuous.continuousAt (x := y)
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl, hc.eventually h,
    hc.eventually (hl.1.mem_nhds hyU)] with z (hz : z.index = y.index) h1 hzU
  have h2 := hψ _ hzU
  rw [← hz, Over.mk_coord] at h2
  rw [Function.comp_apply, Function.comp_apply, h2.2, spherePoint, Over.index_mk,
    Over.coord_mk (hl.2.2.1 hzU), h1, spherePoint, hz]

/-- **The contact form of the round metric.** -/
theorem exists_isContactForm_roundMetric (ho : (flatAtlas hr).IsOriented) :
    ∃ v s, IsContactForm (metricFrame (roundMetric hr) ho convex_band) v s :=
  exists_isContactForm ((WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq.trans (by simp))
    (isSphereImmersion_spherePoint ho) inner_turnPair norm_turnPair fun m y hy =>
      let ⟨a, b, h⟩ := exists_spherePoint_move m hy
      ⟨signPair a b, h, turnPair_signPair a b⟩

end GaugeAnalysis.EmptyWebValue

end
