/-
A slide along a chart in a glued manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.GraphRun
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Pole
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Clear

/-!
# A slide along a chart

The data of a slide of one tube over another along a chart into a glued manifold, the circle piece
in such a chart, and the clearing of a segment from the new cores and infinity.

## Main definitions

* `HandleCalculus.IsChartSlide`: a tube is slid over another along the chart.

## Main results

* `HandleCalculus.IsChartSlide.core_of_mem`, `HandleCalculus.exists_circle_piece`
* `HandleCalculus.exists_clear_segment`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {Y : ClosedOrientedManifold 3} {m : ℕ}

/-- The tube `i` of `T` is slid over the tube `j` along `Ψ` and the result is `T'`: the thickened
square less a disc has the tube `j` about its hole, framed by the plane, meets the tube `i` in the
line `y = -3` with `X = 16 x`, and this runs afterwards over the graph of `slideGraph`. -/
structure IsChartSlide (T T' : Fin m → ℝ × ℂ → Y.carrier) (i j : Fin m) (Ψ : Model → Y.carrier) :
    Prop where
  /-- The tubes are different. -/
  ne : i ≠ j
  /-- The chart is a local diffeomorphism. -/
  localDiffeomorph : ∀ p ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ p
  /-- The chart is injective. -/
  injOn : InjOn Ψ slideRegion
  /-- Other tubes stay away. -/
  disjoint : ∀ l, l ≠ i → l ≠ j → Disjoint (Ψ '' slideRegion) (tubeSet T l)
  /-- Other tubes are kept. -/
  keep : ∀ l, l ≠ i → T' l = T l
  /-- The tube slid over lies about the hole. -/
  circle : ∀ s w, ‖w‖ ≤ 1 → T j (s, w) = Ψ (planeModel.symm (planarTube s w))
  /-- The tube `i` comes into the chart in its window only. -/
  window : ∀ x w, ‖w‖ ≤ 1 → T i (x, w) ∈ Ψ '' slideRegion →
    ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π)
  /-- Before and afterwards it runs over the line and over the graph. -/
  line : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
    T i (X / 16, w) = Ψ ((X, -3 + w.re / 8), w.im / 8) ∧
      T' i (X / 16, w) = Ψ ((X, slideGraph X + w.re / 8), w.im / 8)
  /-- Outside the window nothing moves. -/
  far : ∀ x w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) → T' i (x, w) = T i (x, w)

/-- The points of the unit circle lie in the region. -/
theorem circlePoint_mem_slideRegion (θ : ℝ) :
    (((cos θ, sin θ), 0) : Model) ∈ slideRegion :=
  ⟨by show 1 / 4 < cos θ ^ 2 + sin θ ^ 2; rw [cos_sq_add_sin_sq]; norm_num,
    (abs_cos_le_one θ).trans_lt (by norm_num), (abs_sin_le_one θ).trans_lt (by norm_num),
    by norm_num⟩

/-- The points of the graph of a profile lie in the region. -/
theorem graphPoint_mem_slideRegion {f : ℝ → ℝ} (hf : Profile f) {X : ℝ} (hX : |X| < 8) :
    (((X, f X), 0) : Model) ∈ slideRegion :=
  ⟨by show 1 / 4 < X ^ 2 + f X ^ 2; linarith [hf.one_lt X], hX,
    (hf.abs_lt X).trans (by norm_num), by norm_num⟩

/-- The circle, read in the model. -/
theorem planeModel_symm_planarTube_zero (θ : ℝ) :
    planeModel.symm (planarTube θ 0) = (((cos θ, sin θ), 0) : Model) := by
  simp [planeModel_symm_planarTube]

variable {T T' : Fin m → ℝ × ℂ → Y.carrier} {i j : Fin m} {Ψ : Model → Y.carrier}

/-- A core point in the chart is on the circle or on the line. -/
theorem IsChartSlide.core_of_mem (h : IsChartSlide T T' i j Ψ) (hT : IsTubes T) {l : Fin m}
    {x : ℝ} {p : Model} (hp : p ∈ slideRegion) (e : T l (x, 0) = Ψ p) :
    (l = j ∧ p = ((cos x, sin x), 0)) ∨
      (l = i ∧ ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π) ∧ p = ((X, -3), 0)) := by
  rcases eq_or_ne l j with rfl | hj
  · left
    rw [h.circle x 0 (by simp), planeModel_symm_planarTube_zero] at e
    exact ⟨rfl, (h.injOn (circlePoint_mem_slideRegion x) hp e).symm⟩
  rcases eq_or_ne l i with rfl | hi
  · obtain ⟨X, n, hX, rfl⟩ := h.window x 0 (by simp) ⟨p, hp, e.symm⟩
    rw [apply_add_int (hT.periodic _), (h.line X 0 hX (by simp)).1] at e
    refine Or.inr ⟨rfl, X, n, hX, rfl, (h.injOn ?_ hp e).symm.trans (by simp)⟩
    simpa using graphPoint_mem_slideRegion profile_line hX
  · exact absurd ⟨(x, 0), ⟨mem_univ _, by simp⟩, rfl⟩
      (disjoint_left.1 (h.disjoint l hi hj) ⟨p, hp, e.symm⟩)

/-- Near its core the planar tube is a piece in the chart, and the framing is radial. -/
theorem exists_circle_piece (Ψ : Model → Y.carrier) {K : ℝ × ℂ → Y.carrier}
    (hcirc : ∀ s w, ‖w‖ ≤ 1 → K (s, w) = Ψ (planeModel.symm (planarTube s w))) (t : ℝ) :
    ∃ P : ℝ × ℂ → Model, DifferentiableAt ℝ P (2 * π * t, 0) ∧
      P (2 * π * t, 0) = ((cos (2 * π * t), sin (2 * π * t)), 0) ∧
      K =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] Ψ ∘ P ∧
      HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ)))
        ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0) 0 := by
  let P : ℝ × ℂ → Model := fun x => (((1 + Complex.reCLM x.2 / 8) * cos x.1,
    (1 + Complex.reCLM x.2 / 8) * sin x.1), Complex.imCLM x.2 / 8)
  refine ⟨P, by fun_prop, by simp [P], ?_, ?_⟩
  · filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show ‖(0 : ℂ)‖ < 1 by simp)] with x hw
    rw [hcirc x.1 x.2 hw.le, planeModel_symm_planarTube]
    rfl
  · simp only [P, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re, Complex.ofReal_im,
      zero_div]
    have h1 := ((hasDerivAt_id' (0 : ℝ)).div_const 8).const_add 1
    refine (HasDerivAt.prodMk ?_ ?_).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simpa [div_eq_inv_mul] using h1.mul_const (cos (2 * π * t))
    · simpa [div_eq_inv_mul] using h1.mul_const (sin (2 * π * t))

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- An arc is carried over space less the link by an isotopy which fixes the neighbourhood of
given points there. -/
theorem exists_clear_segment (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {γ : ℝ → Y.carrier}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ γ (Icc a b)) {B : Set Y.carrier} (hB : IsCompact B)
    (hBext : B ⊆ exteriorImage F ψ) :
    ∃ h : Y.carrier → Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) univ h ∧
      (∃ W, IsOpen W ∧ B ⊆ W ∧ ∀ y ∈ W, h y = y) ∧ ∀ x ∈ Icc a b, h (γ x) ∈ exteriorImage F ψ := by
  obtain ⟨hfree, hcov⟩ := Detour.isOpen_exterior g
  obtain ⟨W₂, hW₂, hBW₂, hW₂C⟩ :=
    normal_exists_closure_subset hB.isClosed (isOpen_exteriorImage g) hBext
  obtain ⟨W₁, hW₁, hBW₁, hW₁₂⟩ := normal_exists_closure_subset hB.isClosed hW₂ hBW₂
  set A := γ '' Icc a b \ W₂
  have hA : IsCompact A := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).diff hW₂
  have hk : ∀ l : Option (Fin F.numComponents), ContMDiff 𝓘(ℝ) (𝓡 3) ∞
      fun t : ℝ => l.elim (ψ SphereThree.northPole) fun l => σ l (t, (0 : ℂ)) := by
    intro l
    cases l with
    | none => exact contMDiff_const
    | some l =>
      exact fun t => (g.solid_localDiffeomorph l (t, 0)).contMDiffAt.comp t
        (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)
  obtain ⟨h, hh, hhd⟩ := Canon.exists_isIsotopicToIdIn_disjoint_of_subset_curves hk
    hfree.isClosed_compl hcov (fun _ : Unit => convex_Icc a b) (γ := fun _ => γ) (fun _ => hγ) hA
    (fun x hx => mem_iUnion.2 ⟨(), hx.1⟩) (B := closure W₂) isClosed_closure.isCompact
    (disjoint_compl_right_iff_subset.2 hW₂C) (V := (closure W₁)ᶜ) isClosed_closure.isOpen_compl
    (fun x hx hx' => hx.2 (hW₁₂ hx'))
  refine ⟨h, hh.mono (subset_univ _), ⟨W₁, hW₁, hBW₁,
    fun y hy => hh.apply_of_notMem fun hV => hV (subset_closure hy)⟩, fun x hx => ?_⟩
  by_contra hxC
  refine disjoint_left.1 hhd ⟨γ x, ?_, rfl⟩ hxC
  by_cases hw : γ x ∈ W₂
  · exact Or.inl (subset_closure hw)
  · exact Or.inr ⟨⟨x, hx, rfl⟩, hw⟩

end HandleCalculus

end
