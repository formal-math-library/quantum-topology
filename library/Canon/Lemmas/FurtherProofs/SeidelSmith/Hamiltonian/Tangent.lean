/-
Tangent spaces of regular fibres and derivatives of maps of them.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre

/-!
# Tangent spaces of regular fibres

The tangent space of a regular fibre is the kernel of the derivative of its equation, and the
derivative within the fibre of a map, applied to tangent vectors, is that of any smooth extension.

## Main results

* `SeidelSmith.IsRegularFibre.mem_tangent_iff`: the tangent space.
* `SeidelSmith.IsRegularFibre.isSymplecticSubmanifold`: regular fibres are symplectic submanifolds.
* `SeidelSmith.IsRegularFibre.fderivWithin_apply`: derivatives within the fibre.
* `SeidelSmith.IsRegularFibre.exists_extension`: maps that are smooth on the fibre, with a
  parameter, extend to smooth maps.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- The tangent cone of a regular fibre is the kernel of the derivative. -/
theorem mem_tangentConeAt_iff {y v : E} (hy : y ∈ Y) :
    v ∈ tangentConeAt ℝ Y y ↔ fderiv ℂ G y v = 0 := by
  have hGy := (h.mem_iff y).1 hy
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have h1 : HasFDerivWithinAt G (fderiv ℝ G y) Y y :=
      (h.contDiff.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
    have h2 : HasFDerivWithinAt G (0 : E →L[ℝ] W) Y y :=
      (hasFDerivWithinAt_const (0 : W) y Y).congr (fun z hz => (h.mem_iff z).1 hz) hGy
    have h3 := h1.unique_on h2 hv
    rwa [h.fderiv_real] at h3
  · obtain ⟨R, hR⟩ := h.exists_rightInverse hGy
    have := FiniteDimensional.complete ℂ E
    obtain ⟨U, r, hU, hyU, hr, hr0, hr1, hr'⟩ := exists_localRetraction h.contDiff hGy hR
    have h1 : HasFDerivWithinAt r (fderiv ℝ r y) U y :=
      ((hr.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have h2 : fderiv ℝ r y v ∈ tangentConeAt ℝ (r '' U) (r y) := h1.mapsTo_tangent_cone (by
      rw [tangentConeAt_of_mem_nhds (hU.mem_nhds hyU)]
      exact mem_univ v)
    rw [hr', h.fderiv_real, hr1 y hyU hGy] at h2
    refine tangentConeAt_mono (s := r '' U)
      (image_subset_iff.2 fun z hz => (h.mem_iff _).2 (hr0 z hz)) ?_
    simpa [hv] using h2

/-- The tangent space of a regular fibre is the kernel of the derivative. -/
theorem mem_tangent_iff {y v : E} (hy : y ∈ Y) : v ∈ tangent Y y ↔ fderiv ℂ G y v = 0 := by
  have h1 : tangentConeAt ℝ Y y = ((fderiv ℂ G y).ker.restrictScalars ℝ : Submodule ℝ E) :=
    Set.ext fun v => h.mem_tangentConeAt_iff hy
  rw [tangent, h1, Submodule.span_eq]
  rfl

/-- A regular fibre is a submanifold. -/
theorem exists_isSubmanifold : ∃ d : ℕ, HigherBord.IsSubmanifold d Y := by
  have := FiniteDimensional.complexToReal W
  have := FiniteDimensional.complexToReal E
  let e : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := .ofFinrankEq (by simp)
  refine ⟨Module.finrank ℝ E - Module.finrank ℝ W, fun y hy => ⟨_, fun z => e (G z), ?_,
    e.contDiff.comp h.contDiff, ?_, univ, isOpen_univ, trivial, ?_⟩⟩
  · exact Nat.add_sub_of_le (LinearMap.finrank_le_finrank_of_surjective
      (f := ((fderiv ℂ G y).restrictScalars ℝ).toLinearMap) (h.surjective y hy))
  · have h1 := e.hasFDerivAt.comp y (h.contDiff.differentiable (by simp) y).hasFDerivAt
    rw [h.fderiv_real] at h1
    exact h1.fderiv ▸ e.surjective.comp (h.surjective y hy)
  · ext z
    simp [h.mem_iff]

/-- **Regular fibres are symplectic submanifolds.** -/
theorem isSymplecticSubmanifold : IsSymplecticSubmanifold Y :=
  ⟨inferInstance, h.exists_isSubmanifold, fun _ hy _ hv hw =>
    eq_zero_of_im_inner ((h.mem_tangent_iff hy).1 hv) fun w hw' =>
      hw w ((h.mem_tangent_iff hy).2 hw')⟩

/-- The derivative within the fibre of a map is on tangent vectors that of a smooth extension. -/
theorem fderivWithin_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f F : E → V}
    {y v : E} (hF : DifferentiableAt ℝ F y) (hf : ∀ᶠ z in 𝓝[Y] y, F z = f z) (hy : y ∈ Y)
    (hv : fderiv ℂ G y v = 0) : fderivWithin ℝ f Y y v = fderiv ℝ F y v := by
  have h1 : HasFDerivWithinAt f (fderiv ℝ F y) Y y :=
    hF.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (hf.mono fun z hz => hz.symm) (hf.self_of_nhdsWithin hy).symm
  exact h1.differentiableWithinAt.hasFDerivWithinAt.unique_on h1 ((h.mem_tangentConeAt_iff hy).2 hv)

/-- The derivatives of two maps that agree on the fibre agree on tangent vectors. -/
theorem fderiv_apply_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F F' : E → V}
    {y v : E} (hF : DifferentiableAt ℝ F y) (hF' : DifferentiableAt ℝ F' y)
    (hFF' : ∀ᶠ z in 𝓝[Y] y, F z = F' z) (hy : y ∈ Y) (hv : fderiv ℂ G y v = 0) :
    fderiv ℝ F y v = fderiv ℝ F' y v :=
  (h.fderivWithin_apply hF hFF' hy hv).symm.trans
    (h.fderivWithin_apply hF' (.of_forall fun _ => rfl) hy hv)

/-- A map that sends the fibre to another one sends tangent vectors to tangent vectors. -/
theorem fderiv_map_eq_zero {E' W' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] {G' : E' → W'} {Y' : Set E'}
    (h' : IsRegularFibre G' Y') {F : E → E'} {y v : E} (hF : DifferentiableAt ℝ F y)
    (hFY : ∀ᶠ z in 𝓝[Y] y, F z ∈ Y') (hy : y ∈ Y) (hv : fderiv ℂ G y v = 0) :
    fderiv ℂ G' (F y) (fderiv ℝ F y v) = 0 := by
  have hG := h'.contDiff.differentiable (by simp) (F y)
  have h1 := h.fderiv_apply_congr (hG.comp y hF) (differentiableAt_const (0 : W'))
    (hFY.mono fun z hz => (h'.mem_iff _).1 hz) hy hv
  rw [fderiv_comp y hG hF, h'.fderiv_real] at h1
  simpa using h1

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The velocity of a curve in the fibre is tangent to the fibre. -/
theorem fderiv_velocity {u : ℝ → E} {v : E} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : HasDerivWithinAt u v (Icc 0 1) r) (hY : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Y) :
    fderiv ℂ G (u r) v = 0 := by
  have h1 := (h.contDiff.differentiable (by simp) (u r)).hasFDerivAt.comp_hasDerivWithinAt r hu
  have h2 : HasDerivWithinAt (G ∘ u) 0 (Icc 0 1) r := (hasDerivWithinAt_const r _ (0 : W)).congr
    (fun s hs => (h.mem_iff _).1 (hY s hs)) ((h.mem_iff _).1 (hY r hr))
  have h3 := (uniqueDiffOn_Icc zero_lt_one r hr).eq_deriv _ h1 h2
  rwa [h.fderiv_real] at h3

/-- **Extension.**  A map that is smooth on the fibre is there the restriction of a smooth map. -/
theorem exists_contDiff_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    (hf : ContDiffOn ℝ ∞ f Y) : ∃ F : E → V, ContDiff ℝ ∞ F ∧ ∀ y ∈ Y, F y = f y := by
  have hY : Y = {y | G y = 0} := Set.ext h.mem_iff
  rw [hY] at hf
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eqOn_zeros h.contDiff (fun _ => h.exists_rightInverse) hf
  exact ⟨F, hF, fun y hy => hFf y ((h.mem_iff y).1 hy)⟩

/-- **Extension with parameters.**  A map that is smooth on the product of a vector space with the
fibre is there the restriction of a smooth map. -/
theorem exists_extension {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P × E → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Y)) :
    ∃ F : P × E → V, ContDiff ℝ ∞ F ∧ ∀ p, ∀ y ∈ Y, F (p, y) = f (p, y) := by
  have hG : ContDiff ℝ ∞ fun q : P × E => G q.2 := h.contDiff.comp contDiff_snd
  have hY : (univ : Set P) ×ˢ Y = {q : P × E | G q.2 = 0} := by
    ext q
    simp [h.mem_iff]
  rw [hY] at hf
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eqOn_zeros hG (fun q hq => by
    obtain ⟨R, hR⟩ := h.exists_rightInverse hq
    refine ⟨(ContinuousLinearMap.inr ℝ P E).comp R, fun w => ?_⟩
    rw [fderiv_fun_comp q (h.contDiff.differentiable (by simp) _) differentiableAt_snd]
    simpa [fderiv_snd] using hR w) hf
  exact ⟨F, hF, fun p y hy => hFf (p, y) ((h.mem_iff y).1 hy)⟩

end SeidelSmith.IsRegularFibre
