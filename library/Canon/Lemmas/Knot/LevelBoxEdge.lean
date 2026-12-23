/-
The orbit box of a level curve of a two-sided surface at a point of its edge.
-/
import Canon.Lemmas.Knot.ChartBound
import Canon.Lemmas.Knot.OrbitBox
import Canon.Lemmas.Knot.SurfaceVelocity

/-!
# The orbit box at an edge point of a level curve

Let `F` be a two-sided surface of `ℝ³` with boundary curve `C` near a point `p` of `C`, let the
plane through `p` orthogonal to the first axis be transverse to `C` at `p`, and let `V` be a
smooth vector field without component along the first axis that is orthogonal to the unit normal
of `F` along `F` and does not vanish at `p`.  Then, near `p`, the level curve
`F ∩ {x₀ = x₀(p)}` is a half-open segment of the orbit of `p` under the flow of `V`, starting at
`p` and running forwards or backwards in time (`Knot.exists_orbit_box_of_isSurfaceWithEdgeAt`).
This is the edge clause of `Flow.IsLocallyOrbit` for the level curves of a spanning surface.

The proof applies the orbit box `Knot.exists_orbit_box` to the coordinates
`q ↦ (φ q 0, q 0, φ q 1)` made of a flattening chart `φ` and of the height: the field preserves
the height, changes the first chart coordinate at a rate bounded by that coordinate
(`Knot.exists_abs_le_mul_abs_chart_zero`), and the level curve is the set where the first two
coordinates vanish and the third is non-negative.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The map `q ↦ (φ q 0, q 0, φ q 1)` made of the first two coordinates of a chart `φ` of `ℝ³`
and of the first coordinate of `ℝ³` is smooth on the domain of the chart, and its derivative is
made of the corresponding coordinates of the derivative of the chart. -/
theorem contDiffOn_chartHeight
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ (fun q => (!₂[φ q 0, q 0, φ q 1] : EuclideanSpace ℝ (Fin 3))) φ.source ∧
      ∀ q ∈ φ.source, ∀ z : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (fun q => (!₂[φ q 0, q 0, φ q 1] : EuclideanSpace ℝ (Fin 3))) q z =
          !₂[fderiv ℝ φ q z 0, z 0, fderiv ℝ φ q z 1] := by
  have hφs : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hP : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hs : ContDiffOn ℝ ∞ (fun q => (!₂[φ q 0, q 0, φ q 1] : EuclideanSpace ℝ (Fin 3)))
      φ.source := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · have h1 : ContDiffOn ℝ ∞ (fun x => φ x 0) φ.source := (hP 0).comp_contDiffOn hφs
      simpa using h1
    · simpa using (hP 0).contDiffOn (s := φ.source)
    · have h1 : ContDiffOn ℝ ∞ (fun x => φ x 1) φ.source := (hP 1).comp_contDiffOn hφs
      simpa using h1
  refine ⟨hs, fun q hq z => ?_⟩
  have hd : DifferentiableAt ℝ (fun q => (!₂[φ q 0, q 0, φ q 1] : EuclideanSpace ℝ (Fin 3))) q :=
    (hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hq)
  have hφd : HasFDerivAt φ (fderiv ℝ φ q) q := (differentiableAt_chart hφ hq).hasFDerivAt
  have hcoord : ∀ i : Fin 3, HasFDerivAt
      (fun x => (!₂[φ x 0, x 0, φ x 1] : EuclideanSpace ℝ (Fin 3)) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ (fun q => (!₂[φ q 0, q 0, φ q 1] : EuclideanSpace ℝ (Fin 3))) q)) q :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
      hd.hasFDerivAt
  have hφcoord : ∀ i : Fin 3, HasFDerivAt (fun x => φ x i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ φ q)) q :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q hφd
  ext i
  fin_cases i
  · have h1 := (hcoord 0).unique (by simpa using hφcoord 0)
    simpa using congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T z) h1
  · have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0)
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have h1 := (hcoord 1).unique (by simpa using h2)
    simpa using congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T z) h1
  · have h1 := (hcoord 2).unique (by simpa using hφcoord 1)
    simpa using congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T z) h1

/-- **The orbit box at an edge point.**  Let `ν` be a field of unit normals along `F`, `V` a
smooth vector field with vanishing first coordinate that is orthogonal to `ν` along `F`, and `Θ`
its flow.  Let `p` be a point of the boundary curve `C` of `F`, near which `F` is a smooth
surface with boundary curve `C`, such that `V p ≠ 0` and some velocity of `C` at `p` has non-zero
first coordinate.  Then in a neighbourhood of `p` the level curve `F ∩ {x₀ = x₀(p)}` is a
half-open segment of the orbit of `p` that starts at `p` and runs forwards (`σ = 1`) or backwards
(`σ = -1`) in time, and the orbit of `p` is injective near time `0`. -/
theorem exists_orbit_box_of_isSurfaceWithEdgeAt {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal F ν)
    (hV : ContDiff ℝ ∞ V) (hV0 : ∀ q, V q 0 = 0)
    (hVν : ∀ q ∈ F, inner ℝ (ν q) (V q) = 0) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t)
    {p : EuclideanSpace ℝ (Fin 3)} (hpC : p ∈ C) (hp : IsSurfaceWithEdgeAt F C p)
    (hVp : V p ≠ 0) (hw : ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧
      p ∈ U ∧ (F ∩ {q | q 0 = p 0}) ∩ U = (fun t => Θ (σ * t) p) '' Ico 0 ε ∧
      InjOn (fun t => Θ t p) (Ioo (-ε) ε) := by
  obtain ⟨φ, hφ, hpφ, hφF, hφC⟩ := hp
  obtain ⟨w, hwC, hw0⟩ := hw
  have hφs : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hpy : φ p 0 = 0 ∧ φ p 1 = 0 := chart_mem_of_mem hφC hpφ hpC
  -- membership in `F`, read in the chart
  have hmemF : ∀ q ∈ φ.source, (q ∈ F ↔ φ q 0 = 0 ∧ 0 ≤ φ q 1) := by
    intro q hq
    refine ⟨fun hqF => chart_mem_of_mem hφF hq hqF, fun h => ?_⟩
    have h1 : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
      ⟨φ.map_source hq, h⟩
    rw [← hφF] at h1
    obtain ⟨q', ⟨hq', hq'F⟩, hqq⟩ := h1
    rwa [← φ.injOn hq' hq hqq]
  -- the rate of change of the first chart coordinate along the field
  have hG : ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ q (V q) 0) φ.source := by
    have h1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ q (V q)) φ.source :=
      (hφs.fderiv_of_isOpen φ.open_source (by simp)).clm_apply hV.contDiffOn
    exact (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn h1
  have hH : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1},
      (∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}) ∧
      ∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := by
    rintro y ⟨hy0, hy1⟩
    exact ⟨fun s hs => ⟨by simp [hy0], by simpa using add_nonneg hy1 hs⟩,
      fun s hs => ⟨by simp [hy0], by simpa using hy1⟩⟩
  have hG0 : ∀ q ∈ φ.source, φ q 0 = 0 → 0 ≤ φ q 1 → fderiv ℝ φ q (V q) 0 = 0 :=
    fun q hq h0 h1 => fderiv_chart_apply_zero_of_inner_eq_zero hφ hφF hH hν hq
      ((hmemF q hq).2 ⟨h0, h1⟩) (hVν q ((hmemF q hq).2 ⟨h0, h1⟩))
  obtain ⟨M, W, hWo, hpW, hWφ, hM⟩ :=
    exists_abs_le_mul_abs_chart_zero hφ hG (P := fun s => 0 ≤ s) hG0 hpφ hpy.1
  obtain ⟨hΨs, hΨd⟩ := contDiffOn_chartHeight hφ
  set Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[φ q 0, q 0, φ q 1] with hΨ
  -- the derivative of `Ψ` at `p` is injective
  have hΨinj : Function.Injective (fderiv ℝ Ψ p) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hΨd p hpφ] at hz
    have hz0 : fderiv ℝ φ p z 0 = 0 := by
      simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hz
    have hz1 : z 0 = 0 := by
      simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) hz
    have hz2 : fderiv ℝ φ p z 1 = 0 := by
      simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hz
    have hwφ := (isVelocityIn_iff_of_isEdgeChart hφ hφC hpφ hpC).1 hwC
    have hwsum := eq_fderiv_symm_sum hφ hpφ w
    rw [hwφ.1, hwφ.2, zero_smul, zero_smul, zero_add, zero_add] at hwsum
    have hzsum := eq_fderiv_symm_sum hφ hpφ z
    rw [hz0, hz2, zero_smul, zero_smul, zero_add, zero_add] at hzsum
    have hg : fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 ≠ 0 := by
      intro hg
      apply hw0
      rw [hwsum]
      simp [hg]
    have hζ : fderiv ℝ φ p z 2 = 0 := by
      have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hzsum
      simp only [PiLp.smul_apply, smul_eq_mul] at h3
      rw [hz1] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_right hg
    rw [hzsum, hζ, zero_smul]
  have hΓ : (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = p 0}) ∩ W =
      {q | q ∈ W ∧ Ψ q 0 = Ψ p 0 ∧ Ψ q 1 = Ψ p 1 ∧ Ψ q 2 ∈ Ici (0 : ℝ)} := by
    ext q
    constructor
    · rintro ⟨⟨hqF, hq0⟩, hqW⟩
      have h1 := (hmemF q (hWφ hqW)).1 hqF
      exact ⟨hqW, by simp [hΨ, h1.1, hpy.1], by simpa [hΨ] using hq0, by simpa [hΨ] using h1.2⟩
    · rintro ⟨hqW, h0, h1, h2⟩
      exact ⟨⟨(hmemF q (hWφ hqW)).2 ⟨by simpa [hΨ, hpy.1] using h0, by simpa [hΨ] using h2⟩,
        by simpa [hΨ] using h1⟩, hqW⟩
  have hΨ1 : ∀ q ∈ W, fderiv ℝ Ψ q (V q) 1 = 0 := by
    intro q hq
    rw [hΨd q (hWφ hq)]
    simpa using hV0 q
  have hΨ0 : ∀ q ∈ W, Ψ q 2 ∈ Ici (0 : ℝ) → |fderiv ℝ Ψ q (V q) 0| ≤ M * |Ψ q 0 - Ψ p 0| := by
    intro q hq hqQ
    rw [hΨd q (hWφ hq)]
    have h1 := hM q hq (by simpa [hΨ] using hqQ)
    simpa [hΨ, hpy.1] using h1
  obtain ⟨ε, hε, U, hUo, hpU, hmono, hΓU⟩ := exists_orbit_box hV.continuous hΘ0 hΘ hWo hpW hVp
    (hΨs.mono hWφ) hΨinj ordConnected_Ici (by simp [hΨ, hpy.2]) hΓ hΨ1 hΨ0
  have hg0 : Ψ (Θ 0 p) 2 = 0 := by
    rw [hΘ0]
    simp [hΨ, hpy.2]
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hinj : InjOn (fun t => Θ t p) (Ioo (-ε) ε) := by
    intro s hs t ht hst
    have h1 : Ψ (Θ s p) 2 = Ψ (Θ t p) 2 := congrArg (fun x => Ψ x 2) hst
    rcases hmono with hm | hm
    · exact hm.injOn hs ht h1
    · exact hm.injOn hs ht h1
  rcases hmono with hm | hm
  · refine ⟨1, Or.inl rfl, ε, hε, U, hUo, hpU, ?_, hinj⟩
    rw [hΓU]
    ext x
    constructor
    · rintro ⟨t, ⟨htI, htQ⟩, rfl⟩
      have ht0 : 0 ≤ t := by
        by_contra hneg
        push Not at hneg
        have h1 : Ψ (Θ t p) 2 < Ψ (Θ 0 p) 2 := hm htI h0I hneg
        rw [hg0] at h1
        exact absurd htQ (not_le.2 h1)
      exact ⟨t, ⟨ht0, htI.2⟩, by simp⟩
    · rintro ⟨t, ⟨ht0, htε⟩, rfl⟩
      have htI : t ∈ Ioo (-ε) ε := ⟨by linarith, htε⟩
      refine ⟨t, ⟨htI, ?_⟩, by simp⟩
      have h1 : Ψ (Θ 0 p) 2 ≤ Ψ (Θ t p) 2 := hm.monotoneOn h0I htI ht0
      rw [hg0] at h1
      exact h1
  · refine ⟨-1, Or.inr rfl, ε, hε, U, hUo, hpU, ?_, hinj⟩
    rw [hΓU]
    ext x
    constructor
    · rintro ⟨t, ⟨htI, htQ⟩, rfl⟩
      have ht0 : t ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h1 : Ψ (Θ t p) 2 < Ψ (Θ 0 p) 2 := hm h0I htI hpos
        rw [hg0] at h1
        exact absurd htQ (not_le.2 h1)
      exact ⟨-t, ⟨by linarith, by linarith [htI.1]⟩, by simp⟩
    · rintro ⟨t, ⟨ht0, htε⟩, rfl⟩
      have htI : -t ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      refine ⟨-t, ⟨htI, ?_⟩, by simp⟩
      have h1 : Ψ (Θ 0 p) 2 ≤ Ψ (Θ (-t) p) 2 := hm.antitoneOn htI h0I (by linarith)
      rw [hg0] at h1
      exact h1

end Knot
