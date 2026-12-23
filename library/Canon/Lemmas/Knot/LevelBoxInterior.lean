/-
The orbit box at a point of a surface without boundary that is transverse to a level.
-/
import Canon.Lemmas.Knot.ChartBound
import Canon.Lemmas.Knot.OrbitBox
import Canon.Lemmas.Knot.TransverseLevelChart

/-!
# The orbit box at an interior point of a transverse level

Let `F` be a two-sided surface in `ℝ³`, and let `V` be a smooth vector field that is tangent to
the levels of the first coordinate and to `F`, with flow `Θ`.  Near a point `p` where `F` is a
surface without boundary, transverse to the level of `p`, and where `V` does not vanish, the
level curve of `F` through `p` is an open segment of the orbit of `p`, on which the orbit is
injective (`Knot.exists_orbit_box_of_isSurfaceAt`).

The proof applies the orbit box `Knot.exists_orbit_box` to a flattening chart at `p` whose last
coordinate is the height (`Knot.IsSurfaceAt.exists_chart_apply_two_eq_sub`), with the last two
coordinates exchanged: the level curve is then the set where the first two coordinates vanish.
The field preserves the height, and changes the first chart coordinate at a rate bounded by that
coordinate (`Knot.exists_abs_le_mul_abs_chart_zero`,
`Knot.fderiv_chart_apply_zero_of_inner_eq_zero`).
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- **The orbit box at an interior point.**  Let `ν` be a unit normal of `F` and let `V` be a
smooth field with flow `Θ` that preserves the first coordinate and is orthogonal to `ν` along
`F`.  Near a point `p` where `F` is a surface without boundary, transverse to the level of `p`,
and where `V` does not vanish, the level curve of `F` is an open segment of the orbit of `p`,
and the orbit is injective on the corresponding interval of times. -/
theorem exists_orbit_box_of_isSurfaceAt {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal F ν)
    (hV : ContDiff ℝ ∞ V) (hV0 : ∀ q, V q 0 = 0)
    (hVν : ∀ q ∈ F, inner ℝ (ν q) (V q) = 0) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t)
    {p : EuclideanSpace ℝ (Fin 3)} (hpF : p ∈ F) (hp : IsSurfaceAt F p) (hVp : V p ≠ 0)
    (hw : ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0) :
    ∃ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      (F ∩ {q | q 0 = p 0}) ∩ U = (fun t => Θ t p) '' Ioo (-ε) ε ∧
      InjOn (fun t => Θ t p) (Ioo (-ε) ε) := by
  obtain ⟨φ, hφ, hpφ, hφF, hφ2⟩ := hp.exists_chart_apply_two_eq_sub hw
  have hφs : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hp0 : φ p 0 = 0 := chart_mem_of_mem hφF hpφ hpF
  -- membership in `F`, read in the chart
  have hmemF : ∀ q ∈ φ.source, (q ∈ F ↔ φ q 0 = 0) := by
    intro q hq
    refine ⟨fun hqF => chart_mem_of_mem hφF hq hqF, fun h => ?_⟩
    have h1 : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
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
  have hH : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0},
      (∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}) ∧
      ∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
    intro y hy
    have hy0 : y 0 = 0 := hy
    exact ⟨fun s _ => by simp [hy0], fun s _ => by simp [hy0]⟩
  have hG0 : ∀ q ∈ φ.source, φ q 0 = 0 → True → fderiv ℝ φ q (V q) 0 = 0 :=
    fun q hq h0 _ => fderiv_chart_apply_zero_of_inner_eq_zero hφ hφF hH hν hq
      ((hmemF q hq).2 h0) (hVν q ((hmemF q hq).2 h0))
  obtain ⟨M, W, hWo, hpW, hWφ, hM⟩ :=
    exists_abs_le_mul_abs_chart_zero hφ hG (P := fun _ => True) hG0 hpφ hp0
  -- the chart with the last two coordinates exchanged
  set S : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2) with hS
  have hS0 : ∀ y : EuclideanSpace ℝ (Fin 3), S y 0 = y 0 := fun y => rfl
  have hS1 : ∀ y : EuclideanSpace ℝ (Fin 3), S y 1 = y 2 := fun y => rfl
  have hS2 : ∀ y : EuclideanSpace ℝ (Fin 3), S y 2 = y 1 := fun y => rfl
  have hΨd : ∀ q ∈ φ.source, ∀ z : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q => S (φ q)) q z = S (fderiv ℝ φ q z) := by
    intro q hq z
    have h1 : HasFDerivAt (fun q => S (φ q))
        ((S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (fderiv ℝ φ q)) q :=
      (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp q
        (differentiableAt_chart hφ hq).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hΨs : ContDiffOn ℝ ∞ (fun q => S (φ q)) W :=
    ((S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.comp_contDiffOn
      hφs).mono hWφ
  have hΨinj : Function.Injective (fderiv ℝ (fun q => S (φ q)) p) := by
    intro z z' h
    rw [hΨd p hpφ, hΨd p hpφ] at h
    rw [← fderiv_chart_symm_comp hφ hpφ z, ← fderiv_chart_symm_comp hφ hpφ z', S.injective h]
  -- the first derivative of the height along the field vanishes
  have hφ2d : ∀ q ∈ φ.source, ∀ z : EuclideanSpace ℝ (Fin 3), fderiv ℝ φ q z 2 = z 0 := by
    intro q hq z
    have h1 : HasFDerivAt (fun x => φ x 2)
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ φ q)) q :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
        (differentiableAt_chart hφ hq).hasFDerivAt
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 - p 0)
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).sub_const (p 0)
    have h3 : HasFDerivAt (fun x => φ x 2)
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hq) hφ2)
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T z) (h1.unique h3)
  have hΓ : (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = p 0}) ∩ W =
      {q | q ∈ W ∧ S (φ q) 0 = S (φ p) 0 ∧ S (φ q) 1 = S (φ p) 1 ∧ S (φ q) 2 ∈ (univ : Set ℝ)} := by
    ext q
    constructor
    · rintro ⟨⟨hqF, hq0⟩, hqW⟩
      refine ⟨hqW, ?_, ?_, mem_univ _⟩
      · rw [hS0, hS0, hp0, (hmemF q (hWφ hqW)).1 hqF]
      · have hq0' : q 0 = p 0 := hq0
        rw [hS1, hS1, hφ2 q (hWφ hqW), hφ2 p hpφ, hq0']
    · rintro ⟨hqW, h0, h1, -⟩
      rw [hS0, hS0, hp0] at h0
      rw [hS1, hS1, hφ2 q (hWφ hqW), hφ2 p hpφ, sub_self, sub_eq_zero] at h1
      exact ⟨⟨(hmemF q (hWφ hqW)).2 h0, h1⟩, hqW⟩
  have hΨ1 : ∀ q ∈ W, fderiv ℝ (fun q => S (φ q)) q (V q) 1 = 0 := by
    intro q hq
    rw [hΨd q (hWφ hq), hS1, hφ2d q (hWφ hq), hV0]
  have hΨ0 : ∀ q ∈ W, S (φ q) 2 ∈ (univ : Set ℝ) →
      |fderiv ℝ (fun q => S (φ q)) q (V q) 0| ≤ M * |S (φ q) 0 - S (φ p) 0| := by
    intro q hq _
    rw [hΨd q (hWφ hq), hS0, hS0, hS0, hp0, sub_zero]
    exact hM q hq trivial
  obtain ⟨ε, hε, U, hUo, hpU, hmono, hΓU⟩ := exists_orbit_box hV.continuous hΘ0 hΘ hWo hpW hVp
    hΨs hΨinj ordConnected_univ (mem_univ _) hΓ hΨ1 hΨ0
  refine ⟨ε, hε, U, hUo, hpU, ?_, fun s hs t ht hst => ?_⟩
  · rw [hΓU]
    congr 1
    ext t
    simp
  · have h1 : S (φ (Θ s p)) 2 = S (φ (Θ t p)) 2 := congrArg (fun x => S (φ x) 2) hst
    rcases hmono with hm | hm
    · exact hm.injOn hs ht h1
    · exact hm.injOn hs ht h1

end Knot
