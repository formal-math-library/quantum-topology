/-
The self-dual two-form of all changes of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.FormOver
import Canon.Lemmas.FurtherProofs.SingularCobordism.StructureForm
import Canon.Lemmas.FurtherProofs.SingularCube.DataComplex
import Canon.Lemmas.FurtherProofs.SingularCube.HasMetrics

/-!
# The two-form of all changes

The almost complex structures of the data of a cube of resolutions are products with a self-dual
two-form on the orbifold of all changes.  It has bounded derivatives off the surface.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsDataForm`: this two-form.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOrthonormalOver.exists_isFormOver`: almost complex
  structures are products with two-forms.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_form`: **the two-form of
  all changes**.
-/

open Metric Set SingularInstanton
open scoped Manifold ContDiff Matrix NNReal Quaternion Topology

noncomputable section

namespace FurtherProofs

open InstantonKnot (fieldForm)
open Orbifold OrbifoldSpace

/-- **Almost complex structures are products with self-dual two-forms** of length one, in
orthonormal frames. -/
theorem Orbifold.MetricFrame.IsOrthonormalOver.exists_isFormOver {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {I' : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold I' ∞ M] {T : MetricFrame I X 4} {S : InstantonKnot.MetricFrame I' M 4}
    {G J : M → Matrix (Fin 4) (Fin 4) ℝ} {r : X → M} {O : Set X}
    (h : T.IsOrthonormalOver S G r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I I' (r ∘ proj) y)
    (hp : ∀ y ∈ (regular : Set (Cover I X)), proj y ∈ O →
      0 < (T.cover.derivMatrix S (r ∘ proj) y).det)
    (hJ : ∀ x ∈ O, J (r x) * J (r x) = -1)
    (hJp : ∀ x ∈ O, SingularInstanton.IsPositive (J (r x)))
    (ho : ∀ x ∈ O, (J (r x))ᵀ * G (r x) * J (r x) = G (r x)) {w₀ : PiLp 2 fun _ : Fin 3 => ℝ}
    (h₀ : ‖w₀‖ = 1) : ∃ w : X → PiLp 2 fun _ : Fin 3 => ℝ, (∀ x, ‖w x‖ = 1) ∧
      (∀ x, (lift x : Cover I X) ∉ regular → w x = w₀) ∧
        T.IsFormOver S (fun p => G p * J p) r w O := by
  have key (x : X) : ∃ w : PiLp 2 fun _ : Fin 3 => ℝ, ‖w‖ = 1 ∧
      ((lift x : Cover I X) ∉ regular → w = w₀) ∧ ((lift x : Cover I X) ∈ regular → x ∈ O →
        InstantonKnot.productMatrix (fieldForm w) =
          (T.cover.derivMatrix S (r ∘ proj) (lift x) * (G (r x) * J (r x)) *
            (T.cover.derivMatrix S (r ∘ proj) (lift x))ᵀ)ᵀ) := by
    by_cases hx : (lift x : Cover I X) ∈ regular ∧ x ∈ O
    · have hxO : proj (lift x : Cover I X) ∈ O := by rw [proj_lift]; exact hx.2
      have h1 := h _ hx.1 hxO
      rw [proj_lift] at h1
      have h2 := productMatrix_almostComplex h1 (hp _ hx.1 hxO) (hJ x hx.2) (hJp x hx.2) (ho x hx.2)
      exact ⟨_, h2.1, fun h3 => (h3 hx.1).elim, fun _ _ => h2.2.trans
        (by rw [Matrix.mul_assoc _ (G _)])⟩
    · exact ⟨w₀, h₀, fun _ => rfl, fun h1 h2 => (hx ⟨h1, h2⟩).elim⟩
  choose w hw1 hw2 hw3 using key
  refine ⟨w, hw1, hw2, fun y hy hyO => ?_⟩
  have h1 := T.derivMatrix_move S (isMatched_base y) ((move_base y).symm ▸ hr y hy)
  rw [move_base] at h1
  rw [hw3 _ (lift_mem_regular_iff.2 hy) hyO, h1]

namespace SingularCube

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}
  {R : Z.Realization 5} {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The almost complex structure of all changes is one of the orbifold along the surface of all
changes. -/
theorem isAlmostComplex_dataComplex (X : ResolutionCubeData P o) (τ : Fin P.numCrossings → ℝ) :
    IsAlmostComplex (dataSurface X τ) (dataComplex X τ) := by
  have h : (0 : Fin P.numCrossings → Fin 2) ≤ 1 := fun _ => Fin.zero_le _
  have hb {x : ℍ[ℝ]} (hx : ∀ i ∈ Finset.univ, x ∉ pieceBall X i) (s : Set (Fin P.numCrossings)) :
      x ∉ crossingBalls X.chart s := fun h => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
    exact hx i (Finset.mem_univ i) (mem_iUnion₂.2 ⟨i, rfl, hi⟩)
  have hS {x : ℍ[ℝ]} (hx : ∀ i ∈ Finset.univ, x ∉ pieceBall X i) :=
    mem_hopfSurface_iff X h (hb hx _)
  exact isAlmostComplex_movedGram (X.complex 1 0 h).isAlmostComplex
    (fun t t' x _ hx => propext ((hS hx t).trans (hS hx t').symm))
    (fun t t' x hn hx => (X.complex_product 1 0 h t x hn (hb hx _)).trans
      (X.complex_product 1 0 h t' x hn (hb hx _)).symm) (fun i _ => isClosed_crossingBall X i)
    (pairwiseDisjoint_pieceBall X _)

/-- The almost complex structure of all changes is orthogonal. -/
theorem transpose_dataComplex_mul_mul (X : ResolutionCubeData P o) (τ : Fin P.numCrossings → ℝ)
    {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ dataSurface X τ) :
    (dataComplex X τ t x)ᵀ * dataMetric X τ t x * dataComplex X τ t x = dataMetric X τ t x :=
  X.complex_isOrthogonal 1 0 (fun _ => Fin.zero_le _) _ x hx hS

/-- The self-dual two-form with the components `Ω` is that of the almost complex structures of the
data `X`, in the last changes along `Ψ`. -/
def SaddleCube.Realization.IsDataForm (R : Z.Realization 5) (X : ResolutionCubeData P o)
    (Ψ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Ω : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → PiLp 2 fun _ : Fin 3 => ℝ) : Prop :=
  R.frame.IsFormOver sphereFrame.cylinder (fun q =>
    dataMetric X (fun i => eventTime i (0 : Fin 5)) q.1 (toQuaternion q.2) *
      dataComplex X (fun i => eventTime i (0 : Fin 5)) q.1 (toQuaternion q.2)) Ψ Ω
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p ∈ lateRegion 5 Z.ball ∧
      ((Ψ p).1, toQuaternion (Ψ p).2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)}

namespace SaddleCube.Realization.HasMetrics

variable (h : R.HasMetrics X Ψ χ)
include h

/-- The two-form at the regular points. -/
private theorem exists_isDataForm {w₀ : PiLp 2 fun _ : Fin 3 => ℝ} (h₀ : ‖w₀‖ = 1) :
    ∃ Ω : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → PiLp 2 fun _ : Fin 3 => ℝ,
      (∀ x, ‖Ω x‖ = 1) ∧ (∀ x : ConeManifold (R.equations.surface Z.isSaddleCube 5),
        (lift x : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _) ∉ regular → Ω x = w₀) ∧
          R.IsDataForm X Ψ Ω := by
  have hJ := isAlmostComplex_dataComplex X fun i => eventTime i (0 : Fin 5)
  have hn (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖toQuaternion (Ψ p).2‖ = 1 :=
    norm_toQuaternion_coe _
  have hR : R.frame.IsPositiveOver sphereFrame.cylinder := R.base_ground ▸ R.isTotal.isPositiveOver
  have hΨ := Ψ.contMDiff.mdifferentiable (by simp)
  have hq (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (R.equations.surface Z.isSaddleCube 5))) :=
    (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)
  obtain ⟨Ω, h1, h2, h3⟩ := h.isOrthonormalOver.exists_isFormOver
    (J := fun q => dataComplex X (fun i => eventTime i (0 : Fin 5)) q.1 (toQuaternion q.2))
    (fun y _ => (hΨ _).comp y (hq y))
    (fun y hy _ => by
      have h1 := InstantonKnot.MetricFrame.derivMatrix_comp (T := sphereFrame.cylinder)
        (T' := sphereFrame.cylinder) (T'' := R.frame.cover) (hΨ _) (hq y)
      refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
      rw [Matrix.det_mul]
      exact mul_pos (hR y hy) (h.det_derivMatrix_pos _))
    (fun x _ => hJ.mul_self _ _ (hn x)) (fun x _ => hJ.isPositive _ _ (hn x))
    (fun x hx => by exact transpose_dataComplex_mul_mul X _ (hn x) hx.2) h₀
  exact ⟨Ω, h1, h2, h3⟩

/-- In the last changes the surface is that of the data. -/
private theorem mem_zeros_iff {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5)))
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ lateRegion 5 Z.ball) :
    p ∈ (R.equations.surface Z.isSaddleCube 5).zeros ↔ Ψ p ∈ D.zeros := by
  obtain ⟨k, hk⟩ := (R.equations.surface Z.isSaddleCube 5).exists_mem_source p
  obtain ⟨l, hl⟩ := D.exists_mem_source (Ψ p)
  obtain ⟨a, -, h0, h1⟩ := h.isConformalAt_surface hD p hp k l hk hl
  rw [← (R.equations.surface Z.isSaddleCube 5).isEquationSystem.eq_zero_iff hk,
    ← D.isEquationSystem.eq_zero_iff hl]
  rcases h1 with h1 | h1 <;> rw [show D.equation l (Ψ p) = _ from h1.self_of_nhds] <;> simp [h0]

/-- The equation of the data has square roots on the manifold over the orbifold. -/
private theorem exists_isRootAt {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5)))
    {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (R.equations.surface Z.isSaddleCube 5))}
    (hy : ConeManifold.toManifold y ∈ lateRegion 5 Z.ball) :
    ∃ w U ζ, cylinderPoint (Ψ (ConeManifold.toManifold y)) ∈ U ∧
      IsSurfaceFunctionOn (dataSurface X fun i => eventTime i (0 : Fin 5)) U ζ ∧
        IsRootAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Ψ ∘ ConeManifold.toManifold) (onCylinder ζ) w y := by
  obtain ⟨k, hk⟩ := (R.equations.surface Z.isSaddleCube 5).exists_mem_source
    (ConeManifold.toManifold y)
  obtain ⟨l, hl⟩ := D.exists_mem_source (Ψ (ConeManifold.toManifold y))
  obtain ⟨l, w, hl, hw⟩ := (ConeManifold.isCoverAt y).postcomp (Ψ.isLocalDiffeomorph _) hk hl
    (h.isConformalAt_surface hD _ hy k l hk hl)
  obtain ⟨U, ζ, Q, hU, hζ, -, h4⟩ := hD.exists_isCoverMetric hl
  refine ⟨w, U, ζ, hU, hζ, hw.eventually_contMDiffAt_proj, hw.eventually_contMDiffAt, ?_,
    hw.eq_zero⟩
  filter_upwards [hw.eventually_sq,
    hw.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually h4] with z h6 h7
  exact h6.trans h7

/-- **The two-form of all changes** exists, and has bounded derivatives off the surface. -/
theorem exists_form {w₀ : PiLp 2 fun _ : Fin 3 => ℝ} (h₀ : ‖w₀‖ = 1) :
    ∃ Ω : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → PiLp 2 fun _ : Fin 3 => ℝ,
      (∀ x, ‖Ω x‖ = 1) ∧ R.IsDataForm X Ψ Ω ∧
      (∀ x : ConeManifold (R.equations.surface Z.isSaddleCube 5),
        (lift x : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _) ∉ regular → Ω x = w₀) ∧
      ∀ x ∈ lateRegion 5 Z.ball, ∃ C : ℝ≥0,
        ∀ᶠ z : ConeManifold (R.equations.surface Z.isSaddleCube 5) in 𝓝 x,
          lift z ∈ (regular : Set (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _)) →
            (MetricBundle.trivial R.frame ℝ).values.IsSmoothAt (fun z => fieldForm (Ω z)) z ∧
              ‖(MetricBundle.trivial R.frame ℝ).values.gradient (fun z => fieldForm (Ω z)) z‖ ≤
                C := by
  obtain ⟨D, hD⟩ := (isOrbifoldMetricAlong_dataMetric X
    fun i => eventTime i (0 : Fin 5)).exists_isStructureOf
  obtain ⟨Ω, h1, h2, h3⟩ := h.exists_isDataForm h₀
  refine ⟨Ω, h1, h3, h2, fun x hx => ?_⟩
  have hx' := proj_lift (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
    (show ConeManifold (R.equations.surface Z.isSaddleCube 5) from x)
  obtain ⟨w, U, ζ, hU, hζ, hw⟩ := h.exists_isRootAt hD (y := lift x)
    ((congrArg (· ∈ lateRegion 5 Z.ball) hx').mpr hx)
  have hU' := (congrArg (fun p => cylinderPoint (Ψ p) ∈ U) hx').mp hU
  have hO := isOpen_lateRegion Z.isSaddleCube (m := 5)
  have hO' : IsOpen {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p ∈ lateRegion 5 Z.ball ∧
      ((Ψ p).1, toQuaternion (Ψ p).2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)} := by
    simp only [← hD.mem_zeros_iff]
    exact hO.inter (D.isClosed_zeros.isOpen_compl.preimage Ψ.contMDiff.continuous)
  obtain ⟨C, hC⟩ := h3.exists_norm_gradient_le h.isOrthonormalOver hO' (fun _ hp => hp.2)
    (fun y hy => ConeManifold.mem_regular_iff.2 fun hz =>
      hy.2 ((hD.mem_zeros_iff _).1 ((h.mem_zeros_iff hD hy.1).1 hz)))
    (isAlmostComplex_dataComplex X _).isOrbifoldComplex hζ hU' hw
  refine ⟨C, ?_⟩
  filter_upwards [hC, hO.mem_nhds hx] with z h4 h5 h6
  refine h4 ⟨h5, fun h7 => ConeManifold.mem_regular_iff.1 h6 ?_⟩
  exact (congrArg (· ∈ (R.equations.surface Z.isSaddleCube 5).zeros) (proj_lift
    (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) z)).mpr
      ((h.mem_zeros_iff hD h5).2 ((hD.mem_zeros_iff _).2 h7))

end SaddleCube.Realization.HasMetrics

end SingularCube

end FurtherProofs
