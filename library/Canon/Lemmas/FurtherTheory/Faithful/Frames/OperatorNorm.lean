/-
Smooth families of differential operators in the operator norm.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.IsometricEmbedding
import Canon.Lemmas.FurtherTheory.Faithful.Frames.Multiplication
import Canon.Lemmas.FurtherTheory.Faithful.Frames.SobolevModel

/-!
# Smooth families of differential operators in the operator norm

On a closed manifold the extensions of a smooth family of differential operators of order `m` to
the Sobolev spaces of orders `k + m` and `k` depend smoothly on the parameter, in the operator
norm.

## Main results

* `FurtherTheory.Faithful.familyExtension`: the family of extensions.
* `FurtherTheory.Faithful.IsSmoothOperatorFamily.contDiffOn_familyExtension`: its smoothness.
* `FurtherTheory.Faithful.IsSmoothFamily.contDiffOn_toModel`: smooth families of functions.
-/

open Bundle Set Filter EllipticPatch Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type u} [RCLike 𝕜]
  {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {O : Set Y}
  {m : ℕ} {T : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

/-- A smooth family of differential operators of order `m` is, near every parameter, a smooth
family of bounded operators from the Sobolev space of order `m` to the square integrable
functions. -/
theorem IsSmoothOperatorFamily.exists_contDiffAt (hO : IsOpen O) (hT : IsSmoothOperatorFamily m O T)
    {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ R : Y → SobolevModel g 𝕜 m →L[ℝ] Lp 𝕜 2 (Riemannian.volumeMeasure g),
      ContDiffAt ℝ ∞ R y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ s, R y (toModel g m s) = smoothFunToL2 g (T y s) := by
  obtain ⟨N, c, B, hc, hB, -, hval⟩ := hT.exists_decomposition hO
  choose R hR hRe using fun i =>
    (hc i).exists_contDiffAt_mul hO (Riemannian.volumeMeasure g) hy₀
  refine ⟨fun y => ∑ i, R i y ∘L (modelComponent g ⟨B i, hB i⟩).restrictScalars ℝ,
    ContDiffAt.sum fun i _ => (hR i).clm_comp contDiffAt_const, ?_⟩
  filter_upwards [eventually_all.2 hRe, hO.mem_nhds hy₀] with y hy hyO s
  let w : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) := fun i =>
    ⟨fun x => c i y x * (B i s).1 x, mem_contMDiffSections_trivial_iff.2
      ((IsSmoothFamily.mul (hc i) (isSmoothOperatorFamily_const (O := O) (hB i)
        |>.isSmoothFamily s)).contMDiff hyO)⟩
  have hw : T y s = ∑ i, w i := Subtype.ext (funext fun x => by
    rw [hval y hyO s x]
    simp [w])
  rw [hw, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => Lp.ext ?_
  show R i y (modelComponent g ⟨B i, hB i⟩ (toModel g m s)) =ᵐ[_] _
  rw [modelComponent_toModel]
  filter_upwards [hy i (smoothFunToL2 g (B i s)), coeFn_smoothFunToL2 g (B i s),
    coeFn_smoothFunToL2 g (w i)] with x h1 h2 h3
  rw [h1, h2, h3]

variable (T O) in
/-- The extensions of a family of differential operators to the Sobolev spaces, over the real
numbers; zero outside `O`. -/
def familyExtension (k m : ℕ) (h : ∀ y ∈ O, IsDifferentialOperator m (T y)) (y : Y) :
    SobolevModel g 𝕜 (k + m) →L[ℝ] SobolevModel g 𝕜 k :=
  open Classical in
  if hy : y ∈ O then (modelExtension g k (h y hy)).restrictScalars ℝ else 0

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The extension on smooth functions. -/
theorem familyExtension_toModel (k : ℕ) (h : ∀ y ∈ O, IsDifferentialOperator m (T y)) {y : Y}
    (hy : y ∈ O) (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    familyExtension g O T k m h y (toModel g (k + m) s) = toModel g k (T y s) := by
  rw [familyExtension, dif_pos hy]
  exact modelExtension_toModel g k (h y hy) s

/-- The extensions of a smooth family of differential operators to the Sobolev spaces are smooth
in the operator norm. -/
theorem IsSmoothOperatorFamily.contDiffOn_familyExtension (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (k : ℕ) :
    ContDiffOn ℝ ∞ (familyExtension g O T k m hT.isDifferentialOperator) O := by
  let f : SobolevModel g 𝕜 k →ₗᵢ[ℝ]
      (Fin (modelOperators g 𝕜 k).1 → Lp 𝕜 2 (Riemannian.volumeMeasure g)) :=
    { toLinearMap := (finiteSobolevModel g (modelOperators g 𝕜 k).2).subtype.restrictScalars ℝ
      norm_map' := fun _ => rfl }
  refine contDiffOn_clm_of_linearIsometry_comp hO f fun y₀ hy₀ => ?_
  choose R hR hRe using fun i =>
    ((isSmoothOperatorFamily_const ((modelOperators g 𝕜 k).2 i).2).comp hO hT).exists_contDiffAt
      g hO hy₀
  have hs : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.pi fun i => R i y) y₀ := by
    have h : ContDiffAt ℝ ∞ (fun y => ∑ i, (ContinuousLinearMap.single ℝ
        (fun _ : Fin (modelOperators g 𝕜 k).1 => Lp 𝕜 2 (Riemannian.volumeMeasure g)) i) ∘L R i y)
        y₀ := ContDiffAt.sum fun i _ => contDiffAt_const.clm_comp (hR i)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext1 u
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [eventually_all.2 hRe, hO.mem_nhds hy₀] with y hy hyO
  refine ContinuousLinearMap.ext fun u => ?_
  refine (denseRange_toModel (𝕜 := 𝕜) g (k + m)).induction_on u (isClosed_eq (by fun_prop)
    (by fun_prop)) fun s => ?_
  funext i
  show (familyExtension g O T k m hT.isDifferentialOperator y (toModel g (k + m) s)).1 i =
    R i y (toModel g (k + m) s)
  rw [familyExtension_toModel g k hT.isDifferentialOperator hyO, hy i s]
  rfl

/-- Multiplication by a smooth function. -/
def mulOperator (c : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun s := ⟨fun x => c.1 x * s.1 x, mem_contMDiffSections_trivial_iff.2
    ((contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun p : 𝕜 × 𝕜 => p.1 * p.2).contMDiff.comp
      ((mem_contMDiffSections_trivial_iff.1 c.2).prodMk_space
        (mem_contMDiffSections_trivial_iff.1 s.2)))⟩
  map_add' s t := Subtype.ext (funext fun x => mul_add (c.1 x) (s.1 x) (t.1 x))
  map_smul' a s := Subtype.ext (funext fun x => mul_left_comm (c.1 x) a (s.1 x))

/-- Smooth functions that depend smoothly on a parameter and the point together depend smoothly
on the parameter as elements of every Sobolev space. -/
theorem IsSmoothFamily.contDiffOn_toModel (hO : IsOpen O)
    {u : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hu : IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (u y).1) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => toModel g k (u y)) O := by
  have hT : IsSmoothOperatorFamily 0 O fun y => mulOperator (u y) :=
    ⟨fun y _ => isDifferentialOperator_of_pointwise
      (fun x => LinearMap.mulLeft 𝕜 ((u y).1 x : 𝕜)) fun _ _ => rfl, fun s =>
      hu.mul ((mem_contMDiffSections_trivial_iff.1 s.2).comp contMDiff_snd).contMDiffOn⟩
  have h1 : (fun _ => 1 : M → 𝕜) ∈ contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) :=
    mem_contMDiffSections_trivial_iff.2 contMDiff_const
  refine ((hT.contDiffOn_familyExtension g hO k).clm_apply
    (contDiffOn_const (c := toModel g (k + 0) ⟨_, h1⟩))).congr fun y hy => ?_
  rw [familyExtension_toModel g k hT.isDifferentialOperator hy]
  exact congrArg _ (Subtype.ext (funext fun x => (mul_one _).symm))

end FurtherTheory.Faithful

end
