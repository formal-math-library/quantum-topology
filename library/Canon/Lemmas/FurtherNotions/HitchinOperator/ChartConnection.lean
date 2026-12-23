/-
The Levi-Civita connection of a Kähler manifold in holomorphic charts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.CircleBundle
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FrameChart
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartCurvature

/-!
# The Levi-Civita connection of a Kähler manifold in holomorphic charts

In a holomorphic chart the torsion-free metric connection of a Kähler manifold is the connection
`d + Γ` of the Kähler form in the chart, and its curvature is the curvature of that connection.

## Main results

* `FurtherNotions.HitchinOperator.coordField_mlieBracket`: the Lie bracket in a chart.
* `FurtherNotions.HitchinOperator.coordField_cov`: the connection in a chart.
* `FurtherNotions.HitchinOperator.rawDeriv_curvature`: the curvature in a chart.
-/

open Filter FurtherTheory.Faithful Disproofs VectorField
open scoped Manifold Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {c : OpenPartialHomeomorph M (Fin r → ℂ)}

omit [IsManifold (𝓡 m) ∞ M] in
/-- The coordinates of a vector field at a point. -/
theorem coordField_apply {x : M} (hx : x ∈ c.source) (Y : M → EuclideanSpace ℝ (Fin m)) :
    coordField c Y (c x) = rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x (Y x) := by
  rw [coordField, c.left_inv hx]

section Bracket

variable (hc : ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ c c.source)
  (hci : ContMDiffOn 𝓘(ℝ, Fin r → ℂ) (𝓡 m) ∞ c.symm c.target)
  {X Y : Π x : M, TangentSpace (𝓡 m) x}
  (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
  (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
  {z : Fin r → ℂ} (hz : z ∈ c.target)

include hc hci hX hY hz in
/-- **The Lie bracket** of two vector fields in a chart. -/
theorem coordField_mlieBracket : coordField c (mlieBracket (𝓡 m) X Y) z =
    fderiv ℝ (coordField c Y) z (coordField c X z) -
      fderiv ℝ (coordField c X) z (coordField c Y z) := by
  have hd : c.MDifferentiable (𝓡 m) 𝓘(ℝ, Fin r → ℂ) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have h1 : ∀ X : Π x : M, TangentSpace (𝓡 m) x, ∀ y ∈ c.target,
      mpullback 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm X y = coordField c X y := fun X y hy =>
    congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ => L (X (c.symm y)))
      (ContinuousLinearMap.inverse_eq (by
        have h2 := hd.symm_comp_deriv (c.map_target hy)
        rwa [c.right_inv hy] at h2) (hd.comp_symm_deriv hy))
  have h0 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold (𝓡 m) (minSmoothness ℝ 2) M := IsManifold.of_le h0
  have h2 := mpullback_mlieBracket (I := 𝓘(ℝ, Fin r → ℂ)) (n := ∞) (f := c.symm) (x₀ := z)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (hci.contMDiffAt (c.open_target.mem_nhds hz)) h0
  have h3 : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      mpullback 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm X =ᶠ[𝓝 z] coordField c X := fun X =>
    eventually_of_mem (c.open_target.mem_nhds hz) fun y hy => h1 X y hy
  have h4 : ∀ X Y : Π x : Fin r → ℂ, TangentSpace 𝓘(ℝ, Fin r → ℂ) x,
      mlieBracket 𝓘(ℝ, Fin r → ℂ) X Y z = lieBracketWithin ℝ X Y Set.univ z := fun X Y => by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  refine (h1 _ z hz).symm.trans (h2.trans (((h3 X).mlieBracket_vectorField_eq (h3 Y)).trans
    ((h4 _ _).trans ?_)))
  rw [lieBracketWithin, fderivWithin_univ, fderivWithin_univ]

end Bracket

section Chart

variable {J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  (hc : IsHolomorphicChart (𝓡 m) J c)
include hc

omit [IsManifold (𝓡 m) ∞ M] in
/-- A holomorphic chart is smooth. -/
theorem contMDiffOn_chart : ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ c c.source :=
  fun x hx => (contMDiffAt_pi_space.2 fun a => (hc.holomorphic x hx a).1).contMDiffWithinAt

omit [IsManifold (𝓡 m) ∞ M] in
/-- The value of a two-form in a chart on vectors of the manifold. -/
theorem chartForm_rawDeriv
    (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {z : Fin r → ℂ}
    (hz : z ∈ c.target) (v w : EuclideanSpace ℝ (Fin m)) :
    chartForm Ω c z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
      (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) w) = Ω (c.symm z) v w := by
  have h1 := rawDeriv_symm_chart (contMDiffOn_chart hc) hc.contMDiffOn_symm (c.map_target hz)
  rw [c.right_inv hz] at h1
  rw [chartForm, ContinuousLinearMap.bilinearComp_apply, h1, h1]

omit [IsManifold (𝓡 m) ∞ M] in
/-- The derivative of a smooth function in a chart along a vector of the manifold. -/
theorem fderiv_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {z : Fin r → ℂ} (hz : z ∈ c.target) (hf : ContMDiffAt (𝓡 m) 𝓘(ℝ, F) ∞ f (c.symm z))
    (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y => f (c.symm y)) z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v) =
      rawDeriv (𝓡 m) 𝓘(ℝ, F) f (c.symm z) v := by
  have h1 : DifferentiableAt ℝ (fun y => f (c.symm y)) z := (hf.comp z
    (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt.differentiableAt
      (by simp)
  have h2 := rawDeriv_eq_fderiv_chart (f := f) (contMDiffOn_chart hc) (c.map_target hz)
    (by rwa [c.right_inv hz]) v
  rw [h2, c.right_inv hz]

end Chart

variable {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω}
  {cov : CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m) : M → Type _)}

variable (Ω cov) in
/-- The difference of a connection of a Kähler manifold and that of the form in a chart,
contracted with the metric. -/
def connectionDiff (c : OpenPartialHomeomorph M (Fin r → ℂ)) (z : Fin r → ℂ)
    (X Y Z : Π x : M, TangentSpace (𝓡 m) x) : ℝ :=
  chartForm Ω c z (coordField c (fun x => cov Y x (X x)) z -
    chartCov (chartForm Ω c) (coordField c X) (coordField c Y) z) (Complex.I • coordField c Z z)

section Fields

variable [T2Space M] (htor : cov.torsion = 0)
  (hmet : ∀ Y Z : Π x : M, TangentSpace (𝓡 m) x,
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) → ∀ x v,
      (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) x : TangentSpace (𝓡 m) x →L[ℝ] ℝ) v =
        Ω x (cov Y x v) (K.J x (Z x)) + Ω x (Y x) (K.J x (cov Z x v)))
  (hc : IsHolomorphicChart (𝓡 m) (fun x => K.J x) c)
  (hB : IsKahlerFormOn (chartForm Ω c) c.target) {z : Fin r → ℂ} (hz : z ∈ c.target)
  {X Y Z : Π x : M, TangentSpace (𝓡 m) x}
  (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
  (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
  (hZ : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M))

include hc hz in
omit [T2Space M] in
/-- The metric in a chart. -/
theorem form_J_eq (v w : EuclideanSpace ℝ (Fin m)) : Ω (c.symm z) v (K.J (c.symm z) w) =
    chartForm Ω c z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
      (Complex.I • rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) w) :=
  (chartForm_rawDeriv hc Ω hz v (K.J (c.symm z) w)).symm.trans
    (congrArg (chartForm Ω c z _) (hc.rawDeriv_J (c.map_target hz) w))

include hc hB hz hY hZ in
/-- **The derivative of the metric** on two vector fields, in a chart. -/
theorem rawDeriv_metric (v : EuclideanSpace ℝ (Fin m)) :
    rawDeriv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) (c.symm z) v =
      chartForm Ω c z (chartCov (chartForm Ω c)
        (fun _ => rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v) (coordField c Y) z)
          (Complex.I • coordField c Z z) +
        chartForm Ω c z (coordField c Y z) (Complex.I • chartCov (chartForm Ω c)
          (fun _ => rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v) (coordField c Z) z) := by
  have hs : ∀ {Y : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
        HasFDerivAt (coordField c Y) (fderiv ℝ (coordField c Y) z) z := fun hY =>
    ((contDiffAt_chart_field (contMDiffOn_chart hc) hc.contMDiffOn_symm hY hz).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : (fun y => Ω (c.symm y) (Y (c.symm y)) (K.J (c.symm y) (Z (c.symm y)))) =ᶠ[𝓝 z]
      fun y => chartForm Ω c y (coordField c Y y) (Complex.I • coordField c Z y) :=
    eventually_of_mem (c.open_target.mem_nhds hz) fun y hy => form_J_eq hc hy _ _
  have h2 : HasFDerivAt (fun y => chartForm Ω c y (coordField c Y y)
      (Complex.I • coordField c Z y)) _ z :=
    ((hB.differentiableAt hz).hasFDerivAt.clm_apply (hs hY)).clm_apply
      ((hs hZ).const_smul Complex.I)
  have h3 := fderiv_comp_symm hc hz (K.contMDiff_metric hY hZ (c.symm z)) v
  have h4 := hB.form_christoffel_add hz (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
    (coordField c Y z) (Complex.I • coordField c Z z)
  rw [h1.fderiv_eq, h2.fderiv] at h3
  rw [hB.christoffel_smul_I hz] at h4
  rw [← h3]
  simp only [chartCov, map_add, smul_add, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply]
  rw [← h4]
  ring

include hmet hc hB hz hY hZ in
/-- Both connections are metric. -/
theorem connectionDiff_add :
    connectionDiff Ω cov c z X Y Z + connectionDiff Ω cov c z X Z Y = 0 := by
  have h1 : ∀ v w : Fin r → ℂ, chartForm Ω c z v (Complex.I • w) =
      chartForm Ω c z w (Complex.I • v) := fun v w => by
    have h2 := hB.invariant z hz v (Complex.I • w)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hB.skew z hz, neg_neg] at h2
    exact h2.symm
  have h3 : chartForm Ω c z (coordField c (fun x => cov Y x (X x)) z)
          (Complex.I • coordField c Z z) +
        chartForm Ω c z (coordField c Y z)
          (Complex.I • coordField c (fun x => cov Z x (X x)) z) =
      chartForm Ω c z (chartCov (chartForm Ω c) (coordField c X) (coordField c Y) z)
          (Complex.I • coordField c Z z) +
        chartForm Ω c z (coordField c Y z)
          (Complex.I • chartCov (chartForm Ω c) (coordField c X) (coordField c Z) z) :=
    (congrArg₂ (· + ·) (form_J_eq hc hz _ _) (form_J_eq hc hz _ _)).symm.trans
      ((hmet Y Z hY hZ (c.symm z) (X (c.symm z))).symm.trans
        (rawDeriv_metric hc hB hz hY hZ (X (c.symm z))))
  rw [h1 (coordField c Y z), h1 (coordField c Y z)] at h3
  simp only [connectionDiff, map_sub, sub_apply]
  linarith

include htor hc hB hz hX hY in
omit [T2Space M] in
/-- Both connections have no torsion. -/
theorem connectionDiff_comm : connectionDiff Ω cov c z X Y Z = connectionDiff Ω cov c z Y X Z := by
  have h1 := cov.torsion_eq_zero_iff.1 htor (x := c.symm z)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have h2 := congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z)) h1
  have h3 : coordField c (fun x => cov Y x (X x)) z - coordField c (fun x => cov X x (Y x)) z =
      coordField c (mlieBracket (𝓡 m) X Y) z := (map_sub _ _ _).symm.trans h2
  rw [coordField_mlieBracket (contMDiffOn_chart hc) hc.contMDiffOn_symm hX hY hz] at h3
  rw [connectionDiff, connectionDiff, ← sub_eq_zero, ← sub_apply, ← map_sub]
  have h4 : coordField c (fun x => cov Y x (X x)) z -
      chartCov (chartForm Ω c) (coordField c X) (coordField c Y) z -
      (coordField c (fun x => cov X x (Y x)) z -
        chartCov (chartForm Ω c) (coordField c Y) (coordField c X) z) = 0 := by
    rw [sub_sub_sub_comm, h3, chartCov, chartCov, hB.christoffel_symm hz (coordField c X z)]
    abel
  rw [h4, map_zero, zero_apply]

include htor hmet hc hB hz hX hY hZ in
/-- Both connections agree. -/
theorem connectionDiff_eq_zero : connectionDiff Ω cov c z X Y Z = 0 := by
  have h1 := connectionDiff_add hmet hc hB hz (X := X) hY hZ
  have h2 := connectionDiff_add hmet hc hB hz (X := Y) hZ hX
  have h3 := connectionDiff_add hmet hc hB hz (X := Z) hX hY
  have h4 := connectionDiff_comm htor hc hB hz hX hY (Z := Z)
  have h5 := connectionDiff_comm htor hc hB hz hY hZ (Z := X)
  have h6 := connectionDiff_comm htor hc hB hz hZ hX (Z := Y)
  linarith

include htor hmet hc hB hz hX hY in
/-- **The connection of a Kähler manifold** in a holomorphic chart. -/
theorem coordField_cov : coordField c (fun x => cov Y x (X x)) z =
    chartCov (chartForm Ω c) (coordField c X) (coordField c Y) z := by
  refine sub_eq_zero.1 (hB.eq_zero hz fun w => ?_)
  obtain ⟨Z, hZ, hZw⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z)
    (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z (-(Complex.I • w)))
  have h1 : coordField c Z z = -(Complex.I • w) :=
    (congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z)) hZw).trans
      (rawDeriv_chart_symm (contMDiffOn_chart hc) hc.contMDiffOn_symm hz _)
  have h2 := connectionDiff_eq_zero htor hmet hc hB hz hX hY hZ
  rwa [connectionDiff, h1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h2

include htor hmet hc hB hz hX hY hZ in
/-- The curvature of a Kähler manifold on vector fields in a holomorphic chart. -/
theorem coordField_curvature : coordField c (fun x => cov (fun y => cov Z y (Y y)) x (X x) -
    cov (fun y => cov Z y (X y)) x (Y x) - cov Z x (mlieBracket (𝓡 m) X Y x)) z =
      chartCurvature (chartForm Ω c) z (coordField c X z) (coordField c Y z)
        (coordField c Z z) := by
  have hs : ∀ {X : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContDiffAt ℝ ∞ (coordField c X) z := fun hX =>
    contDiffAt_chart_field (contMDiffOn_chart hc) hc.contMDiffOn_symm hX hz
  have h1 : ∀ {X Y Z : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
        coordField c (fun x => cov (fun y => cov Z y (Y y)) x (X x)) z =
          chartCov (chartForm Ω c) (coordField c X)
            (chartCov (chartForm Ω c) (coordField c Y) (coordField c Z)) z :=
      fun {X Y Z} hX hY hZ => by
    have h2 : coordField c (fun y => cov Z y (Y y)) =ᶠ[𝓝 z]
        chartCov (chartForm Ω c) (coordField c Y) (coordField c Z) :=
      eventually_of_mem (c.open_target.mem_nhds hz) fun y hy =>
        coordField_cov htor hmet hc hB hy hY hZ
    rw [coordField_cov htor hmet hc hB hz hX
      (K.contMDiff_cov_of_torsion_eq_zero cov hmet htor hY hZ), chartCov, chartCov, h2.fderiv_eq,
      h2.self_of_nhds]
  have h3 : coordField c (fun x => cov Z x (mlieBracket (𝓡 m) X Y x)) z =
      chartCov (chartForm Ω c) (fun _ => fderiv ℝ (coordField c Y) z (coordField c X z) -
        fderiv ℝ (coordField c X) z (coordField c Y z)) (coordField c Z) z := by
    rw [coordField_cov htor hmet hc hB hz (Manifold.contMDiff_mlieBracket hX hY) hZ, chartCov,
      chartCov, coordField_mlieBracket (contMDiffOn_chart hc) hc.contMDiffOn_symm hX hY hz]
  rw [← hB.chartCov_commutator hz (hs hX) (hs hY) (hs hZ), ← h1 hX hY hZ, ← h1 hY hX hZ, ← h3]
  exact (map_sub _ _ _).trans (congrArg (· - _) (map_sub _ _ _))

end Fields

/-- **The curvature of a Kähler manifold** in a holomorphic chart. -/
theorem rawDeriv_curvature [T2Space M] (D : Manifold.KahlerConnection K)
    (hc : IsHolomorphicChart (𝓡 m) (fun x => K.J x) c)
    (hB : IsKahlerFormOn (chartForm Ω c) c.target) {z : Fin r → ℂ} (hz : z ∈ c.target)
    (u v w : EuclideanSpace ℝ (Fin m)) :
    rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) (D.R (c.symm z) u v w) =
      chartCurvature (chartForm Ω c) z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) u)
        (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
        (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) w) := by
  obtain ⟨X, hX, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z) u
  obtain ⟨Y, hY, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z) v
  obtain ⟨Z, hZ, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z) w
  exact (congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z))
    (D.R_apply X Y Z hX hY hZ (c.symm z))).trans
      (coordField_curvature D.torsion_eq_zero D.cov_metric hc hB hz hX hY hZ)

end FurtherNotions.HitchinOperator

end
