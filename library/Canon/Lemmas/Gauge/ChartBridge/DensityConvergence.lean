/-
Anti-self-duality and the energy density under convergence of connections in local gauges.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Lemmas.Gauge.ChartBridge.Density
import Canon.Lemmas.Gauge.ChartBridge.Duality
import Canon.Lemmas.Gauge.ChartBridge.GaugedForm
import Canon.Lemmas.Gauge.MatrixBundle.CurvatureChange
import Canon.Lemmas.Gauge.Patching.LimitForms
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# Anti-self-duality and energy density of a limit

When the forms of anti-self-dual connections in local gauges converge with all derivatives in a
preferred chart, the limit form is anti-self-dual and the energy densities converge to its
density, uniformly near every point.  The same holds for connections converging under
isomorphisms of bundles.

## Main definitions

* `Gauge.ChartBridge.formDensity`: half the sum of the squared entries of a matrix valued
  two-form on an orthonormal basis.
* `Gauge.ChartBridge.coordDensity`: the same from the coordinates of a form and its derivative.

## Main results

* `Gauge.ChartBridge.hodgeStar_limitForm_eq_neg`: the limit form is anti-self-dual.
* `Gauge.ChartBridge.tendstoLocallyUniformlyOn_curvatureDensity`: the densities converge.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Bundle Matrix.Norms.L2Operator RealInnerProductSpace
open Gauge.CurvatureEstimates (Space basisVec pd)
open SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.ChartBridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {N : ℕ}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- The value of the star of a two-form at a point is a combination, independent of the form, of
its values there. -/
theorem exists_hodgeStar_eq_sum (x : M) (v w : TangentSpace (𝓡 4) x) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u u' : ι → TangentSpace (𝓡 4) x),
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        (F : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] X),
        Manifold.hodgeStar g o 2 F x ![v, w] = ∑ i, c i • F x ![u i, u' i] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 4) x) = finrank ℝ (Space 4)) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Space 4))
  have h : 2 + 2 = finrank ℝ (Space 4) := finrank_euclideanSpace_fin.symm
  set s := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  refine ⟨_ × _, inferInstance, fun i => (2 : ℝ)⁻¹ *
    (o.toFun x).volumeFormL h ![s i.1, s i.2, v, w], fun i => s i.1, fun i => s i.2, ?_⟩
  intro X _ _ F
  refine (hodgeStar_two_form_apply_eq_sum (o.toFun x) h (F x) v w).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum, smul_smul]
  rfl

/-- A pair of vectors is a pair of values. -/
theorem fin_two_eta {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i => by fin_cases i <;> rfl

/-- A linear image of the values of an anti-self-dual form is anti-self-dual. -/
theorem hodgeStar_eq_neg_of_map {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {F : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] X}
    {F' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Y} {x : M}
    (hFF' : ∀ v w, F' x ![v, w] = L (F x ![v, w]))
    (hF : Manifold.hodgeStar g o 2 F x = -F x) : Manifold.hodgeStar g o 2 F' x = -F' x := by
  ext1 v
  rw [fin_two_eta v]
  obtain ⟨ι, _, c, u, u', hc⟩ := exists_hodgeStar_eq_sum g o x (v 0) (v 1)
  have h := congrArg (fun a => L (a ![v 0, v 1])) hF
  simp only [hc, map_sum, map_smul, ← hFF', ContinuousAlternatingMap.neg_apply, map_neg] at h
  rw [hc, h, ContinuousAlternatingMap.neg_apply]

/-- Anti-self-duality at a point passes to limits of the values. -/
theorem hodgeStar_eq_neg_of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] X}
    {F' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] X} {x : M}
    (hlim : ∀ v w, Tendsto (fun n => F n x ![v, w]) l (𝓝 (F' x ![v, w])))
    (hF : ∀ᶠ n in l, Manifold.hodgeStar g o 2 (F n) x = -F n x) :
    Manifold.hodgeStar g o 2 F' x = -F' x := by
  ext1 v
  rw [fin_two_eta v]
  obtain ⟨ι, _, c, u, u', hc⟩ := exists_hodgeStar_eq_sum g o x (v 0) (v 1)
  rw [hc, ContinuousAlternatingMap.neg_apply]
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => (hlim (u i) (u' i)).const_smul (c i)) (hlim _ _).neg
    (hF.mono fun n hn => ?_)
  show ∑ i, c i • F n x ![u i, u' i] = _
  rw [← hc, hn, ContinuousAlternatingMap.neg_apply]

/-- The values of two-forms at a point converge when those on the coordinate frame of a chart
do. -/
theorem tendsto_pair_of_frame {κ : Type*} {l : Filter κ} {e : OpenPartialHomeomorph M (Space 4)}
    (he : IsSmoothChart e) {z : Space 4} (hz : z ∈ e.target)
    {F : κ → TangentSpace (𝓡 4) (e.symm z) [⋀^Fin 2]→L[ℝ] V}
    {F' : TangentSpace (𝓡 4) (e.symm z) [⋀^Fin 2]→L[ℝ] V}
    (h : ∀ p q, Tendsto (fun n => F n ![frame e p z, frame e q z]) l
      (𝓝 (F' ![frame e p z, frame e q z])))
    (v w : TangentSpace (𝓡 4) (e.symm z)) :
    Tendsto (fun n => F n ![v, w]) l (𝓝 (F' ![v, w])) := by
  obtain ⟨B, hB⟩ := he.exists_frame_basis hz
  have hexp : ∀ G : TangentSpace (𝓡 4) (e.symm z) [⋀^Fin 2]→L[ℝ] V, G ![v, w] =
      ∑ p, ∑ q, (B.repr v p * B.repr w q) • G ![frame e p z, frame e q z] := by
    intro G
    let π₂ : TangentSpace (𝓡 4) (e.symm z) →ₗ[ℝ] TangentSpace (𝓡 4) (e.symm z) →ₗ[ℝ] V :=
      LinearMap.mk₂ ℝ (fun x y => G ![x, y])
        (fun x x' y => G.toAlternatingMap.map_vecCons_add ![y] x x')
        (fun c x y => G.toAlternatingMap.map_vecCons_smul ![y] c x)
        (fun x y y' => by
          rw [G.apply_pair_swap (y + y') x, G.apply_pair_swap y x, G.apply_pair_swap y' x,
            ← neg_add]
          exact congrArg Neg.neg (G.toAlternatingMap.map_vecCons_add ![x] y y'))
        (fun c x y => by
          rw [G.apply_pair_swap (c • y) x, G.apply_pair_swap y x, smul_neg]
          exact congrArg Neg.neg (G.toAlternatingMap.map_vecCons_smul ![x] c y))
    show π₂ v w = _
    conv_lhs => rw [← B.sum_repr v, ← B.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
    rfl
  simp only [hexp]
  exact tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (h p q).const_smul _

section Density

/-- Half the sum of the squared absolute values of the entries of a matrix valued two-form on
the pairs of an orthonormal basis of the tangent space, as in the energy density of a
connection. -/
def formDensity (x : M) (F : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖F ![e a, e b] p q‖ ^ 2

/-- The energy density is a supremum of densities of forms. -/
theorem curvatureDensity_eq_iSup
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    (x : M) : A.curvatureDensity g x =
      ⨆ i : {i // x ∈ P.baseSet i}, formDensity g x (A.curvature i.1 x) :=
  rfl

/-- The Frobenius norm is unchanged by unitary conjugation. -/
theorem sum_norm_sq_conj {s : Matrix (Fin N) (Fin N) ℂ}
    (hs : s ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ p, ∑ q, ‖(s * X * star s) p q‖ ^ 2 = ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  rw [← frobForm_self, ← frobForm_self, frobForm_conj hs]

/-- The density depends on a form only up to unitary conjugation of its values. -/
theorem formDensity_conj {x : M} {s : Matrix (Fin N) (Fin N) ℂ}
    (hs : s ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    {F F' : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ v w, F' ![v, w] = s * F ![v, w] * star s) : formDensity g x F' = formDensity g x F := by
  simp only [formDensity, h, sum_norm_sq_conj hs]

/-- The energy density is the density of the curvature in any member of the cover. -/
theorem curvatureDensity_eq_formDensity
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    {i : P.ι} {x : M} (hi : x ∈ P.baseSet i) :
    A.curvatureDensity g x = formDensity g x (A.curvature i x) := by
  rw [curvatureDensity_eq_iSup]
  have : Nonempty {j // x ∈ P.baseSet j} := ⟨⟨i, hi⟩⟩
  refine (iSup_congr fun j => ?_).trans ciSup_const
  have hs := Matrix.mem_specialUnitaryGroup_iff.1 (P.transition_mem j.1 i x ⟨j.2, hi⟩)
  refine (formDensity_conj g hs.1 fun v w => ?_)
  rw [A.transition_mul_curvature j.1 i ⟨j.2, hi⟩ v w, mul_assoc, (Unitary.mem_iff.1 hs.1).2,
    mul_one]

/-- The component in the directions `p`, `q` of the curvature of a form with value and derivative
`v`. -/
def coordCurv (v : (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
    (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) (p q : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  v.2 (basisVec p) (basisVec q) - v.2 (basisVec q) (basisVec p) +
    (v.1 (basisVec p) * v.1 (basisVec q) - v.1 (basisVec q) * v.1 (basisVec p))

/-- The density in coordinates, from an inverse Gram matrix and the value and derivative of a
form. -/
def coordDensity (v : (Fin 4 → Fin 4 → ℝ) × (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
    (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) : ℝ :=
  coordEnergy v.1 (coordCurv v.2)

/-- The coordinate density is smooth. -/
theorem contDiff_coordDensity : ContDiff ℝ ∞ (coordDensity (N := N)) := by
  set B : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap
        ∘ₗ frobForm) with hB
  have hf : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, frobForm X Y = B X Y := fun X Y => rfl
  have hT : ∀ p q, ContDiff ℝ ∞ (fun v => coordCurv (N := N) v p q) := fun p q => by
    have h1 : ∀ r, ContDiff ℝ ∞ (fun v : (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
        (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) => v.1 (basisVec r)) :=
      fun r => contDiff_fst.clm_apply contDiff_const
    have h2 : ∀ r t, ContDiff ℝ ∞ (fun v : (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
        (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) =>
          v.2 (basisVec r) (basisVec t)) :=
      fun r t => (contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const
    exact ((h2 p q).sub (h2 q p)).add (((h1 p).mul (h1 q)).sub ((h1 q).mul (h1 p)))
  have hG : ∀ p r, ContDiff ℝ ∞ (fun v : (Fin 4 → Fin 4 → ℝ) ×
      (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
      (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) => v.1 p r) :=
    fun p r => contDiff_pi.1 (contDiff_pi.1 contDiff_fst p) r
  unfold coordDensity coordEnergy
  simp only [hf]
  exact contDiff_const.mul (ContDiff.sum fun p _ => ContDiff.sum fun q _ => ContDiff.sum fun r _ =>
    ContDiff.sum fun s _ => ((hG p r).mul (hG q s)).mul
      ((B.contDiff.comp ((hT p q).comp contDiff_snd)).clm_apply ((hT r s).comp contDiff_snd)))

/-- A form with the coordinates of a curvature has the coordinate density. -/
theorem formDensity_eq_coordDensity {e : OpenPartialHomeomorph M (Space 4)}
    (he : IsSmoothChart e) {z : Space 4} (hz : z ∈ e.target)
    {F : TangentSpace (𝓡 4) (e.symm z) [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {v : (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
      (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ)}
    (hF : ∀ p q, F ![frame e p z, frame e q z] = coordCurv v p q) :
    formDensity g (e.symm z) F = coordDensity (fun p q => (gram g e z)⁻¹ p q, v) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (e.symm z)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨hsymm, hGH, -⟩ := he.inv_gram_spec g hz
  have key := sum_orthonormal_eq_sum_gram frobForm (pairMap F)
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm z))) (d := fun p => frame e p z)
    (by show Fintype.card (Fin 4) = finrank ℝ (EuclideanSpace ℝ (Fin 4)); simp)
    (G := fun p q => (gram g e z)⁻¹ p q) hsymm hGH
  simp only [formDensity, coordDensity, coordEnergy]
  congr 1
  simp only [frobForm_self] at key
  refine key.trans ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
    fun r _ => Finset.sum_congr rfl fun s _ => ?_
  show _ * frobForm (F ![frame e p z, frame e q z]) (F ![frame e r z, frame e s z]) = _
  rw [hF, hF]

end Density

section Limit

variable {g o} {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} {c : M}
  {U : Set M} {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ}

/-- In a preferred chart the form in a local gauge has the components of the gauged form. -/
theorem coordGaugedForm_chartAt (A : P.Connection) (hU : IsOpen U) (hσ : P.IsLocalGauge U σ)
    {z : Space 4} (hz : z ∈ (chartAt (Space 4) c).target)
    (hy : (chartAt (Space 4) c).symm z ∈ U) (p : Fin 4) :
    coordGaugedForm A σ (chartAt (Space 4) c) p z = A.gaugedForm σ c z (basisVec p) := by
  have hsrc : (chartAt (Space 4) c).symm z ∈ (extChartAt (𝓡 4) c).source := by
    rw [extChartAt_source]
    exact (chartAt (Space 4) c).map_target hz
  rw [gaugedForm_extChartAt (fun a (ha : a ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) =>
      (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) (isSmoothChart_chartAt c) A hU hσ
      (fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) hz hy hsrc p]
  have hid : (fun y => extChartAt (𝓡 4) c ((chartAt (Space 4) c).symm y)) =ᶠ[𝓝 z] id :=
    eventually_of_mem ((chartAt (Space 4) c).open_target.mem_nhds hz)
      fun y hy => (chartAt (Space 4) c).right_inv hy
  rw [hid.fderiv_eq, fderiv_id, show extChartAt (𝓡 4) c ((chartAt (Space 4) c).symm z) = z from
    (chartAt (Space 4) c).right_inv hz]
  rfl

/-- In a local gauge the values of the curvature on the frame are the curvature of the gauged
form. -/
theorem coordCurv_gaugedForm (A : P.Connection) (hU : IsOpen U) (hσ : P.IsLocalGauge U σ)
    {z : Space 4} (hz : z ∈ (chartAt (Space 4) c).target)
    (hy : (chartAt (Space 4) c).symm z ∈ U) {i : P.ι}
    (hi : (chartAt (Space 4) c).symm z ∈ P.baseSet i)
    (hd : DifferentiableAt ℝ (A.gaugedForm σ c) z) (p q : Fin 4) :
    coordCurv (A.gaugedForm σ c z, fderiv ℝ (A.gaugedForm σ c) z) p q =
      σ i ((chartAt (Space 4) c).symm z) *
        coordTwoForm (chartAt (Space 4) c) (A.curvature i) p q z *
          star (σ i ((chartAt (Space 4) c).symm z)) := by
  rw [← curvature_coordGaugedForm (fun a (ha : a ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) =>
      (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) (isSmoothChart_chartAt c) A hU hσ hz hy hi]
  have heq : ∀ r, coordGaugedForm A σ (chartAt (Space 4) c) r =ᶠ[𝓝 z]
      fun w => A.gaugedForm σ c w (basisVec r) := fun r =>
    eventually_of_mem (((chartAt (Space 4) c).symm.isOpen_inter_preimage hU).mem_nhds ⟨hz, hy⟩)
      fun w hw => coordGaugedForm_chartAt A hU hσ hw.1 hw.2 r
  have hpd : ∀ r t, fderiv ℝ (A.gaugedForm σ c) z (basisVec r) (basisVec t) =
      pd r (coordGaugedForm A σ (chartAt (Space 4) c) t) z := fun r t => by
    rw [pd, (heq t).fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [coordCurv, hpd, coordGaugedForm_chartAt A hU hσ hz hy]

/-- The values of `dβ + β ∧ β`, `β` the form of a limit given in the chart at `c`, on the frame of
that chart. -/
theorem coordCurv_limitForm (hU : IsOpen U) (hUc : U ⊆ (extChartAt (𝓡 4) c).source)
    {α : Space 4 → Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : ∀ y ∈ U, ∃ O, IsOpen O ∧ extChartAt (𝓡 4) c y ∈ O ∧ ContDiffOn ℝ ∞ α O)
    {z : Space 4} (hz : z ∈ (chartAt (Space 4) c).target)
    (hy : (chartAt (Space 4) c).symm z ∈ U) (p q : Fin 4) :
    coordTwoForm (chartAt (Space 4) c)
      (Manifold.extDeriv (𝓡 4) (MatrixBundle.limitForm (𝓡 4) c α) +
        Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
          (MatrixBundle.limitForm (𝓡 4) c α) (MatrixBundle.limitForm (𝓡 4) c α)) p q z =
      coordCurv (α z, fderiv ℝ α z) p q := by
  set e := chartAt (Space 4) c with he
  set β := MatrixBundle.limitForm (𝓡 4) c α with hβ
  have hcoord : ∀ r, ∀ w ∈ e.target, coordForm e β r w = α w (basisVec r) := fun r w hw => by
    rw [coordForm, hβ, MatrixBundle.limitForm_apply]
    congr 1
    · rw [show extChartAt (𝓡 4) c (e.symm w) = e (e.symm w) from rfl, e.right_inv hw]
    · exact (isSmoothChart_chartAt c).mfderiv_frame hw r
  have hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 4) (e.symm z) β) (range (𝓡 4))
      (extChartAt (𝓡 4) (e.symm z) (e.symm z)) :=
    ((MatrixBundle.contDiffOn_limitForm hU hUc hα (e.symm z)).contDiffAt
      (((continuousOn_extChartAt_symm (e.symm z)).isOpen_inter_preimage
        (isOpen_extChartAt_target _) hU).mem_nhds
          ⟨mem_extChartAt_target _, by rw [mem_preimage, extChartAt_to_inv]; exact hy⟩)
      ).contDiffWithinAt
  obtain ⟨O, hO, hzO, hαO⟩ := hα _ hy
  rw [show extChartAt (𝓡 4) c (e.symm z) = e (e.symm z) from rfl, e.right_inv hz] at hzO
  have hd : DifferentiableAt ℝ α z :=
    (hαO.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)
  have heq : ∀ r, coordForm e β r =ᶠ[𝓝 z] fun w => α w (basisVec r) := fun r =>
    eventually_of_mem (e.open_target.mem_nhds hz) (hcoord r)
  have hpd : ∀ r t, fderiv ℝ α z (basisVec r) (basisVec t) = pd r (coordForm e β t) z :=
    fun r t => by
      rw [pd, (heq t).fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
      simp
  rw [(isSmoothChart_chartAt c).coordTwoForm_extDeriv_add_wedgeOne hz hη p q]
  simp only [coordCurv, hpd]
  rw [← he, hcoord _ z hz, hcoord _ z hz]

variable {κ : Type*} {l : Filter κ} {A : κ → P.Connection}
  {σ : κ → P.ι → M → Matrix (Fin N) (Fin N) ℂ}
  {α : Space 4 → Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ}
  (hU : IsOpen U) (hUc : U ⊆ (extChartAt (𝓡 4) c).source)
  (hσ : ∀ᶠ n in l, P.IsLocalGauge U (σ n))
  (hα : ∀ y ∈ U, TendstoNear l (fun n => (A n).gaugedForm (σ n) c) α (extChartAt (𝓡 4) c y))
include hU hUc hσ hα

/-- **The limit of anti-self-dual connections is anti-self-dual.** -/
theorem hodgeStar_limitForm_eq_neg [l.NeBot] (hA : ∀ n, (A n).IsAntiSelfDual g o) {x : M}
    (hx : x ∈ U) :
    Manifold.hodgeStar g o 2 (Manifold.extDeriv (𝓡 4) (MatrixBundle.limitForm (𝓡 4) c α) +
        Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
          (MatrixBundle.limitForm (𝓡 4) c α) (MatrixBundle.limitForm (𝓡 4) c α)) x =
      -(Manifold.extDeriv (𝓡 4) (MatrixBundle.limitForm (𝓡 4) c α) +
        Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
          (MatrixBundle.limitForm (𝓡 4) c α) (MatrixBundle.limitForm (𝓡 4) c α)) x := by
  set e := chartAt (Space 4) c with he
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.target, e.symm z = x := by
    have hxs : x ∈ e.source := by simpa only [extChartAt_source] using hUc hx
    exact ⟨e x, e.map_source hxs, e.left_inv hxs⟩
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  have h0 : TendstoNear l (fun n => (A n).gaugedForm (σ n) c) α z := by
    have h := hα _ hx
    rwa [show extChartAt (𝓡 4) c (e.symm z) = z from e.right_inv hz] at h
  obtain ⟨O, hO, hzO, hOc, hαO, -⟩ := id h0
  have hconj : ∀ n, ∃ F : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ,
      ∀ y v w, F y ![v, w] = σ n i y * (A n).curvature i y ![v, w] * star (σ n i y) := fun n =>
    ⟨fun y => ((ContinuousLinearMap.mul ℝ _ (σ n i y)).comp
      ((ContinuousLinearMap.mul ℝ _).flip (star (σ n i y)))).compContinuousAlternatingMap
        ((A n).curvature i y), fun y v w => by simp [mul_assoc]⟩
  choose F hF using hconj
  refine hodgeStar_eq_neg_of_tendsto g o (l := l) (F := F) (tendsto_pair_of_frame
    (isSmoothChart_chartAt c) hz fun p q => ?_) (.of_forall fun n => ?_)
  · change Tendsto _ l (𝓝 (coordTwoForm e _ p q z))
    rw [coordCurv_limitForm hU hUc (fun y hy => by
      obtain ⟨O, hO, hyO, -, hαO, -⟩ := hα y hy
      exact ⟨O, hO, hyO, hαO⟩) hz hx]
    have hT := ((h0.prodMk h0.fderiv).tendsto_apply)
    have hc : Continuous fun v : (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
        (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) => coordCurv v p q := by
      unfold coordCurv
      fun_prop
    refine ((hc.tendsto _).comp hT).congr' ?_
    filter_upwards [hσ, hOc] with n hn hn'
    show coordCurv _ p q = _
    rw [coordCurv_gaugedForm (A n) hU hn hz hx hi
      ((hn'.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)), hF]
    rfl
  · refine hodgeStar_eq_neg_of_map g o
      ((ContinuousLinearMap.mul ℝ _ (σ n i (e.symm z))).comp
        ((ContinuousLinearMap.mul ℝ _).flip (star (σ n i (e.symm z)))))
      (fun v w => ?_) (hA n i _ hi)
    rw [hF]
    simp [mul_assoc]

/-- **The energy densities converge**, uniformly near every point, to the density of the limit
form. -/
theorem tendstoLocallyUniformlyOn_curvatureDensity :
    TendstoLocallyUniformlyOn (fun n => (A n).curvatureDensity g)
      (fun x => formDensity g x
        ((Manifold.extDeriv (𝓡 4) (MatrixBundle.limitForm (𝓡 4) c α) +
          Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
            (MatrixBundle.limitForm (𝓡 4) c α) (MatrixBundle.limitForm (𝓡 4) c α)) x)) l U := by
  set e := chartAt (Space 4) c with he
  have hsmooth : ∀ y ∈ U, ∃ O, IsOpen O ∧ extChartAt (𝓡 4) c y ∈ O ∧ ContDiffOn ℝ ∞ α O :=
    fun y hy => by
      obtain ⟨O, hO, hyO, -, hαO, -⟩ := hα y hy
      exact ⟨O, hO, hyO, hαO⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hxs : x ∈ e.source := by simpa only [extChartAt_source] using hUc hx
  have hz : e x ∈ e.target := e.map_source hxs
  have h0 : TendstoNear l (fun n => (A n).gaugedForm (σ n) c) α (e x) := hα x hx
  have hG : ContDiffOn ℝ ∞ (fun w => fun p q => (gram g e w)⁻¹ p q) e.target :=
    contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q =>
      (contDiffOn_inv_gram_of_posDef g (fun w hw => (isSmoothChart_chartAt c).posDef_gram g hw)
        ((isSmoothChart_chartAt c).contDiffOn_gram g)).1 p q
  have : FiniteDimensional ℝ (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) := inferInstance
  have : FiniteDimensional ℝ (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) := inferInstance
  have : FiniteDimensional ℝ ((Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
      (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) := inferInstance
  have : FiniteDimensional ℝ ((Fin 4 → Fin 4 → ℝ) × (Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ) ×
      (Space 4 →L[ℝ] Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) := inferInstance
  have hD : TendstoNear l
      (fun n => coordDensity ∘ fun w => ((fun p q => (gram g e w)⁻¹ p q),
        (A n).gaugedForm (σ n) c w, fderiv ℝ ((A n).gaugedForm (σ n) c) w))
      (coordDensity ∘ fun w => ((fun p q => (gram g e w)⁻¹ p q), α w, fderiv ℝ α w)) (e x) :=
    ((tendstoNear_const e.open_target hz hG).prodMk (h0.prodMk h0.fderiv)).comp isOpen_univ
      contDiff_coordDensity.contDiffOn (mem_univ _)
  obtain ⟨O, hO, hzO, hOc, hαO, -⟩ := id h0
  obtain ⟨W, hW, hzW, -, -, hdW⟩ := hD
  refine ⟨U ∩ (e.source ∩ e ⁻¹' (O ∩ W)), mem_nhdsWithin_of_mem_nhds
    ((hU.inter (e.isOpen_inter_preimage (hO.inter hW))).mem_nhds ⟨hx, hxs, hzO, hzW⟩), ?_⟩
  filter_upwards [hσ, hOc, (hdW 0).eventually_norm_sub_lt hε] with n hn hn' hn'' y hy
  have hy' : e y ∈ e.target := e.map_source hy.2.1
  have hyU : e.symm (e y) ∈ U := by rw [e.left_inv hy.2.1]; exact hy.1
  have h1 : (A n).curvatureDensity g (e.symm (e y)) = coordDensity
      ((fun p q => (gram g e (e y))⁻¹ p q), (A n).gaugedForm (σ n) c (e y),
        fderiv ℝ ((A n).gaugedForm (σ n) c) (e y)) := by
    obtain ⟨i, hi⟩ := P.exists_mem (e.symm (e y))
    rw [curvatureDensity_eq_gauged g (isSmoothChart_chartAt c) (A n) hU hn hy' hyU]
    show coordEnergy _ _ = coordEnergy _ _
    refine congrArg _ (funext₂ fun p q => ?_)
    rw [coordCurv_gaugedForm (A n) hU hn hy' hyU hi
      ((hn'.contDiffAt (hO.mem_nhds hy.2.2.1)).differentiableAt (by simp)),
      formCurv_coordGaugedForm (isSmoothChart_chartAt c) (A n) hU hn hy' hyU hi]
  have h2 := formDensity_eq_coordDensity g (isSmoothChart_chartAt c) hy'
    (F := (Manifold.extDeriv (𝓡 4) (MatrixBundle.limitForm (𝓡 4) c α) +
      Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
        (MatrixBundle.limitForm (𝓡 4) c α) (MatrixBundle.limitForm (𝓡 4) c α)) (e.symm (e y)))
    (v := (α (e y), fderiv ℝ α (e y)))
    fun p q => coordCurv_limitForm hU hUc hsmooth hy' hyU p q
  have h3 := hn'' (e y) hy.2.2.2
  rw [e.left_inv hy.2.1] at h1 h2
  rw [dist_eq_norm, norm_sub_rev, h1, h2]
  exact h3

end Limit

end Gauge.ChartBridge

end
