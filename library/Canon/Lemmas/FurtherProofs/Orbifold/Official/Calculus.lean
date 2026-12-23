/-
Covariant derivatives, curvature and inner products of forms with values in the adjoint bundle of a
bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Reference
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverForms

/-!
# Calculus of forms with values in the adjoint bundle of a bifold bundle

The functions of sections and one-forms over a bifold are those over the manifold, at the chosen
points.  So the covariant derivatives, the curvature, the inner product and the Hodge star are given
by the formulas in the charts, as over a manifold.

## Main definition

* `FurtherProofs.Orbifold.Official.toTwoForm`: a two-form as a function.

## Main results

* `covForm_toSection`, `covExtDeriv_toForm`, `divergence_toForm_add`: covariant derivatives.
* `curvature_toForm`: the curvature of a connection.
* `inner_toForm`: the inner product of one-forms.
* `toForm_starTwo`: the Hodge star of a two-form in dimension three.
* `hasDerivAt_toForm`, `hasDerivAt_ofForm`: derivatives in time.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace
open FarTopology.Excision.ParallelFrame (spinCLM)
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open InstantonWeb.FlatModel (smul_zero_end star_zero_end)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' b : FrameOneForm A} {γ : FrameZeroForm A}

theorem toSection_add (a b : FrameZeroForm A) : toSection (a + b) = toSection a + toSection b :=
  funext fun _ => map_add spinCLM _ _

theorem toSection_smul (c : ℝ) (b : FrameZeroForm A) : toSection (c • b) = c • toSection b :=
  funext fun _ => map_smul spinCLM c _

theorem toSection_neg (b : FrameZeroForm A) : toSection (-b) = -toSection b :=
  funext fun _ => map_neg spinCLM _

theorem toForm_add (a b : FrameOneForm A) : toForm g hA (a + b) = toForm g hA a + toForm g hA b :=
  funext fun p => congrFun (InstantonKnot.Official.toForm_add (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overForm a) (overForm b)) (lift p)

theorem toForm_smul (c : ℝ) (b : FrameOneForm A) : toForm g hA (c • b) = c • toForm g hA b :=
  funext fun p => congrFun (InstantonKnot.Official.toForm_smul (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) c (overForm b)) (lift p)

theorem toForm_sub (a b : FrameOneForm A) : toForm g hA (a - b) = toForm g hA a - toForm g hA b :=
  funext fun p => congrFun (InstantonKnot.Official.toForm_sub (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overForm a) (overForm b)) (lift p)

theorem hasDerivAt_toForm {b : ℝ → FrameOneForm A} {b' : FrameOneForm A} {t : ℝ}
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => b s i x μ) (b' i x μ) t) (p : Bifold A) :
    HasDerivAt (fun s => toForm g hA (b s) p) (toForm g hA b' p) t :=
  InstantonKnot.Official.hasDerivAt_toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (b := fun s => overForm (b s)) (b' := overForm b')
      (fun i => h i.1) (lift p)

theorem hasDerivAt_ofForm {a : ℝ → Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {a' : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {t : ℝ}
    (h : ∀ p, HasDerivAt (fun s => a s p) (a' p) t) (i : A.Index) (x : Coord n) (μ : Fin n) :
    HasDerivAt (fun s => ofForm g hA P (a s) i x μ) (ofForm g hA P a' i x μ) t := by
  unfold ofForm
  split_ifs
  · have h1 (ν : Fin n) : HasDerivAt (fun s => components g hA (a s (A.chart i x)) (chosen i x) ν)
        (components g hA (a' (A.chart i x)) (chosen i x) ν) t :=
      InstantonKnot.Official.hasDerivAt_ofForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
        (isOriented_overAtlas A) (fun i => hA i.1) (fun _ => h _) _ _ ν
    exact HasDerivAt.fun_sum fun ν _ =>
      (((h1 ν).const_mul _).mul_const _).fun_const_smul _
  · exact hasDerivAt_const _ _

/-- A one-form is determined by its components in the charts. -/
theorem toForm_indicator (b : FrameOneForm A) :
    toForm g hA (fun i => (A.domain i).indicator (b i)) = toForm g hA b :=
  funext fun p => congrFun (InstantonKnot.Official.toForm_indicator (I := 𝓘(ℝ, Coord n))
    (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) (overForm b)) (lift p)

/-- A two-form as a function: its values on two vectors of the frame. -/
def toTwoForm (β : FrameTwoForm A) (i j : Fin n) (p : Bifold A) : ℍ[ℝ] :=
  InstantonKnot.Official.toTwoForm (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (fun i => β i.1) i j (lift p : Over A)

include hA in
/-- The section on the manifold over the bifold which belongs to a section. -/
private theorem pullSection_eq (hγ : P.IsZeroForm γ) :
    pullSection (fun m y => InstantonKnot.Official.quaternionTurn (rotation P m y)) (toSection γ) =
      InstantonKnot.Official.toSection (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
        (fun i => hA i.1) fun i => γ i.1 :=
  funext fun y => (pullSection_toSection hγ y).trans (toSection_over g hA γ y).symm

/-- **The covariant derivative of a section.** -/
theorem covForm_toSection (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (hγ : P.IsZeroForm γ) : (quaternionBundle g ho hA hB).covForm (toForm g hA (B' - B))
      (toSection γ) = toForm g hA (covDeriv B' γ) := by
  funext p
  have h := congrFun ((isInvariant_overQuaternions g ho hA hB).pullForm_covForm
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _) (a := toForm g hA (B' - B))
      (isSmooth_toSection g ho hA hB hγ)) (lift p)
  rw [IsInvariant.pullForm_lift (isInvariant_overQuaternions g ho hA hB),
    pullForm_toForm g ho hA (isOneForm_sub hB' hB), pullSection_eq g hA hγ] at h
  exact h.trans (congrFun (InstantonKnot.Official.covForm_toSection (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (isConnection_overForm hB') (isZeroForm_over hγ)) (lift p))

/-- **The covariant exterior derivative of a one-form.** -/
theorem covExtDeriv_toForm (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (hb : P.IsOneForm b) (i j : Fin n) (p : Bifold A) :
    (quaternionBundle g ho hA hB).covExtDeriv (toForm g hA (B' - B)) (toForm g hA b) i j p =
      toTwoForm g hA (covCurl B' b) i j p := by
  have h := (isInvariant_overQuaternions g ho hA hB).covExtDeriv_quaternionBundle
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _) (a := toForm g hA (B' - B))
      (isSmooth_toForm g ho hA hB hb) i j p
  rw [pullForm_toForm g ho hA (isOneForm_sub hB' hB), pullForm_toForm g ho hA hb] at h
  exact h.trans (InstantonKnot.Official.covExtDeriv_toForm (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (isConnection_overForm hB') (isOneForm_overForm hb) i j (lift p))

/-- **The covariant divergence of a one-form.** -/
theorem divergence_toForm_add (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (hb : P.IsOneForm b) (p : Bifold A) :
    (quaternionBundle g ho hA hB).divergence (toForm g hA b) p +
      ∑ i, ⁅toForm g hA (B' - B) p i, toForm g hA b p i⁆ = -toSection (covAdjoint g B' b) p := by
  have h := (isInvariant_overQuaternions g ho hA hB).covDivergence_quaternionBundle
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _) (a := toForm g hA (B' - B))
      (isSmooth_toForm g ho hA hB hb) p
  rw [pullForm_toForm g ho hA (isOneForm_sub hB' hB), pullForm_toForm g ho hA hb] at h
  refine h.trans ((InstantonKnot.Official.divergence_toForm_add (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (isConnection_overForm hB') (isOneForm_overForm hb) (lift p)).trans ?_)
  exact congrArg (-·) (toSection_over g hA (covAdjoint g B' b) (lift p))

/-- **The curvature of a connection.** -/
theorem curvature_toForm (hB : P.IsConnection B) (hB' : P.IsConnection B') (i j : Fin n)
    (p : Bifold A) : (quaternionBundle g ho hA hB).curvature (toForm g hA (B' - B)) i j p =
      toTwoForm g hA (curvature B') i j p := by
  have h := (isInvariant_overQuaternions g ho hA hB).curvature_quaternionBundle
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _)
      (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) i j p
  rw [pullForm_toForm g ho hA (isOneForm_sub hB' hB)] at h
  exact h.trans (InstantonKnot.Official.curvature_toForm (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (isConnection_overForm hB') i j (lift p))

omit [LindelofSpace M] [T2Space M] in
/-- The inner product of one-forms does not depend on the chart. -/
private theorem sum_innerEnd_eq {a : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b)
    {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ)
    {r : Coord n} (hr : r ∈ U) :
    ∑ μ, ∑ ν, (g.gram i r)⁻¹ μ ν * innerEnd (a i r μ) (b i r ν) =
      ∑ μ, ∑ ν, (g.gram j (ψ r))⁻¹ μ ν * innerEnd (a j (ψ r) μ) (b j (ψ r) ν) := by
  obtain ⟨h, H⟩ := exists_isFrameChange P hl
  have hh := H.isRotation hr
  set J := jacobian ψ r
  have hJ : J.det ≠ 0 := by
    rw [det_jacobian_eq_det_fderiv]
    exact det_fderiv_lift_ne_zero hl hr
  have h1 {b : FrameOneForm A} (hb : P.IsOneForm b) (μ : Fin n) :
      b i r μ = star (h r) * (∑ ν, J ν μ • b j (ψ r) ν) * star (star (h r)) := by
    rw [star_star, mul_assoc, H.mul_oneForm hb hr μ, ← mul_assoc, hh.1, one_mul]
  have h2 (α β : Fin n) : (g.gram j (ψ r))⁻¹ α β =
      ∑ μ, ∑ ν, J α μ * (g.gram i r)⁻¹ μ ν * J β ν := by
    rw [← (gram_congruence hJ (g.gram_lift i j U ψ hl r hr)).2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [h1 ha, h1 hb, innerEnd_conj (isRotation_star hh), h2, innerEnd_sum_left,
    innerEnd_sum_right, innerEnd_smul_left, innerEnd_smul_right, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun μ _ => (Finset.sum_congr rfl fun ν _ =>
    Finset.sum_comm).trans Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl
      fun α _ => (Finset.sum_congr rfl fun μ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by ring))))

/-- The zero form is a connection of the trivial bundle. -/
private theorem isConnection_zero : (overBundle A).IsConnection (0 : FrameOneForm (overAtlas A)) :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => star_zero_end.trans neg_zero.symm, fun i j U ψ _ r _ _ μ => by
      have h : pderiv μ (fun t => (overBundle A).transition i j t (ψ t)) r = 0 := by
        show fderiv ℝ (fun _ => (1 : End3)) r _ = 0
        simp
      simp [h, smul_zero_end]⟩

/-- **The inner product of one-forms.** -/
theorem inner_toForm {a : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) :
    ⟪toForm g hA a (A.chart i x), toForm g hA b (A.chart i x)⟫ =
      (∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a i x μ) (b i x ν)) / 4 := by
  obtain ⟨U, ψ, hl, hU, hψ, -⟩ := exists_toChosen hx
  rw [sum_innerEnd_eq g ha hb hl hU, hψ]
  have h := InstantonKnot.Official.inner_toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) isConnection_zero (isOneForm_overForm ha)
      (isOneForm_overForm hb) (chosen i x).coord_mem
  rwa [show (overAtlas A).chart (chosen i x).index (chosen i x).coord = chosen i x from
    Over.mk_coord _] at h

/-- **The Hodge star of a two-form** in dimension three. -/
theorem toForm_starTwo {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
    (hA : ∀ i, Convex ℝ (A.domain i)) {β : FrameTwoForm A} (hβ : ∀ i x μ ν, β i x ν μ = -β i x μ ν)
    (i : Fin 3) (p : Bifold A) :
    toForm g hA (starTwo g β) p i = toTwoForm g hA β (i + 1) (i + 2) p :=
  InstantonKnot.Official.toForm_starTwo (I := 𝓘(ℝ, Coord 3)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (β := fun i => β i.1) (fun i => hβ i.1) i (lift p)

end FurtherProofs.Orbifold.Official
