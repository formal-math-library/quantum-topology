/-
Models of isomorphic bundles over bifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConjugatedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsWithBundle

/-!
# Models of isomorphic bundles

A bundle over a bifold with cylindrical ends which is isomorphic to that of a model, by an
isomorphism that is the identity on the ends, has a model with the same orbifold, the same bundle
and the same ends.  Connections which correspond are the same over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.carry`: the model.

## Main results

* `FurtherProofs.Orbifold.Official.turn_toValue`: sections and two-forms which correspond.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.read_carry`: connections which correspond.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.TwistedOrientation
open FarTopology.Excision (selfDual)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)
open FurtherProofs.InstantonKnot (consForm formMap formMap_apply)
open FurtherProofs.InstantonKnot.Official (quaternionTurn_spinValue_of_mul)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (rotated)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} (g : BifoldMetric A) {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- The self-dual part of a two-form in turned frames. -/
theorem selfDual_conjTwoForm (τ : FrameZeroForm A) (β : FrameTwoForm A) (i : A.Index) (x : Coord 4)
    (μ ν : Fin 4) :
    selfDual g (conjTwoForm τ β) i x μ ν = τ i x * selfDual g β i x μ ν * star (τ i x) := by
  simp only [selfDual, conjTwoForm, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3,
    mul_add, add_mul]

variable [LindelofSpace W] [T2Space W] (hA : ∀ i, Convex ℝ (A.domain i)) (hτ : P.IsBundleIso Q τ)
include hτ

/-- Two-forms which correspond under an isomorphism. -/
private theorem turn_toTwoForm {β β' : FrameTwoForm A} (hβ : P.IsTwoForm β)
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, β' i x μ ν * τ i x = τ i x * β i x μ ν) (j k : Fin 4)
    (p : Bifold A) : turn τ p (toTwoForm g hA β j k p) = toTwoForm g hA β' j k p := by
  rw [toTwoForm_eq, toTwoForm_eq]
  refine quaternionTurn_spinValue_of_mul (hτ.2.1 _ _ (Over.coord_mem (lift p : Over A))) ?_ ?_
  · simp only [rotated, star_sum_end3, star_smul_end3, hβ.2.2.1, smul_neg, Finset.sum_neg_distrib]
  · simp only [rotated, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      congrArg _ (h _ _ (Over.coord_mem (lift p : Over A)) μ ν)

/-- **Sections and two-forms which correspond** under an isomorphism. -/
theorem turn_toValue {v v' : FrameZeroForm A × FrameTwoForm A} (h1 : P.IsZeroForm v.1)
    (h2 : P.IsTwoForm v.2) (h : ∀ i, ∀ x ∈ A.domain i, v'.1 i x * τ i x = τ i x * v.1 i x ∧
      ∀ μ ν, v'.2 i x μ ν * τ i x = τ i x * v.2 i x μ ν) (p : Bifold A) (j : Fin 4) :
    turn τ p (toValue g hA v p j) = toValue g hA v' p j := by
  refine Fin.cases (turn_toSection hτ h1 (fun i x hx => (h i x hx).1) p) (fun a => ?_) j
  have h3 := turn_toTwoForm g hA hτ h2 fun i x hx => (h i x hx).2
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (h3 _ _ p) (h3 _ _ p))

end Four

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

omit [LindelofSpace W] [T2Space W] in
/-- Where an isomorphism is the identity it keeps the components of connections. -/
theorem carriedForm_eq_of_eq_one (D : BifoldEnds g P N ε ρ) {B : FrameOneForm A}
    (hB : ∀ i, ∀ x ∉ A.domain i, B i x = 0) {τ : FrameZeroForm A} {e : κ} {i : (N e).atlas.Index}
    (h1 : ∀ t, ρ e + δ < ε e * t → ∀ x ∈ (N e).atlas.domain i,
      τ (D.index e i) (timeCons t x) = 1) {t : ℝ} (ht : ρ e + δ < ε e * t) (x : Coord 3) :
    carriedForm τ B (D.index e i) (timeCons t x) = B (D.index e i) (timeCons t x) := by
  funext μ
  by_cases hx : timeCons t x ∈ A.domain (D.index e i)
  · have h2 : τ (D.index e i) =ᶠ[𝓝 (timeCons t x)] fun _ => 1 := by
      have h2 : Continuous fun y : Coord 4 => ε e * y 0 := by fun_prop
      filter_upwards [(A.isOpen_domain _).mem_nhds hx, (isOpen_lt continuous_const h2).mem_nhds
        (show ρ e + δ < ε e * timeCons t x 0 from ht)] with y hy hy'
      rw [(D.isPiece e).domain_eq] at hy
      exact (congrArg _ (timeEquiv.apply_symm_apply y).symm).trans (h1 (y 0) hy' _ hy.2)
    have h3 : pderiv μ (τ (D.index e i)) (timeCons t x) = 0 := by
      rw [pderiv, h2.fderiv_eq, fderiv_fun_const]
      rfl
    rw [carriedForm, if_pos hx, h3, h2.self_of_nhds, one_mul, star_one, mul_one, sub_zero]
  · rw [carriedForm, if_neg hx, hB _ _ hx]
    rfl

/-- Endomorphisms which correspond under a rotation. -/
private theorem mul_eq_mul_conj {T : End3} (hT : IsRotation T) (w : End3) :
    w * T = T * (star T * w * star (star T)) := by
  rw [star_star, ← mul_assoc, ← mul_assoc, mul_star_of_isRotation hT, one_mul]

private theorem conj_of_eq_one {T : End3} (hT : T = 1) (w : End3) :
    star T * w * star (star T) = w := by
  rw [hT, star_one, star_one, one_mul, mul_one]

/-- Two changes of the fibres. -/
private theorem formMap_trans_symm {C : Matrix (Fin 4) (Fin 4) ℝ} {U V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {y y' : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : ∀ j, V (y j) = y' j) :
    formMap C ((U.trans V).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) y' =
      formMap C (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) y := by
  refine PiLp.ext fun i => ?_
  rw [formMap_apply, formMap_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg (fun q => C i l • U.symm q)
    ((LinearIsometryEquiv.symm_apply_eq V).2 (h l).symm)

/-- **The model for an isomorphic bundle**: orbifold, bundle and ends are the same. -/
def Model.carry (m : D.Model ho hA S δ) {Q : BifoldBundle A}
    (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (h1 : ∀ e i t, ρ e + δ < ε e * t →
      ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = 1) :
    (D.withBundle hQ).Model ho hA S δ where
  form := carriedForm τ m.form
  isConnection := isConnection_carriedForm hτ m.isConnection
  isConstantAfter e t ht := by
    have h2 (i x) := D.carriedForm_eq_of_eq_one m.isConnection.2.1 (h1 e i) ht x
    refine ⟨(funext₂ fun i x => ?_).trans (m.isConstantAfter e t ht).1,
      (funext₂ fun i x => ?_).trans (m.isConstantAfter e t ht).2⟩
    · exact congrFun (h2 i x) 0
    · exact funext fun μ => congrFun (h2 i x) μ.succ
  frame := m.frame
  bundle := m.bundle
  isIsometry := m.isIsometry
  turn x := (m.turn x).trans (Official.turn τ x)
  matrix := m.matrix
  isBundleMap := by
    have h2 := m.isBundleMap.trans (isBundleMap_turn g ho hA m.isConnection
      (isConnection_carriedForm hτ m.isConnection) hτ m.isConnection (carries_carriedForm hτ))
    rw [OpenPartialHomeomorph.trans_refl, toForm_sub, sub_self] at h2
    convert h2 using 1 <;> funext p <;> simp
  ends := m.ends
  map_eq := m.map_eq
  turn_toSection e p γ hγ hp := by
    have h2 := isZeroForm_conjSection (isBundleIso_star hτ) hγ
    have h3 := Official.turn_toSection hτ h2 (γ' := γ) (fun i x hx =>
      mul_eq_mul_conj (hτ.2.1 i x hx) _) ((m.ends.endAt e).map p)
    refine (congrArg (m.turn ((m.ends.endAt e).map p)).symm ((LinearIsometryEquiv.symm_apply_eq
      _).2 h3.symm)).trans ((m.turn_toSection e p h2 hp).trans ?_)
    exact congrArg spinValue (conj_of_eq_one (h1 e _ _ (by linarith [D.sign_mul_time δ e p.1]) _
      (Over.coord_mem _)) _)
  formMap_toForm e p b hb hp := by
    have h2 := isOneForm_conjForm (isBundleIso_star hτ) hb
    have h3 := turn_toForm g hA hτ h2 (b' := b) (fun i x hx μ => mul_eq_mul_conj (hτ.2.1 i x hx) _)
      ((m.ends.endAt e).map p)
    refine (formMap_trans_symm h3).trans ((m.formMap_toForm e p h2 hp).trans ?_)
    have h4 : ρ e + δ < ε e * D.time δ e p.1 := by linarith [D.sign_mul_time δ e p.1]
    refine congrArg (consForm 3 ℍ[ℝ]) (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
    · exact congrArg spinValue (conj_of_eq_one (h1 e _ _ h4 _ (Over.coord_mem _)) _)
    · exact congrFun (toForm_congr (N e).metric (N e).convex_domain fun i x hx => funext fun μ =>
        conj_of_eq_one (h1 e _ _ h4 _ hx) _) p.2
  formMap_toValue e p v h2 h3 hv hp := by
    have h4 := isZeroForm_conjSection (isBundleIso_star hτ) h2
    have h5 := isTwoForm_conjTwoForm (isBundleIso_star hτ) h3
    have h6 := turn_toValue g hA hτ (v := (_, _)) h4 h5 (v' := v) (fun i x hx =>
      ⟨mul_eq_mul_conj (hτ.2.1 i x hx) _, fun μ ν => mul_eq_mul_conj (hτ.2.1 i x hx) _⟩)
        ((m.ends.endAt e).map p)
    have h7 : ρ e + δ < ε e * D.time δ e p.1 := by linarith [D.sign_mul_time δ e p.1]
    refine (formMap_trans_symm h6).trans ((m.formMap_toValue e p h4 h5 (fun i x hx μ ν => ?_)
      hp).trans ?_)
    · exact (selfDual_conjTwoForm g _ _ i x μ ν).trans
        (congrArg (fun w => star (τ i x) * w * star (star (τ i x))) (hv i x hx μ ν))
    · refine congrArg (consForm 3 ℍ[ℝ]) (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
      · exact congrArg spinValue (conj_of_eq_one (h1 e _ _ h7 _ (Over.coord_mem _)) _)
      · exact congrFun (toForm_congr (N e).metric (N e).convex_domain fun i x hx => funext fun μ =>
          congrArg ((2 : ℝ) • ·) (conj_of_eq_one (h1 e _ _ h7 _ hx) _)) p.2

/-- Corresponding connections are the same over the orbifold. -/
theorem Model.read_carry (m : D.Model ho hA S δ) {Q : BifoldBundle A}
    (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (h1 : ∀ e i t, ρ e + δ < ε e * t →
      ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = 1) {B B' : FrameOneForm A}
    (hB : P.IsConnection B) (h : Carries τ B B') :
    (m.carry hQ hτ h1).read (B' - (m.carry hQ hτ h1).form) = m.read (B - m.form) := funext fun x =>
  formMap_trans_symm (turn_toForm g hA hτ (isOneForm_sub hB m.isConnection) (fun i x hx μ =>
    (sub_mul _ _ _).trans ((congrArg₂ (· - ·) (h i x hx μ)
      (carries_carriedForm hτ i x hx μ)).trans ((sub_sub_sub_cancel_right _ _ _).trans
        (mul_sub _ _ _).symm))) x)

end BifoldEnds

end FurtherProofs.Orbifold.Official
