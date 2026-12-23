/-
A connection over the complement of a link with an arc for which the operator of orientations has no
framing.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.InstantonFloer.PathOperator
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.InstantonFloer.WildFunction
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# A connection without orientations

For a function `s` on the 3-sphere that is measurable on no open set, the operator that orients the
connection `s i`, in the direction of the first vector of the left-invariant frame, carries no
function `g j ≠ 0` to a measurable section, since `[s i, g j] = 2 s g k`.  On classes of sections it
is zero there, so its kernel has infinite dimension and it has no framing.

## Main results

* `SingularInstanton.AuxData.exists_forall_not_isFraming`: for all auxiliary data there is such a
  connection.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology Polynomial
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

/-- The 1-form with the values `s i` on the first vector of the frame and zero on the others. -/
def axisForm (s : ℍ[ℝ] → ℝ) : Form := fun b x => if b = 0 then s x • imUnit 0 else 0

/-- The derivative of a curve without `k`-component has none. -/
theorem imK_deriv_eq_zero {c : ℝ → ℍ[ℝ]} (hc : ∀ r, (c r).imK = 0) (r : ℝ) :
    (deriv c r).imK = 0 := by
  have e (q : ℍ[ℝ]) : innerSL ℝ (imUnit 2) q = q.imK := by
    simp [Quaternion.inner_def, show (imUnit 2).re = 0 from rfl, show (imUnit 2).imI = 0 from rfl,
      show (imUnit 2).imJ = 0 from rfl, show (imUnit 2).imK = 1 from rfl]
  by_cases h : DifferentiableAt ℝ c r
  · have h1 := (innerSL ℝ (imUnit 2)).hasFDerivAt.comp_hasDerivAt r h.hasDerivAt
    have h2 : (fun r => innerSL ℝ (imUnit 2) (c r)) = fun _ => 0 :=
      funext fun r => (e _).trans (hc r)
    have h3 := h1.deriv
    rw [e] at h3
    rw [← h3]
    exact (congrArg (fun f => deriv f r) h2).trans (deriv_const r 0)
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

variable {V : Set ℍ[ℝ]} {G : Gram} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ} {s : ℍ[ℝ] → ℝ}

/-- The operator that orients the connection `s i`, on a function with values in `ℝ j` that is zero
for negative times. -/
theorem imK_endOperator {u : PairPath} {h : ℝ → ℍ[ℝ] → ℝ} (h2 : ∀ t, (u t).2 = 0)
    (h1 : ∀ t x, (u t).1 x = h t x • imUnit 1) (h0 : ∀ t ≤ 0, ∀ x, h t x = 0) (t : ℝ) {x : ℍ[ℝ]}
    (hx : x ∈ V) :
    ((endOperator V G f v (axisForm s) u t).2 0 x).imK = -(2 * (h t x * s x)) := by
  have hk1 : (imUnit 1).imK = 0 := rfl
  have hd : timeDeriv u t = (fun x => deriv (fun s => (u s).1 x) t, 0) := by
    refine Prod.ext rfl (funext fun a => funext fun x => ?_)
    simp [timeDeriv, h2]
  rcases le_or_gt t 0 with ht | ht
  · have hu : u t = 0 := Prod.ext (funext fun x => by simp [h1, h0 t ht]) (h2 t)
    simp only [endOperator, transitionOperator, hd, hu, complexStructure_zero, perturbedHessian_zero,
      smul_zero, sub_zero, add_zero, restrict, Pi.zero_apply, Set.indicator_of_mem hx, h0 t ht]
    simp
  · have hs : Real.smoothTransition (-t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hK : (frameDeriv 0 (u t).1 x).imK = 0 :=
      imK_deriv_eq_zero (fun r => by simp [h1, hk1]) 0
    simp only [endOperator, transitionOperator, hd, hs, zero_div, sub_zero, one_smul, zero_smul,
      restrict, Set.indicator_of_mem hx, perturbedHessian, extendedHessian, h2, Prod.snd_add,
      Pi.add_apply, Pi.zero_apply]
    have e := lie_imUnit 2
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, Ring.lie_def] at e
    have e1 : ⁅axisForm s 0 x, (u t).1 x⁆ = (2 * (h t x * s x)) • imUnit 2 := by
      rw [h1, axisForm, if_pos rfl, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
        mul_comm (h t x), ← smul_sub, e, smul_smul]
      congr 1
      ring
    have e2 : covDeriv (axisForm s) (u t).1 0 x =
        frameDeriv 0 (u t).1 x + (2 * (h t x * s x)) • imUnit 2 := by rw [covDeriv, e1]
    have e3 : starTwo G (covCurl (axisForm s) 0) 0 x = 0 := by
      simp [starTwo, covCurl, frameDeriv, Ring.lie_def]
    rw [e2, e3]
    simp [hK, show (imUnit 2).imK = 1 from rfl, starTwo]

/-- An operator that is zero on a space of smooth sections of infinite dimension has no framing. -/
theorem SobolevData.not_isFraming_of_family {S : SobolevData} (hN : S.IsQuadratic S.norm)
    (hV : S.IsQuadratic S.valueNorm) {D : PairPath → PairPath} (φ : ℝ[X] → PairPath)
    (hφ : ∀ P, φ P ∈ S.testSections) (hφa : ∀ (P R : ℝ[X]) (c : ℝ),
      toClass (φ (P + c • R)) = toClass (φ P) + c • toClass (φ R))
    (hφ0 : ∀ P, toClass (φ P) = 0 → P = 0) (hD : ∀ P, toClass (D (φ P)) = 0)
    (b : Border PairPath PairPath) : ¬ S.IsFraming D b := by
  rintro ⟨-, hb⟩
  obtain ⟨ε, -, -, hadd, hsmul, hsol⟩ := hb.exists
  have himg (P : ℝ[X]) : S.IsImage D ε (toClass (φ P)) 0 := by
    refine ⟨hN.toClass_mem ε (hφ P), hV.zero_mem ε, fun _ => φ P, fun _ => hφ P, ?_, ?_⟩
    · simpa only [sub_self, hN.normSq_zero] using tendsto_const_nhds
    · simpa only [hD, sub_self, hV.normSq_zero] using tendsto_const_nhds
  have hext (P : ℝ[X]) : S.extend D ε (toClass (φ P)) = 0 := by
    unfold SobolevData.extend
    split_ifs with h
    · exact h.unique h.choose_spec.1 (himg P)
    · rfl
  have hz : toClass (φ 0) = 0 := by
    have e := hφa 0 0 1
    rwa [smul_zero, add_zero, one_smul ℝ (toClass (φ 0)), left_eq_add] at e
  let L : ℝ[X] →ₗ[ℝ] (Fin (classBorder b).n → ℝ) :=
    { toFun := fun P => (classBorder b).Q (toClass (φ P))
      map_add' := fun P R => by
        have e := hφa P R 1
        rw [one_smul ℝ R, one_smul ℝ (toClass (φ R))] at e
        rw [e, hadd _ ⟨0, himg P⟩ _ ⟨0, himg R⟩]
      map_smul' := fun c P => by
        have e := hφa 0 P c
        rw [zero_add, hz, zero_add] at e
        rw [e, hsmul c _ ⟨0, himg P⟩, RingHom.id_apply] }
  have hL : ¬ Function.Injective L := fun h => Polynomial.not_finite (Module.Finite.of_injective L h)
  obtain ⟨P, hP, hP0⟩ : ∃ P, L P = 0 ∧ P ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hL
  obtain ⟨z, -, hz'⟩ := hsol 0 (hV.zero_mem ε) 0
  have h1 (R : ℝ[X]) (hR : (classBorder b).Q (toClass (φ R)) = 0) :
      (toClass (φ R), (0 : Fin (classBorder b).m → ℝ)) = z := by
    refine hz' _ ⟨⟨0, himg R⟩, ?_⟩
    have h2 : ∑ j, (0 : Fin (classBorder b).m → ℝ) j • (classBorder b).ψ j = 0 :=
      Finset.sum_eq_zero fun j _ => zero_smul ℝ ((classBorder b).ψ j)
    rw [Border.extend, hext, hR, h2, Matrix.mulVec_zero, add_zero, add_zero]
  have h2 := (h1 P hP).trans (h1 0 (map_zero L)).symm
  exact hP0 (hφ0 P ((congrArg Prod.fst h2).trans hz))

/-- A connection `s i` in the direction of the first vector of the frame, where `s` is measurable
nowhere, has no framing: the operator that orients it is zero on sections of infinite dimension. -/
theorem not_isFraming_axisForm
    (hq : (cylinderData V G).IsQuadratic (cylinderData V G).norm)
    (hs : ∀ g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ, Continuous g →
      (∃ p, ‖toQuaternion p.2‖ = 1 ∧ g p ≠ 0) →
        ¬ AEStronglyMeasurable (fun p => g p * s (toQuaternion p.2)) cylinderMeasure)
    {g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgV : ∀ p ∈ tsupport g, 0 < p.1 ∧ (‖toQuaternion p.2‖ = 1 → toQuaternion p.2 ∈ V))
    (hg0 : ∃ p, ‖toQuaternion p.2‖ = 1 ∧ g p ≠ 0) (b : Border PairPath PairPath) :
    ¬ (cylinderData V G).IsFraming (endOperator V G f v (axisForm s)) b := by
  intro hb
  set S := cylinderData V G
  set D := endOperator V G f v (axisForm s)
  let φ : ℝ[X] → PairPath := fun P => SobolevData.bumpSection (fun p => P.eval p.1 * g p) (imUnit 1, 0)
  have hPg (P : ℝ[X]) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P.eval p.1 * g p :=
    ((by simpa using P.contDiff_aeval (𝕜 := ℝ) ∞ : ContDiff ℝ ∞ fun t => P.eval t).comp
      contDiff_fst).mul hg
  have hφ (P : ℝ[X]) : φ P ∈ S.testSections := by
    refine SobolevData.bumpSection_mem_testSections (U := {q | ‖q.2‖ = 1 → q.2 ∈ V}) (fun t x hx h => h hx)
      (hPg P) hgc.mul_left (fun p hp => (hgV p (tsupport_mul_subset_right hp)).2)
      ⟨re_imUnit 1, fun _ => rfl⟩
  have hwild (P : ℝ[X]) (hP : P ≠ 0) : ¬ AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P.eval p.1 * g p * s (toQuaternion p.2))
      cylinderMeasure := by
    refine hs _ (hPg P).continuous ?_
    obtain ⟨⟨t, x⟩, hx, h1⟩ := hg0
    by_contra! h2
    refine hP (P.eq_zero_of_infinite_isRoot ?_)
    have h3 : {r | g (r, x) ≠ 0} ∈ 𝓝 t :=
      (hg.continuous.comp (by fun_prop : Continuous fun r : ℝ => (r, x))).continuousAt.eventually_ne
        h1
    exact (infinite_of_mem_nhds t h3).mono fun r hr =>
      (mul_eq_zero.1 (h2 (r, x) hx)).resolve_right hr
  have hval (P : ℝ[X]) {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : ‖toQuaternion p.2‖ = 1) :
      valueAt (φ P) p = (P.eval p.1 * g p) • (imUnit 1, 0) := SobolevData.valueAt_bumpSection _ _ hp
  have hD (P : ℝ[X]) : toClass (D (φ P)) = 0 := by
    have h1 : ∀ᵐ p ∂cylinderMeasure, ((valueAt (D (φ P)) p).2 0).imK =
        -(2 * (P.eval p.1 * g p * s (toQuaternion p.2))) := by
      filter_upwards [SobolevData.ae_norm_eq_one] with p hp
      have e : Quaternion.linearIsometryEquivTuple (toQuaternion p.2) = p.2 := by
        rw [toQuaternion_eq_symm, LinearIsometryEquiv.apply_symm_apply]
      by_cases hV : toQuaternion p.2 ∈ V
      · refine (imK_endOperator (u := φ P) (h := fun t x => open Classical in if ‖x‖ = 1 then
          P.eval t * g (t, Quaternion.linearIsometryEquivTuple x) else 0) (fun t => ?_)
          (fun t x => ?_) (fun t ht x => ?_) p.1 hV).trans ?_
        · funext a x
          simp [φ, SobolevData.bumpSection]
        · simp only [φ, SobolevData.bumpSection, ite_smul, zero_smul]
        · have h0 : g (t, Quaternion.linearIsometryEquivTuple x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => (hgV _ h).1.not_ge ht
          simp only [h0, mul_zero, ite_self]
        · simp only [hp, if_true, e]
      · have h0 : g p = 0 := image_eq_zero_of_notMem_tsupport fun h => hV ((hgV _ h).2 hp)
        simp [h0, D, valueAt, endOperator, transitionOperator, restrict, hV]
    by_cases hP : P = 0
    · have h2 : φ P = 0 := by
        refine funext fun t => Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
          simp [φ, SobolevData.bumpSection, hP]
      have h3 : timeDeriv 0 = 0 := funext fun t => by
        refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
          simp [timeDeriv]
      have h4 : D 0 = 0 := funext fun t => by
        simp only [D, endOperator, transitionOperator, Pi.zero_apply, h3, complexStructure_zero,
          perturbedHessian_zero, smul_zero, sub_zero, add_zero]
        refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
          simp [restrict]
      rw [h2, h4, toClass_zero]
    · refine dif_neg fun hm => hwild P hP ?_
      have h2 : Continuous fun w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => (-1 / 2 : ℝ) * (w.2 0).imK :=
        continuous_const.mul (Quaternion.continuous_imK.comp
          ((continuous_apply 0).comp continuous_snd))
      refine (h2.comp_aestronglyMeasurable hm).congr (h1.mono fun p hp => ?_)
      simp only [hp]
      ring
  have hφa (P R : ℝ[X]) (c : ℝ) : toClass (φ (P + c • R)) = toClass (φ P) + c • toClass (φ R) := by
    rw [← toClass_add_smul (SobolevData.aestronglyMeasurable_of_test (hφ P))
      (SobolevData.aestronglyMeasurable_of_test (hφ R))]
    refine toClass_congr (SobolevData.ae_norm_eq_one.mono fun p hp => ?_)
    rw [hval _ hp, valueAt_add, valueAt_smul, Pi.add_apply, Pi.smul_apply, hval _ hp, hval _ hp,
      smul_smul, ← add_smul]
    congr 1
    simp
    ring
  refine SobolevData.not_isFraming_of_family hq hq φ hφ hφa (fun P h2 => by_contra fun hP0 =>
    hwild P hP0 ?_) hD b hb
  refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
  filter_upwards [coeFn_toClass (SobolevData.aestronglyMeasurable_of_test (hφ P)),
    SobolevData.ae_norm_eq_one, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
      (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h3 h4 h5
  rw [h2, h5, hval P h4] at h3
  have h6 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => w.1.imJ) h3
  have h7 : P.eval p.1 * g p = 0 := by simpa [show (imUnit 1).imJ = 1 from rfl] using h6
  rw [h7, zero_mul]

/-- **A connection without orientations.**  For all auxiliary data some form is no connection with
orientations: the operator that would orient it has no framing. -/
theorem AuxData.exists_forall_not_isFraming {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (J : TangentField Γ.link) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    ∃ β : Form, ∀ b, ¬ (cylinderData Γ.complement a.metric).IsFraming
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) b := by
  obtain ⟨s, hs⟩ := exists_wild
  have hx' := hx
  rw [Γ.complement_eq_inter] at hx'
  have e : toQuaternion (Quaternion.linearIsometryEquivTuple x) = x := by
    rw [toQuaternion_eq_symm, LinearIsometryEquiv.symm_apply_apply]
  have hN : {p : ℝ × EuclideanSpace ℝ (Fin 4) | 0 < p.1 ∧ toQuaternion p.2 ∈ Γ.singularSetᶜ} ∈
      𝓝 ((1 : ℝ), Quaternion.linearIsometryEquivTuple x) := by
    refine ((isOpen_lt continuous_const continuous_fst).inter
      (Γ.isClosed_singularSet.isOpen_compl.preimage
        (continuous_toQuaternion.comp continuous_snd))).mem_nhds ⟨one_pos (α := ℝ), ?_⟩
    simpa only [Set.mem_preimage, Function.comp_apply, e] using hx'.1
  obtain ⟨g, hgN, hgc, hg, -, hg1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hN
  refine ⟨axisForm s, not_isFraming_axisForm a.isQuadratic_cylinderData hs hg hgc (fun p hp =>
    ⟨(hgN hp).1, fun h1 => ?_⟩) ⟨_, ?_, hg1.trans_ne one_ne_zero⟩⟩
  · rw [Γ.complement_eq_inter]
    exact ⟨(hgN hp).2, mem_sphere_zero_iff_norm.2 h1⟩
  · rw [e]
    exact mem_sphere_zero_iff_norm.1 hx'.2

end SingularInstanton

end
