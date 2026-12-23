/-
Operators over the cylinder without gauge fixing have an infinite dimensional cokernel.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Operators without gauge fixing

The values of the linearised anti-self-duality operator with gauge fixing are pairs of a function
and a 1-form.  An operator on the sections over an open part of the cylinder whose values have no
function component, as without gauge fixing, is not onto in any of the weighted spaces, and its
cokernel has infinite dimension: it has no framing.

## Main results

* `SingularInstanton.SobolevData.not_surjOn_of_fst_eq_zero`: such an operator is not onto.
* `SingularInstanton.SobolevData.not_isFraming_of_fst_eq_zero`: it has no framing.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology Polynomial
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- A continuous function on the cylinder that vanishes almost everywhere is zero there. -/
theorem eq_zero_of_ae_cylinderMeasure {f : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ} (hf : Continuous f)
    (h : ∀ᵐ p ∂cylinderMeasure, f p = 0) (t : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : f (t, x) = 0 := by
  have hm : MeasurePreserving (Prod.map id Subtype.val :
      ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × EuclideanSpace ℝ (Fin 4))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
      cylinderMeasure :=
    (MeasurePreserving.id _).prod ⟨measurable_subtype_coe, rfl⟩
  have h1 := hm.quasiMeasurePreserving.ae h
  have h2 : (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f (p.1, p.2)) =
      fun _ => 0 := Continuous.ae_eq_iff_eq _ (by fun_prop) continuous_const |>.1 h1
  exact congrFun h2 (t, x)

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {D : PairPath → PairPath}
  {η : PairPath} {ε : ℝ}

/-- The integral of the zero class. -/
theorem integralAgainst_ofClass_zero (η : PairPath) : integralAgainst η (ofClass 0) = 0 :=
  (integralAgainst_congr η (w := 0) (AEEqFun.coeFn_zero.mono fun p hp =>
    (valueAt_ofClass 0 p).trans hp)).trans (by simp [integralAgainst, valueAt])

/-- A section that is orthogonal to the values of an operator is orthogonal to those of its
closure. -/
theorem integralAgainst_extend (hV : S.IsQuadratic S.valueNorm) (hη : η ∈ S.testSections)
    (h0 : ∀ φ ∈ S.testSections, integralAgainst η (D φ) = 0) (u : SectionClass) :
    integralAgainst η (ofClass (S.extend D ε u)) = 0 := by
  by_cases h : ∃! w, S.IsImage D ε u w
  · obtain ⟨-, hw, φ, hφ, -, h2⟩ := h.choose_spec.1
    rw [extend, dif_pos h]
    refine tendsto_nhds_unique (tendsto_integralAgainst hV hη hw.2 h2) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    by_cases hm : AEStronglyMeasurable (valueAt (D (φ n))) cylinderMeasure
    · rw [integralAgainst_congr η (valueAt_ofClass_toClass hm), h0 _ (hφ n)]
    · rw [toClass, dif_neg hm, integralAgainst_ofClass_zero]
  · rw [extend, dif_neg h, integralAgainst_ofClass_zero]

/-- For finitely many sections there is a function with compact support, orthogonal to them. -/
theorem exists_orthogonal (hS : S.IsOpenPart) {t₀ : ℝ} {x₀ : ℍ[ℝ]} (hx : x₀ ∈ S.slice t₀) {m : ℕ}
    {ψ : Fin m → PairPath} (hψ : ∀ j, ψ j ∈ S.testSections) :
    ∃ η ∈ S.testSections, (∀ p a, (valueAt η p).2 a = 0) ∧ (∀ j, integralAgainst η (ψ j) = 0) ∧
      integralAgainst η η ≠ 0 := by
  obtain ⟨U, hU, hUS⟩ := hS.exists_isOpen
  have hx1 := hS.norm_eq_one t₀ x₀ hx
  have hU' : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ U} :=
    hU.preimage (continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd))
  set y₀ := Quaternion.linearIsometryEquivTuple x₀
  have he : toQuaternion y₀ = x₀ := Quaternion.linearIsometryEquivTuple.symm_apply_apply x₀
  have hy₀ : y₀ ∈ Metric.sphere 0 1 :=
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ x₀).trans hx1)
  obtain ⟨g, hgU, hgc, hg, -, hg1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hU'.mem_nhds (show (t₀, y₀) ∈ _ by
      rw [Set.mem_ofPred_eq, he]
      exact (hUS t₀ x₀ hx1).1 hx))
  let η : ℝ[X] → PairPath := fun P => bumpSection (fun p => P.eval p.1 * g p) (imUnit 0, 0)
  have hP (P : ℝ[X]) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P.eval p.1 * g p :=
    ((P.contDiff_aeval (n := ∞)).comp contDiff_fst).mul hg
  have hPc (P : ℝ[X]) : HasCompactSupport
      fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P.eval p.1 * g p := hgc.mul_left
  have hη (P : ℝ[X]) : η P ∈ S.testSections :=
    bumpSection_mem_testSections (fun t x hx => (hUS t x hx).2) (hP P) (hPc P)
      ((tsupport_mul_subset_right).trans hgU) ⟨re_imUnit 0, fun _ => rfl⟩
  have hη' (P : ℝ[X]) (u : PairPath) : integralAgainst (η P) u =
      ∫ p, (P.eval p.1 * g p) * ⟪imUnit 0, (valueAt u p).1⟫ ∂cylinderMeasure := by
    rw [integralAgainst_eq]
    refine integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)
    simp [η, valueAt_bumpSection _ _ hp, valueInner, real_inner_smul_left]
  have hi (P : ℝ[X]) (j : Fin m) : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      (P.eval p.1 * g p) * ⟪imUnit 0, (valueAt (ψ j) p).1⟫) cylinderMeasure := by
    obtain ⟨-, -, -, -, C, hC⟩ := exists_norm_valueAt_le (hψ j)
    refine ((hP P).continuous.integrable_of_hasCompactSupport (hPc P)).mul_bdd (c := C)
      (AEStronglyMeasurable.inner (𝕜 := ℝ) aestronglyMeasurable_const
        (continuous_fst.comp_aestronglyMeasurable (aestronglyMeasurable_of_test (hψ j)))) ?_
    filter_upwards [hC] with p hp
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_imUnit, one_mul]
    exact (norm_fst_le _).trans (by simpa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal] using hp)
  let L : Polynomial.degreeLT ℝ (m + 1) →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun P j => integralAgainst (η P) (ψ j)
      map_add' := fun P Q => funext fun j => by
        simp only [hη', Pi.add_apply]
        rw [← integral_add (hi _ j) (hi _ j)]
        simp [add_mul]
      map_smul' := fun c P => funext fun j => by
        simp only [hη', Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        simp [mul_assoc] }
  obtain ⟨P, hL, hP0⟩ : ∃ P, L P = 0 ∧ P ≠ 0 := by
    by_contra h
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw =>
      by_contra fun h0 => h ⟨w, hw, h0⟩
    have h4 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(Polynomial.degreeLTEquiv ℝ (m + 1)).finrank_eq] at h4
    simp at h4
  refine ⟨η P, hη P, fun p a => ?_, congrFun hL, fun h => hP0 (Subtype.ext ?_)⟩
  · simp only [η, valueAt, bumpSection]
    split_ifs <;> simp
  · have h1 : ∫ p, (P.1.eval p.1 * g p) * (P.1.eval p.1 * g p) ∂cylinderMeasure = 0 := by
      rw [← h, hη']
      refine integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)
      simp [η, valueAt_bumpSection _ _ hp, inner_smul_right, norm_imUnit]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun p => mul_self_nonneg _)
      (((hP P.1).continuous.mul (hP P.1).continuous).integrable_of_hasCompactSupport
        (hPc P.1).mul_left)).1 h1
    refine Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds t₀ ?_)
    have h3 : ∀ᶠ t in 𝓝 t₀, g (t, y₀) ≠ 0 :=
      (hg.continuous.comp (Continuous.prodMk_left y₀)).continuousAt.eventually_ne (by simp [hg1])
    filter_upwards [h3] with t ht
    exact (mul_eq_zero.1 (eq_zero_of_ae_cylinderMeasure (hP P.1).continuous
      (h2.mono fun p hp => mul_self_eq_zero.1 hp) t ⟨y₀, hy₀⟩)).resolve_right ht

variable (hV : S.IsQuadratic S.valueNorm) (hS : S.IsOpenPart) {t : ℝ} {x : ℍ[ℝ]}
  (hx : x ∈ S.slice t) (hD : ∀ φ ∈ S.testSections, ∀ p, (valueAt (D φ) p).1 = 0)
include hV hS hx hD

/-- **An operator whose values have no function component is not onto**, in any weight. -/
theorem not_surjOn_of_fst_eq_zero (ε : ℝ) :
    ¬Set.SurjOn (S.extend D ε) (S.domain D ε) (S.values ε) := fun h => by
  obtain ⟨η, hη, h2, -, hne⟩ := exists_orthogonal hS hx (m := 0) (ψ := Fin.elim0) fun j => j.elim0
  obtain ⟨u, -, hu⟩ := h (hV.toClass_mem ε hη)
  refine hne ?_
  rw [← integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test hη)), ← hu]
  exact integralAgainst_extend hV hη (fun φ hφ => by simp [integralAgainst, h2, hD φ hφ]) u

/-- **Such an operator has no framing**: its cokernel has infinite dimension. -/
theorem not_isFraming_of_fst_eq_zero (b : Border PairPath PairPath) : ¬S.IsFraming D b :=
  fun h => by
  obtain ⟨η, hη, h2, hψ, hne⟩ := exists_orthogonal hS hx h.1.1
  obtain ⟨ε, hε⟩ := h.2.exists
  obtain ⟨⟨u, c⟩, ⟨-, hu⟩, -⟩ := hε.2.2.2.2 (toClass η) (hV.toClass_mem ε hη) 0
  change Fin b.m → ℝ at c
  have hm (j : Fin b.m) : toClass (b.ψ j) ∈ hV.squareSubmodule ε := hV.toClass_mem ε (h.1.1 j)
  have key (s : Finset (Fin b.m)) :
      integralAgainst η (ofClass (∑ j ∈ s, c j • toClass (b.ψ j))) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using integralAgainst_ofClass_zero η
    | insert j s hj ih =>
      have hs : ∑ j ∈ s, c j • toClass (b.ψ j) ∈ hV.squareSubmodule ε :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)
      rw [Finset.sum_insert hj, add_comm, integralAgainst_add_smul hV hη hs.2 (hm j).2, ih,
        integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (h.1.1 j))),
        hψ j, mul_zero, add_zero]
  have hu' : S.extend D ε u + ∑ j, c j • toClass (b.ψ j) = toClass η := congrArg Prod.fst hu
  refine hne ?_
  have hs : ∑ j, c j • toClass (b.ψ j) ∈ hV.squareSubmodule ε :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)
  have he : S.extend D ε u ∈ hV.squareSubmodule ε := by
    rw [eq_sub_of_add_eq hu']
    exact Submodule.sub_mem _ (hV.toClass_mem ε hη) hs
  have e := integralAgainst_add_smul hV hη he.2 hs.2 1
  rw [← integralAgainst_congr η (valueAt_ofClass_toClass (aestronglyMeasurable_of_test hη)), ← hu',
    ← one_smul ℝ (∑ j, _), e, key, mul_zero, add_zero]
  exact integralAgainst_extend hV hη (fun φ hφ => by simp [integralAgainst, h2, hD φ hφ]) u

end SobolevData

/-- **Over the cylinder of a link with an arc** an operator whose values have no function component
is not onto in any weight and has no framing, in any norms equivalent to those of the end. -/
theorem AuxData.not_surjOn_of_fst_eq_zero {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (hΓ : Γ.complement.Nonempty) {S : SobolevData}
    (hS : S.IsEquivalent (cylinderData Γ.complement a.metric)) {D : PairPath → PairPath}
    (hD : ∀ u p, (valueAt (D u) p).1 = 0)
    (h0 : ∀ u p, toQuaternion p.2 ∉ Γ.complement → valueAt (D u) p = 0) :
    (∀ ε, ¬Set.SurjOn (S.extend D ε) (S.domain D ε) (S.values ε)) ∧ ∀ b, ¬S.IsFraming D b := by
  obtain ⟨x, hx⟩ := hΓ
  have h1 := isOpenPart_cylinderData (G := a.metric) Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter
  have h2 (φ : PairPath) (_ : φ ∈ S.testSections) (p) (hp : toQuaternion p.2 ∉ S.slice p.1) :
      valueAt (D φ) p = 0 := h0 φ p (by rwa [hS.slice_eq] at hp)
  refine ⟨fun ε => ?_, fun b => ?_⟩
  · rw [hS.extend_eq (fun _ _ => rfl) h2, hS.domain_eq (fun _ _ => rfl) h2, hS.values_eq]
    exact SobolevData.not_surjOn_of_fst_eq_zero a.isQuadratic_cylinderData h1 (t := 0) hx
      (fun φ _ => hD φ) ε
  · rw [hS.isFraming_iff (fun _ _ => rfl) h2]
    exact SobolevData.not_isFraming_of_fst_eq_zero a.isQuadratic_cylinderData h1 (t := 0) hx
      (fun φ _ => hD φ) b

end SingularInstanton
