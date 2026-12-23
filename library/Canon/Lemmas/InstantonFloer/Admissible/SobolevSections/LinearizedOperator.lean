/-
The linearised operator of a path of connections on the weighted Sobolev spaces.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeHessian
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.FirstOrder
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Weights
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The linearised operator of a path of connections

The operator `d/dt + K_B` of a path `B` of connections, without a perturbation, is a differential
operator of first order over the cylinder.  Its coefficients are bounded on the compact parts of the
charts if `B` is, so that it extends to the weighted Sobolev spaces.  On `exp (-ε t) L²₁` it is
conjugate to the operator `d/dt + K_B - ε` on `L²₁`.

## Main definitions and results

* `InstantonFloer.Admissible.firstPart`, `InstantonFloer.Admissible.zeroPart`: the coefficients.
* `InstantonFloer.Admissible.isFirstOrder_linearizedOperator`: the operator is of first order.
* `InstantonFloer.Admissible.IsFirstOrder.extend_sub_smul`: the conjugate operator.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb GaugeAnalysis FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- If the derivative in time has the coefficient one, then the product with `exp (ε t)` conjugates
the operator on `exp (-ε t) L²₁` to its difference with `ε` on `L²₁`. -/
theorem IsFirstOrder.extend_sub_smul {D : (ℝ → FramePair A) → ℝ → FramePair A}
    {a : A.Index → ℝ × Coord 3 →
      (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3)}
    {b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)}
    (h : IsFirstOrder P D a b)
    (ha : ∀ i p v, a i p ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight v) = v) (ε : ℝ)
    (u : SectionClass A) : extend P 0 (fun φ => D φ - ε • φ) (classExp A ε u) =
      classExp A ε (extend P ε D u) := by
  rw [← sub_self ε]
  refine extend_classExp (fun φ hφ => ?_) u
  have hφ' := expEquiv_mem_testSections ε hφ
  suffices h1 : ∀ i p, valueAt (D (expEquiv A ε φ) - ε • expEquiv A ε φ) i p =
      valueAt (expEquiv A ε (D φ)) i p by
    funext t
    exact Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (h1 i (t, x)))
      (funext fun i => funext fun x => congrArg Prod.snd (h1 i (t, x)))
  intro i p
  by_cases hp : p.2 ∈ A.domain i
  · let e (q : ℝ × Coord 3) : ℝ := Real.exp (ε * q.1)
    have he : HasFDerivAt e ((e p * ε) • ContinuousLinearMap.fst ℝ ℝ (Coord 3)) p := by
      have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Coord 3) (p := p)).const_mul ε).exp
      rwa [smul_smul] at h
    have hf : DifferentiableAt ℝ (valueAt φ i) p := ((hφ.2.1 i).contDiffAt ((isOpen_univ.prod
      (A.isOpen_domain i)).mem_nhds ⟨trivial, hp⟩)).differentiableAt (by simp)
    have h1 : fderiv ℝ (valueAt (expEquiv A ε φ) i) p = e p • fderiv ℝ (valueAt φ i) p +
        (e p * ε) • (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (valueAt φ i p) :=
      (he.smul hf.hasFDerivAt).fderiv.trans
        (congrArg _ (ContinuousLinearMap.ext fun v => smul_assoc (e p * ε) v.1 (valueAt φ i p)))
    have h2 : valueAt (D (expEquiv A ε φ) - ε • expEquiv A ε φ) i p =
        valueAt (D (expEquiv A ε φ)) i p - ε • e p • valueAt φ i p := rfl
    rw [h2, h.valueAt_eq _ hφ' i p hp, valueAt_expEquiv, valueAt_expEquiv, h.valueAt_eq _ hφ i p hp,
      h1, map_add, map_smul, map_smul, map_smul, ha]
    module
  · have h1 {v : ℝ → FramePair A} (hv : v ∈ testSections P) : valueAt v i p = 0 :=
      Prod.ext ((hv.1 p.1).1.2.1 i p.2 hp) ((hv.1 p.1).2.2.1 i p.2 hp)
    exact (h1 ((testSubmodule P).sub_mem (h.mem_testSections _ hφ')
      ((testSubmodule P).smul_mem ε hφ'))).trans
        (h1 (expEquiv_mem_testSections ε (h.mem_testSections _ hφ))).symm

variable (g : BifoldMetric A)

/-- The entry `√g g^{μν}` of the metric in a chart. -/
def density (i : A.Index) (μ ν : Fin 3) (x : Coord 3) : ℝ :=
  Real.sqrt (g.gram i x).det * (g.gram i x)⁻¹ μ ν

/-- The part of first order of the operators `d/dt + K_B`, in terms of the derivative of a section
in a chart. -/
def firstPart (i : A.Index) (x : Coord 3) :
    (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => d (1, 0) + ((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, ∑ ν, density g i μ ν x •
          (d (0, EuclideanSpace.single μ 1)).2 ν,
        fun μ => (Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, g.gram i x μ κ •
          ((d (0, EuclideanSpace.single (κ + 1) 1)).2 (κ + 2) -
            (d (0, EuclideanSpace.single (κ + 2) 1)).2 (κ + 1)) -
          (d (0, EuclideanSpace.single μ 1)).1)
      map_add' := fun d d' => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
            Finset.sum_add_distrib]
          abel
        · simp only [add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
            Finset.sum_add_distrib, add_sub_add_comm]
          abel
      map_smul' := fun c d => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [smul_apply, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_add, Finset.smul_sum, smul_comm c, RingHom.id_apply]
        · simp only [smul_apply, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            Pi.add_apply, smul_add, smul_sub, Finset.smul_sum, smul_comm c, RingHom.id_apply] }

theorem firstPart_smulRight (i : A.Index) (x : Coord 3) (v : End3 × (Fin 3 → End3)) :
    firstPart g i x ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight v) = v := by
  refine Prod.ext ?_ (funext fun μ => ?_) <;> simp [firstPart]

/-- The part of order zero of the operators `d/dt + K_B`, for the value `Y` of `B` at a point of a
chart. -/
def zeroPart (i : A.Index) (x : Coord 3) (Y : Fin 3 → End3) :
    End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, ∑ ν,
          (pderiv μ (density g i μ ν) x • v.2 ν +
            density g i μ ν x • (Y μ * v.2 ν - v.2 ν * Y μ)),
        fun μ => (Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, g.gram i x μ κ •
          (Y (κ + 1) * v.2 (κ + 2) - v.2 (κ + 2) * Y (κ + 1) -
            (Y (κ + 2) * v.2 (κ + 1) - v.2 (κ + 1) * Y (κ + 2))) - (Y μ * v.1 - v.1 * Y μ))
      map_add' := fun v v' => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, smul_add, smul_sub,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, smul_add, smul_sub,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]
          abel
      map_smul' := fun c v => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, smul_sub,
            Finset.smul_sum, smul_comm c, RingHom.id_apply, smul_mul_end3, mul_smul_end3]
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_sub,
            Finset.smul_sum, smul_comm c, RingHom.id_apply, smul_mul_end3, mul_smul_end3] }

theorem contDiffOn_density (i : A.Index) (μ ν : Fin 3) :
    ContDiffOn ℝ ∞ (density g i μ ν) (A.domain i) :=
  (contDiffOn_sqrt_det g i).mul (contDiffOn_inv_gram g i μ ν)

/-- The coefficients are smooth. -/
theorem contDiffOn_parts (i : A.Index) : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) =>
    (firstPart g i p.1, zeroPart g i p.1 p.2)) (A.domain i ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) => (Real.sqrt (g.gram i p.1).det)⁻¹)
      (A.domain i ×ˢ univ) :=
    ((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne').comp
      contDiffOn_fst fun p hp => hp.1
  have hd (μ ν : Fin 3) : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) => density g i μ ν p.1)
      (A.domain i ×ˢ univ) :=
    (contDiffOn_density g i μ ν).comp contDiffOn_fst fun p hp => hp.1
  have hG (μ ν : Fin 3) : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) => g.gram i p.1 μ ν)
      (A.domain i ×ˢ univ) :=
    (g.contDiffOn_gram i μ ν).comp contDiffOn_fst fun p hp => hp.1
  have hp (μ ν : Fin 3) : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) =>
      pderiv μ (density g i μ ν) p.1) (A.domain i ×ˢ univ) :=
    (((contDiffOn_density g i μ ν).fderiv_of_isOpen (A.isOpen_domain i) (m := ∞)
      (by simp)).clm_apply contDiffOn_const).comp contDiffOn_fst fun p hp => hp.1
  have hY (μ : Fin 3) (a : End3) : ContDiffOn ℝ ∞ (fun p : Coord 3 × (Fin 3 → End3) =>
      p.2 μ * a - a * p.2 μ) (A.domain i ×ˢ univ) := by
    fun_prop
  refine .prodMk (contDiffOn_clm_apply.2 fun d => ?_) (contDiffOn_clm_apply.2 fun v => ?_)
  · refine contDiffOn_const.add (.prodMk (hs.smul ?_) (contDiffOn_pi.2 fun μ => ?_))
    · exact .sum fun μ _ => .sum fun ν _ => (hd μ ν).smul contDiffOn_const
    · exact (hs.smul (.sum fun κ _ => (hG μ κ).smul contDiffOn_const)).sub contDiffOn_const
  · refine .prodMk (hs.smul ?_) (contDiffOn_pi.2 fun μ => ?_)
    · exact .sum fun μ _ => .sum fun ν _ =>
        ((hp μ ν).smul contDiffOn_const).add ((hd μ ν).smul (hY μ _))
    · exact (hs.smul (.sum fun κ _ => (hG μ κ).smul ((hY _ _).sub (hY _ _)))).sub (hY μ _)

/-- The coefficients are bounded on the compact parts of a chart. -/
theorem exists_norm_parts_le {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) (r : ℝ) : ∃ c : ℝ, ∀ x ∈ C, ∀ Y : Fin 3 → End3, ‖Y‖ ≤ r →
      ‖firstPart g i x‖ ≤ c ∧ ‖zeroPart g i x Y‖ ≤ c := by
  obtain ⟨c, hc⟩ :=
    (hC.prod (isCompact_closedBall (0 : Fin 3 → End3) r)).exists_bound_of_continuousOn
      ((contDiffOn_parts g i).continuousOn.mono (prod_mono hCi (subset_univ _)))
  exact ⟨c, fun x hx Y hY => norm_prod_le_iff.1 (hc (x, Y) ⟨hx, mem_closedBall_zero_iff.2 hY⟩)⟩

/-- The linearised operator in a chart. -/
theorem valueAt_linearizedOperator {U w : Set M} (L : SpinLift P (U \ (S ∪ w)))
    (B : ℝ → FrameOneForm A) {u : ℝ → FramePair A} {i : A.Index} {p : ℝ × Coord 3}
    (hp : p.2 ∈ A.domain i) (hu : DifferentiableAt ℝ (valueAt u i) p) :
    valueAt (linearizedOperator g ([] : Perturbation A U w) L B u) i p =
      firstPart g i p.2 (fderiv ℝ (valueAt u i) p) +
        zeroPart g i p.2 (B p.1 i p.2) (valueAt u i p) := by
  obtain ⟨t, x⟩ := p
  set d := fderiv ℝ (valueAt u i) (t, x) with hd
  have hf : HasFDerivAt (valueAt u i) d (t, x) := hu.hasFDerivAt
  have ht : HasDerivAt (fun s => valueAt u i (s, x)) (d (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t hf
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hx : HasFDerivAt (fun y => valueAt u i (t, y))
      (d ∘L ContinuousLinearMap.inr ℝ ℝ (Coord 3)) x :=
    hf.comp x (hasFDerivAt_prodMk_right t x)
  have ht1 : deriv (fun s => (u s).1 i x) t = (d (1, 0)).1 :=
    ((ContinuousLinearMap.fst ℝ End3 (Fin 3 → End3)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have ht2 (μ : Fin 3) : deriv (fun s => (u s).2 i x μ) t = (d (1, 0)).2 μ :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => End3) μ) ∘L
      ContinuousLinearMap.snd ℝ End3 (Fin 3 → End3)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hx1 (μ : Fin 3) : pderiv μ ((u t).1 i) x = (d (0, EuclideanSpace.single μ 1)).1 :=
    congrArg (· (EuclideanSpace.single μ 1)) hx.fst.fderiv
  have hx2 (ν : Fin 3) : HasFDerivAt (fun y => (u t).2 i y ν) _ x := hasFDerivAt_pi'.1 hx.snd ν
  have hx3 (μ ν : Fin 3) : pderiv μ (fun y => (u t).2 i y ν) x =
      (d (0, EuclideanSpace.single μ 1)).2 ν :=
    congrArg (· (EuclideanSpace.single μ 1)) (hx2 ν).fderiv
  have hr (μ : Fin 3) : raised g (u t).2 i μ = fun y => ∑ ν, density g i μ ν y • (u t).2 i y ν :=
    funext fun y => by simp only [raised, density, Finset.smul_sum, smul_smul]
  have hdens (μ ν : Fin 3) : DifferentiableAt ℝ (density g i μ ν) x :=
    ((contDiffOn_density g i μ ν).contDiffAt ((A.isOpen_domain i).mem_nhds hp)).differentiableAt
      (by simp)
  have hr1 (μ : Fin 3) : pderiv μ (raised g (u t).2 i μ) x = ∑ ν,
      (pderiv μ (density g i μ ν) x • (u t).2 i x ν +
        density g i μ ν x • (d (0, EuclideanSpace.single μ 1)).2 ν) := by
    rw [hr, pderiv, fderiv_fun_sum fun ν _ => (hdens μ ν).fun_smul (hx2 ν).differentiableAt,
      sum_apply]
    exact Finset.sum_congr rfl fun ν _ => (pderiv_smul (hdens μ ν)
      (hx2 ν).differentiableAt).trans (by rw [hx3])
  have hz : Perturbation.gradientDeriv ([] : Perturbation A U w) g L (B t) (u t).2 = 0 := by
    funext j y μ
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  refine Prod.ext ?_ (funext fun μ => ?_)
  · show deriv (fun s => (u s).1 i x) t + -covAdjoint g (B t) (u t).2 i x = (d (1, 0)).1 +
      (Real.sqrt (g.gram i x).det)⁻¹ • _ + (Real.sqrt (g.gram i x).det)⁻¹ • _
    rw [ht1, add_assoc, ← smul_add, covAdjoint, neg_neg, ← Finset.sum_add_distrib]
    refine congrArg (fun a => (d (1, 0)).1 + (Real.sqrt (g.gram i x).det)⁻¹ • a)
      (Finset.sum_congr rfl fun μ _ => ?_)
    rw [hr1, hr, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_smul_end3, smul_mul_end3, ← smul_sub]
    show _ = _ + (_ • (u t).2 i x ν + _ • (B t i x μ * (u t).2 i x ν - (u t).2 i x ν * B t i x μ))
    abel
  · show deriv (fun s => (u s).2 i x μ) t + (starTwo g (covCurl (B t) (u t).2) i x μ +
      Perturbation.gradientDeriv ([] : Perturbation A U w) g L (B t) (u t).2 i x μ -
        covDeriv (B t) (u t).1 i x μ) = (d (1, 0)).2 μ +
      ((Real.sqrt (g.gram i x).det)⁻¹ • _ - (d (0, EuclideanSpace.single μ 1)).1) +
        ((Real.sqrt (g.gram i x).det)⁻¹ • _ - _)
    have h (κ : Fin 3) : covCurl (B t) (u t).2 i x (κ + 1) (κ + 2) =
        (d (0, EuclideanSpace.single (κ + 1) 1)).2 (κ + 2) -
          (d (0, EuclideanSpace.single (κ + 2) 1)).2 (κ + 1) +
        (B t i x (κ + 1) * (u t).2 i x (κ + 2) - (u t).2 i x (κ + 2) * B t i x (κ + 1) -
          (B t i x (κ + 2) * (u t).2 i x (κ + 1) - (u t).2 i x (κ + 1) * B t i x (κ + 2))) := by
      rw [covCurl, hx3, hx3, add_sub_assoc]
    rw [ht2, hz, covDeriv, hx1, starTwo]
    simp only [h, smul_add, Finset.sum_add_distrib]
    have key (a b c e f : End3) : a + (b + c + 0 - (e + f)) = a + (b - e) + (c - f) := by abel
    exact key _ _ _ _ _

/-- The derivative in time of a smooth section over the cylinder has values in the bundle. -/
theorem timeDeriv_mem_pairForms {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) (t : ℝ) :
    ((fun i x => deriv (fun s => (φ s).1 i x) t, fun i x μ => deriv (fun s => (φ s).2 i x μ) t) :
      FramePair A) ∈ pairForms P := by
  have ho (i) {x : Coord 3} (hx : x ∈ A.domain i) : (univ : Set ℝ) ×ˢ A.domain i ∈ 𝓝 (t, x) :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hx⟩
  have h0 (i) {x : Coord 3} (hx : x ∈ A.domain i) :
      HasDerivAt (fun s => valueAt φ i (s, x)) (fderiv ℝ (valueAt φ i) (t, x) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t
      ((((hφ.2.1 i).contDiffAt (ho i hx)).differentiableAt (by simp)).hasFDerivAt)
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h1 (i) {x : Coord 3} (hx : x ∈ A.domain i) : HasDerivAt (fun s => (φ s).1 i x)
      (fderiv ℝ (valueAt φ i) (t, x) (1, 0)).1 t :=
    (ContinuousLinearMap.fst ℝ End3 (Fin 3 → End3)).hasFDerivAt.comp_hasDerivAt t (h0 i hx)
  have h2 (i) {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) : HasDerivAt (fun s => (φ s).2 i x μ)
      ((fderiv ℝ (valueAt φ i) (t, x) (1, 0)).2 μ) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => End3) μ) ∘L
      ContinuousLinearMap.snd ℝ End3 (Fin 3 → End3)).hasFDerivAt.comp_hasDerivAt t (h0 i hx)
  have hs (i) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (valueAt φ i) (t, x) (1, 0)) (A.domain i) :=
    (((hφ.2.1 i).fderiv_of_isOpen (isOpen_univ.prod (A.isOpen_domain i)) (m := ∞) (by simp)).comp
      (f := fun x : Coord 3 => (t, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩).clm_apply
        contDiffOn_const
  refine ⟨⟨fun i => ?_, fun i x hx => ?_, fun i x => ?_, fun i j U ψ h r hr hf => ?_⟩,
    ⟨fun i μ => ?_, fun i x hx => ?_, fun i x μ => ?_, fun i j U ψ h r hr hf μ => ?_⟩⟩
  · exact (contDiff_fst.comp_contDiffOn (hs i)).congr fun x hx => (h1 i hx).deriv
  · simp only [(hφ.1 _).1.2.1 i x hx, deriv_const]
  · refine (deriv.star (f := fun s => (φ s).1 i x) (x := t)).symm.trans ?_
    simp only [(hφ.1 _).1.2.2.1 i x]
    exact deriv.neg
  · have e := ((h1 j (h.2.2.1 hr)).mul_const (P.transition i j r (ψ r))).unique
      (((h1 i (h.2.1 hr)).const_mul (P.transition i j r (ψ r))).congr_of_eventuallyEq
        (.of_forall fun s => (hφ.1 s).1.2.2.2 i j U ψ h r hr hf))
    rwa [← (h1 j (h.2.2.1 hr)).deriv, ← (h1 i (h.2.1 hr)).deriv] at e
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => End3) μ).contDiff.comp
      contDiff_snd).comp_contDiffOn (hs i) |>.congr fun x hx => (h2 i hx μ).deriv
  · funext μ
    simp only [(hφ.1 _).2.2.1 i x hx, Pi.zero_apply, deriv_const]
  · refine (deriv.star (f := fun s => (φ s).2 i x μ) (x := t)).symm.trans ?_
    simp only [(hφ.1 _).2.2.2.1 i x μ]
    exact deriv.neg
  · have e := ((HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
      (h2 j (h.2.2.1 hr) ν).const_smul (jacobian ψ r ν μ)).mul_const
        (P.transition i j r (ψ r))).unique
      (((h2 i (h.2.1 hr) μ).const_mul (P.transition i j r (ψ r))).congr_of_eventuallyEq
        (.of_forall fun s => (hφ.1 s).2.2.2.2 i j U ψ h r hr hf μ))
    simp only [← (h2 j (h.2.2.1 hr) _).deriv, ← (h2 i (h.2.1 hr) μ).deriv] at e
    exact e

/-- **The linearised operator** of a path of connections that is bounded on the compact parts of the
charts is of first order. -/
theorem isFirstOrder_linearizedOperator (hA : A.IsOriented) {U w : Set M}
    (L : SpinLift P (U \ (S ∪ w))) {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2) (univ ×ˢ A.domain i))
    (hb : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c : ℝ, ∀ t, ∀ x ∈ C, ‖B t i x‖ ≤ c) :
    IsFirstOrder P (fun u t =>
        (fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B u t).1 i),
        fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B u t).2 i)))
      (fun i p => firstPart g i p.2) fun i p => zeroPart g i p.2 (B p.1 i p.2) := by
  have ho (i) {p : ℝ × Coord 3} (hp : p.2 ∈ A.domain i) : (univ : Set ℝ) ×ˢ A.domain i ∈ 𝓝 p :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hp⟩
  have hval : ∀ φ ∈ testSections P, ∀ i, ∀ p : ℝ × Coord 3, p.2 ∈ A.domain i →
      valueAt (fun t => ((fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B φ t).1 i),
        fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B φ t).2 i)) : FramePair A)) i p =
        firstPart g i p.2 (fderiv ℝ (valueAt φ i) p) +
          zeroPart g i p.2 (B p.1 i p.2) (valueAt φ i p) := fun φ hφ i p hp =>
    (Prod.ext (indicator_of_mem hp _) (indicator_of_mem hp _)).trans
      (valueAt_linearizedOperator g L B hp
        (((hφ.2.1 i).contDiffAt (ho i hp)).differentiableAt (by simp)))
  refine ⟨fun φ hφ => ?_, hval, fun i C hC hCi => ?_⟩
  · have h0 (t : ℝ) : ((fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B φ t).1 i),
        fun i => (A.domain i).indicator
          ((linearizedOperator g ([] : Perturbation A U w) L B φ t).2 i)) : FramePair A) =
        (fun i x => deriv (fun s => (φ s).1 i x) t, fun i x μ => deriv (fun s => (φ s).2 i x μ) t) +
          freePart g (B t) (φ t) := by
      have hz : Perturbation.gradientDeriv ([] : Perturbation A U w) g L (B t) (φ t).2 = 0 := by
        funext j y μ
        simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
      have h1 := timeDeriv_mem_pairForms hφ t
      refine Prod.ext ?_ ?_ <;> funext i x <;> by_cases hx : x ∈ A.domain i
      · simp [freePart, hx, linearizedOperator, extendedHessian]
      · simpa [freePart, hx] using (h1.1.2.1 i x hx).symm
      · simp [freePart, hx, linearizedOperator, extendedHessian, hz]
      · simpa [freePart, hx] using (h1.2.2.1 i x hx).symm
    obtain ⟨R, hR⟩ := hφ.2.2
    refine ⟨fun t => ?_, fun i => ?_, R, fun t ht => ?_⟩
    · have h1 := (pairForms P).add_mem (timeDeriv_mem_pairForms hφ t)
        (freePart_mem g hA (hB t) (hφ.1 t))
      rw [← h0 t] at h1
      exact h1
    · have h1 := (contDiffOn_parts g i).comp (f := fun p : ℝ × Coord 3 => (p.2, B p.1 i p.2))
        (contDiffOn_snd.prodMk (hs i)) fun p hp => ⟨hp.2, mem_univ _⟩
      exact (((contDiff_fst.comp_contDiffOn h1).clm_apply ((hφ.2.1 i).fderiv_of_isOpen
        (isOpen_univ.prod (A.isOpen_domain i)) (m := ∞) (by simp))).add
          ((contDiff_snd.comp_contDiffOn h1).clm_apply (hφ.2.1 i))).congr fun p hp =>
            hval φ hφ i p hp.2
    · suffices h : ∀ i x, valueAt (fun t => ((fun i => (A.domain i).indicator
            ((linearizedOperator g ([] : Perturbation A U w) L B φ t).1 i),
          fun i => (A.domain i).indicator
            ((linearizedOperator g ([] : Perturbation A U w) L B φ t).2 i)) : FramePair A))
              i (t, x) = 0 from
        Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (h i x))
          (funext fun i => funext fun x => congrArg Prod.snd (h i x))
      intro i x
      by_cases hx : x ∈ A.domain i
      · have e : valueAt φ i =ᶠ[𝓝 (t, x)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_fst.abs)).mem_nhds ht] with q hq
          rw [valueAt, hR q.1 hq]
          rfl
        rw [hval φ hφ i (t, x) hx, e.fderiv_eq, e.eq_of_nhds, fderiv_fun_const, Pi.zero_apply,
          map_zero, map_zero, add_zero]
      · exact Prod.ext (indicator_of_notMem hx _) (indicator_of_notMem hx _)
  · obtain ⟨r, hr⟩ := hb i C hC hCi
    obtain ⟨c, hc⟩ := exists_norm_parts_le g hC hCi r
    exact ⟨c, fun p hp => hc p.2 hp.2 _ (hr p.1 p.2 hp.2)⟩

end InstantonFloer.Admissible

end
