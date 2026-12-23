/-
The operator of a critical point of the unperturbed twisted complex under changes of frames.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Restriction
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# Linearity and covariance of the operator of a critical point

For the perturbation with no terms the extended Hessian is linear on smooth pairs, on the domains
of the charts, and rotations of the frames that carry one connection to another carry its Hessian
to that of the other.  So the operator that orients a critical point is linear on the orienting
sections and commutes with isomorphisms.

## Main results

* `GaugeAnalysis.TwistedOrientation.isLinearOn_endOperator_nil`: the operator is linear.
* `GaugeAnalysis.TwistedOrientation.endOperator_conjugateBy`: it commutes with isomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection
open SingularInstanton (IsLinearOn)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {n : ℕ} {B B' : Coord n → Fin n → End3} {μ : Fin n} {f h : Coord n → End3} {x : Coord n}

/-- The covariant derivative is additive. -/
theorem covAt_add (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    covAt B μ (fun y => f y + h y) x = covAt B μ f x + covAt B μ h x := by
  simp only [covAt, pderiv]
  rw [fderiv_fun_add hf hh]
  simp only [add_apply, mul_add, add_mul]
  abel

/-- The covariant derivative is homogeneous. -/
theorem covAt_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    covAt B μ (fun y => c • f y) x = c • covAt B μ f x := by
  simp only [covAt, pderiv]
  rw [fderiv_fun_const_smul hf]
  simp only [smul_apply, mul_smul_end3, smul_mul_end3, smul_add, smul_sub]

/-- Conjugation of a field by a field of rotations that carries one connection to another
conjugates its covariant derivative. -/
theorem covAt_conj {T : Coord n → End3} (hT : DifferentiableAt ℝ T x)
    (hr : ∀ᶠ y in 𝓝 x, IsRotation (T y)) (hc : B' x μ * T x = T x * B x μ - pderiv μ T x)
    (hf : DifferentiableAt ℝ f x) :
    covAt B' μ (fun y => T y * f y * star (T y)) x = T x * covAt B μ f x * star (T x) := by
  have hT' : DifferentiableAt ℝ (fun y => star (T y)) x :=
    ((contDiff_star.differentiable (by simp)) _).comp x hT
  have key := covAt_conjugate (φ := fun y => T y * f y * star (T y)) hT ((hT.mul hf).mul hT') hf hc
    (hr.mono fun y hy => by simp only [mul_assoc, hy.1, mul_one])
  rw [key, mul_assoc, mul_star_of_isRotation hr.self_of_nhds, mul_one]
  rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}

/-- The times of an orienting section are smooth pairs. -/
theorem isSmoothPair_apply {P : BifoldBundle A} {u : PairPaths A} (hu : u ∈ orientingSections P)
    (t : ℝ) : IsSmoothPair (u t) := fun i => ⟨(hu.1 t).1.1 i, fun μ => (hu.1 t).2.1 i μ⟩

variable {g : BifoldMetric A} (ξ : OrbifoldField g)

/-- The complex structure is additive. -/
theorem pairI_add (u v : FramePair A) : ξ.pairI (u + v) = ξ.pairI u + ξ.pairI v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [OrbifoldField.pairI, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib, neg_add]
  · simp only [OrbifoldField.pairI, starTwo, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel

/-- The complex structure is homogeneous. -/
theorem pairI_smul (c : ℝ) (u : FramePair A) : ξ.pairI (c • u) = c • ξ.pairI u := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [OrbifoldField.pairI, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_comm (_ : ℝ) c, ← Finset.smul_sum, smul_neg]
  · simp only [OrbifoldField.pairI, starTwo, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_sub_end3, Finset.smul_sum, smul_add, smul_smul, mul_comm, mul_left_comm, mul_assoc]

variable {P Q : BifoldBundle A} (L : SpinLift P (univ \ (K ∪ w))) {C C' : FrameOneForm A}
  {u v : FramePair A}

/-- The Hessian without perturbation, written with the covariant derivatives. -/
theorem extendedHessian_nil_apply (i : A.Index) (x : Coord 3) :
    (extendedHessian g ([] : Perturbation A univ w) L C u).1 i x =
        (Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, covAt (C i) μ (raised g u.2 i μ) x ∧
      ∀ μ, (extendedHessian g ([] : Perturbation A univ w) L C u).2 i x μ =
        (Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d •
            (covAt (C i) (d + 1) (fun y => u.2 i y (d + 2)) x -
              covAt (C i) (d + 2) (fun y => u.2 i y (d + 1)) x) -
          covAt (C i) μ (u.1 i) x := by
  refine ⟨neg_neg _, fun μ => ?_⟩
  have h0 : Perturbation.gradientDeriv ([] : Perturbation A univ w) g L C u.2 = 0 := by
    funext i x μ
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  have e : ∀ a b, covCurl C u.2 i x a b =
      covAt (C i) a (fun y => u.2 i y b) x - covAt (C i) b (fun y => u.2 i y a) x := fun a b => by
    simp only [covCurl, covAt]
    abel
  simp only [extendedHessian, h0, add_zero, Pi.sub_apply, starTwo, e]
  rfl

/-- The fields of which the Hessian takes covariant derivatives are differentiable. -/
theorem differentiableAt_pair (hu : IsSmoothPair u) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    DifferentiableAt ℝ (u.1 i) x ∧ (∀ μ, DifferentiableAt ℝ (fun y => u.2 i y μ) x) ∧
      ∀ μ, DifferentiableAt ℝ (raised g u.2 i μ) x := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  exact ⟨((hu i).1.contDiffAt hn).differentiableAt (by simp),
    fun μ => (((hu i).2 μ).contDiffAt hn).differentiableAt (by simp),
    fun μ => ((((contDiffOn_sqrt_det g i).smul (ContDiffOn.sum fun ν _ =>
      (contDiffOn_inv_gram g i μ ν).smul ((hu i).2 ν))).contDiffAt hn).differentiableAt (by simp))⟩

/-- On the domains the Hessian without perturbation is additive on smooth pairs. -/
theorem restrict_extendedHessian_add (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C (u + v)) =
      restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C u +
        extendedHessian g ([] : Perturbation A univ w) L C v) := by
  have hr : ∀ i μ, raised g (u.2 + v.2) i μ = fun y => raised g u.2 i μ y + raised g v.2 i μ y :=
    fun i μ => funext fun y => by
      simp only [raised, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [restrictToCharts, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
  split_ifs with hx <;> try rfl
  · obtain ⟨-, -, hu3⟩ := differentiableAt_pair (g := g) hu hx
    obtain ⟨-, -, hv3⟩ := differentiableAt_pair (g := g) hv hx
    simp only [(extendedHessian_nil_apply L i x).1, Prod.snd_add, hr,
      covAt_add (hu3 _) (hv3 _), Finset.sum_add_distrib, smul_add]
  · obtain ⟨hu1, hu2, -⟩ := differentiableAt_pair (g := g) hu hx
    obtain ⟨hv1, hv2, -⟩ := differentiableAt_pair (g := g) hv hx
    have e : u.1 i + v.1 i = fun y => u.1 i y + v.1 i y := rfl
    simp only [(extendedHessian_nil_apply L i x).2 μ, Prod.fst_add, Prod.snd_add, Pi.add_apply, e,
      covAt_add (hu2 _) (hv2 _), covAt_add hu1 hv1, smul_sub, smul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel

/-- On the domains the Hessian without perturbation is homogeneous on smooth pairs. -/
theorem restrict_extendedHessian_smul (c : ℝ) (hu : IsSmoothPair u) :
    restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C (c • u)) =
      restrictToCharts (c • extendedHessian g ([] : Perturbation A univ w) L C u) := by
  have hr : ∀ i μ, raised g (c • u.2) i μ = fun y => c • raised g u.2 i μ y :=
    fun i μ => funext fun y => by
      simp only [raised, Pi.smul_apply, smul_comm (_ : ℝ) c, ← Finset.smul_sum]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [restrictToCharts, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;>
  split_ifs with hx <;> try rfl
  · obtain ⟨-, -, hu3⟩ := differentiableAt_pair (g := g) hu hx
    simp only [(extendedHessian_nil_apply L i x).1, Prod.smul_snd, hr, covAt_smul c (hu3 _),
      ← Finset.smul_sum, smul_comm (_ : ℝ) c]
  · obtain ⟨hu1, hu2, -⟩ := differentiableAt_pair (g := g) hu hx
    have e : c • u.1 i = fun y => c • u.1 i y := rfl
    simp only [(extendedHessian_nil_apply L i x).2 μ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      e, covAt_smul c (hu2 _), covAt_smul c hu1, smul_sub_end3, smul_smul, Finset.smul_sum,
      mul_comm, mul_left_comm]

/-- On the domains rotations that carry one connection to another carry its Hessian without
perturbation to that of the other. -/
theorem restrict_extendedHessian_conjPair (L' : SpinLift Q (univ \ (K ∪ w))) {τ : FrameZeroForm A}
    (hs : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i))
    (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) (hc : Carries τ C C') (hu : IsSmoothPair u) :
    restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L' C' (conjPair τ u)) =
      conjPair τ (restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C u)) := by
  rw [← restrictToCharts_conjPair]
  have key : ∀ i x, x ∈ A.domain i → ∀ μ (f : Coord 3 → End3), DifferentiableAt ℝ f x →
      covAt (C' i) μ (fun y => τ i y * f y * star (τ i y)) x =
        τ i x * covAt (C i) μ f x * star (τ i x) := fun i x hx μ f hf =>
    covAt_conj (((hs i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp))
      (Filter.mem_of_superset ((A.isOpen_domain i).mem_nhds hx) fun y hy => hτ i y hy)
      (hc i x hx μ) hf
  have hr : ∀ i μ, raised g (conjPair τ u).2 i μ =
      fun y => τ i y * raised g u.2 i μ y * star (τ i y) := fun i μ => funext fun y => by
    simp only [raised, conjPair, sum_smul_conj, mul_smul_end3, smul_mul_end3]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [restrictToCharts] <;>
  split_ifs with hx <;> try rfl
  · obtain ⟨-, -, hu3⟩ := differentiableAt_pair (g := g) hu hx
    show _ = τ i x * _ * star (τ i x)
    simp only [(extendedHessian_nil_apply L i x).1, (extendedHessian_nil_apply L' i x).1, hr,
      key i x hx _ _ (hu3 _), mul_smul_end3, smul_mul_end3, Finset.mul_sum, Finset.sum_mul]
  · obtain ⟨hu1, hu2, -⟩ := differentiableAt_pair (g := g) hu hx
    show _ = τ i x * _ * star (τ i x)
    simp only [(extendedHessian_nil_apply L i x).2 μ, (extendedHessian_nil_apply L' i x).2 μ,
      conjPair, key i x hx _ _ (hu2 _), key i x hx _ _ hu1, mul_sub, sub_mul, mul_smul_end3,
      smul_mul_end3, Finset.mul_sum, Finset.sum_mul]

variable (u) in
/-- The deformed Hessian cut down to the domains, from the Hessian cut down to them. -/
theorem restrict_homotopyHessian (s : ℝ) :
    restrictToCharts (homotopyHessian ξ ([] : Perturbation A univ w) L s C u) =
      (1 - s / 2) • restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C u) -
        (s / 2) • ξ.pairI
          (restrictToCharts (extendedHessian g ([] : Perturbation A univ w) L C (ξ.pairI u))) := by
  simp only [homotopyHessian, restrictToCharts_sub, restrictToCharts_smul, pairI_restrictToCharts]

/-- **The operator of a critical point is linear on the orienting sections.** -/
theorem isLinearOn_endOperator_nil (C : FrameOneForm A) :
    IsLinearOn (endOperator ξ ([] : Perturbation A univ w) L C) (orientingSections P)
      (orientingSections P) := by
  obtain ⟨E, hE⟩ := exists_submodule_orientingSections P
  have hmem : ∀ p : E, (p : PairPaths A) ∈ orientingSections P := fun p => hE ▸ p.2
  have hsm : ∀ (p : E) t, IsSmoothPair ((p : PairPaths A) t) := fun p =>
    isSmoothPair_apply (hmem p)
  have hd : ∀ (p : E) t {i x}, x ∈ A.domain i →
      DifferentiableAt ℝ (fun s => ((p : PairPaths A) s).1 i x) t ∧
      ∀ μ, DifferentiableAt ℝ (fun s => ((p : PairPaths A) s).2 i x μ) t :=
    fun p t {i x} hx => by
    have hn := (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds (mk_mem_prod (mem_univ t) hx)
    exact ⟨DifferentiableAt.comp (g := fun q : ℝ × Coord 3 => ((p : PairPaths A) q.1).1 i q.2)
        (f := fun s => (s, x)) t ((((hmem p).2.1 i).1.contDiffAt hn).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x)),
      fun μ => DifferentiableAt.comp (g := fun q : ℝ × Coord 3 => ((p : PairPaths A) q.1).2 i q.2 μ)
        (f := fun s => (s, x)) t
        (((((hmem p).2.1 i).2 μ).contDiffAt hn).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x))⟩
  refine ⟨⟨E, hE, ⟨fun p q => funext fun t => ?_, fun c p => funext fun t => ?_⟩⟩, E, hE⟩
  · have hder : restrictToCharts (timeDerivative ((p : PairPaths A) + (q : PairPaths A)) t) =
        restrictToCharts
          (timeDerivative (p : PairPaths A) t + timeDerivative (q : PairPaths A) t) := by
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      simp only [restrictToCharts, timeDerivative, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      split_ifs with hx <;> try rfl
      · exact deriv_add (hd p t hx).1 (hd q t hx).1
      · exact deriv_add ((hd p t hx).2 μ) ((hd q t hx).2 μ)
    simp only [Submodule.coe_add, endOperator, pathOperator, Pi.add_apply, restrictToCharts_add,
      restrict_homotopyHessian, hder, pairI_add,
      restrict_extendedHessian_add L (hsm p t) (hsm q t),
      restrict_extendedHessian_add L (isSmoothPair_pairI ξ (hsm p t))
        (isSmoothPair_pairI ξ (hsm q t))]
    module
  · have hder : restrictToCharts (timeDerivative (c • (p : PairPaths A)) t) =
        restrictToCharts (c • timeDerivative (p : PairPaths A) t) := by
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      simp only [restrictToCharts, timeDerivative, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd] <;>
      split_ifs with hx <;> try rfl
      · exact deriv_fun_const_smul c (hd p t hx).1
      · exact deriv_fun_const_smul c ((hd p t hx).2 μ)
    simp only [SetLike.val_smul, endOperator, pathOperator, Pi.smul_apply, restrictToCharts_add,
      restrict_homotopyHessian, hder, pairI_smul, restrict_extendedHessian_smul L c (hsm p t),
      restrict_extendedHessian_smul L c (isSmoothPair_pairI ξ (hsm p t)), restrictToCharts_smul]
    module

/-- **The operator of a critical point commutes with isomorphisms.** -/
theorem endOperator_conjugateBy (L' : SpinLift Q (univ \ (K ∪ w))) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (hc : Carries τ C C') {p : PairPaths A}
    (hp : p ∈ orientingSections P) :
    endOperator ξ ([] : Perturbation A univ w) L' C' (conjugateBy τ p) =
      conjugateBy τ (endOperator ξ ([] : Perturbation A univ w) L C p) := by
  funext t
  have hlin : ∀ (a b : ℝ) (u v r : FramePair A), conjPair τ (r + (a • u - b • v)) =
      conjPair τ r + (a • conjPair τ u - b • conjPair τ v) := fun a b u v r => by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [conjPair, mul_add, add_mul, mul_sub, sub_mul, mul_smul_end3, smul_mul_end3]
  simp only [conjugateBy_apply, endOperator, pathOperator, restrictToCharts_add,
    restrict_homotopyHessian, restrict_timeDerivative_conjugateBy τ hp, pairI_conjPair,
    restrict_extendedHessian_conjPair L L' hτ.1 hτ.2.1 hc (isSmoothPair_apply hp t),
    restrict_extendedHessian_conjPair L L' hτ.1 hτ.2.1 hc
      (isSmoothPair_pairI ξ (isSmoothPair_apply hp t)), hlin]

end GaugeAnalysis.TwistedOrientation

end
