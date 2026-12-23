/-
The two parts of a solution on the tuples on which the structure is a product.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusTarget

/-!
# Solutions in the product piece

Where a structure on the tuples with one point in an open set `W` is the product of a structure of
the other points and of `i`, a solution consists of a solution for the other points and of a
holomorphic point, and its area density is the sum of those of the two parts.  When the point is
read on the torus of two angles with a structure `P` that tames the area form, its Dirichlet density
is bounded by its area density.

## Main results

* `FurtherProofs.FloerNaturality.split_equation_of_product`: the two equations.
* `FurtherProofs.FloerNaturality.areaDensity_eq_inner_add`: the sum of the densities.
* `FurtherProofs.FloerNaturality.sq_norm_fderiv_torusEmbedding_le`: the Dirichlet density.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The Dirichlet density** of a solution in the torus is bounded by its area density, with a
constant that depends on the taming of the structure only. -/
theorem sq_norm_fderiv_torusEmbedding_le {y : ℝ × ℝ → AngleTorus} {z : ℝ × ℝ}
    (hy : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z) {P : ℂ →L[ℝ] ℂ} {c : ℝ} (hc : 0 < c)
    (hsq : ∀ u, P (P u) = -u) (hpos : ∀ u, c * ‖u‖ ^ 2 ≤ ((starRingEnd ℂ) u * P u).im)
    (heq : (show ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z (1, 0)) +
      P (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z (0, 1)) = 0) :
    ‖fderiv ℝ (torusEmbedding ∘ y) z‖ ^ 2 ≤ 4 / c *
      ((starRingEnd ℂ) (show ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z (1, 0)) *
        (show ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z (0, 1))).im := by
  set L : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) y z
  have hle : ∀ ξ : ℝ × ℝ, ‖fderiv ℝ (torusEmbedding ∘ y) z ξ‖ ≤ ‖L ξ‖ := fun ξ => by
    have h : fderiv ℝ (torusEmbedding ∘ y) z ξ =
        (((y z).1 : ℂ) * ((L ξ).re * Complex.I), ((y z).2 : ℂ) * ((L ξ).im * Complex.I)) := by
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (mfderiv_comp z
        (contMDiff_torusEmbedding.mdifferentiable (by simp) _) hy) ξ).trans
          (mfderiv_torusEmbedding (y z) (L ξ))
    rw [h]
    refine max_le ?_ ?_ <;>
      simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_I, one_mul, mul_one,
        Real.norm_eq_abs]
    exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]
  set a := L (1, 0)
  set b := L (0, 1)
  have ha : P a = b := by
    rw [show a = -P b from eq_neg_of_add_eq_zero_left heq, map_neg, hsq, neg_neg]
  have h1 : c * ‖a‖ ^ 2 ≤ ((starRingEnd ℂ) a * b).im := ha ▸ hpos a
  have h2 : c * ‖b‖ ^ 2 ≤ ((starRingEnd ℂ) a * b).im := by
    have h := hpos b
    rw [show P b = -a from eq_neg_of_add_eq_zero_right heq] at h
    refine h.trans_eq ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring
  refine (sq_norm_le_two_mul _).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle (1, 0)) 2) hc.le
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle (0, 1)) 2) hc.le
  show _ ≤ 4 * ((starRingEnd ℂ) a * b).im
  linarith

/-- A holomorphic map into a surface, read by a map that turns `i` into `P`, solves the equation of
`P`. -/
theorem equation_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T] [ChartedSpace ℂ T] {v : E → S}
    {q : S → T} {z : E}
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v z)
    (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (v z)) {P : ℂ →L[ℝ] ℂ}
    (hP : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (v z) (Complex.I * u : ℂ)) =
      P (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (v z) u)) {a b : E}
    (heq : (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v z a) +
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v z b) = 0) :
    (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (q ∘ v) z a) +
      P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (q ∘ v) z b) = 0 := by
  have h : ∀ ξ : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (q ∘ v) z ξ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (v z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v z ξ) := fun ξ =>
    DFunLike.congr_fun (mfderiv_comp z hq hv) ξ
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (v z)
  exact (congrArg₂ (fun a b : ℂ => a + b) (h a) ((congrArg P (h b)).trans (hP _).symm)).trans
    ((map_add L _ _).symm.trans ((congrArg L heq).trans (map_zero L)))

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf'

/-- **The two equations.**  Where a map solves `a + A b = 0` for a product `A` of `B` and `i`, the
outer part solves it for `B` and the inner point for `i`. -/
theorem split_equation_of_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → SymmetricProductSpace S' (d + 1)} {z : E}
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z)
    (hz : v z ∈ (splitChart f hW hd).target) {B : (Fin d → ℂ) → Fin d → ℂ}
    {A : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}
    (hA : ∀ (ξ : Fin d → ℂ) (τ : ℂ),
      A (splitDeriv f hW hd ((splitChart f hW hd).symm (v z)) (ξ, τ)) =
        splitDeriv f hW hd ((splitChart f hW hd).symm (v z)) (B ξ, Complex.I * τ)) {a b : E}
    (heq : (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z a) +
      A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z b) = 0) :
    (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => ((splitChart f hW hd).symm (v w)).1) z a) +
        B (show Fin d → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ)
            (fun w => ((splitChart f hW hd).symm (v w)).1) z b) = 0 ∧
      (show ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => ((splitChart f hW hd).symm (v w)).2) z a) +
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
          (fun w => ((splitChart f hW hd).symm (v w)).2) z b) = 0 := by
  set Φ := splitChart (d := d) f hW hd
  have hdv := (mfderiv_eq_splitDeriv f hW hd hf hf' hv hz).2.2
  set L := splitDeriv f hW hd (Φ.symm (v z))
  have hinj : ∀ u, L u = 0 → u = 0 := fun u hu => by
    have h := (splitDeriv_inverse f hW hd hf hf' (Φ.map_target hz)).1 u
    rw [show L u = 0 from hu, map_zero] at h
    exact h.symm
  exact Prod.mk.inj (hinj _ ((map_add L _ _).trans ((congrArg₂
    (fun a b : Fin (d + 1) → ℂ => a + b) (hdv a).symm
    ((hA _ _).symm.trans (congrArg A (hdv b).symm))).trans heq)))

/-- **The density** of a map into the product piece is the sum of the area of the inner point and of
the density of the outer part, when `f` keeps the metrics. -/
theorem areaDensity_eq_inner_add
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (hgf : ∀ x ∈ f.source, ∀ a b : ℂ, g'.inner (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x a)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x b) = g.inner x a b)
    {v : ℂ → SymmetricProductSpace S' (d + 1)} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) v w)
    (hz : v w ∈ (splitChart f hW hd).target) (hn : (points (v w)).Nodup) :
    areaDensity g' v w = areaJacobian g' (fun z => ((splitChart f hW hd).symm (v z)).2) w +
      areaDensity g (fun z => ((splitChart f hW hd).symm (v z)).1) w := by
  set Φ := splitChart (d := d) f hW hd
  obtain ⟨-, -, hD⟩ := mfderiv_eq_splitDeriv f hW hd hf hf' hv hz
  set q := Φ.symm (v w) with hq
  obtain ⟨r, hr⟩ := mk_surjective q.1
  have hsrc : ((SymmetricProductSpace.mk r, q.2) : SymmetricProductSpace S d × S') ∈ Φ.source := by
    rw [hr]
    exact Φ.map_target hz
  have hrs : ∀ k, r k ∈ f.source := fun k =>
    ((mem_splitChart_source f hW hd).1 hsrc).1 _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hmk : SymmetricProductSpace.mk (Fin.cons q.2 fun k => f (r k)) = v w := by
    refine Eq.trans ?_ (Φ.right_inv hz)
    rw [show Φ.symm (v w) = (SymmetricProductSpace.mk r, q.2) from Prod.ext hr.symm rfl,
      splitChart_apply, map_mk, appendPoint_mk]
    rfl
  have hinj' : Function.Injective (Fin.cons q.2 fun k => f (r k) : Fin (d + 1) → S') :=
    nodup_points_mk.1 (hmk.symm ▸ hn)
  have hinj : Function.Injective r := fun i j h => Fin.succ_injective _ (hinj' (by simp [h]))
  obtain ⟨a, b, hl⟩ := exists_isVectorLift (u := fun z => (Φ.symm (v z)).1) (z := w) hr hinj
  set τ : ℂ → ℂ := fun ξ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (Φ.symm (v z)).2) w ξ with hτ
  set df : Fin d → (ℂ →L[ℝ] ℂ) := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k) with hdf
  have key : ∀ (a : Fin d → ℂ) (ξ : ℂ),
      mkDeriv r a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => (Φ.symm (v z)).1) w ξ →
      mkDeriv (Fin.cons q.2 fun k => f (r k)) (Fin.cons (τ ξ) fun k => df k (a k)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) v w ξ := by
    intro a ξ ha
    refine (mkDeriv_cons f hW hd hf hf' hsrc a (τ ξ)).trans ?_
    rw [hD ξ, ha]
    have hp : ((SymmetricProductSpace.mk r, q.2) : SymmetricProductSpace S d × S') = q :=
      Prod.ext hr rfl
    rw [hp]
  have hlift : IsVectorLift v w
      (Fin.cons q.2 fun k => f (r k)) (Fin.cons (τ 1) fun k => df k (a k))
      (Fin.cons (τ Complex.I) fun k => df k (b k)) :=
    ⟨hmk, hinj', key a 1 hl.2.2.1, key b Complex.I hl.2.2.2⟩
  rw [areaDensity_eq_of_lift hl]
  refine (areaDensity_eq_of_lift (g := g') hlift).trans
    ((Fin.sum_univ_succ (fun k => g'.inner _ _ _)).trans ?_)
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  rw [← hgf (r k) (hrs k)]
  exact congrArg (fun ζ : ℂ => g'.inner (f (r k)) ζ (df k (b k)))
    (mfderiv_mul_I f hf (hrs k) (a k)).symm

end FurtherProofs.FloerNaturality
