/-
The holomorphic maps of the disc into a symmetric product of the disc with the boundary conditions
of an inscribed polygon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Pencil

/-!
# The discs of a polygon

A disc of a polygon with `2 * n` corners is a holomorphic family of `n` points of the closed disc,
given by the coefficients of the polynomial with these roots.  On the right half of the circle there
is one point on each side that starts at an even corner, on the left half one on each other side.
The product of the points is an automorphism of the disc, and the polynomial is the member of the
pencil with this product.  So there is exactly one disc up to translation of the strip.

## Main definitions

* `FurtherProofs.TautFoliation.PolygonAngles.IsTupleMap`: the discs of a polygon.

## Main results

* `FurtherProofs.TautFoliation.PolygonAngles.isTupleMap_of_isDiscMap`: existence.
* `FurtherProofs.TautFoliation.PolygonAngles.IsTupleMap.exists_eq_pencil`: the disc runs through
  the pencil.
* `FurtherProofs.TautFoliation.PolygonAngles.IsTupleMap.exists_translate`: uniqueness.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Polynomial SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk
open FloerAnalysis.NICE
open scoped Real ComplexConjugate

/-- The unit circle is infinite. -/
theorem infinite_unit_circle : {ζ : ℂ | ‖ζ‖ = 1}.Infinite := by
  refine ((Icc_infinite (zero_lt_one' ℝ)).image (f := circlePoint) fun s hs t ht h => ?_).mono ?_
  · rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd h (circlePoint_ne h' (by linarith [hs.1, ht.2, Real.two_le_pi]))
    · exact h'
    · exact absurd h.symm (circlePoint_ne h' (by linarith [ht.1, hs.2, Real.two_le_pi]))
  · rintro _ ⟨t, -, rfl⟩
    exact norm_circlePoint t

/-- A function holomorphic in the disc that on the circle is the conjugate of itself times the disc
`p` of a bigon is affine in `p`. -/
theorem exists_eq_add_mul_of_isDiscMap {φ₀ φ₁ : ℝ} {p f : ℂ → ℂ} (hp : IsDiscMap φ₀ φ₁ p)
    (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π) (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hs : ∀ z : ℂ, ‖z‖ = 1 → f z = p z * conj (f z)) :
    ∃ a, ∀ z ∈ closedBall (0 : ℂ) 1, f z = a + conj a * p z := by
  obtain ⟨a, c, ha, hc1, he⟩ := hp.exists_eq_blaschke h01 h10
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; norm_num)
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  set r : ℂ → ℂ := fun w => blaschke (-a) (w / c) with hr
  have hr1 : ∀ w : ℂ, ‖w‖ = 1 → ‖r w‖ = 1 := fun w hw =>
    norm_blaschke_of_norm_eq_one hna (by rw [norm_div, hc1, div_one, hw])
  have hpr : ∀ w : ℂ, ‖w‖ = 1 → p (r w) = w := fun w hw => by
    have h1 := blaschke_neg_blaschke hna (z := w / c) (by rw [norm_div, hc1, div_one, hw])
    rw [neg_neg] at h1
    rw [he _ (mem_closedBall_zero_iff.2 (hr1 w hw).le), h1, mul_div_cancel₀ _ hc0]
  have haff := exists_eq_affine (f := f ∘ r)
    (hc.comp ((continuousOn_blaschke hna).comp (continuousOn_id.div_const c) fun w hw => by
      simpa [hc1] using hw) fun w hw => mem_closedBall_zero_iff.2
        (norm_blaschke_le_one hna (by simpa [hc1] using hw)))
    (hd.comp ((differentiableOn_blaschke hna).comp (differentiableOn_id.div_const c) fun w hw => by
      simpa [hc1] using hw) fun w hw => mem_ball_zero_iff.2
        (norm_blaschke_lt_one hna (by simpa [hc1] using hw)))
    fun w hw => by
      have h := hs _ (hr1 w hw)
      rwa [hpr w hw] at h
  refine ⟨f (r 0), fun z hz => ?_⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have h := haff (p z) (mem_closedBall_zero_iff.2 (hp.norm_le h01 h10 hz'))
  have hrp : r (p z) = z := by
    simp only [hr, he z hz, mul_div_cancel_left₀ _ hc0]
    exact blaschke_neg_blaschke ha hz'
  rwa [Function.comp_apply, hrp] at h

namespace PolygonAngles

variable {n : ℕ}

/-- The numbers `M` are one on each side that starts at an even corner. -/
def IsOnSides (K : PolygonAngles n) (M : Multiset ℂ) : Prop :=
  ∃ s : Fin n → ℝ, (∀ i : Fin n, s i ∈ Icc (K.θ (2 * i)) (K.θ (2 * i + 1))) ∧
    M = Finset.univ.val.map fun i => circlePoint (s i)

/-- The coefficients `e` are a disc of the polygon: holomorphic inside, with one root on each side
that starts at an even corner over the right half of the circle, one on each other side over the
left half, and the two kinds of corners at `-i` and `i`. -/
structure IsTupleMap (K : PolygonAngles n) (e : ℂ → Fin n → ℂ) : Prop where
  continuousOn : ContinuousOn e (closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ e (ball 0 1)
  right : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → K.IsOnSides (monicPolynomial (e z)).roots
  left : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → K.rotate.IsOnSides (monicPolynomial (e z)).roots
  apply_neg_I : monicPolynomial (e (-I)) = K.poly
  apply_I : monicPolynomial (e I) = K.rotate.poly

variable {K : PolygonAngles n}

/-- The value at a point of a polynomial with given roots. -/
theorem eval_of_roots {c : Fin n → ℂ} {r : Fin n → ℂ}
    (hr : (monicPolynomial c).roots = Finset.univ.val.map r) (ζ : ℂ) :
    (monicPolynomial c).eval ζ = ∏ i, (ζ - r i) := by
  rw [← prod_roots_monicPolynomial c, hr, Multiset.map_map, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rfl

/-- The product of the roots on the sides, up to sign the constant coefficient. -/
theorem IsOnSides.exists_prod {c : Fin n → ℂ} (h : K.IsOnSides (monicPolynomial c).roots) :
    ∃ t ∈ Icc K.total K.rotate.total,
      (-1) ^ n * (monicPolynomial c).eval 0 = circlePoint t ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → (monicPolynomial c).eval ζ =
        (-ζ) ^ n * circlePoint t * conj ((monicPolynomial c).eval ζ) := by
  obtain ⟨s, hs, hr⟩ := h
  have hprod := eval_of_roots hr
  refine ⟨∑ i, s i, ⟨Finset.sum_le_sum fun i _ => (hs i).1, Finset.sum_le_sum fun i _ => (hs i).2⟩,
    ?_, fun ζ hζ => ?_⟩
  · rw [hprod, circlePoint_sum]
    simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
      ← mul_pow]
    simp
  · have hc : (-ζ) ^ n = ∏ _i : Fin n, (-ζ) := by simp
    rw [hprod, map_prod, hc, circlePoint_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ζ * conj ζ = 1 := by
      rw [Complex.mul_conj, normSq_eq_norm_sq, hζ]
      simp
    have h2 := circlePoint_mul_conj (s i)
    rw [map_sub]
    linear_combination circlePoint (s i) * h1 - ζ * h2

/-- **The disc runs through the pencil**, along a disc of a bigon. -/
theorem IsTupleMap.exists_eq_pencil {e : ℂ → Fin n → ℂ} (h : K.IsTupleMap e) :
    ∃ p, IsDiscMap K.total K.rotate.total p ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, monicPolynomial (e z) = K.pencil (p z) := by
  have hpoly : ∀ K' : PolygonAngles n, (-1) ^ n * K'.poly.eval 0 = circlePoint K'.total := by
    intro K'
    rw [K'.eval_poly, total, circlePoint_sum]
    simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
      ← mul_pow]
    simp
  have hev : ∀ ζ : ℂ, ContinuousOn (fun z => (monicPolynomial (e z)).eval ζ) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z => (monicPolynomial (e z)).eval ζ) (ball 0 1) := fun ζ => by
    simp only [eval_monicPolynomial]
    exact ⟨continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_pi.1 h.continuousOn i).mul continuousOn_const),
      (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ =>
        (differentiableOn_pi.1 h.differentiableOn i).mul_const _)⟩
  set p : ℂ → ℂ := fun z => (-1) ^ n * (monicPolynomial (e z)).eval 0 with hp
  have hdisc : IsDiscMap K.total K.rotate.total p :=
    { continuousOn := (hev 0).1.const_smul ((-1 : ℂ) ^ n)
      differentiableOn := (hev 0).2.const_mul _
      right := fun z hz hre => by
        obtain ⟨t, ht, he, -⟩ := (h.right z hz hre).exists_prod
        exact ⟨t, ht, he.symm⟩
      left := fun z hz hre => by
        obtain ⟨t, ht, he, -⟩ := (h.left z hz hre).exists_prod
        exact ⟨t, K.total_rotate_rotate ▸ ht, he.symm⟩
      apply_neg_I := by rw [hp]; simp only; rw [h.apply_neg_I, hpoly]
      apply_I := by rw [hp]; simp only; rw [h.apply_I, hpoly] }
  refine ⟨p, hdisc, fun z hz => eq_of_infinite_eval_eq _ _ (infinite_unit_circle.mono
    fun ζ (hζ : ‖ζ‖ = 1) => ?_)⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, circlePoint t * circlePoint t = (-ζ) ^ n := by
    have h1 : ‖(-ζ) ^ n‖ = 1 := by rw [norm_pow, norm_neg, hζ, one_pow]
    obtain ⟨u, -, hu⟩ := exists_circlePoint_eq 0 h1
    exact ⟨u / 2, by rw [← circlePoint_add, add_halves, hu]⟩
  have ht' := circlePoint_mul_conj t
  have ht0 := circlePoint_ne_zero t
  obtain ⟨a, ha⟩ := exists_eq_add_mul_of_isDiscMap hdisc K.total_lt K.total_lt'
    (f := fun z => conj (circlePoint t) * (monicPolynomial (e z)).eval ζ)
    ((hev ζ).1.const_smul (conj (circlePoint t))) ((hev ζ).2.const_mul _) fun w hw => by
      have key : (monicPolynomial (e w)).eval ζ =
          (-ζ) ^ n * p w * conj ((monicPolynomial (e w)).eval ζ) := by
        rcases le_total 0 w.re with hre | hre
        · obtain ⟨u, -, hu, hu'⟩ := (h.right w hw hre).exists_prod
          rw [show p w = circlePoint u from hu]
          exact hu' ζ hζ
        · obtain ⟨u, -, hu, hu'⟩ := (h.left w hw hre).exists_prod
          rw [show p w = circlePoint u from hu]
          exact hu' ζ hζ
      rw [map_mul, conj_conj]
      linear_combination conj (circlePoint t) * key - p w * conj (circlePoint t) *
        conj ((monicPolynomial (e w)).eval ζ) * ht + p w * circlePoint t *
        conj ((monicPolynomial (e w)).eval ζ) * ht'
  set A := circlePoint t * a
  set B := circlePoint t * conj a
  have hAB : ∀ z ∈ closedBall (0 : ℂ) 1, (monicPolynomial (e z)).eval ζ = A + B * p z :=
    fun z hz => by
      linear_combination circlePoint t * ha z hz - (monicPolynomial (e z)).eval ζ * ht'
  have h0 := hAB (-I) (by simp)
  have h1 := hAB I (by simp)
  rw [h.apply_neg_I, hdisc.apply_neg_I] at h0
  rw [h.apply_I, hdisc.apply_I] at h1
  refine mul_left_cancel₀ K.circlePoint_total_ne ?_
  rw [K.eval_pencil, hAB z hz, h0, h1]
  ring

/-- **Existence**: a disc of a bigon gives a disc of the polygon. -/
theorem isTupleMap_of_isDiscMap {p : ℂ → ℂ} (hp : IsDiscMap K.total K.rotate.total p) :
    K.IsTupleMap fun z i => (K.pencil (p z)).coeff i := by
  have hm : ∀ w, monicPolynomial (fun i : Fin n => (K.pencil w).coeff i) = K.pencil w := fun w =>
    monicPolynomial_coeff (K.monic_pencil w) (K.natDegree_pencil w)
  have hside : ∀ (K' : PolygonAngles n) (w : ℂ), w ∈ arc K'.total K'.rotate.total →
      K'.IsOnSides (K'.pencil w).roots := fun K' w hw => K'.exists_roots_pencil hw
  refine
    { continuousOn := continuousOn_pi.2 fun i => ?_
      differentiableOn := differentiableOn_pi.2 fun i => ?_
      right := fun z hz hre => by rw [hm]; exact hside K _ (hp.right z hz hre)
      left := fun z hz hre => ?_
      apply_neg_I := by rw [hm, hp.apply_neg_I, K.pencil_total]
      apply_I := by rw [hm, hp.apply_I, K.pencil_rotate_total] }
  · simp only [pencil, coeff_add, coeff_C_mul]
    exact continuousOn_const.add (hp.continuousOn.mul continuousOn_const)
  · simp only [pencil, coeff_add, coeff_C_mul]
    exact (differentiableOn_const _).add (hp.differentiableOn.mul_const _)
  · have := hside K.rotate (p z) (K.total_rotate_rotate.symm ▸ hp.left z hz hre)
    rwa [hm, ← K.pencil_rotate]

/-- **Uniqueness**: the disc of a polygon is unique up to translation. -/
theorem IsTupleMap.exists_translate {e e' : ℂ → Fin n → ℂ} (h : K.IsTupleMap e)
    (h' : K.IsTupleMap e') :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, e' z = e (diskTranslationFun c z) := by
  obtain ⟨p, hp, he⟩ := h.exists_eq_pencil
  obtain ⟨p', hp', he'⟩ := h'.exists_eq_pencil
  obtain ⟨c, hc, hpp⟩ := hp.exists_translate hp' K.total_lt K.total_lt'
  refine ⟨c, hc, fun z hz => monicPolynomial_injective ?_⟩
  rw [he' z hz, hpp z hz, he _ (mem_closedBall_zero_iff.2
    (norm_diskTranslationFun_le hc (mem_closedBall_zero_iff.1 hz)))]

end PolygonAngles

end FurtherProofs.TautFoliation
