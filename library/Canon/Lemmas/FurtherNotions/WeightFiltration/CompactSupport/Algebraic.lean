/-
The one-point compactification of a complex variety as a real algebraic set.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The one-point compactification of a complex variety is real algebraic

The one-point compactification `X(ℂ)⁺` of the complex points of a variety `X` embeds in a real
vector space: each chart of a finite affine cover gives the map to a sphere that is the inverse
stereographic projection on the chart and constant off it.  The image is a compact real algebraic
set.

## Main results

* `FurtherNotions.WeightFiltration.exists_homeomorph_onePoint`
-/

open CategoryTheory MvPolynomial AlgebraicGeometry Set Topology Filter
open StatementNotions.SchemePoints SkeinStructure.Constructible

noncomputable section

namespace FurtherNotions.WeightFiltration

/-! ### Polynomials and fractions in real variables -/

section Fractions

variable {ι : Type*}

/-- A real polynomial with complex coefficients has the same values. -/
theorem eval_map_ofReal (s : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval (fun a => (x a : ℂ)) (map Complex.ofRealHom s) = (eval x s : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x s).symm

/-- The functions of real variables that become polynomial after multiplication with a power of
`s`, off the zeros of `s`. -/
def fractions (s : MvPolynomial ι ℝ) : Subalgebra ℂ ((ι → ℝ) → ℂ) where
  carrier := {f | ∃ (d : ℕ) (Q : MvPolynomial ι ℂ), ∀ x, eval x s ≠ 0 →
    eval (fun a => (x a : ℂ)) Q = (eval x s : ℂ) ^ d * f x}
  mul_mem' := by
    rintro f g ⟨d, Q, hQ⟩ ⟨e, R, hR⟩
    refine ⟨d + e, Q * R, fun x hx => ?_⟩
    rw [map_mul, hQ x hx, hR x hx, Pi.mul_apply]
    ring
  add_mem' := by
    rintro f g ⟨d, Q, hQ⟩ ⟨e, R, hR⟩
    refine ⟨d + e, map Complex.ofRealHom s ^ e * Q + map Complex.ofRealHom s ^ d * R,
      fun x hx => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, eval_map_ofReal, hQ x hx, hR x hx,
      Pi.add_apply]
    ring
  algebraMap_mem' c := ⟨0, C c, fun x _ => by simp⟩

variable {s t : MvPolynomial ι ℝ} {f : (ι → ℝ) → ℂ}

/-- More functions are fractions with more denominators. -/
theorem fractions_le_mul : fractions s ≤ fractions (s * t) := by
  rintro f ⟨d, Q, hQ⟩
  refine ⟨d, map Complex.ofRealHom t ^ d * Q, fun x hx => ?_⟩
  rw [map_mul] at hx ⊢
  rw [map_pow, eval_map_ofReal, hQ x (left_ne_zero_of_mul hx), map_mul]
  push_cast
  ring

/-- The conjugate of a fraction is a fraction. -/
theorem conj_mem_fractions (hf : f ∈ fractions s) :
    (fun x => (starRingEnd ℂ) (f x)) ∈ fractions s := by
  obtain ⟨d, Q, hQ⟩ := hf
  refine ⟨d, map (starRingEnd ℂ) Q, fun x hx => ?_⟩
  have h := congrArg (starRingEnd ℂ) (hQ x hx)
  rw [map_mul, map_pow, Complex.conj_ofReal] at h
  rw [← h, eval_map]
  exact (congrArg (fun g => eval₂ (starRingEnd ℂ) g Q)
    (funext fun a => (Complex.conj_ofReal (x a)).symm)).trans
      (eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) _ Q).symm

/-- The squared absolute value of a fraction is a fraction. -/
theorem normSq_mem_fractions (hf : f ∈ fractions s) :
    (fun x => (Complex.normSq (f x) : ℂ)) ∈ fractions s := by
  simp only [← Complex.mul_conj]
  exact (fractions s).mul_mem hf (conj_mem_fractions hf)

/-- A coordinate is a fraction. -/
theorem coord_mem_fractions (a : ι) : (fun x : ι → ℝ => (x a : ℂ)) ∈ fractions s :=
  ⟨0, X a, fun x _ => by simp⟩

/-- A polynomial in fractions is a fraction. -/
theorem eval_mem_fractions {σ : Type*} {u : (ι → ℝ) → σ → ℂ}
    (hu : ∀ k, (fun x => u x k) ∈ fractions s) (q : MvPolynomial σ ℂ) :
    (fun x => eval (u x) q) ∈ fractions s := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact (fractions s).algebraMap_mem a
  | add p q hp hq =>
    simp only [map_add]
    exact (fractions s).add_mem hp hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    exact (fractions s).mul_mem hp (hu k)

/-- Complex coordinates divided by a real one are fractions. -/
theorem complexCoord_div_mem_fractions {σ : Type} (a : ι) (b : σ × Bool → ι) (m : σ) :
    (fun x : ι → ℝ => complexCoord (fun t => x (b t) / x a) m) ∈ fractions (X a) := by
  refine ⟨1, X (b (m, false)) + C Complex.I * X (b (m, true)), fun x hx => ?_⟩
  rw [eval_X] at hx
  apply Complex.ext <;> simp [complexCoord] <;> field_simp

/-- The fraction `f` vanishes at a point of the Zariski closure of a set on which it vanishes. -/
theorem eq_zero_of_mem_fractions {Y : Type*} {F : Y → ι → ℝ} {z : ι → ℝ}
    (hz : ∀ Q : MvPolynomial ι ℂ, (∀ y, eval (fun a => (F y a : ℂ)) Q = 0) →
      eval (fun a => (z a : ℂ)) Q = 0) (hf : f ∈ fractions s) (hs : eval z s ≠ 0)
    (h : ∀ y, eval (F y) s ≠ 0 → f (F y) = 0) : f z = 0 := by
  obtain ⟨d, Q, hQ⟩ := hf
  have h1 := hz (map Complex.ofRealHom s * Q) fun y => by
    rw [map_mul, eval_map_ofReal]
    by_cases hy : eval (F y) s = 0
    · rw [hy, Complex.ofReal_zero, zero_mul]
    · rw [hQ _ hy, h y hy, mul_zero, mul_zero]
  rw [map_mul, eval_map_ofReal, hQ z hs] at h1
  have h2 : (eval z s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  simpa [h2] using h1

/-- **A compact set of real vectors is algebraic** as soon as it contains every point at which all
polynomials vanish that vanish on it. -/
theorem exists_homeomorph_zeroSet {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {ι : Type*}
    [Fintype ι] {F : Y → ι → ℝ} (hF : Continuous F) (hinj : Function.Injective F)
    (hz : ∀ z : ι → ℝ, (∀ Q : MvPolynomial ι ℂ, (∀ y, eval (fun a => (F y a : ℂ)) Q = 0) →
      eval (fun a => (z a : ℂ)) Q = 0) → z ∈ range F) :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ∧
        Nonempty (Y ≃ₜ {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0}) := by
  let κ := Fintype.equivFin ι
  let G : Y → Fin (Fintype.card ι) → ℝ := fun y a => F y (κ.symm a)
  have hG : Continuous G := continuous_pi fun a => (continuous_apply _).comp hF
  have hGinj : Function.Injective G := fun y y' h => hinj (funext fun a => by
    simpa [G] using congrFun h (κ a))
  obtain ⟨P, hP⟩ := Module.Grassmannian.exists_finset_zeroSet
    {Q | ∀ y, eval (fun a => (G y a : ℂ)) Q = 0}
  have hr : range G = {x | ∀ p ∈ P, eval x p = 0} := by
    rw [hP]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩ Q hQ
      exact hQ y
    · obtain ⟨y, hy⟩ := hz (fun a => x (κ a)) fun Q hQ => by
        have h := hx (rename κ Q) fun y => by
          rw [eval_rename]
          refine (congrArg (fun g => eval g Q) (funext fun a => ?_)).trans (hQ y)
          simp [G]
        rwa [eval_rename] at h
      exact ⟨y, funext fun a => by simp [G, hy]⟩
  exact ⟨_, P, hr ▸ isCompact_range hG,
    ⟨(hG.isClosedEmbedding hGinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩⟩

end Fractions

/-! ### The inverse of the stereographic projection -/

section Sphere

variable {κ : Type*} [Fintype κ]

/-- The point `(1, v) / (1 + |v|²)` of a sphere. -/
def sphereCoord (v : κ → ℝ) (a : Option κ) : ℝ :=
  a.elim 1 v / (1 + ∑ k, v k ^ 2)

/-- The denominator is positive. -/
theorem one_add_sum_pos (v : κ → ℝ) : 0 < 1 + ∑ k, v k ^ 2 := by positivity

/-- The points of the image satisfy the equation of the sphere. -/
theorem sum_sphereCoord_sq (v : κ → ℝ) : ∑ a, sphereCoord v a ^ 2 = sphereCoord v none := by
  have h := (one_add_sum_pos v).ne'
  simp only [sphereCoord, Fintype.sum_option, Option.elim, div_pow, ← Finset.sum_div]
  field_simp

/-- The vector is a quotient of the coordinates. -/
theorem sphereCoord_some_div (v : κ → ℝ) (k : κ) :
    sphereCoord v (some k) / sphereCoord v none = v k := by
  have h := (one_add_sum_pos v).ne'
  simp only [sphereCoord, Option.elim]
  field_simp

/-- The first coordinate is not zero. -/
theorem sphereCoord_none_ne_zero (v : κ → ℝ) : sphereCoord v none ≠ 0 :=
  (div_pos one_pos (one_add_sum_pos v)).ne'

/-- Points of the sphere with first coordinate not zero come from a vector. -/
theorem sphereCoord_div {z : Option κ → ℝ} (h : ∑ a, z a ^ 2 = z none) (h0 : z none ≠ 0) :
    sphereCoord (fun k => z (some k) / z none) = z := by
  have h1 : 1 + ∑ k, (z (some k) / z none) ^ 2 = 1 / z none := by
    rw [Fintype.sum_option] at h
    simp only [div_pow, ← Finset.sum_div]
    field_simp
    linarith
  funext a
  rw [sphereCoord, h1]
  cases a <;> simp [h0]

/-- The only other point of the sphere is zero. -/
theorem eq_zero_of_sum_sq {z : Option κ → ℝ} (h : ∑ a, z a ^ 2 = z none) (h0 : z none = 0) :
    z = 0 := by
  rw [h0, Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _] at h
  exact funext fun a => pow_eq_zero_iff two_ne_zero |>.1 (h a (Finset.mem_univ a))

/-- The first coordinate of a complex vector. -/
theorem sphereCoord_realCoord_none {σ : Type} [Fintype σ] (c : σ → ℂ) :
    sphereCoord (realCoord c) none = 1 / (1 + ∑ m, Complex.normSq (c m)) := by
  simp [sphereCoord, Fintype.sum_prod_type, realCoord, Complex.normSq_apply, sq, add_comm]

/-- The coordinates are continuous. -/
theorem continuous_sphereCoord (a : Option κ) : Continuous fun v : κ → ℝ => sphereCoord v a := by
  refine Continuous.div ?_ (by fun_prop) fun v => (one_add_sum_pos v).ne'
  cases a
  · exact continuous_const
  · exact continuous_apply _

/-- The coordinates vanish at infinity. -/
theorem tendsto_sphereCoord (a : Option κ) :
    Tendsto (fun v : κ → ℝ => sphereCoord v a) (cocompact (κ → ℝ)) (𝓝 0) := by
  have hle : ∀ v : κ → ℝ, ‖sphereCoord v a‖ ≤ 2 / (1 + ‖v‖) := fun v => by
    have h1 := one_add_sum_pos v
    have h2 : ‖v‖ ^ 2 ≤ ∑ k, v k ^ 2 := by
      refine (Real.le_sqrt (norm_nonneg v) (by positivity)).1 ?_
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => v k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k))
    have h3 := norm_nonneg v
    have h4 : |a.elim 1 v| ≤ 1 + ‖v‖ := by
      cases a with
      | none => simp
      | some k => exact (norm_le_pi_norm v k).trans (by linarith)
    rw [sphereCoord, Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_div_iff₀ h1 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1 + ‖v‖), sq_nonneg (‖v‖ - 1)]
  exact squeeze_zero_norm hle (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := κ → ℝ))))

end Sphere

/-- A function on an open subspace of a Hausdorff space `M` that vanishes at infinity extends by
zero to a continuous function on the one-point compactification of `M`. -/
theorem continuous_extend_onePoint {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    (hU : IsOpen U) {f : U → ℝ} (hf : Continuous f) (h0 : Tendsto f (cocompact U) (𝓝 0)) :
    Continuous (Function.extend (fun p : U => (p.1 : OnePoint M)) f 0) := by
  let j : U → OnePoint M := fun p => (p.1 : OnePoint M)
  have hj : IsOpenEmbedding j := OnePoint.isOpenEmbedding_coe.comp hU.isOpenEmbedding_subtypeVal
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range j
  · obtain ⟨p, rfl⟩ := hy
    rw [← hj.continuousAt_iff]
    exact (Function.extend_comp hj.injective f 0).symm ▸ hf.continuousAt
  · rw [ContinuousAt, Function.extend_apply' _ _ _ hy, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK, hKf⟩ := mem_cocompact.1 (h0 (Metric.ball_mem_nhds 0 hε))
    have hcl : IsClosed (j '' K) := by
      have h := hK.image continuous_subtype_val
      have h' := OnePoint.isClosed_image_coe.2 ⟨h.isClosed, h⟩
      rwa [image_image] at h'
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with x hx
    by_cases hx' : x ∈ range j
    · obtain ⟨p, rfl⟩ := hx'
      rw [hj.injective.extend_apply]
      exact hKf fun hp => hx ⟨p, hp, rfl⟩
    · rw [Function.extend_apply' _ _ _ hx']
      simpa using hε

/-! ### Pairs of points -/

section Points

variable {X : Over (Spec (.of ℂ))}

/-- The value of a function on a product of two affine opens is a polynomial in the coordinates. -/
theorem exists_eval_eq_pairHom {U V : X.left.Opens} [Algebra ℂ Γ(X.left, U)]
    [Algebra ℂ Γ(X.left, V)] (hA : algebraMap ℂ Γ(X.left, U) = constHom U)
    (hB : algebraMap ℂ Γ(X.left, V) = constHom V) {σ τ : Type*}
    {π : MvPolynomial σ ℂ →+* Γ(X.left, U)} {ρ : MvPolynomial τ ℂ →+* Γ(X.left, V)}
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ) (hC : π.comp C = constHom U)
    (hD : ρ.comp C = constHom V) (t : TensorProduct ℂ Γ(X.left, U) Γ(X.left, V)) :
    ∃ T : MvPolynomial (σ ⊕ τ) ℂ, ∀ p q,
      pairHom hA hB p q t = eval (Sum.elim (coordinates π p) (coordinates ρ q)) T := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun p q => by simp⟩
  | tmul a b =>
    obtain ⟨P, rfl⟩ := hπ a
    obtain ⟨Q, rfl⟩ := hρ b
    refine ⟨rename Sum.inl P * rename Sum.inr Q, fun p q => ?_⟩
    rw [pairHom_tmul, evalHom_presentation hC, evalHom_presentation hD, map_mul, eval_rename,
      eval_rename]
    rfl
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨P + Q, fun p q => by rw [map_add, map_add, hP, hQ]⟩

/-- Coordinates on an affine open are a closed embedding. -/
theorem isClosedEmbedding_realCoord_coordinates {U : X.left.Opens} (hU : IsAffineOpen U) {σ : Type}
    {π : MvPolynomial σ ℂ →+* Γ(X.left, U)} (hπ : Function.Surjective π)
    (hC : π.comp C = constHom U) :
    IsClosedEmbedding fun p : pointsIn U => realCoord (coordinates π p) := by
  let e : (σ → ℂ) ≃ₜ (σ × Bool → ℝ) :=
    ⟨⟨realCoord, complexCoord, complexCoord_realCoord, realCoord_complexCoord⟩,
      continuous_realCoord, continuous_complexCoord⟩
  have hcl : IsClosed {a : σ → ℂ | ∀ q ∈ RingHom.ker π, eval a q = 0} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _ => isClosed_eq (continuous_eval q) continuous_const
  exact e.isClosedEmbedding.comp (hcl.isClosedEmbedding_subtypeVal.comp
    (chart hU hπ hC).isClosedEmbedding)

/-- **The one-point compactification of the complex points of a variety is a compact real algebraic
set.** -/
theorem exists_homeomorph_onePoint_of_over [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ∧
        Nonempty (OnePoint (analyticPoints X) ≃ₜ {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0}) := by
  have := t2Space_analyticPoints (X := X)
  obtain ⟨k, U, hU, hcov⟩ := exists_finite_affine_cover (X := X)
  choose n π hπ hC using fun i => exists_presentation (hU i)
  let v i : pointsIn (U i) → Fin (n i) × Bool → ℝ := fun p => realCoord (coordinates (π i) p)
  have hv i : IsClosedEmbedding (v i) :=
    isClosedEmbedding_realCoord_coordinates (hU i) (hπ i) (hC i)
  let j i : pointsIn (U i) → OnePoint (analyticPoints X) := fun p => (p.1 : OnePoint _)
  have hj i : Function.Injective (j i) := OnePoint.coe_injective.comp Subtype.val_injective
  let F : OnePoint (analyticPoints X) → (Σ i, Option (Fin (n i) × Bool)) → ℝ := fun y a =>
    Function.extend (j a.1) (fun p => sphereCoord (v a.1 p) a.2) 0 y
  have hFj i p a : F (j i p) ⟨i, a⟩ = sphereCoord (v i p) a := (hj i).extend_apply _ _ p
  have hF0 {i y} (hy : y ∉ range (j i)) a : F y ⟨i, a⟩ = 0 := Function.extend_apply' _ _ _ hy
  have hF : Continuous F := continuous_pi fun a => continuous_extend_onePoint (isOpen_pointsIn _)
    ((continuous_sphereCoord _).comp (hv a.1).continuous)
    ((tendsto_sphereCoord _).comp (hv a.1).tendsto_cocompact)
  have hFne {i y} : F y ⟨i, none⟩ ≠ 0 ↔ y ∈ range (j i) := by
    refine ⟨fun h => by_contra fun hy => h (hF0 hy none), ?_⟩
    rintro ⟨p, rfl⟩
    rw [hFj]
    exact sphereCoord_none_ne_zero _
  have hinfty {y} (hy : ∀ i, y ∉ range (j i)) : y = OnePoint.infty := by
    cases y with
    | infty => rfl
    | coe p =>
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((iUnion_pointsIn hcov).ge (mem_univ p))
      exact absurd ⟨⟨p, hi⟩, rfl⟩ (hy i)
  have hinj : Function.Injective F := fun y y' h => by
    by_cases hy : ∃ i, y ∈ range (j i)
    · obtain ⟨i, p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ : y' ∈ range (j i) := hFne.1 (h ▸ hFne.2 ⟨p, rfl⟩)
      refine congrArg (j i) ((hv i).injective (funext fun t => ?_))
      rw [← sphereCoord_some_div (v i p), ← sphereCoord_some_div (v i q), ← hFj, ← hFj, ← hFj,
        ← hFj, h]
    · rw [not_exists] at hy
      exact (hinfty hy).trans (hinfty fun i hi => hy i (hFne.1 (h ▸ hFne.2 hi))).symm
  refine exists_homeomorph_zeroSet hF hinj fun z hz => ?_
  -- the points of the closure lie on spheres
  have hsum i : ∑ a, z ⟨i, a⟩ ^ 2 = z ⟨i, none⟩ := by
    have h := hz (∑ a, MvPolynomial.X ⟨i, a⟩ ^ 2 - MvPolynomial.X ⟨i, none⟩) fun y => by
      have h' : ∑ a, F y ⟨i, a⟩ ^ 2 = F y ⟨i, none⟩ := by
        by_cases hy : y ∈ range (j i)
        · obtain ⟨p, rfl⟩ := hy
          simp only [hFj]
          exact sum_sphereCoord_sq _
        · simp [hF0 hy]
      simp only [map_sub, map_sum, map_pow, eval_X]
      exact_mod_cast sub_eq_zero.2 h'
    simp only [map_sub, map_sum, map_pow, eval_X] at h
    exact_mod_cast sub_eq_zero.1 h
  -- off the zeros of a first coordinate they are points of the chart
  let u i (x : (Σ i, Option (Fin (n i) × Bool)) → ℝ) : Fin (n i) → ℂ :=
    complexCoord fun t => x ⟨i, some t⟩ / x ⟨i, none⟩
  have hu i m : (fun x => u i x m) ∈ fractions (MvPolynomial.X ⟨i, none⟩) :=
    complexCoord_div_mem_fractions (ι := Σ i, Option (Fin (n i) × Bool)) ⟨i, none⟩
      (fun t => ⟨i, some t⟩) m
  have huj i p : u i (F (j i p)) = coordinates (π i) p := by
    simp only [u, hFj, sphereCoord_some_div, v]
    exact complexCoord_realCoord _
  have hpt {i} (hi : z ⟨i, none⟩ ≠ 0) :
      ∃ p : pointsIn (U i), coordinates (π i) p = u i z ∧ ∀ a, F (j i p) ⟨i, a⟩ = z ⟨i, a⟩ := by
    have hrel : ∀ q ∈ RingHom.ker (π i), eval (u i z) q = 0 := fun q hq =>
      eq_zero_of_mem_fractions hz (eval_mem_fractions (hu i) q) (by simpa using hi) fun y hy => by
        obtain ⟨p, rfl⟩ := hFne.1 (by simpa using hy)
        rw [huj]
        exact (chart (hU i) (hπ i) (hC i) p).2 q hq
    have hp := coordinates_chartEquiv_symm (hU i) (hπ i) (hC i) ⟨u i z, hrel⟩
    refine ⟨_, hp, fun a => ?_⟩
    rw [hFj]
    simp only [v, hp, u, realCoord_complexCoord]
    exact congrFun (sphereCoord_div (z := fun a => z ⟨i, a⟩) (hsum i) hi) a
  have hz0 {i} (hi : z ⟨i, none⟩ = 0) a : z ⟨i, a⟩ = 0 :=
    congrFun (eq_zero_of_sum_sq (z := fun a => z ⟨i, a⟩) (hsum i) hi) a
  by_cases h0 : ∀ i, z ⟨i, none⟩ = 0
  · refine ⟨OnePoint.infty, funext fun ⟨i, a⟩ => ?_⟩
    rw [hF0 (by rintro ⟨p, hp⟩; exact OnePoint.coe_ne_infty _ hp)]
    exact (hz0 (h0 i) a).symm
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨p, hp, hpF⟩ := hpt hi
  refine ⟨j i p, funext fun ⟨l, a⟩ => ?_⟩
  by_cases hl : z ⟨l, none⟩ = 0
  · refine (hF0 ?_ a).trans (hz0 hl a).symm
    rintro ⟨p', hp'⟩
    have hpl : p.1 ∈ pointsIn (U l) := OnePoint.coe_injective hp' ▸ p'.2
    obtain ⟨g, hgl, hg⟩ := (hU i).exists_basicOpen_le (V := U l)
      ⟨basePoint p.1, mem_pointsIn_iff.1 hpl⟩ (mem_pointsIn_iff.1 p.2)
    have := (hU i).isLocalization_basicOpen g
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g)
      fun m => X.left.presheaf.map (homOfLE hgl).op (π l (MvPolynomial.X m))
    choose a' ha using hb
    obtain ⟨N, hN⟩ := b.2
    have hval {r} (hr : r ∈ pointsIn (U i)) (h : evalHom r hr g ≠ 0) :
        ∃ hrl : r ∈ pointsIn (U l), evalHom r hr b ≠ 0 ∧
          ∀ m, evalHom r hr (a' m) = evalHom r hr b * coordinates (π l) ⟨r, hrl⟩ m := by
      have hrg := (mem_pointsIn_basicOpen (hU i) g r hr).2 h
      refine ⟨pointsIn_mono hgl hrg, ?_, fun m => ?_⟩
      · rw [← hN, map_pow]
        exact pow_ne_zero _ h
      · have h' := congrArg (evalHom r hrg) (ha m)
        rw [Algebra.smul_def, map_mul, evalHom_res] at h'
        exact (evalHom_res (X.left.basicOpen_le g) r hrg (a' m)).symm.trans (h'.trans
          (congrArg (· * _) (evalHom_res (X.left.basicOpen_le g) r hrg b)))
    obtain ⟨G, hG⟩ := hπ i g
    obtain ⟨B, hB⟩ := hπ i b
    choose A hA using fun m => hπ i (a' m)
    have hev {r} (hr : r ∈ pointsIn (U i)) (P : MvPolynomial (Fin (n i)) ℂ) :
        eval (coordinates (π i) ⟨r, hr⟩) P = evalHom r hr (π i P) :=
      (evalHom_presentation (hC i) ⟨r, hr⟩ P).symm
    have h := eq_zero_of_mem_fractions hz (s := MvPolynomial.X ⟨i, none⟩)
      (f := fun x => eval (u i x) G * ((Complex.normSq (eval (u i x) B) +
        ∑ m, (Complex.normSq (eval (u i x) (A m)) : ℂ)) * x ⟨l, none⟩ -
          Complex.normSq (eval (u i x) B))) ?_ (by simpa using hi) fun y hy => ?_
    · have hgp := (mem_pointsIn_basicOpen (hU i) g p.1 p.2).1 (mem_pointsIn_iff.2 hg)
      simp only [← hp, hev p.2, hG, hB, hl] at h
      simp [hgp, (hval p.2 hgp).choose_spec.1] at h
    · refine (fractions _).mul_mem (eval_mem_fractions (hu i) G) ((fractions _).sub_mem
        ((fractions _).mul_mem ((fractions _).add_mem (normSq_mem_fractions
          (eval_mem_fractions (hu i) B)) ?_) (coord_mem_fractions _))
            (normSq_mem_fractions (eval_mem_fractions (hu i) B)))
      rw [← Finset.sum_fn]
      exact (fractions _).sum_mem fun m _ => normSq_mem_fractions (eval_mem_fractions (hu i) (A m))
    · obtain ⟨r, rfl⟩ := hFne.1 (by simpa using hy)
      simp only [huj, hev r.2, hG, hB, hA]
      by_cases hgr : evalHom r.1 r.2 g = 0
      · rw [hgr, zero_mul]
      obtain ⟨hrl, hb0, hm⟩ := hval r.2 hgr
      have hF : F (j i r) ⟨l, none⟩ = sphereCoord (v l ⟨r.1, hrl⟩) none := hFj l ⟨r.1, hrl⟩ none
      have hD : (1 + ∑ m, (Complex.normSq (coordinates (π l) ⟨r.1, hrl⟩ m) : ℂ)) ≠ 0 := by
        exact_mod_cast (add_pos_of_pos_of_nonneg one_pos
          (Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _)).ne'
      simp only [hF, hm, map_mul, v, sphereCoord_realCoord_none, Complex.ofReal_mul,
        ← Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_sum]
      field_simp
      ring
  · obtain ⟨q, hq, hqF⟩ := hpt hl
    suffices h : q.1 = p.1 by
      rw [← hqF, show j l q = j i p from congrArg _ h]
    by_contra hne
    let _ := (constHom (U i)).toAlgebra
    let _ := (constHom (U l)).toAlgebra
    obtain ⟨t, ht, ht0⟩ := exists_pairHom_ne_zero (hU i) (hU l) rfl rfl p q (Ne.symm hne)
    obtain ⟨T, hT⟩ := exists_eval_eq_pairHom rfl rfl (hπ i) (hπ l) (hC i) (hC l) t
    refine ht ?_
    rw [hT, hp, hq]
    refine eq_zero_of_mem_fractions hz (f := fun x => eval (Sum.elim (u i x) (u l x)) T)
      (s := MvPolynomial.X ⟨i, none⟩ * MvPolynomial.X ⟨l, none⟩)
      (eval_mem_fractions (fun k => ?_) T) (by simp [hi, hl]) fun y hy => ?_
    · rcases k with m | m
      · exact fractions_le_mul (hu i m)
      · rw [mul_comm]
        exact fractions_le_mul (hu l m)
    · rw [map_mul, eval_X, eval_X] at hy
      obtain ⟨r, rfl⟩ := hFne.1 (left_ne_zero_of_mul hy)
      obtain ⟨r', h⟩ := hFne.1 (right_ne_zero_of_mul hy)
      have hr : r' = ⟨r.1, OnePoint.coe_injective h ▸ r'.2⟩ :=
        Subtype.ext (OnePoint.coe_injective h)
      have h' : u l (F (j i r)) = coordinates (π l) r' := by rw [← h, huj]
      simp only [huj, h']
      rw [← hT, hr]
      exact ht0 r.1 r.2 _

end Points

/-- **The one-point compactification of the complex points of a variety is a compact real algebraic
set.** -/
theorem exists_homeomorph_onePoint {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π]
    [LocallyOfFiniteType π] [QuasiCompact π] :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ∧
        Nonempty (OnePoint (analyticPoints (Over.mk π)) ≃ₜ
          {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0}) :=
  have : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  have : LocallyOfFiniteType (Over.mk π).hom := ‹LocallyOfFiniteType π›
  have : QuasiCompact (Over.mk π).hom := ‹QuasiCompact π›
  exists_homeomorph_onePoint_of_over

end FurtherNotions.WeightFiltration
