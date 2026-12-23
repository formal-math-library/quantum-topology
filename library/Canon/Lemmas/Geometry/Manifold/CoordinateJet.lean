import Canon.Geometry.Manifold.Jet.ThomBoardman
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Jets of quadratic maps and coordinate projections

Tools for computing with jets of explicit maps between normed spaces, read as maps of manifolds.

* `Manifold.truncate_jet`, `Manifold.differential_jet_vec`, `Manifold.iteratedDerivative_jet_vec`:
  truncation, differential and higher derivatives of the jet of a map between normed spaces.
* `Manifold.hasFDerivAt_quadratic`, `Manifold.iteratedFDeriv_two_quadratic`,
  `Manifold.iteratedFDeriv_quadratic_of_three_le`: the derivatives of a map
  `p ↦ L p + B p p`, for `L` linear and `B` bilinear.
* `Manifold.coordProj`: the projection of `ℝ^n` onto the coordinates in a finite set `s`, with its
  rank (`Manifold.finrank_range_coordProj`), its range and kernel, and the ranks of its composites
  with one coordinate and with a choice of coordinates.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Truncating the `k`-jet of a map gives its `l`-jet. -/
theorem truncate_jet {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {k l : ℕ} (h : l ≤ k)
    (f : C^∞⟮I, M; I', N⟯) (x : M) :
    JetSpace.truncate h (jet I I' k f x) = jet I I' l f x := rfl

/-- The differential of the jet of a map between normed spaces is its Fréchet derivative. -/
theorem differential_jet_vec {k : ℕ} (hk : 1 ≤ k) (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a : E) :
    JetSpace.differential hk (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f a) = fderiv ℝ f a :=
  mfderiv_eq_fderiv

/-- The `n`-th derivative of the jet of a map between normed spaces is its `n`-th Fréchet
derivative. -/
theorem iteratedDerivative_jet_vec {k n : ℕ} (hn : n ≤ k)
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a : E) :
    JetSpace.iteratedDerivative n hn (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f a) = iteratedFDeriv ℝ n f a := by
  simp [JetSpace.iteratedDerivative, jet, iteratedFDerivWithin_univ, chartAt_self_eq]

/-- The derivative of `p ↦ L p + B p p` at `a` is `L + B a + B(·, a)`. -/
theorem hasFDerivAt_quadratic {f : E → E'} {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hf : ∀ p, f p = L p + B p p) (a : E) : HasFDerivAt f (L + B a + B.flip a) a := by
  have h1 : HasFDerivAt (fun p : E => B p p) (B a + B.flip a) a := by
    have hB := B.isBoundedBilinearMap.hasFDerivAt (a, a)
    have hg : HasFDerivAt (fun x : E => (x, x))
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) a :=
      (hasFDerivAt_id a).prodMk (hasFDerivAt_id a)
    have h2 := HasFDerivAt.comp (g := fun p : E × E => B p.1 p.2) (f := fun x : E => (x, x)) a hB hg
    refine h2.congr_fderiv ?_
    ext v
    simp [IsBoundedBilinearMap.deriv_apply]
  have h3 := L.hasFDerivAt (x := a) |>.add h1
  rw [add_assoc]
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

/-- The derivative of `p ↦ L p + B p p`, as a function of the point. -/
theorem fderiv_quadratic {f : E → E'} {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hf : ∀ p, f p = L p + B p p) : fderiv ℝ f = fun a => L + B a + B.flip a :=
  funext fun a => (hasFDerivAt_quadratic hf a).fderiv

/-- The second derivative of `p ↦ L p + B p p` is `(v, w) ↦ B v w + B w v`, at every point. -/
theorem iteratedFDeriv_two_quadratic {f : E → E'} {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hf : ∀ p, f p = L p + B p p) (a : E) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 f a m = B (m 0) (m 1) + B (m 1) (m 0) := by
  rw [iteratedFDeriv_two_apply, fderiv_quadratic hf]
  have : HasFDerivAt (fun a : E => L + B a + B.flip a) (B + B.flip) a := by
    have h1 := (B.hasFDerivAt (x := a)).add (B.flip.hasFDerivAt (x := a))
    have h2 := h1.const_add L
    simpa [add_assoc] using h2
  rw [this.fderiv]
  simp

/-- The derivatives of order at least three of `p ↦ L p + B p p` vanish. -/
theorem iteratedFDeriv_quadratic_of_three_le {f : E → E'} {L : E →L[ℝ] E'}
    {B : E →L[ℝ] E →L[ℝ] E'} (hf : ∀ p, f p = L p + B p p) {n : ℕ} (hn : 3 ≤ n) :
    iteratedFDeriv ℝ n f = 0 := by
  have h2 : ∃ c, iteratedFDeriv ℝ 2 f = fun _ => c := by
    refine ⟨iteratedFDeriv ℝ 2 f 0, funext fun a => ?_⟩
    ext m
    rw [iteratedFDeriv_two_quadratic hf, iteratedFDeriv_two_quadratic hf]
  have h3 : iteratedFDeriv ℝ 3 f = 0 := by
    obtain ⟨c, hc⟩ := h2
    funext a
    rw [iteratedFDeriv_succ_eq_comp_left, hc]
    simp only [Function.comp_apply, fderiv_fun_const, Pi.zero_apply]
    exact LinearIsometryEquiv.map_zero _
  induction n, hn using Nat.le_induction with
  | base => exact h3
  | succ n _ ih =>
    funext a
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    simp only [Function.comp_apply, fderiv_zero, Pi.zero_apply]
    exact LinearIsometryEquiv.map_zero _

/-- A map `p ↦ L p + B p p` is smooth. -/
theorem contDiff_quadratic {f : E → E'} {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hf : ∀ p, f p = L p + B p p) : ContDiff ℝ ∞ f := by
  rw [show f = fun p => L p + B p p from funext hf]
  exact L.contDiff.add (B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id))

/-- The differential at `a` of the jet of `p ↦ L p + B p p` is `L + B a + B(·, a)`. -/
theorem differential_jet_quadratic {k : ℕ} (hk : 1 ≤ k)
    (F : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hF : ∀ p, F p = L p + B p p) (a : E) :
    JetSpace.differential hk (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k F a) = L + B a + B.flip a := by
  rw [differential_jet_vec, (hasFDerivAt_quadratic hF a).fderiv]

/-- The second derivative of the jet of `p ↦ L p + B p p` is `(v, w) ↦ B v w + B w v`. -/
theorem iteratedDerivative_two_jet_quadratic {k : ℕ} (hk : 2 ≤ k)
    (F : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hF : ∀ p, F p = L p + B p p) (a : E) (m : Fin 2 → E) :
    JetSpace.iteratedDerivative 2 hk (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k F a) m =
      B (m 0) (m 1) + B (m 1) (m 0) := by
  rw [iteratedDerivative_jet_vec, iteratedFDeriv_two_quadratic hF]

/-- The derivatives of order at least three of the jet of `p ↦ L p + B p p` vanish. -/
theorem iteratedDerivative_jet_quadratic_of_three_le {k n : ℕ} (hn : n ≤ k) (h3 : 3 ≤ n)
    (F : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) {L : E →L[ℝ] E'} {B : E →L[ℝ] E →L[ℝ] E'}
    (hF : ∀ p, F p = L p + B p p) (a : E) :
    JetSpace.iteratedDerivative n hn (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k F a) = 0 := by
  rw [iteratedDerivative_jet_vec, iteratedFDeriv_quadratic_of_three_le hF h3]
  rfl

/-! ### Coordinate projections -/

/-- The coordinate projection of `ℝ^n` which keeps the coordinates in `s` and kills the others. -/
def coordProj {n : ℕ} (s : Finset (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => if i ∈ s then ContinuousLinearMap.proj i else 0

/-- The coordinates of a coordinate projection. -/
theorem coordProj_apply {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    coordProj s x i = if i ∈ s then x i else 0 := by
  by_cases h : i ∈ s <;> simp [coordProj, h]

/-- The rank of the coordinate projection onto `s` is the number of elements of `s`. -/
theorem finrank_range_coordProj {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank ℝ (LinearMap.range (coordProj s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = s.card := by
  have h : (coordProj s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      (Matrix.diagonal fun i => if i ∈ s then (1 : ℝ) else 0).mulVecLin := by
    ext x i
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      coordProj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    by_cases hi : i ∈ s <;> simp [hi, Pi.single_apply]
  rw [h]
  change (Matrix.diagonal fun i => if i ∈ s then (1 : ℝ) else 0).rank = s.card
  rw [Matrix.rank_diagonal]
  have : ∀ i, (if i ∈ s then (1 : ℝ) else 0) ≠ 0 ↔ i ∈ s := fun i => by
    by_cases hi : i ∈ s <;> simp [hi]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight this)]
  exact Fintype.card_coe s

/-- The range of the coordinate projection onto `s`: the vectors vanishing outside `s`. -/
theorem mem_range_coordProj {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) :
    y ∈ LinearMap.range (coordProj s : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ↔ ∀ i, i ∉ s → y i = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i hi
    simp [coordProj_apply, hi]
  · intro h
    refine ⟨y, funext fun i => ?_⟩
    by_cases hi : i ∈ s
    · simp [coordProj_apply, hi]
    · simp [coordProj_apply, hi, h i hi]

/-- The kernel of the coordinate projection onto `s`: the vectors vanishing on `s`. -/
theorem coordProj_eq_zero_iff {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    coordProj s x = 0 ↔ ∀ i ∈ s, x i = 0 := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [coordProj_apply, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simp [coordProj_apply, hi, h i hi]
    · simp [coordProj_apply, hi]

/-- The rank of the `j`-th coordinate of the coordinate projection onto `s`: one if `j ∈ s`, zero
if not. -/
theorem finrank_range_proj_comp_coordProj {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    Module.finrank ℝ (LinearMap.range (((ContinuousLinearMap.proj j :
      (Fin n → ℝ) →L[ℝ] ℝ).comp (coordProj s) : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ)) =
      if j ∈ s then 1 else 0 := by
  by_cases hj : j ∈ s
  · rw [if_pos hj]
    have : LinearMap.range (((ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ).comp (coordProj s) : (Fin n → ℝ) →L[ℝ] ℝ) :
        (Fin n → ℝ) →ₗ[ℝ] ℝ) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single j c, ?_⟩
      simp [coordProj_apply, hj]
    rw [this, finrank_top, Module.finrank_self]
  · rw [if_neg hj]
    have : (((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp (coordProj s) :
        (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ) = 0 := by
      ext x
      simp [coordProj_apply, hj]
    rw [this, LinearMap.range_zero, finrank_bot]

/-- The rank of the coordinate projection onto `s` followed by the projection onto the coordinates
`g 0`, …, `g (m - 1)`, for `g` injective: the number of `i` with `g i ∈ s`. -/
theorem finrank_range_pi_comp_coordProj {m n : ℕ} (g : Fin m → Fin n)
    (hg : Function.Injective g) (s : Finset (Fin n)) :
    Module.finrank ℝ (LinearMap.range (((ContinuousLinearMap.pi fun i : Fin m =>
      (ContinuousLinearMap.proj (g i) : (Fin n → ℝ) →L[ℝ] ℝ)).comp (coordProj s) :
        (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))) =
      (Finset.univ.filter fun i : Fin m => g i ∈ s).card := by
  have h : (((ContinuousLinearMap.pi fun i : Fin m =>
      (ContinuousLinearMap.proj (g i) : (Fin n → ℝ) →L[ℝ] ℝ)).comp (coordProj s) :
        (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
      (coordProj (Finset.univ.filter fun i : Fin m => g i ∈ s) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ∘ₗ (LinearMap.funLeft ℝ ℝ g) := by
    ext x i
    simp [coordProj_apply, LinearMap.funLeft]
  rw [h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℝ ℝ _ hg)),
    finrank_range_coordProj]

end Manifold
