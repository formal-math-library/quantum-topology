/-
A disk in a symmetric product has at most one Maslov index.
-/
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A disk has at most one Maslov index

The Maslov index of a disk `u` in a symmetric product is computed from a trivialisation of the
tangent bundle along `u`, from tuples of points of the curves over the boundary of `u`, from
tangent vectors of the curves at these points, from continuous lifts of the angles of the
resulting determinants, and from tangent vectors at the two corners.  This file shows that none
of these choices matters: for two families of pairwise disjoint curves that have tangent lines
and cross transversally, a disk has at most one Maslov index.

The argument: the tuple over a boundary point is determined, since the curves of a family are
disjoint; two tangent vectors of a curve at a point are real multiples of each other, so the
determinant of a second set of choices is the first one times a real number and times the
quotient of the determinants of the two trivialisations; this quotient is continuous and
without zeros on the closed disc, so that its argument does not turn along the boundary circle.

## Main results

* `HeegaardFloer.MaslovUnique.eq_of_forall_mem`: a tuple of points on pairwise disjoint curves
  is determined by its image in the symmetric product.
* `HeegaardFloer.MaslovUnique.isCornerAngle_unique`: the corner angle at a point is unique.
* `HeegaardFloer.MaslovUnique.exp_sub_eq_of_isBoundaryAngle`: two boundary angles along an arc,
  for two trivialisations, differ by twice an argument of the quotient of the determinants.
* `HeegaardFloer.MaslovUnique.hasMaslovIndex_unique`: a disk in a symmetric product has at most
  one Maslov index; `hasMaslovIndex_unique_of_fibres` is the same for any quotient map onto a
  manifold whose fibres are orbits of permutations.
-/

noncomputable section

namespace HeegaardFloer

namespace MaslovUnique

open scoped Manifold ContDiff Topology Real
open Complex Metric ModelDisk PlaneModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-! ### Tuples and tangent vectors -/

omit [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] in
/-- A tuple of points on the curves of a family of pairwise disjoint curves is determined by
its image in the symmetric product. -/
theorem eq_of_forall_mem {q : (Fin d → S) → X}
    (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {c : Fin d → Set S} (hc : Pairwise (Function.onFun Disjoint c)) {p p' : Fin d → S}
    (hp : ∀ k, p k ∈ c k) (hp' : ∀ k, p' k ∈ c k) (h : q p = q p') : p' = p := by
  obtain ⟨σ, rfl⟩ := hq p p' h
  funext k
  have hk : σ k = k := by
    by_contra hne
    exact Set.disjoint_left.1 (hc hne) (hp (σ k)) (hp' k)
  simp [hk]

/-- A tangent vector of a subset is a tangent vector of every larger subset. -/
theorem isTangentVector_of_subset {A A' : Set S} (h : A ⊆ A') {p : S} {τ : ℂ}
    (hτ : IsTangentVector A p τ) : IsTangentVector A' p τ := by
  obtain ⟨γ, h0, hγ, hc, hd⟩ := hτ
  exact ⟨γ, h0, fun t => h (hγ t), hc, hd⟩

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The corner angle at a point of the two tori is unique, for curves of the first family that
are pairwise disjoint and have tangent lines, when the curves of the second family have tangent
lines as well and cross those of the first transversally. -/
theorem isCornerAngle_unique {q : (Fin d → S) → X}
    (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set S} (ha : Pairwise (Function.onFun Disjoint a))
    (hta : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (a k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htb : ∀ p τ τ', IsTangentVector (⋃ j, b j) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htr : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      τ' ≠ 0 → (τ' / τ).im ≠ 0)
    {x : X} {Θ Θ' : ℝ} (h : IsCornerAngle q a b x Θ) (h' : IsCornerAngle q a b x Θ') :
    Θ = Θ' := by
  obtain ⟨p, ta, tb, hp, hk, rfl⟩ := h
  obtain ⟨p', ta', tb', hp', hk', rfl⟩ := h'
  obtain rfl : p' = p :=
    eq_of_forall_mem hq ha (fun k => (hk k).1) (fun k => (hk' k).1) (hp.trans hp'.symm)
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, h1, h2, h3, h4⟩ := hk k
  obtain ⟨-, h1', h2', h3', h4'⟩ := hk' k
  obtain ⟨r, hr⟩ := hta k _ _ _ h1 h1' h2
  obtain ⟨s, hs⟩ := htb _ _ _ h3 h3' h4
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h2' (by rw [hr]; simp)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h4' (by rw [hs]; simp)
  rw [hr, hs, lineAngle_real_mul (htr k _ _ _ h1 h3 h2 h4) hr0 hs0]

/-! ### Determinants -/

/-- The determinant of the images of `d` vectors under a linear map of `ℂ^d` is the determinant
of the map times the determinant of the vectors. -/
theorem det_of_apply (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (V : Fin d → Fin d → ℂ) :
    (Matrix.of fun i k : Fin d => L (V k) i).det =
      L.det * (Matrix.of fun i k : Fin d => V k i).det := by
  have hM : (Matrix.of fun i k : Fin d => L (V k) i) =
      LinearMap.toMatrix' (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) * Matrix.of fun j k => V k j := by
    ext i k
    have h := congrFun (LinearMap.toMatrix'_mulVec (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (V k)) i
    rw [Matrix.of_apply, Matrix.mul_apply]
    exact h.symm
  rw [hM, Matrix.det_mul, LinearMap.det_toMatrix']

/-- A linear map of `ℂ^d` with a left inverse has a determinant other than zero. -/
theorem det_ne_zero_of_comp_eq_id {A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (h : B.comp A = ContinuousLinearMap.id ℂ (Fin d → ℂ)) : A.det ≠ 0 := by
  intro h0
  have h1 : (B.comp A).det = 1 := by
    rw [h]
    exact LinearMap.det_id
  have h2 : (B.comp A).det = B.det * A.det := LinearMap.det_comp _ _
  rw [h2, h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Along a disk, the determinant of a trivialisation has no zero. -/
theorem det_ne_zero {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h : IsTrivialization u Ψ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : (Ψ z).det ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := (h z hz).1
  exact det_ne_zero_of_comp_eq_id hΦ

/-- Along a disk in a manifold, the quotient of the determinants of two trivialisations is
continuous: in a chart both are continuous up to the same factor, the determinant of the
derivative of the inverse chart. -/
theorem continuousOn_det_div_det [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ Ψ' : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (h : IsTrivialization u Ψ) (h' : IsTrivialization u Ψ') :
    ContinuousOn (fun z => (Ψ' z).det / (Ψ z).det) (closedBall 0 1) := by
  intro z₀ hz₀
  -- the derivative of the inverse chart, as an endomorphism of `ℂ^d`
  set M : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun z =>
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
      (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z)) with hM
  have hA : ContinuousWithinAt (fun z => ((Ψ z).comp (M z)).det) (closedBall 0 1) z₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (h z₀ hz₀).2
  have hA' : ContinuousWithinAt (fun z => ((Ψ' z).comp (M z)).det) (closedBall 0 1) z₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (h' z₀ hz₀).2
  have hdet : ∀ (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (z : ℂ),
      (L.comp (M z)).det = L.det * (M z).det := fun L z => LinearMap.det_comp _ _
  -- at `z₀` the derivative of the inverse chart is invertible
  have hM0 : (M z₀).det ≠ 0 :=
    det_ne_zero_of_comp_eq_id
      ((mdifferentiable_chart (I := 𝓘(ℂ, Fin d → ℂ)) (diskExtension u z₀)).comp_symm_deriv
        ((chartAt (Fin d → ℂ) (diskExtension u z₀)).map_source (mem_chart_source _ _)))
  have hΨ0 : (Ψ z₀).det ≠ 0 := det_ne_zero h hz₀
  have hA0 : ((Ψ z₀).comp (M z₀)).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hΨ0 hM0
  have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, ((Ψ z).comp (M z)).det ≠ 0 := hA.eventually_ne hA0
  have hcont : ContinuousWithinAt
      (fun z => ((Ψ' z).comp (M z)).det / ((Ψ z).comp (M z)).det) (closedBall 0 1) z₀ :=
    hA'.div hA hA0
  refine hcont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with z hz
    rw [hdet] at hz
    have h1 : (M z).det ≠ 0 := right_ne_zero_of_mul hz
    rw [hdet, hdet, mul_div_mul_right _ _ h1]
  · rw [hdet, hdet, mul_div_mul_right _ _ hM0]

/-! ### Boundary angles -/

/-- Along a boundary arc of a disk, for pairwise disjoint curves that have tangent lines, two
boundary angles `ϑ` and `ϑ'`, for two trivialisations `Ψ` and `Ψ'` and any choices of the tuples
and of the tangent vectors, differ by twice an argument of the quotient of the determinants of
`Ψ'` and `Ψ`. -/
theorem exp_sub_eq_of_isBoundaryAngle {q : (Fin d → S) → X}
    (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {c : Fin d → Set S} (hc : Pairwise (Function.onFun Disjoint c))
    (htc : ∀ k p τ τ', IsTangentVector (c k) p τ → IsTangentVector (c k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ Ψ' : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ}
    {ϑ ϑ' : ℝ → ℝ} (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) (h' : IsBoundaryAngle q c u Ψ' t₀ t₁ ϑ')
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    Complex.exp ((ϑ' t - ϑ t : ℝ) * I) =
      ((Ψ' (Complex.exp (t * I))).det / (Ψ (Complex.exp (t * I))).det /
        ‖(Ψ' (Complex.exp (t * I))).det / (Ψ (Complex.exp (t * I))).det‖) ^ 2 := by
  obtain ⟨-, P, τ, D, hD⟩ := h
  obtain ⟨-, P', τ', D', hD'⟩ := h'
  obtain ⟨hP, hτ, hdet, hD0, hsq⟩ := hD t ht
  obtain ⟨hP', hτ', hdet', hD0', hsq'⟩ := hD' t ht
  -- the two tuples agree
  have hPP : P' t = P t :=
    eq_of_forall_mem hq hc (fun k => (hτ k).1) (fun k => (hτ' k).1) (hP.trans hP'.symm)
  -- the images of the tangent vectors under the derivative of the quotient map
  set V : Fin d → Fin d → ℂ := fun k =>
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P t)
      (Pi.single k (τ t k)) with hV
  set m : ℂ := (Matrix.of fun i k : Fin d => V k i).det with hm
  have hdetV : D t = (Ψ (Complex.exp (t * I))).det * m := by
    rw [hdet]
    exact det_of_apply _ V
  -- the tangent vectors of the first choice are not zero
  have hτ0 : ∀ k, τ t k ≠ 0 := by
    intro k h0
    apply hD0
    have hz : m = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero k fun i => ?_
      have hz : V k = 0 := by
        simp only [hV, h0, Pi.single_zero]
        exact map_zero _
      rw [Matrix.of_apply, hz]
      rfl
    rw [hdetV, hz, mul_zero]
  -- those of the second choice are real multiples of them
  have hr : ∀ k, ∃ r : ℝ, τ' t k = r * τ t k := fun k =>
    htc k (P t k) _ _ (hτ k).2 (by rw [← hPP]; exact (hτ' k).2) (hτ0 k)
  choose r hr using hr
  have hV' : ∀ k, (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P' t)
      (Pi.single k (τ' t k)) : Fin d → ℂ) = (r k : ℂ) • V k := by
    intro k
    rw [hPP, hr k, ← smul_eq_mul, Pi.single_smul]
    exact map_smul _ _ _
  have hdetV' : D' t = (Ψ' (Complex.exp (t * I))).det * ((∏ k, (r k : ℂ)) * m) := by
    rw [hdet', det_of_apply (Ψ' (Complex.exp (t * I))) fun k =>
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P' t)
        (Pi.single k (τ' t k)), hm, ← Matrix.det_mul_row]
    congr 2
    ext i k
    simp [hV' k]
  -- the algebra of the two squares
  set δ : ℂ := (Ψ (Complex.exp (t * I))).det with hδ
  set δ' : ℂ := (Ψ' (Complex.exp (t * I))).det with hδ'
  set ρ : ℝ := ∏ k, r k with hρ
  have hρc : (∏ k, (r k : ℂ)) = (ρ : ℂ) := by
    rw [hρ]
    push_cast
    rfl
  rw [hρc] at hdetV'
  have hδ0 : δ ≠ 0 := fun h0 => hD0 (by rw [hdetV, h0, zero_mul])
  have hm0 : m ≠ 0 := fun h0 => hD0 (by rw [hdetV, h0, mul_zero])
  have hδ0' : δ' ≠ 0 := fun h0 => hD0' (by rw [hdetV', h0, zero_mul])
  have hρ0 : ρ ≠ 0 := fun h0 => hD0' (by rw [hdetV', h0]; simp)
  have hnδ : (‖δ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hδ0
  have hnδ' : (‖δ'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hδ0'
  have hnm : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hm0
  have hρc0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0
  have e1 : Complex.exp (ϑ t * I) = (δ * m) ^ 2 / ((‖δ‖ : ℂ) * ‖m‖) ^ 2 := by
    rw [hdetV, norm_mul] at hsq
    rw [hsq]
    push_cast
    field_simp
  have e2 : Complex.exp (ϑ' t * I) = (δ' * (ρ * m)) ^ 2 / ((‖δ'‖ : ℂ) * (ρ * ‖m‖)) ^ 2 := by
    rw [hdetV', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hsq'
    rw [hsq']
    have habs : ((|ρ| : ℝ) : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    push_cast
    rw [mul_pow, mul_pow, habs]
    field_simp
  have e3 : ((ϑ' t - ϑ t : ℝ) : ℂ) * I = ϑ' t * I - ϑ t * I := by
    push_cast
    ring
  rw [e3, Complex.exp_sub, e1, e2, norm_div]
  push_cast
  field_simp

/-! ### The Maslov index -/

/-- For a quotient map whose fibres are orbits of permutations, onto a manifold, and two
families of curves, each of pairwise disjoint curves that have tangent lines, with the curves of
the one family crossing those of the other transversally, a disk has at most one Maslov
index. -/
theorem hasMaslovIndex_unique_of_fibres [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}
    (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set S} (ha : Pairwise (Function.onFun Disjoint a))
    (hb : Pairwise (Function.onFun Disjoint b))
    (hta : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (a k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htb : ∀ p τ τ', IsTangentVector (⋃ j, b j) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htr : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      τ' ≠ 0 → (τ' / τ).im ≠ 0)
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ μ' : ℤ}
    (h : HasMaslovIndex q a b x y u μ) (h' : HasMaslovIndex q a b x y u μ') : μ = μ' := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  obtain ⟨Ψ', ϑα', ϑβ', Θx', Θy', hΨ', hα', hβ', hx', hy', hμ'⟩ := h'
  have htb' : ∀ k p τ τ', IsTangentVector (b k) p τ → IsTangentVector (b k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ := fun k p τ τ' h1 h2 h0 =>
    htb p τ τ' (isTangentVector_of_subset (Set.subset_iUnion b k) h1)
      (isTangentVector_of_subset (Set.subset_iUnion b k) h2) h0
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq (continuousOn_det_div_det hΨ hΨ')
    (fun z hz => div_ne_zero (det_ne_zero hΨ' hz) (det_ne_zero hΨ hz)) 2
    (t₀ := -(π / 2)) (t₁ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ϑ₁ := fun t => ϑα' t - ϑα t) (ϑ₂ := fun t => ϑβ' t - ϑβ t) (hα'.1.sub hα.1)
    (by rw [e]; exact hβ'.1.sub hβ.1)
    (fun t ht => exp_sub_eq_of_isBoundaryAngle hq ha hta hα hα' ht)
    (fun t ht => exp_sub_eq_of_isBoundaryAngle hq hb htb' hβ hβ' (by rwa [e] at ht))
  rw [e] at key
  have hΘx : Θx = Θx' := isCornerAngle_unique hq ha hta htb htr hx hx'
  have hΘy : Θy = Θy' := isCornerAngle_unique hq ha hta htb htr hy hy'
  have h2 : (2 * π) * ((μ : ℝ) - μ') = 0 := by
    rw [hΘx, hΘy] at hμ
    linarith
  have h3 : (μ : ℝ) = μ' := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · linarith [Real.pi_pos]
    · linarith
  exact_mod_cast h3

/-- For a symmetric product and two families of curves, each of pairwise disjoint curves that
have tangent lines, with the curves of the one family crossing those of the other transversally,
a disk has at most one Maslov index: the index does not depend on the trivialisation of the
tangent bundle along the disk, on the tuples of points and the tangent vectors over its
boundary, on the continuous lifts of the angles, or on the tangent vectors at the corners. -/
theorem hasMaslovIndex_unique {q : (Fin d → S) → X} (hq : IsSymmetricProduct q)
    {a b : Fin d → Set S} (ha : Pairwise (Function.onFun Disjoint a))
    (hb : Pairwise (Function.onFun Disjoint b))
    (hta : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (a k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htb : ∀ p τ τ', IsTangentVector (⋃ j, b j) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htr : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      τ' ≠ 0 → (τ' / τ).im ≠ 0)
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ μ' : ℤ}
    (h : HasMaslovIndex q a b x y u μ) (h' : HasMaslovIndex q a b x y u μ') : μ = μ' := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) ω X := hq.2.1
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  exact hasMaslovIndex_unique_of_fibres (fun p p' hpp => (hq.2.2.2.2.2 p p').1 hpp) ha hb hta htb
    htr h h'

end MaslovUnique

end HeegaardFloer
