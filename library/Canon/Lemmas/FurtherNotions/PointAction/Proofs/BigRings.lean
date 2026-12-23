/-
Weighted rings that serve for all colours of a theory.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.RingSpan
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.Fusion
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface
import Canon.Lemmas.FurtherNotions.Proofs.MarkedPoints.Colours
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Weighted rings for all colours of a theory

Rings round the strands of two neighbouring banded points are weighted by a polynomial.  One
polynomial serves for all colours of the theory, and it does not vanish at the value of a trivial
loop.  The rings stand over circles of a closed surface with finitely many marked points.  With
these weights they do not lie in the radical.

## Main results

* `FurtherNotions.PointAction.exists_ringWeights`: the polynomial and the heights of the rings.
* `FurtherNotions.PointAction.exists_shadow_eq_rings`: rings over circles are framed links.
* `FurtherNotions.PointAction.exists_bigRings`: the weighted rings do not lie in the radical.
-/

open Function Metric Set
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open FurtherNotions.MarkedPoints (theoryColours)
open QuantumRep (punctured shadow)
open Skein (FramedLink SkeinModule)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

/-! ### The polynomial and the heights -/

/-- The polynomial of a row of strands does not vanish at the value of a trivial loop, unless a
small power of the parameter is one. -/
theorem eval_rootPoly_ne_zero {K : Type*} [Field K] {A : Kˣ} {N : ℕ}
    (h : ∀ k, 0 < k → k ≤ N → (Even k ↔ Even N) → A ^ (2 * k) ≠ 1 ∧ A ^ (2 * k + 4) ≠ 1) :
    (rootPoly A N).eval (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) ≠ 0 := by
  induction N using Nat.twoStepInduction with
  | zero => simp [rootPoly]
  | one =>
    obtain ⟨h1, h2⟩ := h 1 one_pos le_rfl Iff.rfl
    simpa [rootPoly, sub_eq_zero] using (loopEigen_ne (K := K) h1 h2).symm
  | more N ih _ =>
    obtain ⟨h1, h2⟩ := h (N + 2) (by omega) le_rfl Iff.rfl
    rw [rootPoly, Polynomial.eval_mul]
    refine mul_ne_zero ?_ (ih fun k hk hkN he => h k hk (by omega) (he.trans ?_))
    · simpa [sub_eq_zero] using (loopEigen_ne (K := K) h1 h2).symm
    · simp [Nat.even_add]

/-- The polynomial of the strands of two colours does not vanish at the value of a trivial loop, and
the matrix of their closed matchings is invertible. -/
theorem theoryColours_spec {p c c' : ℕ} (hp : 3 ≤ p) (hc : c ∈ theoryColours p)
    (hc' : c' ∈ theoryColours p) {A : ℂˣ} (hA : orderOf A = 2 * p) :
    (rootPoly A (c + c')).eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0 ∧
      IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (c + c')).det := by
  have hle : c + c' + 6 ≤ 2 * p ∧ ∀ k ≤ c + c', (Even k ↔ Even (c + c')) → k ≠ p ∧ k + 2 ≠ p := by
    rw [theoryColours] at hc hc'
    split_ifs at hc hc' with h
    · rw [QuantumRep.mem_colours] at hc hc'
      exact ⟨by omega, fun k hk _ => by omega⟩
    · rw [QuantumRep.mem_evenColours] at hc hc'
      rw [Nat.even_iff] at h hc hc'
      exact ⟨by omega, fun k hk he => by rw [Nat.even_iff, Nat.even_iff] at he; omega⟩
  refine ⟨eval_rootPoly_ne_zero fun k hk hkN he => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hle.2 k hkN he
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, Ne, ← orderOf_dvd_iff_pow_eq_one, hA]
    exact ⟨fun h => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega); omega,
      fun h => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega); omega⟩
  · have h4 : orderOf (A ^ 4) = if Even p then p / 2 else p := by
      rw [orderOf_pow' A four_ne_zero, hA]
      split_ifs with h
      · obtain ⟨m, rfl⟩ := h
        rw [show 2 * (m + m) = m * 4 by ring, Nat.gcd_mul_left_left]
        omega
      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h
        rw [show 2 * (2 * m + 1) = 2 + m * 4 by ring, Nat.gcd_add_mul_right_left]
        norm_num
        omega
    rw [theoryColours] at hc hc'
    split_ifs at hc hc' h4 with h
    · rw [QuantumRep.mem_colours] at hc hc'
      exact isUnit_det_gramMatrix h4 (by omega) (by omega)
    · exact isUnit_det_gramMatrix h4 (by omega) (by omega)

/-- There are disjoint intervals of one length between `-1` and `1`, of any number up to `d`. -/
theorem exists_levels (d : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ T : ℕ → Finset ℝ, ∀ j ≤ d, (T j).card = j ∧
    ((T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) ∧ ∀ t ∈ T j, |t| + r ≤ 1 := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  refine ⟨1 / (4 * (d + 1)), by positivity, fun j => (Finset.range j).image fun i : ℕ =>
    (i : ℝ) / (d + 1), fun j hj => ⟨?_, ?_, ?_⟩⟩
  · refine (Finset.card_image_of_injective _ fun i k h => ?_).trans (Finset.card_range j)
    exact Nat.cast_injective ((div_left_inj' hd.ne').1 h)
  · rw [Finset.coe_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨k, -, rfl⟩ h
    have h0 : (1 : ℤ) ≤ |(i : ℤ) - k| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => h (by rw [Int.ofNat_inj.1 e]))
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - k| := by exact_mod_cast h0
    rw [← sub_div, abs_div, abs_of_pos hd, lt_div_iff₀ hd]
    refine lt_of_lt_of_le ?_ h1
    field_simp
    norm_num
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have h1 : (i : ℝ) + 1 ≤ d := by exact_mod_cast (Finset.mem_range.1 hi).trans_le hj
    rw [abs_of_nonneg (by positivity), ← div_div, ← add_div, div_le_one hd]
    linarith

/-- **The weights of the rings.**  One polynomial serves for the strands of any two colours of the
theory, and for its coefficients there are disjoint intervals of heights between `-1` and `1`. -/
theorem exists_ringWeights {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) :
    ∃ (q : Polynomial ℂ) (r : ℝ) (T : ℕ → Finset ℝ),
      q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0 ∧
      (∀ c ∈ theoryColours p, ∀ c' ∈ theoryColours p, rootPoly A (c + c') ∣ q ∧
        IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (c + c')).det) ∧
      0 < r ∧ ∀ j ≤ q.natDegree, (T j).card = j ∧
        ((T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) ∧ ∀ t ∈ T j, |t| + r ≤ 1 := by
  obtain ⟨q, hq, hqd⟩ : ∃ q : Polynomial ℂ, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0 ∧
      ∀ c ∈ theoryColours p, ∀ c' ∈ theoryColours p, rootPoly A (c + c') ∣ q := by
    refine ⟨∏ c ∈ theoryColours p, ∏ c' ∈ theoryColours p, rootPoly A (c + c'), ?_,
      fun c hc c' hc' => (Finset.dvd_prod_of_mem (fun c' => rootPoly A (c + c')) hc').trans
        (Finset.dvd_prod_of_mem (fun c => ∏ c' ∈ theoryColours p, rootPoly A (c + c')) hc)⟩
    simp only [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun c hc => Finset.prod_ne_zero_iff.2 fun c' hc' =>
      (theoryColours_spec hp hc hc' hA).1
  obtain ⟨r, hr, T, hT⟩ := exists_levels q.natDegree
  exact ⟨q, r, T, hq, fun c hc c' hc' =>
    ⟨hqd c hc c' hc', (theoryColours_spec hp hc hc' hA).2⟩, hr, hT⟩

/-! ### The framed links -/

/-- **Rings over disjoint circles** of a surface, off a set of points, form a framed link. -/
theorem exists_shadow_eq_rings {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {ι : Type*} [Finite ι]
    {E : ι → ℂ → S} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i)) (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    {M : Set S} (hM : ∀ i, Disjoint (E i '' sphere 0 1) (closure M)) {r : ℝ} (hr : 0 < r)
    {T : ι → Finset ℝ} (hT : ∀ i, (T i : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ),
      shadow L = ⋃ i, (E i '' sphere 0 1) ×ˢ ⋃ t ∈ T i, Icc (t - r) (t + r) := by
  obtain ⟨n, ⟨s⟩⟩ := Finite.exists_equiv_fin (Σ i, T i)
  have hcurve : range Skein.CircleBand.curve = sphere 0 1 := by
    rw [Skein.CircleBand.range_curve]
    ext z
    exact mem_sphere_zero_iff_norm.symm
  have himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (E i ∘ Skein.CircleBand.curve) t ≠ 0 := by
    intro i t h
    rw [mfderiv_comp t ((hE i).mdifferentiable (by simp) _)
      (Skein.CircleBand.contDiff_curve.contMDiff.mdifferentiable (by simp) t)] at h
    refine Skein.CircleBand.mfderiv_curve_ne_zero t (ContinuousLinearMap.ext fun v => ?_)
    exact ((hE i (Skein.CircleBand.curve t)).mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h v).trans (map_zero _).symm)
  have hsep : ∀ k l, k ≠ l → (∃ t t', E (s.symm k).1 (Skein.CircleBand.curve t) =
      E (s.symm l).1 (Skein.CircleBand.curve t')) →
        ((s.symm k).2 : ℝ) + r < (s.symm l).2 - r ∨ ((s.symm l).2 : ℝ) + r < (s.symm k).2 - r := by
    rintro k l hkl ⟨t, t', h⟩
    have h1 : (s.symm k).1 = (s.symm l).1 := by_contra fun h1 =>
      disjoint_left.1 (hEd h1) ⟨_, rfl⟩ ⟨_, h.symm⟩
    have h2 : ((s.symm k).2 : ℝ) ≠ (s.symm l).2 := fun h2 => hkl (s.symm.injective
      (Sigma.subtype_ext h1 h2))
    have h3 := hT _ (s.symm k).2.2 (by rw [h1]; exact (s.symm l).2.2) h2
    rcases lt_abs.1 h3 with h3 | h3
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  obtain ⟨k, β, hβ, hset⟩ := Skein.exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2)
    (γ := fun k => E (s.symm k).1 ∘ Skein.CircleBand.curve)
    (a := fun k => ((s.symm k).2 : ℝ) - r) (b := fun k => ((s.symm k).2 : ℝ) + r)
    (fun k => by show _ - r < _ + r; linarith)
    (fun k => (hE _).contMDiff.comp Skein.CircleBand.contDiff_curve.contMDiff)
    (fun k t => congrArg (E _) (Skein.CircleBand.periodic_curve t)) (fun k => himm _)
    (fun k t t' h => Skein.CircleBand.curve_eq_imp (hEi _ h)) hsep
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have hset' : Skein.bandSet β = ⋃ i, (E i '' sphere 0 1) ×ˢ ⋃ t ∈ T i, Icc (t - r) (t + r) := by
    rw [← hset]
    simp only [range_comp, hcurve]
    ext y
    simp only [mem_iUnion, mem_prod]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨_, h1, _, (s.symm k).2.2, h2⟩
    · rintro ⟨i, h1, t, ht, h2⟩
      exact ⟨s ⟨i, t, ht⟩, by rw [Equiv.symm_apply_apply]; exact ⟨h1, h2⟩⟩
  obtain ⟨L, -, hL⟩ := ColouredCylinder.exists_image_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
    (f := Prod.map (Subtype.val : punctured M → S) (id : ℝ → ℝ)) isOpen_univ
    (fun x _ => (Manifold.isLocalDiffeomorph_subtype_val _).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x)
    (Subtype.val_injective.prodMap injective_id).injOn ⟨Skein.bandSet β, k, β, hβ, rfl⟩ (by
      rintro y hy
      obtain ⟨i, h, -⟩ := mem_iUnion.1 (hset'.le hy)
      exact ⟨(⟨y.1, disjoint_left.1 (hM i) h⟩, y.2), trivial, rfl⟩)
  exact ⟨L, hL.trans hset'⟩

/-- **Big rings.**  Over the circles of radius `ρ` of disjoint planes of a connected closed surface
stand framed links of rings, also off a set of points.  When their numbers are weighted by a
polynomial which does not vanish at the value of a trivial loop, they do not lie in the radical. -/
theorem exists_bigRings {S : BordismB.ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {E : κ → ℂ → S.carrier}
    (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) {ρ : ℝ} (hρ : 0 < ρ)
    {M : Set S.carrier} (hM : ∀ i, Disjoint (E i '' sphere 0 ρ) (closure M)) {A : ℂˣ}
    {q : Polynomial ℂ} (hq : q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0) {r : ℝ}
    (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
    (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) :
    ∃ L : (κ → ℕ) → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ),
      (∀ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1),
        shadow (L k) = ⋃ i, (E i '' sphere 0 ρ) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∧
      ∑ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1), (∏ i, q.coeff (k i)) •
          SkeinModule.mk (ColouredCylinder.puncturedOrientation S M) ℂ A (L k) ∉
        QuantumRep.radical (ColouredCylinder.puncturedOrientation S M) A := by
  obtain ⟨g, hS⟩ := exists_isOfType S
  let c : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ.ne')
  have hc : ∀ i, (E i ∘ c) '' sphere 0 1 = E i '' sphere 0 ρ := fun i => by
    rw [image_comp]
    refine congrArg _ ((smul_sphere ρ (0 : ℂ) zero_le_one).trans ?_)
    rw [smul_zero, mul_one, Real.norm_of_nonneg hρ.le]
  have hcE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i ∘ c) := fun i z =>
    (c.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hE i _)
  have hcd : Pairwise fun i j => Disjoint (range (E i ∘ c)) (range (E j ∘ c)) := fun i j hij =>
    (hEd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have hk : ∀ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1), ∀ i,
      k i ≤ q.natDegree := fun k hk i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i))
  have : Nonempty (FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)) := ⟨∅⟩
  choose! L hL using fun k h => exists_shadow_eq_rings hcE (fun i => (hEi i).comp c.injective) hcd
    (fun i => (hc i).symm ▸ hM i) hr (T := fun i => T (k i)) fun i => hT _ (hk k h i)
  exact ⟨L, fun k h => (hL k h).trans (by simp only [hc]),
    ColouredCylinder.sum_rings_notMem_radical hS
      (fun i => (hcE i).contMDiff.continuous.continuousOn)
      (fun i => ((hEi i).comp c.injective).injOn)
      (fun i j hij => (hcd hij).mono (image_subset_range _ _) (image_subset_range _ _)) hr hq hTc hT
      hL⟩

end FurtherNotions.PointAction
