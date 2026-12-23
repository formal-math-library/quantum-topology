/-
Moments of labels of flat bundles: their defect on two manifolds with the same boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Chain
import Canon.Lemmas.FurtherProofs.UniversalPairing.MomentAlgebra
import Canon.Lemmas.FurtherProofs.UniversalPairing.UnionIntegral

/-!
# Moments of labels

Let `G` be a finite group, and let every flat `G`-bundle on a closed manifold have a label, a real
number.  The integral of the even power `2d` of the label is a function of closed manifolds.  On a
union of two manifolds with boundary `S` let the label be the sum of a label of each of the two
restrictions and of a third number which depends on the marks of the restrictions alone, for
instance on the restrictions to some common part of the two manifolds.  If the moments of order less
than `d` of the two labels agree over all marks, then the defect of the function is negative or
zero, and it is zero exactly when the moments of order `d` over the bundles on `S` agree.

More generally every bundle has a finite set of points with labels, such as the maps of some set to
a finite one over the holonomy of the bundle.  The points of a bundle on a union are then the pairs
of points of the two restrictions which have the same state on `S`.

## Main definitions

* `UniversalPairing.boundaryMean A τ F`: the integral of `F` over the bundles on `A` with
  restriction `τ` to the boundary.
* `UniversalPairing.Labelling G M T A`: points of the bundles on `A`, with states, labels and marks.
* `UniversalPairing.markMoment`, `UniversalPairing.labelMoment`: the moments of the labels.
* `UniversalPairing.IsEvenMoment α κ d c`: the function `c` is the even moment of order `2d`.

## Main results

* `UniversalPairing.exists_pairMean_defect`: the defect over one bundle on `S`.
* `UniversalPairing.IsEvenMoment.defect_nonpos_and`: the sign of the defect, and what follows when
  it is zero.
-/

open scoped Manifold
open Function Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {G : Type} [Group G]

/-- The integral of a real function over the flat bundles on `A` with restriction `τ` to `S`. -/
def boundaryMean (A : SigmaManifold S) (τ : PathTransport S.carrier G)
    (F : PathTransport A.carrier G → ℝ) : ℝ :=
  (bundleIntegral (range (boundaryInclusion A)) {ρ | ρ.comap (boundaryInclusion A) = τ}
    fun ρ => (F ρ : ℂ)).re

/-- A labelling of the flat `G`-bundles on `A`: every bundle has finitely many points, and every
point has a state in `M`, a label, which is a real number, and a mark in `T`. -/
structure Labelling (G : Type) [Group G] (M T : Type*) (A : SigmaManifold S) where
  /-- The points of a bundle. -/
  Point : PathTransport A.carrier G → Type
  finite : ∀ ρ, Finite (Point ρ)
  /-- The state of a point on the boundary. -/
  state {ρ : PathTransport A.carrier G} : Point ρ → M
  /-- The label of a point. -/
  label {ρ : PathTransport A.carrier G} : Point ρ → ℝ
  /-- The mark of a point. -/
  mark {ρ : PathTransport A.carrier G} : Point ρ → T

variable {M T : Type*}

namespace Labelling

instance {A : SigmaManifold S} (α : Labelling G M T A) (ρ : PathTransport A.carrier G) :
    Finite (α.Point ρ) :=
  α.finite ρ

variable {A B : SigmaManifold S} (α : Labelling G M T A) (β : Labelling G M T B) (κ : T → T → ℝ)
  (d : ℕ) (ρ : PathTransport A.carrier G) (σ : PathTransport B.carrier G)

/-- The sum of the even powers of the labels of a union over the pairs of points with the same
state, as a function of the two restrictions. -/
def power : ℝ :=
  ∑ᶠ p : {p : α.Point ρ × β.Point σ // α.state p.1 = β.state p.2},
    (α.label p.1.1 + β.label p.1.2 + κ (α.mark p.1.1) (β.mark p.1.2)) ^ (2 * d)

open Classical in
theorem power_eq_sum [Fintype (α.Point ρ)] [Fintype (β.Point σ)] :
    α.power β κ d ρ σ = ∑ f : α.Point ρ, ∑ g : β.Point σ, if α.state f = β.state g then
      (α.label f + β.label g + κ (α.mark f) (β.mark g)) ^ (2 * d) else 0 := by
  rw [power, finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun p => by simp) fun p : α.Point ρ × β.Point σ =>
    (α.label p.1 + β.label p.2 + κ (α.mark p.1) (β.mark p.2)) ^ (2 * d)).symm

end Labelling

section Sums

/-- The integral over bundles with given boundary restriction, as a finite sum over gauge
classes. -/
theorem boundaryMean_eq_sum (A : SigmaManifold S) (τ : PathTransport S.carrier G)
    [Fintype (Quotient (gaugeSetoid (range (boundaryInclusion A))
      {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ}))]
    (F : PathTransport A.carrier G → ℝ) :
    boundaryMean A τ F = ∑ c : Quotient (gaugeSetoid (range (boundaryInclusion A))
      {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ}),
      F c.out.1 / Nat.card {k : A.carrier → G //
        (∀ x ∈ range (boundaryInclusion A), k x = 1) ∧ c.out.1.gauge k = c.out.1} := by
  rw [boundaryMean, bundleIntegral, finsum_eq_sum_of_fintype, Complex.re_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [Complex.div_natCast_re, Complex.ofReal_re]

/-- The integral depends on the values on the bundles with the given restriction alone. -/
theorem boundaryMean_congr (A : SigmaManifold S) (τ : PathTransport S.carrier G)
    {F F' : PathTransport A.carrier G → ℝ}
    (h : ∀ ρ : PathTransport A.carrier G, ρ.comap (boundaryInclusion A) = τ → F ρ = F' ρ) :
    boundaryMean A τ F = boundaryMean A τ F' :=
  congrArg Complex.re (bundleIntegral_congr_of_mem _ _ fun ρ hρ => by rw [h ρ hρ])

/-- The integral over the bundles whose restriction is a gauge transform. -/
theorem boundaryMean_gauge (A : SigmaManifold S) (τ : PathTransport S.carrier G)
    {k : S.carrier → G} {K : A.carrier → G} (hK : ∀ p, K (A.boundaryMap p) = k p)
    {F : PathTransport A.carrier G → ℝ}
    (hF : ∀ (ρ : PathTransport A.carrier G) (n : A.carrier → G),
      ρ.comap (boundaryInclusion A) = τ.gauge k → (∀ p, n (A.boundaryMap p) = 1) →
        F (ρ.gauge n) = F ρ) :
    boundaryMean A (τ.gauge k) F = boundaryMean A τ fun ρ => F (ρ.gauge K) :=
  congrArg Complex.re (bundleIntegral_comap_eq_gauge (boundaryInclusion A) τ k K hK _
    fun ρ n hρ hn => by rw [hF ρ n hρ fun p => hn _ ⟨p, rfl⟩])

/-- The integral over flat bundles of a real function is a real number. -/
theorem ofReal_re_bundleIntegral {X : Type} [TopologicalSpace X] (B : Set X)
    (C : Set (PathTransport X G)) (F : PathTransport X G → ℝ) :
    ((bundleIntegral B C fun ρ => (F ρ : ℂ)).re : ℂ) = bundleIntegral B C fun ρ => (F ρ : ℂ) := by
  refine Complex.conj_eq_iff_re.1 ((conj_bundleIntegral B C _).trans ?_)
  simp only [Complex.conj_ofReal]

end Sums

section Defect

variable [Finite G] {A : Bool → SigmaManifold S} {α : ∀ x, Labelling G M T (A x)} {κ : T → T → ℝ}
  {d : ℕ} {τ : PathTransport S.carrier G}

/-- The double integral of the even powers of the labels, over bundles with restriction `τ`. -/
def pairMean (α : ∀ x, Labelling G M T (A x)) (κ : T → T → ℝ) (d : ℕ)
    (τ : PathTransport S.carrier G) (x y : Bool) : ℝ :=
  boundaryMean (A y) τ fun σ => boundaryMean (A x) τ fun ρ => (α x).power (α y) κ d ρ σ

open Classical in
/-- The integral over the bundles with restriction `τ` of the sum of the `i`-th powers of the labels
of the points with state `μ` and mark `t`. -/
def markMoment (α : ∀ x, Labelling G M T (A x)) (x : Bool) (τ : PathTransport S.carrier G) (μ : M)
    (t : T) (i : ℕ) : ℝ :=
  boundaryMean (A x) τ fun ρ =>
    ∑ᶠ f : (α x).Point ρ, if (α x).state f = μ ∧ (α x).mark f = t then (α x).label f ^ i else 0

open Classical in
/-- The integral over the bundles with restriction `τ` of the sum of the `i`-th powers of the labels
of the points with state `μ`. -/
def labelMoment (α : ∀ x, Labelling G M T (A x)) (x : Bool) (τ : PathTransport S.carrier G) (μ : M)
    (i : ℕ) : ℝ :=
  boundaryMean (A x) τ fun ρ =>
    ∑ᶠ f : (α x).Point ρ, if (α x).state f = μ then (α x).label f ^ i else 0

/-- If the moments of order less than `d` agree over all marks, then the defect of the double
integrals is a negative multiple of the sum of the squares of the differences of the moments of
order `d` over a finite set of states, outside of which these differences are zero. -/
theorem exists_pairMean_defect (hκ : ∀ t t', κ t t' = κ t' t)
    (h : ∀ μ t, ∀ i < d, markMoment α false τ μ t i = markMoment α true τ μ t i) :
    ∃ F : Finset M, (∀ μ ∉ F, labelMoment α false τ μ d = labelMoment α true τ μ d) ∧
      2 * pairMean α κ d τ false true - pairMean α κ d τ false false - pairMean α κ d τ true true =
        -((2 * d).choose d *
          ∑ μ ∈ F, (labelMoment α false τ μ d - labelMoment α true τ μ d) ^ 2) := by
  classical
  let Q : Bool → Type := fun x => Quotient (gaugeSetoid (range (boundaryInclusion (A x)))
    {ρ : PathTransport (A x).carrier G | ρ.comap (boundaryInclusion (A x)) = τ})
  have hfin : ∀ x, Finite (Q x) := fun x => finite_quotient_restriction (A x) τ
  let _ : ∀ x, Fintype (Q x) := fun x => Fintype.ofFinite (Q x)
  let _ : ∀ x ρ, Fintype ((α x).Point ρ) := fun x ρ => Fintype.ofFinite _
  let n : ∀ x, Q x → ℝ := fun x c => Nat.card {k : (A x).carrier → G //
    (∀ p ∈ range (boundaryInclusion (A x)), k p = 1) ∧ c.out.1.gauge k = c.out.1}
  have hmean : ∀ x F, boundaryMean (A x) τ F = ∑ c : Q x, F c.out.1 / n x c :=
    fun x F => boundaryMean_eq_sum (A x) τ F
  let P : Bool → Type := fun x => Σ c : Q x, (α x).Point c.out.1
  let I : Type := Σ x, P x
  let ε : Bool → ℝ := fun x => bif x then -1 else 1
  let s : I → M := fun z => (α z.1).state z.2.2
  let a : I → ℝ := fun z => (α z.1).label z.2.2
  let r : I → T := fun z => (α z.1).mark z.2.2
  let w : M → I → ℝ := fun μ z => if s z = μ then ε z.1 / n z.1 z.2.1 else 0
  let F : Finset M := Finset.univ.image s
  have hsum : ∀ f : I → ℝ, ∑ z, f z = ∑ c, f ⟨true, c⟩ + ∑ c, f ⟨false, c⟩ := fun f => by
    rw [Fintype.sum_sigma, Fintype.sum_bool]
  have key : ∀ μ, ∑ z, ∑ z', w μ z * w μ z' * (a z + a z' + κ (r z) (r z')) ^ (2 * d) =
      (2 * d).choose d * (∑ z, w μ z * a z ^ d) ^ 2 := fun μ => by
    refine sum_sum_mul_pow_eq r κ fun t i hi => ?_
    have h' := h μ t i hi
    rw [markMoment, markMoment, hmean, hmean] at h'
    simp only [finsum_eq_sum_of_fintype] at h'
    have hpart : ∀ x, ∑ c : P x, (if r ⟨x, c⟩ = t then w μ ⟨x, c⟩ * a ⟨x, c⟩ ^ i else 0) =
        ε x * ∑ c : Q x, (∑ f : (α x).Point c.out.1,
          if (α x).state f = μ ∧ (α x).mark f = t then (α x).label f ^ i else 0) / n x c :=
      fun x => by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        change (if (α x).mark f = t then
          (if (α x).state f = μ then ε x / n x c else 0) * (α x).label f ^ i else 0) = _
        by_cases h₁ : (α x).state f = μ <;> by_cases h₂ : (α x).mark f = t <;>
          simp only [h₁, h₂, if_true, if_false, and_self, and_true, and_false, zero_mul, zero_div,
            mul_zero]
        ring
    rw [Finset.sum_filter, hsum, hpart, hpart, h']
    simp only [ε, cond_true, cond_false]
    ring
  have hpair : ∀ x y, pairMean α κ d τ x y = ∑ c : P x, ∑ c' : P y,
      (if s ⟨x, c⟩ = s ⟨y, c'⟩ then
        (a ⟨x, c⟩ + a ⟨y, c'⟩ + κ (r ⟨x, c⟩) (r ⟨y, c'⟩)) ^ (2 * d) else 0) / n x c.1 / n y c'.1 :=
    fun x y => by
      rw [pairMean, hmean]
      simp only [hmean, Labelling.power_eq_sum, Finset.sum_div, P, Fintype.sum_sigma]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have hsymm : pairMean α κ d τ true false = pairMean α κ d τ false true := by
    rw [hpair, hpair]
    refine Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [div_right_comm, hκ, add_comm (a ⟨true, c'⟩)]
    exact congrArg (fun v : ℝ => v / n false c.1 / n true c'.1) (if_congr eq_comm rfl rfl)
  have hD : ∀ x y, ∑ μ ∈ F, ∑ c : P x, ∑ c' : P y, w μ ⟨x, c⟩ * w μ ⟨y, c'⟩ *
      (a ⟨x, c⟩ + a ⟨y, c'⟩ + κ (r ⟨x, c⟩) (r ⟨y, c'⟩)) ^ (2 * d) =
        ε x * ε y * pairMean α κ d τ x y := fun x y => by
    rw [hpair, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single (s ⟨x, c⟩) (fun μ _ hμ => by
      simp only [w, if_neg hμ.symm, zero_mul]) fun hF => (hF (Finset.mem_image_of_mem s
        (Finset.mem_univ _))).elim]
    by_cases hs : s ⟨x, c⟩ = s ⟨y, c'⟩
    · simp only [w, hs, if_true]
      ring
    · simp only [w, if_neg hs, if_neg (Ne.symm hs), mul_zero, zero_mul, zero_div]
  have htot : ∑ μ ∈ F, ∑ z, ∑ z', w μ z * w μ z' * (a z + a z' + κ (r z) (r z')) ^ (2 * d) =
      pairMean α κ d τ false false + pairMean α κ d τ true true -
        2 * pairMean α κ d τ false true := by
    simp only [hsum, Finset.sum_add_distrib, hD]
    rw [hsymm]
    simp only [ε, cond_true, cond_false]
    ring
  have hmom : ∀ μ, ∑ z, w μ z * a z ^ d =
      labelMoment α false τ μ d - labelMoment α true τ μ d := fun μ => by
    have hpart : ∀ x, ∑ c : P x, w μ ⟨x, c⟩ * a ⟨x, c⟩ ^ d =
        ε x * labelMoment α x τ μ d := fun x => by
      rw [labelMoment, hmean, Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [finsum_eq_sum_of_fintype, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      change (if (α x).state f = μ then ε x / n x c else 0) * (α x).label f ^ d = _
      by_cases h₁ : (α x).state f = μ
      · rw [if_pos h₁, if_pos h₁]
        ring
      · rw [if_neg h₁, if_neg h₁, zero_mul, zero_div, mul_zero]
    rw [hsum, hpart, hpart]
    simp only [ε, cond_true, cond_false]
    ring
  refine ⟨F, fun μ hμ => ?_, ?_⟩
  · rw [← sub_eq_zero, ← hmom]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [show w μ z = 0 from if_neg fun e : s z = μ =>
      hμ (e ▸ Finset.mem_image_of_mem s (Finset.mem_univ z)), zero_mul]
  · simp only [key, hmom] at htot
    rw [Finset.mul_sum, htot]
    ring

omit [Finite G] in
/-- The double integral depends on the gauge class of the bundle on `S` alone. -/
theorem pairMean_gauge {x y : Bool}
    (hinv : ∀ ρ σ (k : (A x).carrier → G) (l : (A y).carrier → G),
      ρ.comap (boundaryInclusion (A x)) = σ.comap (boundaryInclusion (A y)) →
      (∀ p, k ((A x).boundaryMap p) = l ((A y).boundaryMap p)) →
        (α x).power (α y) κ d (ρ.gauge k) (σ.gauge l) = (α x).power (α y) κ d ρ σ)
    (k : S.carrier → G) : pairMean α κ d (τ.gauge k) x y = pairMean α κ d τ x y := by
  have hx : Injective (A x).boundaryMap := (A x).isBoundary_boundaryMap.2.1.injective
  have hy : Injective (A y).boundaryMap := (A y).isBoundary_boundaryMap.2.1.injective
  have hK : ∀ p, Function.extend (A x).boundaryMap k 1 ((A x).boundaryMap p) = k p :=
    fun p => hx.extend_apply _ _ p
  have hL : ∀ p, Function.extend (A y).boundaryMap k 1 ((A y).boundaryMap p) = k p :=
    fun p => hy.extend_apply _ _ p
  have hone : ∀ ρ σ (n : (A x).carrier → G), ρ.comap (boundaryInclusion (A x)) = τ.gauge k →
      σ.comap (boundaryInclusion (A y)) = τ.gauge k → (∀ p, n ((A x).boundaryMap p) = 1) →
        (α x).power (α y) κ d (ρ.gauge n) σ = (α x).power (α y) κ d ρ σ := fun ρ σ n hρ hσ hn => by
    have h := hinv ρ σ n (fun _ => 1) (hρ.trans hσ.symm) hn
    rwa [PathTransport.gauge_one] at h
  rw [pairMean, boundaryMean_gauge (A y) τ hL fun σ n hσ hn => ?_]
  · refine boundaryMean_congr _ _ fun σ hσ => ?_
    have hσ' : (σ.gauge (Function.extend (A y).boundaryMap k 1)).comap (boundaryInclusion (A y)) =
        τ.gauge k := by
      rw [PathTransport.comap_gauge, hσ]
      exact congrArg _ (funext hL)
    rw [boundaryMean_gauge (A x) τ hK fun ρ n hρ hn => hone ρ _ n hρ hσ' hn]
    exact boundaryMean_congr _ _ fun ρ hρ =>
      hinv ρ σ _ _ (hρ.trans hσ.symm) fun p => (hK p).trans (hL p).symm
  · refine boundaryMean_congr _ _ fun ρ hρ => ?_
    have h := hinv ρ σ (fun _ => 1) n (hρ.trans hσ.symm) fun p => (hn p).symm
    rwa [PathTransport.gauge_one] at h

/-- The function `c` of closed manifolds is the integral of the even powers of the labels, on the
four unions of the two manifolds, and the sum of these powers is gauge invariant. -/
structure IsEvenMoment (α : ∀ x, Labelling G M T (A x)) (κ : T → T → ℝ) (d : ℕ)
    (c : DiffeoClass (m + 1) → ℝ) : Prop where
  /-- The sum of the powers is gauge invariant. -/
  gauge : ∀ x y ρ σ (k : (A x).carrier → G) (l : (A y).carrier → G),
    ρ.comap (boundaryInclusion (A x)) = σ.comap (boundaryInclusion (A y)) →
    (∀ p, k ((A x).boundaryMap p) = l ((A y).boundaryMap p)) →
      (α x).power (α y) κ d (ρ.gauge k) (σ.gauge l) = (α x).power (α y) κ d ρ σ
  /-- The function is the integral of the sum of the powers. -/
  eq_integral : ∀ x y a b X i j (h : (A x).IsUnionAlong (A y) a b X i j),
    c (DiffeoClass.mk X) = (bundleIntegral ∅ univ fun ρ : PathTransport X.carrier G =>
      ((α x).power (α y) κ d (ρ.comap (unionLeft h)) (ρ.comap (unionRight h)) : ℂ)).re

namespace IsEvenMoment

variable {c : DiffeoClass (m + 1) → ℝ}

/-- The value on a union is the integral over the bundles on `S` of the double integral. -/
theorem apply_unionClass (h : IsEvenMoment α κ d c) (x y : Bool) :
    c (unionClass (SigmaManifold.Class.mk (A x)) (SigmaManifold.Class.mk (A y))) =
      (bundleIntegral ∅ univ fun τ : PathTransport S.carrier G =>
        (pairMean α κ d τ x y : ℂ)).re := by
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion (A x) (A y)
  rw [unionClass_mk hX]
  obtain ⟨a, b, i, j, hX⟩ := hX
  rw [h.eq_integral x y a b X i j hX, bundleIntegral_union hX
    (fun ρ σ => ((α x).power (α y) κ d ρ σ : ℂ)) fun ρ σ k l h₁ h₂ => by
      rw [h.gauge x y ρ σ k l h₁ h₂]]
  refine congrArg Complex.re (bundleIntegral_congr_of_mem _ _ fun τ _ => ?_)
  rw [pairMean, boundaryMean, ofReal_re_bundleIntegral]
  exact bundleIntegral_congr_of_mem _ _ fun σ _ => by rw [boundaryMean, ofReal_re_bundleIntegral]

/-- If the moments of order less than `d` agree over all marks, then the defect of the even moment
of order `2d` is not positive, and if it is zero, then the moments of order `d` agree over every
bundle on `S`. -/
theorem defect_nonpos_and (h : IsEvenMoment α κ d c) (hκ : ∀ t t', κ t t' = κ t' t)
    (hlow : ∀ τ μ t, ∀ i < d, markMoment α false τ μ t i = markMoment α true τ μ t i) :
    defect c (SigmaManifold.Class.mk (A false)) (SigmaManifold.Class.mk (A true)) ≤ 0 ∧
      (defect c (SigmaManifold.Class.mk (A false)) (SigmaManifold.Class.mk (A true)) = 0 →
        ∀ τ μ, labelMoment α false τ μ d = labelMoment α true τ μ d) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have hfin : Finite (Quotient (gaugeSetoid (∅ : Set S.carrier)
      (univ : Set (PathTransport S.carrier G)))) := finite_quotient_gaugeSetoid_univ
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 m) S.carrier)
  let := Fintype.ofFinite (Quotient (gaugeSetoid (∅ : Set S.carrier)
    (univ : Set (PathTransport S.carrier G))))
  let n : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))) →
      ℝ := fun q => Nat.card {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ q.out.1.gauge k = q.out.1}
  have hn : ∀ q, 0 < n q := fun q => by
    have := finite_gauge_stabilizer (G := G) (∅ : Set S.carrier) q.out.1
    have : Nonempty {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ q.out.1.gauge k = q.out.1} :=
      ⟨⟨fun _ => 1, fun _ _ => rfl, q.out.1.gauge_one⟩⟩
    exact Nat.cast_pos.2 Nat.card_pos
  choose F hF hE' using fun τ => exists_pairMean_defect (κ := κ) hκ (hlow τ)
  let E : PathTransport S.carrier G → ℝ := fun τ =>
    (2 * d).choose d * ∑ μ ∈ F τ, (labelMoment α false τ μ d - labelMoment α true τ μ d) ^ 2
  have hE : ∀ τ, 2 * pairMean α κ d τ false true - pairMean α κ d τ false false -
      pairMean α κ d τ true true = -E τ := hE'
  have hE0 : ∀ τ, 0 ≤ E τ := fun τ => by positivity
  have hval : ∀ x y, c (unionClass (SigmaManifold.Class.mk (A x)) (SigmaManifold.Class.mk (A y))) =
      ∑ q : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))),
        pairMean α κ d q.out.1 x y / n q := fun x y => by
    rw [h.apply_unionClass, bundleIntegral, finsum_eq_sum_of_fintype, Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [Complex.div_natCast_re, Complex.ofReal_re]
  have hdef : defect c (SigmaManifold.Class.mk (A false)) (SigmaManifold.Class.mk (A true)) =
      -∑ q : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))),
        E q.out.1 / n q := by
    rw [defect, hval, hval, hval, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← neg_div, ← hE]
    ring
  rw [hdef]
  refine ⟨neg_nonpos.2 (Finset.sum_nonneg fun q _ => div_nonneg (hE0 _) (hn q).le),
    fun h0 τ μ => ?_⟩
  have hq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => div_nonneg (hE0 _) (hn q).le).1
    (neg_eq_zero.1 h0)
  let q : Quotient (gaugeSetoid (∅ : Set S.carrier) (univ : Set (PathTransport S.carrier G))) :=
    Quotient.mk _ ⟨τ, mem_univ τ⟩
  obtain ⟨k, -, hk⟩ := Quotient.exact (Quotient.out_eq q)
  change τ = q.out.1.gauge k at hk
  have hτ : E τ = 0 := by
    have h1 : E q.out.1 = 0 := (div_eq_zero_iff.1 (hq q (Finset.mem_univ q))).resolve_right
      (hn q).ne'
    rw [← neg_eq_zero, ← hE, hk, pairMean_gauge (h.gauge false true),
      pairMean_gauge (h.gauge false false), pairMean_gauge (h.gauge true true), hE, h1, neg_zero]
  have hc : ((2 * d).choose d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  by_cases hμ : μ ∈ F τ
  · have hs := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => sq_nonneg _).1
      ((mul_eq_zero.1 hτ).resolve_left hc) μ hμ
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hs)
  · exact hF τ μ hμ

end IsEvenMoment

end Defect

end UniversalPairing
