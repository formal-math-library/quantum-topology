/-
The weight of a comparison from the signed numbers of discs over the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# The weight from numbers of discs

The numbers of discs with poles over the bigon, less those of the turns along discs without pole,
give a map on the Floer complex of the manifold that anticommutes with the differentials, if both
have the same boundary.  Likewise the numbers with a dot give a homotopy between the commutators of
this map with the dot and the product of the dot with the map of the discs over the bigon.

## Main definitions

* `SeidelSmith.CountsOverBigon`: numbers of discs over the bigon that lower the degree by `k`.

## Main results

* `SeidelSmith.IsComparison.exists_weight`
-/

open Set Metric HeegaardFloer Function
open EmbeddedKahler (rigidStrips)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

section Counts

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set (X × PlanePair)}

/-- The numbers `c` are zero except between points over the corners of the bigon that a disc joins,
and whose degrees differ by `k`. -/
def CountsOverBigon (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))
    (D : X × PlanePair → ℤ) (k : ℤ) (c : ↥(Tα ∩ Tβ) → ↥(Tα ∩ Tβ) → ℤ) : Prop :=
  ∀ x y, c x y ≠ 0 → x.1.2 = corners (true, false) ∧ y.1.2 = corners (true, true) ∧
    D x - D y = k ∧ ∃ u, IsDiscBetween Tα Tβ A x y u

variable {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {D : X × PlanePair → ℤ}
  {k : ℤ} {c c' : ↥(Tα ∩ Tβ) → ↥(Tα ∩ Tβ) → ℤ}

/-- The difference of such numbers. -/
theorem CountsOverBigon.sub (h : CountsOverBigon A D k c) (h' : CountsOverBigon A D k c') :
    CountsOverBigon A D k (c - c') := fun x y hxy => by
  by_cases h0 : c x y = 0
  · exact h' x y fun h1 => hxy (by simp [h0, h1])
  · exact h x y h0

/-- The numbers of the discs of a set over translates of the bigon, if the conditions on them only
isolate discs that lower the degree by `k`. -/
theorem countsOverBigon_weightedCount [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
    {o : CoherentOrientation 𝒥 Tα Tβ} {m : ℕ}
    {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin m → ℝ}
    {S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)} (hS : ∀ u ∈ S, ∃ θ, IsOverBigon θ u)
    (hk : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X × PlanePair) y), ∀ u ∈ S ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) y φ,
        cutSign o A φ G u ≠ 0 → D x - D y = k) (n : C(closedBall (0 : ℂ) 1, X × PlanePair) → ℤ) :
    CountsOverBigon A D k (weightedCount o A G S n) := fun x y h => by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨u, hu, hs⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
  obtain ⟨θ, hθ⟩ := hS u hu.1
  obtain ⟨h1, h2⟩ := hθ.eq_corners_of_isWhitneyDisk hu.2.2.1
  exact ⟨h1, h2, hk x y φ u hu (left_ne_zero_of_mul hs), u,
    isDiscBetween_of_isWhitneyDisk hu.2.2.1 hu.2.2.2.2⟩

end Counts

section Corners

variable {d : ℕ} {M X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : M → X}
  {L V : Set M} {deg : M → ℤ} {D : X × PlanePair → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {c c' : ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
    ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ} {k : ℤ} [Finite ↥(L ∩ V)]
  {R : Type*} [CommRing R]

/-- The entries of the linear map of such numbers. -/
theorem CountsOverBigon.of_cornerMap_ne_zero (hc : CountsOverBigon A D k c)
    (hD : ∀ x ζ, D (j x, ζ) = suspendedDegree (fun _ => deg) (x, ζ)) {S : Type*} [PartialOrder S]
    {st : M → S} (hst : ∀ x y u, IsDiscBetween (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)) A (j x, corners (true, false)) (j y, corners (true, true))
        u → st y ≤ st x) {x y : ↥(L ∩ V)}
    (hxy : cornerMap j L V R (true, false) (true, true) c (Finsupp.single y 1) x ≠ 0) :
    st y ≤ st x ∧ deg x + 1 = deg y + k := by
  obtain ⟨-, -, h1, u, hu⟩ := hc (cornerPoint j L V (true, false) x)
    (cornerPoint j L V (true, true) y) fun h => hxy
      ((countMap_single_apply _ _ _).trans ((congrArg Int.cast h).trans Int.cast_zero))
  refine ⟨hst x y u hu, ?_⟩
  have h2 := hD x (corners (true, false))
  have h3 := hD y (corners (true, true))
  rw [suspendedDegree_corners] at h2 h3
  simp only [cornerPoint, h2, h3] at h1
  simp at h1
  omega

variable (hj : Injective j) [Fintype ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))]
include hj

/-- The product of discs over the bigon with others. -/
theorem CountsOverBigon.cornerMap_mul (hc : CountsOverBigon A D k c) :
    cornerMap j L V R (true, false) (true, true) (fun x z => ∑ y, c x y * c' y z) =
      cornerMap j L V R (true, false) (true, true) c *
        cornerMap j L V R (true, true) (true, true) c' :=
  cornerMap_sum_mul hj fun x y _ hxy _ => (hc x y hxy).2.1

/-- The product of others with discs over the bigon. -/
theorem CountsOverBigon.mul_cornerMap (hc : CountsOverBigon A D k c) :
    cornerMap j L V R (true, false) (true, true) (fun x z => ∑ y, c' x y * c y z) =
      cornerMap j L V R (true, false) (true, false) c' *
        cornerMap j L V R (true, false) (true, true) c :=
  cornerMap_sum_mul hj fun _ y z _ hyz => (hc y z hyz).1

end Corners

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ} {D : X × PlanePair → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
  (hAc : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (hj : IsChartExtension (Fin d → ℂ) j)
  (hD : ∀ x ζ, D (j x, ζ) = suspendedDegree (fun _ => deg) (x, ζ))
  (hrange : ∀ x y u, D x - D y = 1 →
    IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u →
      {v | IsTranslate u v} ∈ rigidStrips A (restingSet (j '' L))
        (movingSet (fun _ => id) (j '' V)) x y → ∀ z, (u z).1 ∈ range j)
  (hA𝒥 : A ∈ 𝒥)
  {o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
  {o' : CoherentOrientation {restrictPath (Prod.map j id) A} (restingSet L)
    (movingSet (fun _ => id) V)} {i : C(M × PlanePair, X × PlanePair)} (hij : ⇑i = Prod.map j id)
  {h : IsCrossedSection (trivialSplitting _) 0 i (fun _ => 0) (restrictPath (Prod.map j id) A) A
    (restingSet L) (movingSet (fun _ => id) V) (restingSet (j '' L))
    (movingSet (fun _ => id) (j '' V))} (ho : h.IsRestriction o o') [Finite ↥(L ∩ V)] (R : Type*)
  [CommRing R]

include hA hAc hj hD hrange hA𝒥 hij ho in
/-- **The weight.**  Let `b` and `t` be numbers of discs over the bigon with the same boundary, and
let the numbers `b' p` and `t' p` with a dot have the same boundary, up to the product of the dot
`χ p` with `φ`.  Then the commutators of the difference of `b` and `t` with the dots are homotopic
to multiples of their products with `φ`. -/
theorem IsComparison.exists_weight {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₀ : CoherentOrientation {J₀} L V} {o₁ : CoherentOrientation {J₁} L V}
    (h₀ : IsCornerSystem o' (restrictPath (Prod.map j id) A) (true, true) o₀)
    (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) (true, false) o₁)
    [Fintype ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))] {S : Type*} [PartialOrder S]
    {st : M → S} (hst : ∀ x y u, IsDiscBetween (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)) A (j x, corners (true, false)) (j y, corners (true, true))
        u → st y ≤ st x)
    {b t φ : ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
      ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ} (hb : CountsOverBigon A D 1 b)
    (ht : CountsOverBigon A D 1 t) (hφ : CountsOverBigon A D 1 φ)
    (hbt : ∀ x z, x.1.2 = corners (true, false) → z.1.2 = corners (true, true) →
      ∑ y, o.signedCount A x y (fun _ => D x - D y = 1) * b y z +
          ∑ y, b x y * o.signedCount A y z (fun _ => D y - D z = 1) =
        ∑ y, o.signedCount A x y (fun _ => D x - D y = 1) * t y z +
          ∑ y, t x y * o.signedCount A y z (fun _ => D y - D z = 1)) {κ : Type*}
    {b' t' χ : κ → ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
      ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ}
    (hb' : ∀ p, CountsOverBigon A D 2 (b' p)) (ht' : ∀ p, CountsOverBigon A D 2 (t' p))
    (hbt' : ∀ p x z, x.1.2 = corners (true, false) → z.1.2 = corners (true, true) →
      ∑ y, o.signedCount A x y (fun _ => D x - D y = 1) * b' p y z -
          ∑ y, b' p x y * o.signedCount A y z (fun _ => D y - D z = 1) -
          ∑ y, χ p x y * b y z + ∑ y, b x y * χ p y z =
        ∑ y, o.signedCount A x y (fun _ => D x - D y = 1) * t' p y z -
          ∑ y, t' p x y * o.signedCount A y z (fun _ => D y - D z = 1) -
          ∑ y, χ p x y * t y z + ∑ y, (t x y - φ x y) * χ p y z) :
    ∃ B : Module.End R (↥(L ∩ V) →₀ R),
      signedDifferential R o₁ J₁ ∘ₗ B + B ∘ₗ signedDifferential R o₀ J₀ = 0 ∧
      (∀ x y, B (Finsupp.single y 1) x ≠ 0 → st y ≤ st x ∧ deg x = deg y) ∧
      ∀ p, ∃ H : Module.End R (↥(L ∩ V) →₀ R),
        (∀ x y, H (Finsupp.single y 1) x ≠ 0 → st y ≤ st x ∧ deg x = deg y + 1) ∧
        B ∘ₗ cornerMap j L V R (true, true) (true, true) (χ p) -
            cornerMap j L V R (true, false) (true, false) (χ p) ∘ₗ B -
            (-1 : R) • cornerMap j L V R (true, false) (true, true) φ ∘ₗ
              cornerMap j L V R (true, true) (true, true) (χ p) =
          signedDifferential R o₁ J₁ ∘ₗ H - H ∘ₗ signedDifferential R o₀ J₀ := by
  have hi := hj.isOpenEmbedding.injective
  have hbt0 := hb.sub ht
  rw [← hA.cornerMap_signedCount hAc hj hD hrange hA𝒥 hij ho R h₀,
    ← hA.cornerMap_signedCount hAc hj hD hrange hA𝒥 hij ho R h₁]
  refine ⟨cornerMap j L V R (true, false) (true, true) (b - t), ?_, fun x y hxy => ?_, fun p =>
    ⟨cornerMap j L V R (true, false) (true, true) (t' p - b' p), fun x y hxy => ?_, ?_⟩⟩
  · refine Eq.trans ?_ (map_zero (cornerMap j L V R (true, false) (true, true)))
    refine (congrArg₂ (· + ·) (hbt0.mul_cornerMap hi) (hbt0.cornerMap_mul hi)).symm.trans
      ((map_add _ _ _).symm.trans (cornerMap_congr fun x z hx hz => ?_))
    simp only [Pi.add_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    linarith [hbt x z hx hz]
  · have := hbt0.of_cornerMap_ne_zero hD hst hxy
    exact ⟨this.1, by omega⟩
  · have := ((ht' p).sub (hb' p)).of_cornerMap_ne_zero hD hst hxy
    exact ⟨this.1, by omega⟩
  · have hp := (ht' p).sub (hb' p)
    have key (f g : Module.End R (↥(L ∩ V) →₀ R)) : f - (-1 : R) • g = f + g := by module
    refine (key _ _).trans ((congrArg₂ (· + ·) (congrArg₂ (· - ·) (hbt0.cornerMap_mul hi)
      (hbt0.mul_cornerMap hi)) (hφ.cornerMap_mul hi)).symm.trans (Eq.trans ?_
        (congrArg₂ (· - ·) (hp.mul_cornerMap hi) (hp.cornerMap_mul hi))))
    let f := cornerMap j L V R (true, false) (true, true)
    refine (congrArg (· + f _) (map_sub f _ _).symm).trans ((map_add f _ _).symm.trans
      ((cornerMap_congr fun x z hx hz => ?_).trans (map_sub f _ _)))
    have := hbt' p x z hx hz
    simp only [Pi.add_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib] at this ⊢
    linarith

end SeidelSmith
