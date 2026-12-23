/-
Quotients of polynomials in the Plücker coordinates, and the closed sets they cut out.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Locus

/-!
# Quotients of polynomials

Near a point a regular function on a set of pairs of subspaces is a quotient of two polynomials in
the Plücker coordinates.  Such functions can be added, multiplied and pulled back along regular
maps, and a set is closed when polynomials separate it from the points outside of it.

## Main definitions

* `FurtherNotions.WeightFiltration.IsQuotientAt ι f x`: the function `f` on a set over the pairs of
  subspaces is near the pair `x` a quotient of two polynomials.

## Main results

* `FurtherNotions.WeightFiltration.IsQuotientAt.comp`: quotients pull back along regular maps.
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_of_separating`: a set that is separated from the
  points outside of it by polynomials is closed.
* `FurtherNotions.WeightFiltration.isClosedLocus_preimage`: a closed condition on one member of a family
  of points is closed.
-/

open Module MvPolynomial Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

section Quotient

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}

/-- A set is closed when each point outside of it is separated from it by a polynomial. -/
theorem isZariskiClosedPair_of_separating {C : Set (Grassmannian K V a × Grassmannian K V b)}
    (h : ∀ W ∉ C, ∃ P : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K,
      (∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → eval (pairCoord φ ψ) P ≠ 0) ∧
      ∀ U ∈ C, ∀ φ ψ, U.1.IsCoframe φ → U.2.IsCoframe ψ → eval (pairCoord φ ψ) P = 0) :
    IsZariskiClosedPair C := by
  refine ⟨{p | ∀ U ∈ C, ∀ φ ψ, U.1.IsCoframe φ → U.2.IsCoframe ψ → eval (pairCoord φ ψ) p = 0},
    fun W φ ψ hφ hψ => ⟨fun hW p hp => hp W hW φ ψ hφ hψ, fun hp => ?_⟩⟩
  by_contra hW
  obtain ⟨P, hP, hPC⟩ := h W hW
  exact hP φ ψ hφ hψ (hp P hPC)

/-- The function `f` on a set `D` over the pairs of subspaces is a quotient `P / Q` of two
polynomials in the Plücker coordinates, and `Q` does not vanish at the pair `x`. -/
def IsQuotientAt {D : Type*} (ι : D → Grassmannian K V a × Grassmannian K V b) (f : D → K)
    (x : Grassmannian K V a × Grassmannian K V b) : Prop :=
  ∃ P Q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K,
    (∀ φ ψ, x.1.IsCoframe φ → x.2.IsCoframe ψ → eval (pairCoord φ ψ) Q ≠ 0) ∧
    ∀ z φ ψ, (ι z).1.IsCoframe φ → (ι z).2.IsCoframe ψ →
      eval (pairCoord φ ψ) Q * f z = eval (pairCoord φ ψ) P

variable {D : Type*} {ι : D → Grassmannian K V a × Grassmannian K V b} {f g : D → K}
  {x : Grassmannian K V a × Grassmannian K V b}

/-- The function `0` is a quotient near every pair. -/
theorem isQuotientAt_zero : IsQuotientAt ι (fun _ => 0) x :=
  ⟨0, 1, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩

/-- Sums of quotients are quotients. -/
theorem IsQuotientAt.add (hf : IsQuotientAt ι f x) (hg : IsQuotientAt ι g x) :
    IsQuotientAt ι (fun z => f z + g z) x := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', Q', hQ', h'⟩ := hg
  refine ⟨P * Q' + P' * Q, Q * Q', fun φ ψ hφ hψ => ?_, fun z φ ψ hφ hψ => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hQ φ ψ hφ hψ) (hQ' φ ψ hφ hψ)
  · rw [map_add, map_mul, map_mul, map_mul, ← h z φ ψ hφ hψ, ← h' z φ ψ hφ hψ]
    ring

/-- Products of quotients are quotients. -/
theorem IsQuotientAt.mul (hf : IsQuotientAt ι f x) (hg : IsQuotientAt ι g x) :
    IsQuotientAt ι (fun z => f z * g z) x := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', Q', hQ', h'⟩ := hg
  refine ⟨P * P', Q * Q', fun φ ψ hφ hψ => ?_, fun z φ ψ hφ hψ => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hQ φ ψ hφ hψ) (hQ' φ ψ hφ hψ)
  · rw [map_mul, map_mul, ← h z φ ψ hφ hψ, ← h' z φ ψ hφ hψ]
    ring

/-- A function that is a quotient outside of a closed set is one at the points outside of it. -/
theorem IsQuotientAt.of_notMem {C : Set (Grassmannian K V a × Grassmannian K V b)}
    (hC : IsZariskiClosedPair C) (hx : x ∉ C)
    (hf : IsQuotientAt (fun z : {z // ι z ∉ C} => ι z) (fun z => f z) x) : IsQuotientAt ι f x := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨r, -, -, -, hr, hrC⟩ := FurtherTheory.exists_bihomogeneous_separating hC hx
  refine ⟨r * P, r * Q, fun φ ψ hφ hψ => ?_, fun z φ ψ hφ hψ => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hr φ ψ hφ hψ) (hQ φ ψ hφ hψ)
  · rw [map_mul, map_mul, mul_assoc]
    by_cases hz : ι z ∈ C
    · rw [hrC _ hz φ ψ hφ hψ, zero_mul, zero_mul]
    · rw [h ⟨z, hz⟩ φ ψ hφ hψ]

section Pullback

variable {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}
  {T : Set (Grassmannian K V' a' × Grassmannian K V' b')}

/-- Polynomials in the Plücker coordinates pull back along a regular map up to a common factor that
does not vanish at a given point. -/
theorem exists_eval_pullback {p : S → T} (hp : IsRegularPairMap S T p) (x : S) :
    ∃ F : MvPolynomial ((Fin a' → V') ⊕ (Fin b' → V')) K →
        MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K,
      ∀ (y : S) φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ → ∃ χ ξ k, (p y).1.1.IsCoframe χ ∧
        (p y).1.2.IsCoframe ξ ∧ (y = x → k ≠ 0) ∧
          ∀ P, eval (pairCoord φ ψ) (F P) = k * eval (pairCoord χ ξ) P := by
  obtain ⟨h₁, h₂⟩ := isRegularPairMap_iff.1 hp
  obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := h₁ x
  obtain ⟨ξ₀, Ψ, hξ₀, hΨ⟩ := h₂ x
  obtain ⟨v, hv⟩ := hχ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hξ₀.exists_pluckerCoord_ne_zero
  refine ⟨fun P => (Matrix.of fun i j => Φ i (v j)).det * (Matrix.of fun i j => Ψ i (w j)).det *
    bind₁ (Sum.elim (fun v => (Matrix.of fun i j => Φ i (v j)).det)
      fun w => (Matrix.of fun i j => Ψ i (w j)).det) P, fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ y φ ψ hφ hψ
  obtain ⟨ξ, hξ, hξ0, hξx⟩ := hΨ y φ ψ hφ hψ
  simp only [map_mul, eval_bind₁_det hχ hξ, eval_det_eq_pluckerCoord hχ,
    eval_det_eq_pluckerCoord hξ]
  by_cases h0 : pluckerCoord χ v * pluckerCoord ξ w = 0
  · obtain ⟨χ', hχ'⟩ := exists_isCoframe (p y).1.1
    obtain ⟨ξ', hξ'⟩ := exists_isCoframe (p y).1.2
    refine ⟨χ', ξ', 0, hχ', hξ', ?_, fun P => by rw [h0, zero_mul, zero_mul]⟩
    rintro rfl
    obtain ⟨k, hk, hχ'⟩ := exists_pluckerCoord_eq_mul (hχx rfl)
    obtain ⟨l, hl, hξ'⟩ := exists_pluckerCoord_eq_mul (hξx rfl)
    rw [hχ', hξ'] at h0
    exact absurd h0 (mul_ne_zero (mul_ne_zero hk hv) (mul_ne_zero hl hw))
  · exact ⟨χ, ξ, _, isCoframe_of_pluckerCoord_ne_zero hχ0 (left_ne_zero_of_mul h0),
      isCoframe_of_pluckerCoord_ne_zero hξ0 (right_ne_zero_of_mul h0), fun _ => h0, fun _ => rfl⟩

/-- Quotients pull back to quotients along regular maps. -/
theorem IsQuotientAt.comp {p : S → T} (hp : IsRegularPairMap S T p) {ι : D → S} {x : S}
    (hf : IsQuotientAt (fun z => (p (ι z)).1) f (p x).1) :
    IsQuotientAt (fun z => (ι z).1) f x.1 := by
  obtain ⟨F, hF⟩ := exists_eval_pullback hp x
  obtain ⟨P, Q, hQ, h⟩ := hf
  refine ⟨F P, F Q, fun φ ψ hφ hψ => ?_, fun z φ ψ hφ hψ => ?_⟩
  · obtain ⟨χ, ξ, k, hχ, hξ, hk, h'⟩ := hF x φ ψ hφ hψ
    rw [h']
    exact mul_ne_zero (hk rfl) (hQ χ ξ hχ hξ)
  · obtain ⟨χ, ξ, k, hχ, hξ, -, h'⟩ := hF (ι z) φ ψ hφ hψ
    rw [h', h', mul_assoc, h z χ ξ hχ hξ]

end Pullback

end Quotient

section Locus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → SmoothProjectiveVariety}

/-- A union of two closed loci is closed. -/
theorem IsClosedLocus.union {R R' : Set (∀ i, (Y i).points)} (hR : IsClosedLocus Y R)
    (hR' : IsClosedLocus Y R') : IsClosedLocus Y (R ∪ R') := by
  rw [IsClosedLocus, image_union]
  exact isZariskiClosedPair_union hR hR'

/-- The families whose member at `i` lies in a closed set form a closed set. -/
theorem isClosedLocus_preimage (i : ι) {T : Set (Y i).points}
    (hT : IsZariskiClosedPair (Subtype.val '' T)) : IsClosedLocus Y {y | y i ∈ T} := by
  let E := coordinateEquiv fun i => (Y i).dim
  have h := isZariskiClosedPair_preimage (isRegularPairMap_factor E (fun i => (Y i).points) i)
    (isZariskiClosedPair_range_productPair E _ fun i => (Y i).isZariskiClosed) hT
  rw [IsClosedLocus]
  convert h using 1
  ext W
  have hx : ∀ x, factor E (fun i => (Y i).points) ⟨familyPoint Y x, x, rfl⟩ = x :=
    factor_productPair E fun i => (Y i).points
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨⟨x, rfl⟩, x i, h, congrArg Subtype.val (congrFun (hx x) i).symm⟩
  · rintro ⟨⟨x, rfl⟩, y, hy, h⟩
    rw [show y = x i from Subtype.ext (h.trans (congrArg Subtype.val (congrFun (hx x) i)))] at hy
    exact ⟨x, hy, rfl⟩

end Locus

end FurtherNotions.WeightFiltration
