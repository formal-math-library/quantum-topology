/-
The absolute level of an isolated generator and the symmetry of the signed count of generators.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.HeegaardFloer.MaslovParity
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.IsolatedStateGrid

/-!
# The level of an isolated generator

An isolated generator of a doubly pointed diagram of a knot in the three-sphere has an absolute
level `c`, at which hat grid homology over the field with two elements is not zero.  Levels
relative to that generator then give the signed count of the generators by powers of `t`, which
is the Alexander polynomial up to a sign: it is symmetric in `t` and not zero at `t = 1`.

## Main results

* `FurtherProofs.GenusLevel.exists_parameters`: the circles' parameters of a generator.
* `FurtherProofs.GenusLevel.signedCount_of_level`: the signed count of the generators.
* `FurtherProofs.GenusLevel.exists_level_of_isolated`: the level with its two properties.
-/

open Set HeegaardFloer GridConcordance
open HeegaardFloer.ClassMaslov (cornerSign)
open Grid (Diagram)
open FloerAnalysis (AnalyticData PointedDiagram offCurves)
open Metric (sphere)
open scoped Manifold DirectSum LaurentPolynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.GenusLevel

open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : PointedDiagram}

/-- A generator is one point on each lower circle, and the same points are one on each upper
circle. -/
theorem exists_parameters (x : D.Generator) :
    ∃ (σ τ : Fin D.d → Circle) (ρ : Equiv.Perm (Fin D.d)),
      SymmetricProductSpace.mk (fun j => D.lower j (σ j)) =
          (x : SymmetricProductSpace D.Surface D.d) ∧
        (fun j => D.upper j (τ j)) = (fun j => D.lower j (σ j)) ∘ ρ := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  choose σ hσ using hp
  choose τ hτ using hq
  obtain rfl := funext hσ
  obtain rfl := funext hτ
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpx.trans hqx.symm)
  exact ⟨σ, τ, ρ, hpx, hρ⟩

section Signs

variable {C : GridConcordance.FilteredComplex}

/-- The parity of the Maslov grading of a generator is, up to one sign for all generators, the
sign of the common point of the two tori. -/
theorem exists_negOnePow_maslov {z : Finset D.Surface} (hj : FloerAnalysis.BP.ClassesJoin D z)
    (e : C.Generator ≃ D.Generator)
    (hM : ∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m)
    (x₀ : D.Generator) {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x) :
    ∃ ε : ℤˣ, ∀ x, (C.maslov (e.symm x)).negOnePow =
      ε * cornerSign D.lower D.upper (σ x) (τ x) (ρ x) := by
  refine ⟨(C.maslov (e.symm x₀)).negOnePow * cornerSign D.lower D.upper (σ x₀) (τ x₀) (ρ x₀),
    fun x => ?_⟩
  obtain ⟨φ, c, -, μ, hc, -, hμ⟩ := hj x x₀
  have hdeg := hM (e.symm x) (e.symm x₀) (maslovDifference μ fun _ : Fin D.k => c)
    (by simpa using ⟨φ, μ, fun _ => c, hμ, hc, rfl⟩)
  have heven := congrArg Int.negOnePow hdeg
  rw [maslovDifference, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one,
    MaslovParity.negOnePow_eq_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses hμ (hσ x) (hρ x) (hσ x₀) (hρ x₀)] at heven
  have h := congrArg (· * (C.maslov (e.symm x₀)).negOnePow) heven
  simp only [mul_assoc, Int.units_mul_self, mul_one] at h
  rw [h]
  ac_rfl

variable [Fintype C.Generator]

/-- The value of the Euler characteristic of a filtered complex at a unit. -/
theorem eval₂_eulerCharacteristic {R : Type*} [CommRing R] (t : Rˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) t C.eulerCharacteristic =
      ∑ g, ((C.maslov g).negOnePow : R) * ((t ^ C.level g : Rˣ) : R) := by
  simp only [FilteredComplex.eulerCharacteristic, finsum_eq_sum_of_fintype, zsmul_eq_mul, map_sum,
    map_mul, map_intCast, LaurentPolynomial.eval₂_T]

end Signs

/-- **The signed count of the generators by their levels.**  If the generators of a diagram have the
levels `c - n x` in a hat complex of the knot, their signed count by the powers `t ^ (c - n x)` is
the Alexander polynomial up to a sign: it is not zero at one and symmetric in `t`. -/
theorem signedCount_of_level {C : GridConcordance.FilteredComplex} (hC : IsHatKnotComplex K C)
    {z : Finset D.Surface} (hj : FloerAnalysis.BP.ClassesJoin D z) (e : C.Generator ≃ D.Generator)
    (hM : ∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m)
    [Fintype D.Generator] (x₀ : D.Generator) {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    {n : D.Generator → ℤ} {c : ℤ} (hn : ∀ x, C.level (e.symm x) = c - n x) :
    (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) ≠ 0 ∧
      ∀ t : ℚ, t ≠ 0 →
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (c - n x) =
          ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (-(c - n x)) := by
  have := Fintype.ofFinite C.Generator
  obtain ⟨ε, hε⟩ := exists_negOnePow_maslov hj e hM x₀ hσ hρ
  -- the count by powers of `t` is the Alexander polynomial up to the sign `ε`
  have hcount : ∀ (R : Type) [CommRing R] (t : Rˣ),
      LaurentPolynomial.eval₂ (Int.castRingHom R) t C.eulerCharacteristic =
        ((ε : ℤ) : R) * ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : R) *
          ((t ^ (c - n x) : Rˣ) : R) := fun R _ t => by
    rw [eval₂_eulerCharacteristic, ← e.symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hε, hn, Units.val_mul, Int.cast_mul, mul_assoc]
  obtain ⟨-, hinv, hone⟩ := hC.isNormalizedAlexanderPolynomial
  refine ⟨fun h0 => ?_, fun t ht => ?_⟩
  · have h := (hcount ℤ 1).symm.trans hone
    simp [h0] at h
  · have h := hcount ℚ (Units.mk0 t ht)
    rw [← hinv, LaurentPolynomial.eval₂_invert, hcount] at h
    simpa using (mul_left_cancel₀ (by exact_mod_cast ε.ne_zero) h).symm

/-- **The level of an isolated generator.**  If no class of index one off the basepoints leaves
or enters the generator `x₀`, then there is a level `c` at which every grid diagram of the knot
has hat homology over the field with two elements, and the signed count of the generators by the
powers `t ^ (c - n x)`, with `-n` the levels relative to `x₀`, is symmetric in `t` and not zero
at one. -/
theorem exists_level_of_isolated (D : PointedDiagram)
    (hk : D.k = 1) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D)
    (x₀ : D.Generator)
    (hout : ∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    (hin : ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x₀)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (n : D.Generator → ℤ) (hn : D.IsLevel (Set.finite_range z).toFinset fun x => -n x)
    (hn₀ : n x₀ = 0) :
    ∃ c : ℤ,
      (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) ≠ 0 ∧
      (∀ t : ℚ, t ≠ 0 →
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (c - n x) =
          ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (-(c - n x))) ∧
      ∀ (l : ℕ) (G : Diagram l), G.Presents K → ∀ i : Fin l,
        Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ)) := by
  obtain ⟨C, e, hC, hM, hL, hmem⟩ :=
    FloerAnalysis.Grid.exists_isHatKnotComplex_of_isolated D hk z hK A x₀ hout hin
  have hj := FloerAnalysis.BP.classesJoin_of_isKnotDiagramOf K hK
  obtain ⟨hne, hsymm⟩ := signedCount_of_level hC hj e hM x₀ hσ hρ (n := n)
    (c := C.level (e.symm x₀)) fun x => by
      obtain ⟨φ, m₀, m, -, hm₀, hm, -⟩ := hj x₀ x
      have h : C.level (e.symm x₀) - C.level (e.symm x) = -n x₀ - -n x :=
        (hL x₀ x φ m₀ m hm₀ hm).trans (hn x₀ x φ m₀ m hm₀ hm).symm
      linarith
  refine ⟨C.level (e.symm x₀), hne, hsymm, fun l G hG i => ?_⟩
  obtain ⟨d, hd⟩ := (FloerAnalysis.Grid.mem_levelSupport_iff_gridHomology hC hG i _).1 hmem
  exact (DirectSum.of_injective (β := fun d : ℤ => G.gridHomology (ZMod 2) (fun _ => 1) {i} d
    fun _ => ((C.level (e.symm x₀) : ℤ) : ℚ)) d).nontrivial

end FurtherProofs.RationalSurgery.GenusLevel

end
