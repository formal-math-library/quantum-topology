/-
The values of a point and a surface for the products of a torus with the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParityPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SumTraces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusPoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusProducts

/-!
# The values for the products of a torus with the circle

All products of a torus with the circle are similar to the flat three-torus, for which the square of
the operator of a point is a number.  The limits of the traces determine this number.

## Main results

* `InstantonKnot.Marked.IsProductOf.exists_equiv`: their homologies are isomorphic.
* `InstantonKnot.Marked.IsProductOf.commute_muPoint`: the operators of a surface and of a point.
* `InstantonKnot.Marked.IsProductOf.hasValues_one`: the values.
* `InstantonKnot.Marked.IsProductOf.mu_eq_zero`: the operators of surfaces vanish.
* `InstantonKnot.values_flatTorus`: the flat three-torus with any odd curve.
-/

open scoped Manifold ContDiff Topology
open Module Filter InstantonFloer.Admissible
open Manifold (FlatTorus)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- The instanton homologies of similar manifolds with frames are isomorphic. -/
theorem Marked.IsSimilar.exists_equiv {A B : Marked} (h : A.IsSimilar B)
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
    (hB : Nonempty (InstantonFloer.Closed.OrientedFrame B.orientation))
    {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {b : FloerData B.orientation B.curve} (d' : OrientationData b) :
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ x, e (d.muOfMap A.surface x) = d'.muOfMap B.surface (e x)) ∧
        (∀ x, e (d.muPoint x) = d'.muPoint (e x)) ∧
          ∀ q, ∀ x ∈ d.parityPart q, e x ∈ d'.parityPart q := by
  obtain ⟨f, hf, hs, hw⟩ := h
  obtain ⟨V⟩ := nonempty_values
  obtain ⟨_, ho, -, hS⟩ := exists_isOfficial
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  obtain ⟨_, _, _, h1, h2⟩ := hS (.ofData d hε hA)
  obtain ⟨e, he, hpt, hq⟩ := V.exists_equiv_of_orientedFrame hA hB f hf hw d d'
  obtain ⟨η, hη⟩ := exists_isCanonicalParity d
  obtain ⟨η', hη'⟩ := exists_isCanonicalParity d'
  refine ⟨e, fun x => ?_, hpt, by
    rw [parityPart_eq_degreePart hη, parityPart_eq_degreePart hη']
    exact hq η η' hη hη'⟩
  have h3 := B.isCircleMap_surface
  have h4 : IsAdditive d.muOfMap := h1.isAdditive_mu h2 (ho _)
  rw [← he _ h3, h4.eq_of_sameClassOn A.isCircleMap_surface
    ⟨h3.contMDiff.comp f.contMDiff, fun y => h3.norm_eq_one (f y)⟩ hs]

namespace Marked.IsProductOf

variable {A : Marked}

/-- The homologies of all products of a torus with the circle are isomorphic to that of the flat
three-torus. -/
theorem exists_equiv (hA : A.IsProductOf 1) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {b : FloerData threeTorus.orientation threeTorus.curve}
    (d' : OrientationData b) : ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ x, e (d.muOfMap A.surface x) = d'.muOfMap threeTorus.surface (e x)) ∧
        ∀ x, e (d.muPoint x) = d'.muPoint (e x) :=
  have ⟨e, h, h', _⟩ := hA.isSimilar_threeTorus.exists_equiv hA.nonempty_orientedFrame
    isProductOf_threeTorus.nonempty_orientedFrame d d'
  ⟨e, h, h'⟩

/-- The operators of surfaces commute with that of a point. -/
theorem commute_muPoint {g : ℕ} (hA : A.IsProductOf g) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {θ : A.Y → ℂ} (hθ : IsCircleMap θ) :
    Commute (d.muOfMap θ : End ℂ d.homology) d.muPoint := by
  obtain ⟨o, ho, -, hS⟩ := exists_isOfficial
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  exact FloerSlice.commute_muPoint (fun N => (hS N).imp fun _ ⟨d, τ, h, h'⟩ =>
    ⟨d, τ, o N, h, h', ho N⟩) (.ofData d hε hA.nonempty_orientedFrame) hθ

/-- The degrees modulo eight turn the operators. -/
private theorem exists_turn {a : FloerData A.orientation A.curve} (d : OrientationData a) :
    ∃ T : d.homology ≃ₗ[ℂ] d.homology, (∀ θ x, T (d.muOfMap θ x) = Complex.I • d.muOfMap θ (T x)) ∧
      ∀ x, T (d.muPoint x) = -d.muPoint (T x) :=
  have ⟨_, h⟩ := d.exists_degree_eq_sub A.isTransverseCurve
  have ⟨T, h1, h2, _⟩ := d.exists_turn h
  ⟨T, h1, h2⟩

/-- **The values for the products of a torus with the circle.** -/
theorem hasValues_one (hA : A.IsProductOf 1) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) :
    finrank ℂ d.homology = 2 ∧ (d.muOfMap A.surface : End ℂ d.homology) = 0 ∧
      (∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x) ∧ HasValues (d.muOfMap A.surface) d.muPoint 1 ∧
        finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint (1 : ℕ)) = 1 := by
  obtain ⟨a₀, d₀, h2, r, hr⟩ := exists_muPoint_threeTorus
  obtain ⟨e, he, hp⟩ := hA.exists_equiv d d₀
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  obtain ⟨p, q, -, -, -, -, h1, -, -, h8, -⟩ := exists_areTwistedTraces ho₀ hσ hS
  obtain ⟨T, hT, hT'⟩ := exists_turn d
  have h3 : ∀ᶠ n in atTop, HasTraces (d.muOfMap A.surface) d.muPoint (p n) (q n) := by
    filter_upwards [h1]
    rintro n ⟨A', a', d', hA', h⟩
    obtain ⟨e', he', hp'⟩ := hA'.isProductOf.exists_equiv d' d₀
    exact h.of_equiv (e'.trans e.symm) (fun x => e.injective (by simp [he, he'])) fun x =>
      e.injective (by simp [hp, hp'])
  exact hasValues_one_of_tendsto (hA.commute_muPoint d A.isCircleMap_surface) (hT _) hT'
    (e.finrank_eq.trans h2).le (fun x => e.injective (by rw [hp, hp, hr, map_smul])) h8 h3

/-- **All operators of surfaces vanish** for the products of a torus with the circle. -/
theorem mu_eq_zero (hA : A.IsProductOf 1) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {θ : A.Y → ℂ} (hθ : IsCircleMap θ) :
    (d.muOfMap θ : End ℂ d.homology) = 0 := by
  obtain ⟨h2, -, h4, -⟩ := hA.hasValues_one d
  obtain ⟨T, hT, hT'⟩ := exists_turn d
  exact eq_zero_of_finrank_eq_two h2 (hA.commute_muPoint d hθ) (hT θ) hT' h4

end Marked.IsProductOf

/-- The second trace is zero for genus one. -/
theorem AreTwistedTraces.eq_zero {p q : ℝ} (h : AreTwistedTraces 1 p q) : q = 0 := by
  obtain ⟨A, a, d, hA, h⟩ := h
  rw [(hA.isProductOf.hasValues_one d).2.1] at h
  exact h.eq_zero

/-- **The values on the flat three-torus** for any curve that crosses the torus where the third
coordinate vanishes an odd number of times.  The operators of surfaces vanish, and that of a point
has the simple eigenvalues `2` and `-2`. -/
theorem values_flatTorus {w : Set (FlatTorus 3)}
    (h : IsTransverseCurve (𝓡 3) (FlatTorus.torusPhase (Pi.single 2 1)) w)
    (ho : Odd (w ∩ {q | FlatTorus.torusPhase (Pi.single 2 1) q = 1}).ncard)
    {a : FloerData (FlatTorus.orientation 3) w} (d : OrientationData a) :
    finrank ℂ d.homology = 2 ∧ (∀ θ, IsCircleMap θ → (d.muOfMap θ : End ℂ d.homology) = 0) ∧
      (∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x) ∧
        finrank ℂ ↥(End.maxGenEigenspace (d.muPoint : End ℂ d.homology) 2) = 1 := by
  obtain ⟨h1, act, h2⟩ := isProductOf_threeTorus
  have h3 : IsOddSurface w (FlatTorus.torusPhase (Pi.single 2 1)) 1 :=
    { h1 with isTransverseCurve := h, odd_ncard := ho }
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace threeTorus.Y)
  have h4 : (h3.marked (FlatTorus.orientation 3)).IsProductOf 1 := ⟨h3, act, { h2 with }⟩
  obtain ⟨h5, h0, h6, -, h7⟩ := h4.hasValues_one d
  refine ⟨h5, fun θ => h4.mu_eq_zero d, h6, ?_⟩
  rwa [h0, topEigenspace_natCast, jointEigenspace, Nat.cast_one, mul_one, sub_self,
    inf_eq_right.2 fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩] at h7

end FurtherProofs.InstantonKnot
