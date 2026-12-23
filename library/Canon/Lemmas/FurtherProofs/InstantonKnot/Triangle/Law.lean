/-
The exact triangle of surgery in instanton homology.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Basic

/-!
# The surgery triangle

Let `B` and `C` be the surgeries on `A` along one tube with two neighbouring framings, the bundle of
`B` being changed along the core of the new solid torus.  Then the instanton homologies of `A`, `B`
and `C` make up an exact triangle, whose maps intertwine the operators of a point and of the
surfaces that agree off the tube.  If one of the three manifolds has a larger first Betti number
than the others, then the map into its homology is odd for the canonical gradings, and the other two
are even.

## Main definitions

* `InstantonKnot.ExactTriangle κ f f' d d' d''`: an exact triangle with these properties.
* `InstantonKnot.TriangleLaw`: it exists for all official data.

## Main results

* `InstantonKnot.ExactTriangle.isHom`: the maps intertwine the operators of the surfaces and of the
  point.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A B C : Marked} {a : FloerData A.orientation A.curve}
  {b : FloerData B.orientation B.curve} {c : FloerData C.orientation C.curve}

/-- An exact triangle of the instanton homologies of `A`, `B` and `C`, where `B` and `C` are
surgeries on `A` along the tube `κ`, by the maps `f` and `f'`. -/
structure ExactTriangle (κ : ℝ × ℂ → A.Y) (f : A.Y → B.Y) (f' : A.Y → C.Y) (d : OrientationData a)
    (d' : OrientationData b) (d'' : OrientationData c) where
  /-- The first map. -/
  fst : d.homology →ₗ[ℂ] d'.homology
  /-- The second map. -/
  snd : d'.homology →ₗ[ℂ] d''.homology
  /-- The third map. -/
  thd : d''.homology →ₗ[ℂ] d.homology
  range_fst : LinearMap.range fst = LinearMap.ker snd
  range_snd : LinearMap.range snd = LinearMap.ker thd
  range_thd : LinearMap.range thd = LinearMap.ker fst
  fst_muPoint : ∀ x, fst (d.muPoint x) = d'.muPoint (fst x)
  snd_muPoint : ∀ x, snd (d'.muPoint x) = d''.muPoint (snd x)
  thd_muPoint : ∀ x, thd (d''.muPoint x) = d.muPoint (thd x)
  mu : ∀ {θ θ' θ''}, IsCircleMap θ → IsCircleMap θ' → IsCircleMap θ'' →
    SameClassOn (solidTorus κ)ᶜ θ (θ' ∘ f) → SameClassOn (solidTorus κ)ᶜ θ (θ'' ∘ f') →
    (∀ x, fst (d.muOfMap θ x) = d'.muOfMap θ' (fst x)) ∧
        (∀ x, snd (d'.muOfMap θ' x) = d''.muOfMap θ'' (snd x)) ∧
      ∀ x, thd (d''.muOfMap θ'' x) = d.muOfMap θ (thd x)
  /-- The degrees of the maps. -/
  degree : Fin 3 → ZMod 2
  mem_parityPart : ∀ {ε ε' ε''}, GaugeAnalysis.IsCanonicalParity d ε →
    GaugeAnalysis.IsCanonicalParity d' ε' → GaugeAnalysis.IsCanonicalParity d'' ε'' → ∀ p,
    (∀ x ∈ d.degreePart ε p, fst x ∈ d'.degreePart ε' (p + degree 0)) ∧
      (∀ x ∈ d'.degreePart ε' p, snd x ∈ d''.degreePart ε'' (p + degree 1)) ∧
        ∀ x ∈ d''.degreePart ε'' p, thd x ∈ d.degreePart ε (p + degree 2)
  degree_of_betti_fst : A.betti = B.betti + 1 → degree = ![0, 0, 1]
  degree_of_betti_snd : B.betti = A.betti + 1 → degree = ![1, 0, 0]
  degree_of_betti_thd : C.betti = A.betti + 1 → degree = ![0, 1, 0]

/-- **The surgery triangle.** -/
def TriangleLaw : Prop :=
  ∀ {A B C : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y} {f' : A.Y → C.Y}
    {ν' : ℝ × ℂ → C.Y}, A.IsSurgery B κ f ν → A.IsSurgery C (turnedTube κ 1) f' ν' →
    B.curve = f '' A.curve ∪ range (fun s : ℝ => ν (s, 0)) → C.curve = f' '' A.curve →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a)
      {b : FloerData B.orientation B.curve} (d' : OrientationData b)
      {c : FloerData C.orientation C.curve} (d'' : OrientationData c),
    Nonempty (ExactTriangle κ f f' d d' d'')

/-- Turning the parallels does not change the solid torus. -/
theorem solidTorus_turnedTube {Y : Type*} (κ : ℝ × ℂ → Y) (n : ℤ) :
    solidTorus (turnedTube κ n) = solidTorus κ := by
  have h (t : ℝ) : ‖Complex.exp ((n * t : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, w⟩, hw, rfl⟩
    refine ⟨(t, w * Complex.exp ((n * t : ℝ) * Complex.I)), ⟨trivial, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, h, mul_one]
    exact mem_closedBall_zero_iff.1 hw.2
  · rintro _ ⟨⟨t, w⟩, hw, rfl⟩
    refine ⟨(t, w * (Complex.exp ((n * t : ℝ) * Complex.I))⁻¹), ⟨trivial, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, h, inv_one, mul_one]
      exact mem_closedBall_zero_iff.1 hw.2
    · rw [turnedTube, inv_mul_cancel_right₀ (Complex.exp_ne_zero _)]

namespace ExactTriangle

open GradedOperators Marked

variable {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y} {f' : A.Y → C.Y} {ν' : ℝ × ℂ → C.Y}
  {d : OrientationData a} {d' : OrientationData b} {d'' : OrientationData c}
  (T : ExactTriangle κ f f' d d' d'') (h : A.IsSurgery B κ f ν)
  (h' : A.IsSurgery C (turnedTube κ 1) f' ν') {ε : a.CriticalClass → ZMod 2}
  {ε' : b.CriticalClass → ZMod 2} {ε'' : c.CriticalClass → ZMod 2}
  (hε : GaugeAnalysis.IsCanonicalParity d ε) (hε' : GaugeAnalysis.IsCanonicalParity d' ε')
  (hε'' : GaugeAnalysis.IsCanonicalParity d'' ε'') (L : Laws) (hp : d.IsParity ε) (hp' : d'.IsParity ε')
  (hp'' : d''.IsParity ε'')
include h h' hε hε' hε''

/-- The three maps are homomorphisms for the operators of the surfaces and of the point. -/
theorem isHom : IsHom (operators L d hp) (operators L d' hp') T.fst (T.degree 0) ∧
    IsHom (operators L d' hp') (operators L d'' hp'') T.snd (T.degree 1) ∧
      IsHom (operators L d'' hp'') (operators L d hp) T.thd (T.degree 2) := by
  have hs := h'.surface
  have hg := h'.grading
  rw [solidTorus_turnedTube] at hs hg
  obtain ⟨s, s', s''⟩ := T.mu ⟨A.contMDiff_surface, A.norm_surface⟩
    ⟨B.contMDiff_surface, B.norm_surface⟩ ⟨C.contMDiff_surface, C.norm_surface⟩ h.surface hs
  obtain ⟨g, g', g''⟩ := T.mu ⟨A.contMDiff_grading, A.norm_grading⟩
    ⟨B.contMDiff_grading, B.norm_grading⟩ ⟨C.contMDiff_grading, C.norm_grading⟩ h.grading hg
  exact ⟨⟨fun p => (T.mem_parityPart hε hε' hε'' p).1, s, T.fst_muPoint, g⟩,
    ⟨fun p => (T.mem_parityPart hε hε' hε'' p).2.1, s', T.snd_muPoint, g'⟩,
    ⟨fun p => (T.mem_parityPart hε hε' hε'' p).2.2, s'', T.thd_muPoint, g''⟩⟩

end ExactTriangle

end FurtherProofs.InstantonKnot
