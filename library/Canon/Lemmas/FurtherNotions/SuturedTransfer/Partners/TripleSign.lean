/-
The sign of a triple of families of circles, and the systems twisted by it.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching

/-!
# The sign of a triple of families

A sign of a triple of families of circles is a multiplicative sign of the functions off the three
families that is one on constants and on the domains of the last pair.  Splicing a disc into a
triangle adds its domain to the multiplicities.  So the sign twists the systems of the first and of
the third pair together with those of triangles, while that of the last pair stays.

## Main definitions

* `FurtherNotions.SuturedTransfer.IsTripleSign`: the sign of a triple.

## Main results

* `FurtherNotions.SuturedTransfer.IsTripleSign.exists_twists`: the twisted systems.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (offTriple offTriple_subset twistTriangle)
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b c : Fin d → Circle → S}

/-- A *sign of a triple* of families: it multiplies, and is one on constants and on the domains of
the last pair. -/
def IsTripleSign (a b c : Fin d → Circle → S)
    (G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ) : Prop :=
  (∀ f h, G (f + h) = G f * G h) ∧ (∀ k : ℤ, G (fun _ => k) = 1) ∧
    ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y)
      (F : S → ℤ), FloerAnalysis.IsDomain (range ∘ b) (range ∘ c) φ F → G (fun p => F p) = 1

variable [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

/-- A multiplicative sign of the functions on a set off two families, one on constants, twists every
system of the families. -/
theorem exists_twist_of_sign (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {U : Set S} (hU : U ⊆ offCurves (range ∘ a) (range ∘ b)) {G : (↥U → ℤ) → ℤˣ}
    (hG : ∀ f h, G (f + h) = G f * G h) (h1 : ∀ k : ℤ, G (fun _ => k) = 1)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))) :
    ∃ o' : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
      ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
        (F : S → ℤ), FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) φ F →
          HasSignRatio o o' φ (G fun p => F p) := by
  have hdom : ∀ {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      {F : S → ℤ}, FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) φ F →
        (fun p : U => (exists_isDomain φ).choose p) = fun p : U => F p := fun φ F hF =>
    funext fun p => (exists_isDomain φ).choose_spec.eqOn hF (hU p.2)
  obtain ⟨o', h⟩ := FarFloer.Signs.exists_orientation_of_character ha hb hab o
    (κ := fun x y φ => G fun p => (exists_isDomain φ).choose p)
    (fun x y z φ φ' => by
      rw [← hG]
      exact congrArg G (hdom (x := x) (y := z) _ (isDomain_juxtapose x.2 y.2 z.2
        (exists_isDomain φ).choose_spec (exists_isDomain φ').choose_spec)))
    fun x y φ φ' F F' k hF hF' hk => by
      rw [hdom φ hF, hdom φ' hF', show (fun p : U => F' p) = (fun p : U => F p) + fun _ => k from
        funext fun p => hk p (hU p.2), hG, h1, mul_one]
  exact ⟨o', fun x y φ F hF => hdom φ hF ▸ h φ⟩

/-- **The twists by the sign of a triple.**  Systems of the first and of the third pair have twists
by the sign that carry systems for triangles wherever the systems themselves do. -/
theorem IsTripleSign.exists_twists
    {G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ} (hG : IsTripleSign a b c G)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hac : Crosses a c)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (oac' : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
        (F : S → ℤ), FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) φ F →
          HasSignRatio oab oab' φ (G fun p => F p)) ∧
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y)
        (F : S → ℤ), FloerAnalysis.IsDomain (range ∘ a) (range ∘ c) φ F →
          HasSignRatio oac oac' φ (G fun p => F p)) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G₀ : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G₀ →
          Nonempty (TriangleOrientation oab' obc oac' Jab Jbc Jac 𝒦 G₀) := by
  obtain ⟨hsab, hsbc, hsac⟩ := offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  obtain ⟨oab', hoab⟩ := exists_twist_of_sign ha hb hab hsab hG.1 hG.2.1 oab
  obtain ⟨oac', hoac⟩ := exists_twist_of_sign ha hc hac hsac hG.1 hG.2.1 oac
  have hoff : ∀ p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)), (∀ i, (p : S) ∉ range (a i)) ∧
      (∀ i, (p : S) ∉ range (b i)) ∧ ∀ i, (p : S) ∉ range (c i) := fun p =>
    ⟨(notMem_of_mem_offCurves (hsab p.2)).1, notMem_of_mem_offCurves (hsbc p.2)⟩
  choose m hm using fun (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))) (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) =>
      existsUnique_isTriangleMultiplicity (hoff p).1 (hoff p).2.1 (hoff p).2.2 ψ
  have hadd : ∀ {x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      {y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
      {v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y v)
      {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x' : SymmetricProductSpace S d) y' v'} {F : S → ℤ},
      (∀ p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)),
        IsTriangleMultiplicity (p : S) ψ' (F p + m x y v ψ p)) →
        G (m x' y' v' ψ') = G (fun p => F p) * G (m x y v ψ) := fun ψ ψ' F h => by
    rw [← hG.1]
    exact congrArg G (funext fun p => ((hm _ _ _ ψ' p).2 _ (h p)).symm)
  refine ⟨oab', oac', hoab, hoac, fun Jab Jbc Jac 𝒦 G₀ O => ⟨twistTriangle O
    (fun x y v ψ => G (m x y v ψ)) (χbc := fun _ _ _ => 1)
    (fun _ _ φ => hoab φ _ (exists_isDomain φ).choose_spec)
    (fun _ _ φ J r _ _ β _ => (one_mul _).symm)
    (fun _ _ φ => hoac φ _ (exists_isDomain φ).choose_spec)
    (fun x' x y v φ ψ => hadd ψ fun p => isTriangleMultiplicity_spliceFirst (hoff p).1 (hoff p).2.1
      (hoff p).2.2 (((exists_isDomain φ).choose_spec _ (hsab p.2) _).2 rfl) (hm x y v ψ p).1)
    (fun x y' y v φ ψ => ?_) fun x y v v' ψ φ => ?_⟩⟩
  · rw [hadd ψ fun p => isTriangleMultiplicity_spliceSecond (hoff p).1 (hoff p).2.1 (hoff p).2.2
      (((exists_isDomain φ).choose_spec _ (hsbc p.2) _).2 rfl) (hm x y v ψ p).1,
      hG.2.2 φ _ (exists_isDomain φ).choose_spec]
  · rw [mul_comm]
    exact hadd ψ fun p => add_comm (m x y v ψ p) _ ▸ isTriangleMultiplicity_spliceThird (hoff p).1
      (hoff p).2.1 (hoff p).2.2 (hm x y v ψ p).1
      (((exists_isDomain φ).choose_spec _ (hsac p.2) _).2 rfl)

end FurtherNotions.SuturedTransfer

end
