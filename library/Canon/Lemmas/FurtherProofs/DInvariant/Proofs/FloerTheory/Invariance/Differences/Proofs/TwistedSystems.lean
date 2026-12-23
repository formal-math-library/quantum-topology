import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching

/-!
# Twisted systems for triangles

A multiplicative sign of functions off three families, one on constants, gives a sign to every
class of disks and of triangles through its domain, and these multiply under splicing.  When it is
one on the domains of the last pair, a system for triangles twisted by it is a system for the
twisted systems of the first and the outer pair and the same system of the last.  For the sign of a
homomorphism of maps to the circle both twists have that homomorphism as difference (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemma 8.7 and
p.40).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.nonempty_triangleOrientation_of_hasSignRatio`:
  systems for twisted pairs.
* `FurtherProofs.DInvariant.FloerTheory.Differences.exists_twisted_triangleSystem`: the twisted
  systems.
* `FurtherProofs.DInvariant.FloerTheory.Differences.hasTamedDifference_of_sign`: their differences.
  -/

open Set Function HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis
  FloerAnalysis.Orientation FarFloer.ContactIndependence

open FarFloer.Signs (offTriple offTriple_subset twistTriangle)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Pair

variable [PreconnectedSpace S] [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- **A twist by a sign of domains** read on a set off the curves. -/
theorem exists_twistedSystem (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {U : Set S}
    (hU : U ⊆ offCurves (range ∘ a) (range ∘ b)) (G : (↥U → ℤ) → ℤˣ)
    (hG : ∀ f h, G (f + h) = G f * G h) (hG1 : ∀ n : ℤ, G (fun _ => n) = 1)
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))) :
    ∃ o' : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
      ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ F → HasSignRatio o o' φ (G fun p => F p) := by
  choose dom hdom using fun (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  refine ⟨twist o (fun x y φ => G fun p => dom x y φ p)
    (fun x y z φ φ' ψ r r' R T hr hr' hs hs' _ hT hψ => ?_)
    (fun x y φ φ' J r r' n N p v hr hr' hss => ?_), fun x y φ F hF J r _ _ β _ => ?_⟩
  · rw [← hG]
    exact congrArg G (funext fun p => (hdom _ _ ψ).eqOn
      (isDomain_add_of_isOver_glue x.2 y.2 z.2 hr hr' hs hs' hT hψ (hdom _ _ φ) (hdom _ _ φ'))
      (hU p.2))
  · obtain ⟨k, hk⟩ := exists_eq_add_const_of_isSphereSum ha hb hab hr hr' hss (hdom _ _ φ)
      (hdom _ _ φ')
    rw [show (fun p : ↥U => dom x y φ' p) = (fun p : ↥U => dom x y φ p) + fun _ => k from
      funext fun p => hk p (hU p.2), hG, hG1, mul_one]
  · show ((G fun p => dom x y φ p : ℤˣ) : ℤ) * _ = _
    rw [show (fun p : ↥U => dom x y φ p) = fun p : ↥U => F p from
      funext fun p => (hdom x y φ).eqOn hF (hU p.2)]

end Pair

section Triple

variable [PreconnectedSpace S] [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

omit [PreconnectedSpace S] in
/-- **Systems for twisted pairs.**  If three systems of discs differ from those of a system for
triangles by one multiplicative sign of domains read off the three families, they carry a system for
triangles over the same families. -/
theorem nonempty_triangleOrientation_of_hasSignRatio
    (G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ)
    (hG : ∀ f h, G (f + h) = G f * G h)
    {oab oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
    {obc obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
    {oac oac' : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
    (hoab : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) y) (F : S → ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F → HasSignRatio oab oab' φ (G fun p => F p))
    (hobc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y) (F : S → ℤ),
      IsDomain (range ∘ b) (range ∘ c) φ F → HasSignRatio obc obc' φ (G fun p => F p))
    (hoac : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y) (F : S → ℤ),
      IsDomain (range ∘ a) (range ∘ c) φ F → HasSignRatio oac oac' φ (G fun p => F p))
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G₀ : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (O : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G₀) :
    Nonempty (TriangleOrientation oab' obc' oac' Jab Jbc Jac 𝒦 G₀) := by
  obtain ⟨hsab, hsbc, hsac⟩ := offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  have hfree : ∀ p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)),
      (∀ i, (p : S) ∉ range (a i)) ∧ (∀ i, (p : S) ∉ range (b i)) ∧
        ∀ i, (p : S) ∉ range (c i) := fun p =>
    ⟨(notMem_of_mem_offCurves (hsab p.2)).1, (notMem_of_mem_offCurves (hsab p.2)).2,
      (notMem_of_mem_offCurves (hsbc p.2)).2⟩
  choose dab hdab using fun (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  choose dbc hdbc using fun (x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  choose dac hdac using fun (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  choose dtri hdtri using fun (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))) (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) =>
      exists_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ
  have huniq : ∀ {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
      {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y v)
      (p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) {n : ℤ},
      IsTriangleMultiplicity (p : S) ψ n → dtri x y v ψ p = n := fun ψ p n hn =>
    (existsUnique_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ).unique
      (hdtri _ _ _ ψ p) hn
  refine ⟨twistTriangle O (fun x y v ψ => G (dtri x y v ψ))
    (χab := fun x y φ => G fun p => dab x y φ p) (χbc := fun x y φ => G fun p => dbc x y φ p)
    (χac := fun x y φ => G fun p => dac x y φ p)
    (fun x y φ => hoab φ _ (hdab x y φ)) (fun x y φ => hobc φ _ (hdbc x y φ))
    (fun x y φ => hoac φ _ (hdac x y φ)) (fun x' x y v φ ψ => ?_) (fun x y' y v φ ψ => ?_)
    (fun x y v v' ψ φ => ?_)⟩
  · rw [← hG]
    exact congrArg G (funext fun p => huniq _ p (isTriangleMultiplicity_spliceFirst (hfree p).1
      (hfree p).2.1 (hfree p).2.2 ((hdab x' x φ _ (hsab p.2) _).2 rfl) (hdtri x y v ψ p)))
  · rw [← hG]
    exact congrArg G (funext fun p => huniq _ p (isTriangleMultiplicity_spliceSecond (hfree p).1
      (hfree p).2.1 (hfree p).2.2 ((hdbc y' y φ _ (hsbc p.2) _).2 rfl) (hdtri x y v ψ p)))
  · rw [← hG]
    exact congrArg G (funext fun p => huniq _ p (isTriangleMultiplicity_spliceThird (hfree p).1
      (hfree p).2.1 (hfree p).2.2 (hdtri x y v ψ p) ((hdac v v' φ _ (hsac p.2) _).2 rfl)))

/-- **The twisted systems.**  The systems of the first and of the outer pair twisted by a sign that
is one on the domains of the last pair carry, with that of the last pair, a system for triangles
over the same families, as soon as the systems themselves do. -/
theorem exists_twisted_triangleSystem (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hab : CurveFamily.Crosses a b) (hac : CurveFamily.Crosses a c)
    (G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ)
    (hG : ∀ f h, G (f + h) = G f * G h) (hG1 : ∀ n : ℤ, G (fun _ => n) = 1)
    (hGbc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y) (F : S → ℤ),
      IsDomain (range ∘ b) (range ∘ c) φ F → G (fun p => F p) = 1)
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (oac' : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ F → HasSignRatio oab oab' φ (G fun p => F p)) ∧
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ c) φ F → HasSignRatio oac oac' φ (G fun p => F p)) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G₀ : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G₀) →
          Nonempty (TriangleOrientation oab' obc oac' Jab Jbc Jac 𝒦 G₀) := by
  obtain ⟨hsab, -, hsac⟩ := offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  obtain ⟨oab', hoab⟩ := exists_twistedSystem ha hb hab hsab G hG hG1 oab
  obtain ⟨oac', hoac⟩ := exists_twistedSystem ha hc hac hsac G hG hG1 oac
  exact ⟨oab', oac', hoab, hoac, fun Jab Jbc Jac 𝒦 G₀ ⟨O⟩ =>
    nonempty_triangleOrientation_of_hasSignRatio G hG hoab
      (fun x y φ F hF J r _ _ β _ => by rw [hGbc φ F hF, Units.val_one, one_mul]) hoac O⟩

end Triple

variable {M : Type} [TopologicalSpace M]

/-- **The difference of a twist**: a sign that is `δ θ` on the domains dual to `θ` twists by
`δ`. -/
theorem hasTamedDifference_of_sign {P : PlacedSet M} {õ õ' : TamedOrientations P.diagram}
    {δ : C(M, Circle) →* ℤˣ} {U : Set P.diagram.Surface}
    (hU : U ⊆ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper))
    (G : (↥U → ℤ) → ℤˣ)
    (hGdual : ∀ (T : M → ℤ) (θ : C(M, Circle)), IsDual P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower i) (fun i => P.map ∘ P.diagram.upper i) T
      (fun y => (θ y : ℂ)) → G (fun p => T (P.map p)) = δ θ)
    (h : ∀ ⦃x y : P.diagram.Generator⦄
      (φ : WhitneyClass (torus (range ∘ P.diagram.lower)) (torus (range ∘ P.diagram.upper))
        (x : SymmetricProductSpace P.diagram.Surface P.diagram.d) y) (F : P.diagram.Surface → ℤ),
      IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ F →
        HasSignRatio õ õ' φ (G fun p => F p)) :
    HasTamedDifference P õ õ' δ := by
  intro x _ φ T θ _ hT hθ
  obtain ⟨F, hF⟩ := exists_isDomain φ
  rw [← hGdual T θ hθ, show (fun p : ↥U => T (P.map p)) = fun p : ↥U => F p from
    funext fun p => (hF _ (hU p.2) _).1 (hT _ (hU p.2))]
  exact h φ F hF

end FurtherProofs.DInvariant.FloerTheory.Differences

end
