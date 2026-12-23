/-
The double of a page with the circles of two open books that differ by a twist.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData

/-!
# The surface of a twist

Two open books with the same pages whose monodromies differ by a positive twist have diagrams on
one surface, the double of a page.  The lower circles are the same.  The upper circles of the first
book are at one height in disjoint bands; those of the second are at heights that climb slowly,
in the same bands but for one, which is twisted off the page of the strips.

## Main definitions

* `FurtherProofs.ContactClass.slowHeight`: the heights that climb slowly.
* `FurtherProofs.ContactClass.crossAngle`: where the lower circle of a band crosses them.
* `FurtherProofs.ContactClass.IsTwistSurface`: the surface with its bands and lower circles.
* `FurtherProofs.ContactClass.IsContactPair`: two families of circles form a contact diagram.
-/

open Set HeegaardFloer FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The heights near `κ` that climb slowly from the angle `0` to the angle `π` and pass `κ` where
the cosine is `k`. -/
def slowHeight (κ ε k t : ℝ) : ℝ :=
  κ + ε * (k - Real.cos t)

/-- The angle at which a lower circle crosses the slowly climbing circle of its band. -/
def crossAngle (κ ε k : ℝ) : ℝ :=
  Real.arccos (-(2 * (κ + ε * k)) / (1 - 2 * ε))

/-- The surface `S` is the *double of a page* `Q` with lower circles `a` and disjoint bands `G`
that cross `Q` over the angles with positive sine, where the lower circles climb.  The band `B` is
the band `i₀` after a twist off the page: the circles at slowly climbing heights in it miss there
the circle at the height `κ` in the band `i₀`. -/
structure IsTwistSurface (a : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S) (B : ℝ × ℝ → S)
    (Q : Set S) (i₀ : Fin d) (κ : ℝ) (z : S) : Prop where
  /-- The page is open. -/
  isOpen_page : IsOpen Q
  /-- The maps `G i` are bands. -/
  isBand : ∀ i, IsBand (G i)
  /-- They are positive. -/
  isPositiveAt : ∀ i, IsPositiveAt (G i) 0
  /-- They are disjoint. -/
  eq_of_apply_eq : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j
  /-- They cross the page over the angles with positive sine. -/
  mem_page_iff : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ Q ↔ 0 < Real.sin p.1)
  /-- The height of the upper circles is positive and small. -/
  height_mem : κ ∈ Ioo (1 / 8 : ℝ) (1 / 4)
  /-- The upper circles do not cut the page. -/
  isPreconnected_page : IsPreconnected (Q \ ⋃ i, range fun t => G i (t, κ))
  /-- The basepoint is on the page. -/
  basepoint_mem : z ∈ Q
  /-- The basepoint is off the bands. -/
  basepoint_ne : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z
  /-- On the page the lower circles climb through the bands. -/
  lower_apply : ∀ i t, 0 ≤ Real.sin t → a i (Circle.exp t) = G i (t, -Real.cos t / 2)
  /-- The rest of the lower circles is off the page. -/
  lower_notMem : ∀ i t, Real.sin t ≤ 0 → a i (Circle.exp t) ∉ Q
  /-- The map `B` is a band. -/
  isBand_twisted : IsBand B
  /-- On the page it is the band `i₀`. -/
  twisted_apply : ∀ p : ℝ × ℝ, 0 ≤ Real.sin p.1 → B p = G i₀ p
  /-- The rest of it is off the page. -/
  twisted_notMem : ∀ p : ℝ × ℝ, |p.2| < 1 → Real.sin p.1 ≤ 0 → B p ∉ Q
  /-- It is disjoint from the other bands. -/
  twisted_ne : ∀ i ≠ i₀, ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → B p ≠ G i q
  /-- The twist is positive. -/
  exists_forall_ne : ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀, ∀ t s : ℝ, Real.sin t ≤ 0 →
    B (t, slowHeight κ ε k t) ≠ G i₀ (s, κ)

variable [RiemannSurface S] [Nonempty S] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The circles `a` and `b` on `S`, embedded by `θ` in the manifold with orientation `o`, form with
any analytic data a *contact diagram* of `α` with the generator `p` and the basepoint `z`. -/
structure IsContactPair (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (θ : S → M) (H₁ H₂ : Set M)
    (a b : Fin d → Circle → S) (z : S) (p : Fin d → S) : Prop where
  /-- The circles form a diagram of the manifold with the opposite orientation. -/
  isDiagram : IsComplexHeegaardDiagram (-o) d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
    (fun i : Fin (d + 1 - 1) => θ ∘ b i) (fun _ => θ z) θ
  /-- No holomorphic sphere passes through a generator. -/
  sphere_eq_const : ∀ u v : ℂ → SymmetricProductSpace S d,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ a) ∩ torus (range ∘ b) → ∀ z, u z = u 0
  /-- With analytic data they are a contact diagram. -/
  isContactDiagram : ∀ {V : Set S} {U : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) V U η J)
    (hmeet : MeetsEveryRegion (range ∘ a) (range ∘ b) V) (hz : z ∈ V)
    (hU : Disjoint (closure U) (torus (range ∘ a) ∪ torus (range ∘ b)))
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ a) ∩ torus (range ∘ b)),
    IsContactDiagram o α
      (KnotFloer.SurgeryFormula.analyticDiagramOfData isDiagram sphere_eq_const hJ hmeet hz hU)
      ⟨SymmetricProductSpace.mk p, hp⟩

end FurtherProofs.ContactClass

end
