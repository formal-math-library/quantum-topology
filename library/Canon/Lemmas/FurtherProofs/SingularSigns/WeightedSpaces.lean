/-
The weighted spaces of the singular instanton complex as spaces over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Paths
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace

/-!
# Weighted spaces over an orbifold

The operators of the singular instanton complex act on sections over `ℝ × S³` away from a link and
an arc, with an exponential weight.  These sections are square integrable sections over the cylinder
over an orbifold.

## Main definitions

* `FurtherProofs.Orbifold.WeightedSpaces`: the spaces of sections.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy`: they are read over the orbifold.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine`: the operators `d/dt + D₀ + c t`.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isLine`: closures of elliptic operators.
-/

open scoped Manifold Quaternion BoundedContinuousFunction
open SingularInstanton MeasureTheory UniformSpace
open SingularInstanton.SobolevData (IsClosure)
open FloerAnalysis.Orientation (Realisation)

noncomputable section

/-- The unknowns which are the right-hand side `y`, if all elements of `W` are unknowns. -/
private theorem FloerAnalysis.Orientation.Realisation.tgt_eq_iff {U W E : Type*} [AddCommGroup U]
    [Module ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U₀ T₀ : Submodule ℝ U} {Q₀ : Set (U → ℝ)} (R : Realisation U₀ T₀ Q₀ W E) {i : W →L[ℝ] E}
    (hle : U₀ ≤ T₀) (hR : ∀ u : U₀, i (R.emb u) = R.tgt ⟨u, hle u.2⟩)
    (hs : Function.Surjective R.emb) {x : W} {y : E} (h : i x = y) {u : U} :
    (∃ hu : u ∈ T₀, R.tgt ⟨u, hu⟩ = y) ↔ ∃ hu : u ∈ U₀, R.emb ⟨u, hu⟩ = x := by
  constructor
  · rintro ⟨hu, h1⟩
    obtain ⟨u', rfl⟩ := hs x
    obtain rfl : u = u' := congrArg Subtype.val (R.tgt_injective (h1.trans (h.symm.trans (hR u'))))
    exact ⟨u'.2, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨hle hu, (hR ⟨u, hu⟩).symm.trans h⟩

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginary imaginaryPair pairsIn readPair valuesIn)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}

/-- **The weighted spaces** of sections over `ℝ × V` as spaces of square integrable sections over
the cylinder over an orbifold. -/
structure WeightedSpaces (N : SliceDatum (𝓡 3)) (V : Set ℍ[ℝ]) (G : Gram) where
  /-- The sections with a square integrable derivative. -/
  unknowns (ε : ℝ) : Submodule ℝ SectionClass
  /-- The square integrable sections. -/
  values (ε : ℝ) : Submodule ℝ SectionClass
  /-- The sections as sections over the cylinder over the orbifold. -/
  realisation (ε : ℝ) : Realisation (unknowns ε) (values ε) (cylinderData V G).forms
    N.bundle.imaginaryPairs.cylinder.jets
    (Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume)
  /-- The sections as paths of sections over the orbifold. -/
  path : SectionClass → ℝ → Completion (SmoothSection N.bundle.imaginaryPairs)
  coe_values (ε : ℝ) : (values ε : Set SectionClass) = (cylinderData V G).values ε
  areWeightedPaths (ε : ℝ) :
    AreWeightedPaths (realisation ε) path (fun c => mapClass (shift c)) ε
  isCompactBorder {b : Border PairPath PairPath} : (cylinderData V G).IsTestBorder b →
    IsCompactBorder (⋃ ε, (unknowns ε : Set SectionClass)) (⋂ ε, (values ε : Set SectionClass))
      (cylinderData V G).forms path (classBorder b)
  /-- The smooth sections with compact support are dense. -/
  dense (ε : ℝ) : Dense {y | ∃ u : values ε, (∃ φ ∈ (cylinderData V G).testSections,
    toClass φ = u) ∧ (realisation ε).tgt u = y}
  eq_zero {ε : ℝ} {u : SectionClass} : u ∈ values ε → (∀ q ∈ (cylinderData V G).forms, q u = 0) →
    u = 0

namespace WeightedSpaces

variable (𝒮 : WeightedSpaces N V G)

/-- The sections are read over the orbifold by the map `r` to the three-sphere and the orthonormal
frame `R`. -/
def IsReadBy (R : Gram) (r : N.Slice → ℍ[ℝ]) : Prop :=
  ∀ (ε : ℝ) (u : 𝒮.values ε), ∀ᵐ p ∂N.frame.cylinder.volume,
    ((𝒮.realisation ε).tgt u p).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2

/-- The operator `D` on sections is `d/dt + D₀ + c t` over the orbifold. -/
structure IsLine (D : PairPath → PairPath) (c : ℝ →ᵇ N.ZeroTerm) : Prop where
  domain_eq (ε : ℝ) : (cylinderData V G).domain D ε = 𝒮.unknowns ε
  realises (ε : ℝ) : (𝒮.realisation ε).Realises ((cylinderData V G).extend D ε)
    (N.pairLine (c - .const ℝ (ε • .id ℝ _)))

end WeightedSpaces

namespace WeightedSpaces.IsReadBy

variable {𝒮 : WeightedSpaces N V G} {ε : ℝ}

/-- The elements given by the sections. -/
theorem is_iff (h𝒮 : 𝒮.IsReadBy R r) {A : (cylinderData V G).SquareSpace
      (fun u t => pairNorm G (u t)) ε (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2)
    {u : SectionClass} {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} :
    A.Is u y ↔ ∃ hu : u ∈ 𝒮.values ε, (𝒮.realisation ε).tgt ⟨u, hu⟩ = toPairs N.frame y := by
  have h1 : u ∈ A.space ↔ u ∈ 𝒮.values ε := by
    rw [A.mem_space_iff, ← SetLike.mem_coe, 𝒮.coe_values]
    rfl
  constructor
  · intro h2
    refine ⟨h1.1 h2.mem, Lp.ext ?_⟩
    filter_upwards [(hA u h2.mem y).1 h2, h𝒮 ε ⟨u, h1.1 h2.mem⟩, coeFn_toPairs y] with p h3 h4 h5
    exact Subtype.ext (h4.trans (h3.symm.trans (congrArg Subtype.val h5).symm))
  · rintro ⟨hu, h2⟩
    refine (hA u (h1.2 hu) y).2 ?_
    filter_upwards [h𝒮 ε ⟨u, hu⟩, coeFn_toPairs y] with p h4 h5
    rw [← h4, h2, h5]

/-- **Elliptic operators on the official sections** are operators over the cylinder over the
orbifold. -/
theorem isLine (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm}
    (hD : ∀ {ε : ℝ} {A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      (∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
        (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2) →
      IsClosure A A N.bundle.cylinder.imaginaryForms.jetValue D
        (N.line (c - .const ℝ (ε • .id ℝ _)))) :
    𝒮.IsLine D c := by
  have key (ε : ℝ) : (cylinderData V G).domain D ε = 𝒮.unknowns ε ∧
      (𝒮.realisation ε).Realises ((cylinderData V G).extend D ε)
        (N.pairLine (c - .const ℝ (ε • .id ℝ _))) := by
    obtain ⟨A, hA⟩ := h.exists_squareSpace ε
    have hw := 𝒮.areWeightedPaths ε
    exact (hD hA).realises hw.surjective_emb (fun {u J} => (h𝒮.is_iff hA).trans
      ((𝒮.realisation ε).tgt_eq_iff hw.le hw.jetValue_emb hw.surjective_emb
        (QuaternionBundle.jetValue_toPairJets J))) (h𝒮.is_iff hA) (toPairs_line_eq _)
  exact ⟨fun ε => (key ε).1, fun ε => (key ε).2⟩

end WeightedSpaces.IsReadBy

end FurtherProofs.Orbifold
