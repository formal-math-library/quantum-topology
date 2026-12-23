/-
Classes of triangles reflected in the orientation of the surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationClassIndex
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Reflected triangles

A class of triangles for `(a, b, c)` from `x` and `θ` to `v`, turned twice and conjugated, is one
for `(-Σ, a, c, b)` from `v` and `θ` to `x`, with the same index and the same multiplicities.  So
`μ - 2 n_z`, translates by periodic domains, the values of the Chern class and, the intersection
form being symmetric, the number `(c₁² - 2 χ - 3 σ) / 4` are those of the class.

## Main definitions

* `FloerAnalysis.Reflection.reflectClass`: the reflected class.

## Main results

* `FloerAnalysis.Reflection.hasShiftedIndex_reflectClass`: the number `μ - 2 n_z`.
* `FloerAnalysis.Reflection.hasTriangleShift_reflectClass`: the number `(c₁² - 2 χ - 3 σ) / 4`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis.Reflection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

omit [RiemannSurface S] in
/-- The torus of the circles on the conjugate surface is the image of the torus. -/
theorem image_torus_conjFamily (g : Fin d → Circle → S) :
    symHomeomorph (toConj S) d '' torus (range ∘ g) = torus (range ∘ conjFamily g) :=
  image_torus (toConj S) (σ := Equiv.refl _) fun _ => range_comp _ _

/-- Attaching circles form a family of curves. -/
theorem isCurveFamily_of_isAttachingFamily (h : IsAttachingFamily a z) :
    CurveFamily.IsCurveFamily a :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] in
/-- Transverse families cross. -/
theorem crosses_of_isTransversePair (h : IsTransversePair a b) : CurveFamily.Crosses a b :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

variable [Nonempty S] {x θ v : SymmetricProductSpace S d}

/-- **The reflected class** of triangles, from `v` and `θ` to `x`. -/
def reflectClass (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    x θ v) :
    TriangleClass (torus (range ∘ conjFamily a)) (torus (range ∘ conjFamily c))
      (torus (range ∘ conjFamily b)) (symHomeomorph (toConj S) d v) (symHomeomorph (toConj S) d θ)
      (symHomeomorph (toConj S) d x) :=
  triangleClassEquiv (symHomeomorph (toConj S) d) (image_torus_conjFamily a)
    (image_torus_conjFamily c) (image_torus_conjFamily b) rfl rfl rfl
    (rotateClass (rotateClass ψ))

/-- A multiplicity of a class is one of the reflected class at the same point. -/
theorem isTriangleMultiplicity_reflectClass
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {p : S}
    {n : ℤ} (h : IsTriangleMultiplicity p ψ n) :
    IsTriangleMultiplicity (toConj S p) (reflectClass ψ) n :=
  isTriangleMultiplicity_conj isAntiBiholomorphic_toConj _ _ _ _ _ _ rfl
    (isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass h))

/-- An index of a class of a triple is one of the reflected class. -/
theorem isTriangleIndex_reflectClass (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {μ : ℤ}
    (h : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) :
    IsTriangleIndex (range ∘ conjFamily a) (range ∘ conjFamily c) (range ∘ conjFamily b)
      (reflectClass ψ) μ := by
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  have fa := isCurveFamily_of_isAttachingFamily ha
  have fb := isCurveFamily_of_isAttachingFamily hb
  have fc := isCurveFamily_of_isAttachingFamily hc
  have h2 := isTriangleIndex_rotateClass fc fa fb
    (Duality.crosses_symm (crosses_of_isTransversePair hbc)) (crosses_of_isTransversePair hab)
    (isTriangleIndex_rotateClass fa fb fc (crosses_of_isTransversePair hac)
      (crosses_of_isTransversePair hbc) h)
  have H : IsConjugateTriangleCurves (toConj S) (range ∘ b) (range ∘ c) (range ∘ a)
      (range ∘ conjFamily a) (range ∘ conjFamily c) (range ∘ conjFamily b) :=
    { anti := isAntiBiholomorphic_toConj
      first := ⟨1, fun _ => range_comp _ _⟩
      second := ⟨1, fun _ => range_comp _ _⟩
      third := ⟨1, fun _ => range_comp _ _⟩
      isClosed_first := fun k => (isCompact_range (fb.continuous k)).isClosed
      isClosed_second := fun k => (isCompact_range (fc.continuous k)).isClosed
      isClosed_third := fun k => (isCompact_range (fa.continuous k)).isClosed
      disjoint_first := fb.disjoint
      disjoint_second := fc.disjoint
      disjoint_third := fa.disjoint }
  exact isTriangleIndex_conj H rfl rfl rfl h2

/-- **The number `μ - 2 n_z` of the reflected class** is that of the class. -/
theorem hasShiftedIndex_reflectClass (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {F : ℤ}
    (h : HasShiftedIndex z ψ F) : HasShiftedIndex (toConj S z) (reflectClass ψ) F := by
  obtain ⟨μ, n, hμ, hn, rfl⟩ := h
  exact ⟨μ, n, isTriangleIndex_reflectClass hT hμ, isTriangleMultiplicity_reflectClass hn, rfl⟩

/-- Translates are reflected to translates by the same domain. -/
theorem isTranslatedBy_reflectClass
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {P : ConjSurface S → ℤ} (h : IsTranslatedBy ψ ψ' (P ∘ toConj S)) :
    IsTranslatedBy (reflectClass ψ) (reflectClass ψ') P := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [offTriple_reflect]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨n, hn, hn'⟩ := hk p hp
  exact ⟨n, isTriangleMultiplicity_reflectClass hn, isTriangleMultiplicity_reflectClass hn'⟩

/-- The values of the Chern class of the reflected class. -/
theorem hasTriangleChernPairing_reflectClass (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {P : ConjSurface S → ℤ} {l : ℤ} (h : HasTriangleChernPairing z ψ (P ∘ toConj S) l) :
    HasTriangleChernPairing (toConj S z) (reflectClass ψ) P l := by
  obtain ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, hF₁, hF₂, hl⟩ := h
  exact ⟨reflectClass ψ₁, reflectClass ψ₂, F₁, F₂, isTranslatedBy_reflectClass h₁,
    isTranslatedBy_reflectClass (P := -P) h₂, hasShiftedIndex_reflectClass hT hF₁,
    hasShiftedIndex_reflectClass hT hF₂, hl⟩

/-- **The number `(c₁² - 2 χ - 3 σ) / 4` of the reflected class** is that of the class, the
intersection numbers of periodic domains being symmetric. -/
theorem hasTriangleShift_reflectClass {n : ℕ}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {r : ℚ}
    (h : HasTriangleShift z n ψ r) : HasTriangleShift (toConj S z) n (reflectClass ψ) r := by
  obtain ⟨hT, q, σ, ⟨R, m, Q, hm, hRR, hR, rfl⟩, hσ, rfl⟩ := h
  refine ⟨isTwoHandleTriple_reflect hT, _, σ,
    ⟨R ∘ (toConj S).symm, m, Q, hm, hasIntersectionPairing_reflect hRR, fun P hP => ?_, rfl⟩,
    isTripleSignature_reflect hσ, rfl⟩
  obtain ⟨l, hl, hRP⟩ := hR _ (isTriplyPeriodicDomain_reflect_iff.1 hP)
  exact ⟨l, hasTriangleChernPairing_reflectClass hT.1 hl,
    hasIntersectionPairing_reflect (hRP.symm hT.1)⟩

end FloerAnalysis.Reflection

end
