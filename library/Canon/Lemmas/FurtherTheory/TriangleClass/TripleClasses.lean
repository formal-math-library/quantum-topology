/-
The classes of triangles of a pointed triple correspond to its triply periodic domains.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.MultiplicitiesDetermine
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair

/-!
# Classes of triangles and triply periodic domains

On a pointed triple with three or more curves in each family the classes of triangles with given
vertices are an affine copy of the integers times the triply periodic domains: for a class, a
triply periodic domain and an integer there is exactly one class whose multiplicities are those of
the first plus the domain plus the integer, and every class arises in this way (Ozsváth and Szabó,
Proposition 8.3).  For two curves in each family the class exists and only its multiplicities are
determined.

## Main results

* `FurtherTheory.exists_triangleClass_add`: the class exists.
* `FurtherTheory.existsUnique_triangleClass_add`: for three or more curves it is unique.
* `FurtherTheory.exists_periodic_of_triangleClass`: every class arises.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : HeegaardFloer.CurveFamily.Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the circles of a triple lies on none of them. -/
theorem notMem_range_of_mem_offTriple {p : S} (hp : p ∈ offTriple a b c) :
    (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k) := by
  simpa [offTriple, Manifold3.circleSet, and_assoc] using hp

/-- **The classes exist.**  For a class of triangles of a pointed triple, a triply periodic domain
and an integer some class has the multiplicities of the first plus the domain plus the integer. -/
theorem exists_triangleClass_add (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) (k : ℤ) :
    ∃ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
      ∀ p ∈ offTriple a b c, ∃ n,
        IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) := by
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hab := crosses_of_isTransversePair hT.2.2.2.2.1
  obtain ⟨ψ₁, m, h₁⟩ := hT.exists_isTranslatedBy hd ψ hP
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
    obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep ψ
    rw [← hu.1 ⟨-Complex.I, by simp⟩ rfl]
    exact ⟨hu.2.2.2.1 _ (by simp) (by simp), hu.2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
  obtain ⟨o, ho⟩ := nonempty_offCurves ha hb hab
  obtain ⟨ε, hε, hball⟩ := (Metric.nhds_basis_closedBall).mem_iff.1
    ((chartAt ℂ o).open_target.mem_nhds (mem_chart_target ℂ o))
  obtain ⟨φ, hφ⟩ := exists_isDomain_const ha hb hab hd ho hε hball
    (fun G _ Θ hΘ => smallLoop_eq_zero hε hball hΘ) hx.1 hx.2 (k - m)
  refine ⟨spliceFirst φ ψ₁, fun p hp => ?_⟩
  obtain ⟨n, hn, hn'⟩ := h₁ p hp
  obtain ⟨hpa, hpb, hpc⟩ := notMem_range_of_mem_offTriple hp
  have hoff : p ∈ offCurves (range ∘ a) (range ∘ b) := by
    simpa [offCurves, curveUnion] using And.intro hpa hpb
  refine ⟨n, hn, ?_⟩
  have := isTriangleMultiplicity_spliceFirst hpa hpb hpc ((hφ p hoff _).2 rfl) hn'
  rwa [show k - m + (n + P p + m) = n + P p + k by ring] at this

/-- **Proposition 8.3, the classes.**  For a class of triangles of a pointed triple with three or
more curves in each family, a triply periodic domain and an integer exactly one class has the
multiplicities of the first plus the domain plus the integer. -/
theorem existsUnique_triangleClass_add (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) (k : ℤ) :
    ∃! ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
      ∀ p ∈ offTriple a b c, ∃ n,
        IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) := by
  refine existsUnique_of_exists_of_unique (exists_triangleClass_add hT (by omega) ψ hP k)
    fun ψ₁ ψ₂ h₁ h₂ => eq_of_isTriangleMultiplicity hT.1 (Or.inl hd)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
      (crosses_of_isTransversePair hT.2.2.2.2.1)
      (crosses_of_isTransversePair hT.2.2.2.2.2.2.1)
      (crosses_of_isTransversePair hT.2.2.2.2.2.1) fun p hpa hpb hpc => ?_
  have hp : p ∈ offTriple a b c := by
    simpa [offTriple, Manifold3.circleSet, and_assoc] using And.intro hpa (And.intro hpb hpc)
  obtain ⟨n, hn, hn₁⟩ := h₁ p hp
  obtain ⟨m, hm, hm₂⟩ := h₂ p hp
  obtain rfl := (existsUnique_isTriangleMultiplicity hpa hpb hpc ψ).unique hn hm
  exact ⟨_, hn₁, hm₂⟩

/-- **Proposition 8.3, the domains.**  Two classes of triangles of a pointed triple with the same
vertices differ by a triply periodic domain and an integer. -/
theorem exists_periodic_of_triangleClass (hT : IsPointedTriple a b c z)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ (P : S → ℤ) (k : ℤ), IsTriplyPeriodicDomain a b c z P ∧ ∀ p ∈ offTriple a b c, ∃ n,
      IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' (n + P p + k) := by
  obtain ⟨P, hP, k, h⟩ := FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1) z ψ ψ'
  exact ⟨P, k, hP, h⟩

end FurtherTheory
