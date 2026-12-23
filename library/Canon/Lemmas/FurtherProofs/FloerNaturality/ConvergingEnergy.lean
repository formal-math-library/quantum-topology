/-
Energy bounds for the triangles of compact families of families over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound

/-!
# Energy of triangles of any class along families of families

A compact continuous family of families over the triangle is tamed with one constant, so the
multiplicities at the marked points bound the energy of the triangles of all of them with one
constant.  In particular the triangles of one class have bounded energy, whatever their
multiplicities at the basepoints.

## Main results

* `FurtherProofs.FloerNaturality.exists_energy_le_triangles`: the constant.
* `FurtherProofs.FloerNaturality.exists_energy_bound_class_of_tendsto`: one class and a
  convergent sequence of families.
-/

open Complex Metric Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} {T : ℝ}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil

/-- **One constant for a compact family of families**, whose paths at the vertices may vary.  The
energy of a triangle is at most a constant times a bound on its multiplicities at the marked
points. -/
theorem exists_energy_le_triangles {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hab : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jab o))
    (hbc : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jbc o))
    (hac : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jac o))
    {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hK : Continuous K)
    (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (Jab o) (Jbc o) (Jac o) T (K o)) :
    ∃ C : ℝ≥0, ∀ (o : ι) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ, ∀ M : ℕ,
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming_triangleFamily hg hV hdiag hK hfam
  obtain ⟨C, -, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag hC₁
  obtain ⟨K₀, hK₀⟩ := Δ.exists_energy_le_of_isTamedField G (i := i) (j := j) (l := l)
  refine ⟨C.toNNReal * K₀, fun o x y v ψ u hu M hM => ?_⟩
  rw [ENNReal.coe_mul]
  exact hK₀ (K o) C.toNNReal (hfam o)
    (fun z hz => (hC (K o z) fun p hp a b hab' => htame o z hz p hp a b hab').mono
      (Real.le_coe_toNNReal C)) x y v ψ u hu
    (Δ.triangle_energy_ne_top G hij hjl hil (hab o) (hbc o) (hac o) (hfam o) hu) M hM

/-- **One class along a convergent sequence of families.**  The triangles of one class of the
families of the sequence have bounded energy, also when the paths at the vertices vary. -/
theorem exists_energy_bound_class_of_tendsto
    {Jab Jbc Jac : ℕ → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {Jab' Jbc' Jac' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hab : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jab n))
    (hbc : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jbc n))
    (hac : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jac n))
    (hab' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab')
    (hbc' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc')
    (hac' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac')
    {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (Jab n) (Jbc n) (Jac n) T (K n))
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab' Jbc' Jac' T J)
    (hKJ : Tendsto K atTop (𝓝 J)) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (ψ : D.TriClass x y v) :
    ∃ A : ℝ≥0, ∀ n, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  have hcpt := isCompact_iff_compactSpace.1 hKJ.isCompact_insert_range
  have hpaths : ∀ o : ↥(insert J (range K)), ∃ P₁ P₂ P₃,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₁ ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₂ ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₃ ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hab', hbc', hac', hfam⟩, ⟨_, _, _, hab n, hbc n, hac n, hK n⟩]
  choose P₁ P₂ P₃ h₁ h₂ h₃ hP using hpaths
  obtain ⟨C, hC⟩ := exists_energy_le_triangles Δ G hij hjl hil h₁ h₂ h₃ continuous_subtype_val hP
  obtain ⟨f, -, -, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  have hoff := Δ.marked_finite_and_off
  refine ⟨C * (∑ z ∈ hoff.1.toFinset, (f z).toNat : ℕ), fun n u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  refine hC ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩ x y v ψ u hu _ fun z hz k hk => ?_
  rw [(hf z (hoff.2 z hz) k).1 hk]
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
    (f := fun z => (f z).toNat) (fun _ _ => Nat.zero_le _) (hoff.1.mem_toFinset.2 hz)))

end FurtherProofs.FloerNaturality
