/-
An isolated generator of a doubly pointed diagram survives in knot Floer homology.
-/
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift

/-!
# Isolated generators

A generator of a doubly pointed diagram of a knot in the three-sphere is isolated if no class of
index one from it or to it has a non-negative domain that vanishes at both basepoints.  The
differential of the associated graded complex counts discs in such classes only, as the domain of
a disc is non-negative, so an isolated generator gives a class in knot Floer homology at its
level.

## Main results

* `FloerAnalysis.Grid.level_mem_levelSupport_of_entries`: the algebra.
* `FloerAnalysis.Grid.level_mem_levelSupport_of_isolated`: an isolated generator at a path.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- A generator that the differential joins to no generator of its level gives a homology class
of the associated graded complex at its level. -/
theorem level_mem_levelSupport_of_entries (C : GridConcordance.FilteredComplex) (g : C.Generator)
    (hout : ∀ y, C.d (Finsupp.single g 1) y ≠ 0 → C.level y ≠ C.level g)
    (hin : ∀ x, C.d (Finsupp.single x 1) g ≠ 0 → C.level x ≠ C.level g) :
    C.level g ∈ levelSupport C := by
  refine ⟨C.maslov g, ?_⟩
  have hg : Finsupp.single g 1 ∈
      gradedPieceCycles C.grading C.filtration C.d (C.maslov g) (C.level g) := by
    rw [mem_gradedPieceCycles]
    refine ⟨⟨Finsupp.single_mem_supported (ZMod 2) 1 rfl,
      Finsupp.single_mem_supported (ZMod 2) 1 (le_refl (C.level g))⟩, fun y hy => ?_⟩
    have h1 := C.level_le_of_mem_support g y hy
    have h2 := hout y (Finsupp.mem_support_iff.1 hy)
    change C.level y ≤ C.level g - 1
    omega
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
  have h1 : (⟨Finsupp.single g 1, hg⟩ :
      gradedPieceCycles C.grading C.filtration C.d (C.maslov g) (C.level g)) ∈
      (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
  rw [← htop] at h1
  obtain ⟨_, ⟨u, ⟨-, hu⟩, rfl⟩, w, ⟨-, hw⟩, huw⟩ := Submodule.mem_sup.1 h1
  have hwg : w g = 0 := by
    by_contra h
    have h3 : C.level g ≤ C.level g - 1 := hw (Finsupp.mem_support_iff.2 h)
    omega
  have hker : C.filtration (C.level g) ≤
      LinearMap.ker ((Finsupp.lapply g).comp C.d) := by
    rw [GridConcordance.FilteredComplex.filtration, Finsupp.supported_eq_span_single,
      Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lapply_apply]
    by_contra h
    have h3 := C.level_le_of_mem_support x g (Finsupp.mem_support_iff.2 h)
    have h4 := hin x h
    change C.level x ≤ C.level g at hx
    omega
  have hug : C.d u g = 0 := hker hu
  have h5 := DFunLike.congr_fun (show C.d u + w = Finsupp.single g 1 from huw) g
  rw [Finsupp.add_apply, hug, hwg, add_zero, Finsupp.single_eq_same] at h5
  exact zero_ne_one h5

variable {D : PointedDiagram}

/-- An entry of the differential between generators of one level comes from a class of index one
with a non-negative domain that vanishes at both basepoints. -/
theorem exists_domain_of_entry_of_level_eq [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
    {z : Fin D.k → D.Surface} (hz : D.VanishesOnPeriodic (Set.finite_range z).toFinset)
    (A : NearlySymmetricData D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : A.IsPath J) {L : D.Generator → ℤ} (hL : D.IsLevel (Set.finite_range z).toFinset L)
    {x y : D.Generator} (hne : D.hatDifferential J (Finsupp.single x 1) y ≠ 0) (heq : L x = L y) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) ∧
        (∀ m, f (D.w m) = 0) ∧ ∀ m, f (z m) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, hμ, ⟨-, hw⟩, hu⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hne)
  obtain ⟨-, u, hu, -⟩ := hu
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  have hfw : ∀ m, f (D.w m) = 0 := fun m =>
    (hw m _).1 ((hf _ (fun h => D.w_notMem m h) _).2 rfl)
  refine ⟨φ, f, hμ, hf, hpos, hfw, fun m => ?_⟩
  have h := hL x y φ 0 f (fun i => (hw i 0).2 rfl)
    fun p hp => (hf p (hz.mem_offCurves hp) _).2 rfl
  rw [heq, sub_self, finite_range_toFinset_eq i₀ z, Finset.sum_singleton, sub_zero] at h
  rw [Subsingleton.elim m i₀]
  simpa using h.symm

/-- **An isolated generator at a path**: if no class of index one from or to `x₀` has a
non-negative domain that vanishes at both basepoints, every copy of the hat complex has homology
of the associated graded complex at the level of `x₀`. -/
theorem level_mem_levelSupport_of_isolated (hk : D.k = 1) {z : Fin D.k → D.Surface}
    (hz : D.VanishesOnPeriodic (Set.finite_range z).toFinset) (A : NearlySymmetricData D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : A.IsPath J) (x₀ : D.Generator)
    (hout : ∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    (hin : ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x₀)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0)
    {C : GridConcordance.FilteredComplex} (e : C.Generator ≃ D.Generator)
    (hL : D.IsLevel (Set.finite_range z).toFinset (C.level ∘ e.symm))
    (hd : ∀ x y, C.d (Finsupp.single x 1) y =
      D.hatDifferential J (Finsupp.single (e x) 1) (e y)) :
    C.level (e.symm x₀) ∈ levelSupport C := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have i₀ : Fin D.k := ⟨0, by omega⟩
  refine level_mem_levelSupport_of_entries C (e.symm x₀) (fun y hy heq => ?_) fun x hx heq => ?_
  · obtain ⟨φ, f, h1, h2, h3, h4, h5⟩ := exists_domain_of_entry_of_level_eq i₀ hz A hJ hL
      (x := x₀) (y := e y) (by simpa [hd] using hy) (by simpa using heq.symm)
    exact hout _ φ f h1 h2 h3 h4 h5
  · obtain ⟨φ, f, h1, h2, h3, h4, h5⟩ := exists_domain_of_entry_of_level_eq i₀ hz A hJ hL
      (x := e x) (y := x₀) (by simpa [hd] using hx) (by simpa using heq)
    exact hin _ φ f h1 h2 h3 h4 h5

end FloerAnalysis.Grid

end
