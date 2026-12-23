/-
Finitely generated reduced models, and equivalences from quasi-isomorphisms, over two elements.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GridConcordance.Algebra.ConeContraction
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Mathlib.Algebra.Field.ZMod

/-!
# Finitely generated models of filtered complexes over the field with two elements

## Main results

* `GridConcordance.GradedFiltered.exists_filteredComplex`: a graded filtered complex with
  finite-dimensional associated graded homology whose large levels are everything is filtered
  homotopy equivalent to a finitely generated complex whose differential strictly lowers the
  level.
* `GridConcordance.GradedFiltered.filteredHomotopyEquivalent`: a filtered quasi-isomorphism of
  graded filtered complexes is a filtered homotopy equivalence.
-/

namespace GridConcordance

variable {M M' : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup M']
  [Module (ZMod 2) M'] {P F : ℤ → Submodule (ZMod 2) M} {d : M →ₗ[ZMod 2] M}
  {P' F' : ℤ → Submodule (ZMod 2) M'} {d' : M' →ₗ[ZMod 2] M'}

/-- A graded filtered complex whose large levels are everything obeys the laws of a filtered chain
complex. -/
theorem GradedFiltered.isComplex (h : GradedFiltered P F d)
    (htop : ∃ m₀, ∀ m, m₀ ≤ m → F m = ⊤) : FilteredHomotopyEquivalent.IsComplex P F d :=
  ⟨h.isInternal, h.mono, htop, h.homogeneous, h.d_level, h.d_grade, LinearMap.ext h.d_d⟩

/-- A graded filtered complex over the field with two elements whose associated graded homology
is finite-dimensional is filtered homotopy equivalent to a finitely generated complex whose
differential strictly lowers the level. -/
theorem GradedFiltered.exists_filteredComplex (h : GradedFiltered P F d)
    (htop : ∃ m₀, ∀ m, m₀ ≤ m → F m = ⊤)
    (hfin : {p : ℤ × ℤ | ¬ F p.2 ⊓ P p.1 ⊓ (F (p.2 - 1)).comap d ≤
      F (p.2 - 1) ⊓ P p.1 ⊔ (F p.2 ⊓ P (p.1 + 1)).map d}.Finite)
    (hdim : ∀ e m, ∃ S : Submodule (ZMod 2) M, Module.Finite (ZMod 2) S ∧
      F m ⊓ P e ⊓ (F (m - 1)).comap d ≤
        (F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) ⊔ S) :
    ∃ C : FilteredComplex, FilteredHomotopyEquivalent P F d C.grading C.filtration C.d ∧
      ∀ x, ∀ y ∈ (C.d (Finsupp.single x 1)).support, C.level y < C.level x := by
  obtain ⟨N, deg, lev, D, f, g, K, hD, hDD, hf, hg, hK, hfd, hgd, hfg, hgf⟩ :=
    h.exists_finite_reduced hfin hdim
  have hmem := fun x => (Finsupp.mem_supported _ _).1 (hD x)
  refine ⟨⟨Fin N, inferInstance, deg, lev, D, hDD, fun x y hy => (hmem x hy).1,
    fun x y hy => (hmem x hy).2.le⟩, ?_, fun x y hy => (hmem x hy).2⟩
  refine ⟨h.isComplex htop, FilteredComplex.isComplex _, f, g, -K, 0, fun e x hx => ?_, fun e => ?_, fun e x hx => ?_,
    fun e x _ => by simp, fun m => ?_, fun m => ?_, fun m => ?_, fun m x _ => by simp, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_mem e x hx
    exact Finsupp.supported_mono (fun _ hj => hj.1) (hf e m x ⟨hm, hx⟩)
  · have : Finsupp.supported (ZMod 2) (ZMod 2) {j | deg j = e} ≤ (P e).comap g := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact (show deg j = e from hj) ▸ (hg j).2
    exact fun x hx => this hx
  · obtain ⟨m, hm⟩ := h.exists_mem e x hx
    exact neg_mem (hK e m x ⟨hm, hx⟩).2
  · have : F m ≤ (Finsupp.supported (ZMod 2) (ZMod 2) {j | lev j ≤ m}).comap f :=
      (h.homogeneous m).trans (iSup_le fun e x hx =>
        Finsupp.supported_mono (fun _ hj => hj.2) (hf e m x hx))
    exact fun x hx => this hx
  · have : Finsupp.supported (ZMod 2) (ZMod 2) {j | lev j ≤ m} ≤ (F m).comap g := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact h.mono hj (hg j).1
    exact fun x hx => this hx
  · have : F m ≤ (F m).comap (-K) :=
      (h.homogeneous m).trans (iSup_le fun e x hx => neg_mem (hK e m x hx).1)
    exact fun x hx => this hx
  · exact LinearMap.ext hfd
  · exact LinearMap.ext hgd
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.neg_apply, map_neg, hgf]
    abel
  · refine LinearMap.ext fun x => ?_
    simp [hfg]

/-- The gradings and levels of a finitely generated filtered complex form a graded filtered
complex. -/
theorem FilteredComplex.gradedFiltered (C : FilteredComplex) :
    GradedFiltered C.grading C.filtration C.d := by
  have h1 : C.grading =
      fun e => Submodule.span (ZMod 2) (Finsupp.basisSingleOne '' {x | C.maslov x = e}) := by
    funext e
    rw [FilteredComplex.grading, Finsupp.supported_eq_span_single, Finsupp.coe_basisSingleOne]
  have h2 : C.filtration =
      fun m => Submodule.span (ZMod 2) (Finsupp.basisSingleOne '' {x | C.level x ≤ m}) := by
    funext m
    rw [FilteredComplex.filtration, Finsupp.supported_eq_span_single, Finsupp.coe_basisSingleOne]
  rw [h1, h2]
  refine GradedFiltered.of_basis _ _ _ C.d (fun x => ?_) (fun x => ?_) fun e => ?_
  · rw [Finsupp.coe_basisSingleOne, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
    exact fun y hy => ⟨C.maslov_of_mem_support x y hy, C.level_le_of_mem_support x y hy⟩
  · exact LinearMap.congr_fun C.d_comp_d _
  · obtain ⟨a, ha⟩ := (Set.finite_range C.level).bddBelow
    exact ⟨a - 1, fun x _ => lt_of_lt_of_le (by omega) (ha ⟨x, rfl⟩)⟩

/-- Every finitely generated filtered complex is filtered homotopy equivalent to one whose
differential strictly lowers the level. -/
theorem FilteredComplex.exists_reduced_equivalent (C : FilteredComplex) :
    ∃ C' : FilteredComplex, C.Equivalent C' ∧
      ∀ x, ∀ y ∈ (C'.d (Finsupp.single x 1)).support, C'.level y < C'.level x := by
  have h := C.gradedFiltered
  have hfd : FiniteDimensional (ZMod 2) (C.Generator →₀ ZMod 2) := Module.Finite.finsupp
  refine h.exists_filteredComplex
    (C.exists_filtration_bounds.elim fun _ ⟨b, _, hb⟩ => ⟨b, hb⟩) ?_ fun e m =>
    ⟨⊤, inferInstance, le_sup_of_le_right le_top⟩
  refine ((Set.finite_range C.maslov).prod (Set.finite_range C.level)).subset fun p hp => ?_
  by_contra hnot
  refine hp fun x hx => Submodule.mem_sup_left ?_
  obtain ⟨⟨hxF, hxP⟩, -⟩ := hx
  refine ⟨?_, hxP⟩
  have hxF' := (Finsupp.mem_supported _ _).1 hxF
  have hxP' := (Finsupp.mem_supported _ _).1 hxP
  refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
  have hlev : C.level y ≤ p.2 := hxF' hy
  have hne : C.level y ≠ p.2 := fun he => hnot ⟨⟨y, hxP' hy⟩, ⟨y, he⟩⟩
  change C.level y ≤ p.2 - 1
  omega

/-- A filtered graded chain map between graded filtered complexes over the field with two
elements that is bijective on the homology of every level in every degree, the large levels being
everything, is a filtered homotopy equivalence. -/
theorem GradedFiltered.filteredHomotopyEquivalent (h : GradedFiltered P F d)
    (h' : GradedFiltered P' F' d') (htop : ∃ m₀, ∀ m, m₀ ≤ m → F m = ⊤)
    (htop' : ∃ m₀, ∀ m, m₀ ≤ m → F' m = ⊤) (f : M →ₗ[ZMod 2] M') (hfP : ∀ e, ∀ x ∈ P e, f x ∈ P' e)
    (hfF : ∀ m, ∀ x ∈ F m, f x ∈ F' m) (hfd : ∀ x, f (d x) = d' (f x))
    (hinj : ∀ m e, ∀ x ∈ F m ⊓ P e, d x = 0 → (∃ y ∈ F' m ⊓ P' (e + 1), d' y = f x) →
      ∃ x' ∈ F m ⊓ P (e + 1), d x' = x)
    (hsurj : ∀ m e, ∀ y ∈ F' m ⊓ P' e, d' y = 0 →
      ∃ x ∈ F m ⊓ P e, d x = 0 ∧ ∃ y' ∈ F' m ⊓ P' (e + 1), d' y' = f x - y) :
    FilteredHomotopyEquivalent P F d P' F' d' := by
  obtain ⟨g, K, K', hgP, hgF, hKP, hKF, hKP', hKF', hgd, hgf, hfg⟩ :=
    h.exists_homotopyInverse_of_homogeneous h' f hfP hfF hfd hinj hsurj
  refine ⟨h.isComplex htop, h'.isComplex htop', f, g, -K, -K', hfP, hgP, fun e x hx => neg_mem (hKP e x hx),
    fun e x hx => neg_mem (hKP' e x hx), hfF, hgF, fun m x hx => neg_mem (hKF m x hx),
    fun m x hx => neg_mem (hKF' m x hx), LinearMap.ext hfd, LinearMap.ext hgd, ?_, ?_⟩ <;>
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.neg_apply, map_neg, hgf, hfg]
    abel

end GridConcordance
