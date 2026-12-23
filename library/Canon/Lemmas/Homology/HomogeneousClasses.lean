/-
The homology of a based differential module with a homogeneous differential, degree by degree.
-/
import Canon.Lemmas.Homology.EquivariantEquiv
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.StdBasis

/-!
# Classes of homogeneous cycles

Let the generators of a free module carry degrees and let an endomorphism `d` send what is
supported in one degree to what is supported in one degree, injectively in the degrees.  Then the
homology `ker d / im d` is the internal direct sum of the submodules of the classes of the cycles
supported in one degree, and an equivalence of homologies in the sense of
`Cancellation.HomologyEquivOver` maps these submodules onto one another.

## Main results

* `Cancellation.classesIn`: the classes of the cycles supported in one degree.
* `Cancellation.isInternal_classesIn`: the decomposition.
* `Cancellation.HomologyEquivOver.exists_linearEquiv_classesIn`: the equivalence on the summands.
-/

open LinearMap

namespace Cancellation

universe u

variable {R : Type u} [CommRing R] {G ι : Type*}

/-- The classes of the cycles that are combinations of generators of degree `γ`. -/
def classesIn [Finite G] (d : (G → R) →ₗ[R] (G → R)) (deg : G → ι) (γ : ι) :
    Submodule R (ker d ⧸ (range d).submoduleOf (ker d)) :=
  ((Submodule.span R (Pi.basisFun R G '' {g | deg g = γ})).submoduleOf (ker d)).map
    (Submodule.mkQ _)

/-- The combinations of generators of one degree are the functions supported in that degree. -/
theorem mem_span_iff_supportedIn [Finite G] {deg : G → ι} {γ : ι} {x : G → R} :
    x ∈ Submodule.span R (Pi.basisFun R G '' {g | deg g = γ}) ↔ SupportedIn deg γ x := by
  rw [Module.Basis.mem_span_image]
  simp [Set.subset_def, SupportedIn]

/-- A class lies in degree `γ` when some cycle supported there represents it. -/
theorem mem_classesIn_iff [Finite G] {d : (G → R) →ₗ[R] (G → R)} {deg : G → ι} {γ : ι}
    {c : ker d ⧸ (range d).submoduleOf (ker d)} :
    c ∈ classesIn d deg γ ↔
      ∃ z : ker d, SupportedIn deg γ (z : G → R) ∧ Submodule.Quotient.mk z = c := by
  rw [classesIn, Submodule.mem_map]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  exact mem_span_iff_supportedIn

variable [DecidableEq ι]

/-- The part of a function supported in degree `γ`. -/
def restrictTo (deg : G → ι) (γ : ι) : (G → R) →ₗ[R] (G → R) :=
  LinearMap.pi fun g => if deg g = γ then LinearMap.proj g else 0

/-- The restriction to degree `γ` keeps the coordinates of that degree and clears the others. -/
theorem restrictTo_apply (deg : G → ι) (γ : ι) (x : G → R) (g : G) :
    restrictTo deg γ x g = if deg g = γ then x g else 0 := by
  unfold restrictTo
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The restriction to degree `γ` is supported there. -/
theorem supportedIn_restrictTo (deg : G → ι) (γ : ι) (x : G → R) :
    SupportedIn deg γ (restrictTo deg γ x) := fun g hg => by
  by_contra h
  exact hg (by rw [restrictTo_apply, if_neg h])

/-- Restricting a vector of degree `γ` to degree `δ` gives it back when `δ = γ` and zero otherwise.
-/
theorem restrictTo_of_supportedIn {deg : G → ι} {γ δ : ι} {x : G → R}
    (hx : SupportedIn deg γ x) : restrictTo deg δ x = if δ = γ then x else 0 := by
  funext g
  by_cases hg : x g = 0
  · rw [restrictTo_apply, hg, ite_self]
    split_ifs <;> simp [hg]
  · rw [restrictTo_apply, hx g hg]
    by_cases h : γ = δ <;> simp [h, eq_comm (a := δ)]

variable [Fintype G] {d : (G → R) →ₗ[R] (G → R)} {deg : G → ι} {σ : ι → ι}

/-- A function is the sum of its parts. -/
theorem sum_restrictTo (deg : G → ι) (x : G → R) :
    ∑ δ ∈ Finset.univ.image deg, restrictTo deg δ x = x := by
  funext g
  rw [Finset.sum_apply]
  simp [restrictTo_apply]

/-- A homogeneous map commutes with the restrictions to degrees. -/
theorem restrictTo_comp_of_mapsTo (hσ : Function.Injective σ)
    (hd : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (d x)) (γ : ι) (x : G → R) :
    restrictTo deg (σ γ) (d x) = d (restrictTo deg γ x) := by
  conv_lhs => rw [← sum_restrictTo deg x, map_sum, map_sum]
  have h : ∀ δ, restrictTo deg (σ γ) (d (restrictTo deg δ x)) =
      if γ = δ then d (restrictTo deg γ x) else 0 := by
    intro δ
    rw [restrictTo_of_supportedIn (hd δ _ (supportedIn_restrictTo deg δ x))]
    by_cases hγ : γ = δ
    · rw [hγ, if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => hγ (hσ e), if_neg hγ]
  rw [Finset.sum_congr rfl fun δ _ => h δ, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · have h0 : restrictTo deg γ x = 0 := by
      funext g
      rw [restrictTo_apply, if_neg fun e => hmem (Finset.mem_image.2 ⟨g, Finset.mem_univ g, e⟩)]
      rfl
    rw [h0, map_zero]

/-- The homogeneous parts of a boundary are boundaries. -/
theorem restrictTo_mem_range (hσ : Function.Injective σ)
    (hd : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (d x)) (γ : ι) (x : G → R) :
    restrictTo deg γ (d x) ∈ range d := by
  by_cases h : ∃ δ, σ δ = γ
  · obtain ⟨δ, rfl⟩ := h
    exact ⟨restrictTo deg δ x, (restrictTo_comp_of_mapsTo hσ hd δ x).symm⟩
  · rw [← sum_restrictTo deg x, map_sum, map_sum]
    refine Submodule.sum_mem _ fun δ _ => ?_
    rw [restrictTo_of_supportedIn (hd δ _ (supportedIn_restrictTo deg δ x)),
      if_neg fun e => h ⟨δ, e.symm⟩]
    exact zero_mem _

/-- **The homology is the internal direct sum of the classes of homogeneous cycles.** -/
theorem isInternal_classesIn (hσ : Function.Injective σ)
    (hd : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (d x)) :
    DirectSum.IsInternal (classesIn d deg) := by
  have hker : ∀ γ (z : ker d), restrictTo deg γ (z : G → R) ∈ ker d := fun γ z => by
    rw [LinearMap.mem_ker, ← restrictTo_comp_of_mapsTo hσ hd, LinearMap.mem_ker.1 z.2, map_zero]
  let Q : ι → (ker d ⧸ (range d).submoduleOf (ker d)) →ₗ[R]
      (ker d ⧸ (range d).submoduleOf (ker d)) := fun γ =>
    Submodule.mapQ _ _ (LinearMap.codRestrict (ker d) (restrictTo deg γ ∘ₗ (ker d).subtype)
      (hker γ)) (by
      rintro z ⟨w, hw⟩
      show restrictTo deg γ (z : G → R) ∈ range d
      rw [show (z : G → R) = d w from hw.symm]
      exact restrictTo_mem_range hσ hd γ w)
  have hQ : ∀ γ δ, ∀ c ∈ classesIn d deg δ, Q γ c = if γ = δ then c else 0 := by
    intro γ δ c hc
    obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hc
    show Submodule.Quotient.mk _ = _
    have hval : LinearMap.codRestrict (ker d) (restrictTo deg γ ∘ₗ (ker d).subtype) (hker γ) z =
        if γ = δ then z else 0 := by
      refine Subtype.ext ?_
      show restrictTo deg γ (z : G → R) = _
      rw [restrictTo_of_supportedIn hz]
      split_ifs <;> rfl
    rw [hval]
    split_ifs <;> rfl
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun γ => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro c hc hc'
    have h0 : (⨆ (δ) (_ : δ ≠ γ), classesIn d deg δ) ≤ ker (Q γ) :=
      iSup₂_le fun δ hδ v hv => by
        rw [LinearMap.mem_ker, hQ γ δ v hv, if_neg (Ne.symm hδ)]
    have h1 := hQ γ γ c hc
    rw [if_pos rfl, LinearMap.mem_ker.1 (h0 hc')] at h1
    exact h1.symm
  · rw [eq_top_iff]
    rintro c -
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hz : z = ∑ δ ∈ Finset.univ.image deg,
        (⟨restrictTo deg δ (z : G → R), hker δ z⟩ : ker d) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum, sum_restrictTo]
    rw [hz, show (Submodule.Quotient.mk (∑ δ ∈ Finset.univ.image deg,
        (⟨restrictTo deg δ (z : G → R), hker δ z⟩ : ker d)) :
          ker d ⧸ (range d).submoduleOf (ker d)) = _ from map_sum (Submodule.mkQ _) _ _]
    exact Submodule.sum_mem _ fun δ _ => Submodule.mem_iSup_of_mem δ
      (mem_classesIn_iff.2 ⟨_, supportedIn_restrictTo deg δ _, rfl⟩)

omit [DecidableEq ι] in
/-- An equivalence of homologies maps the classes of homogeneous cycles of each degree onto those
of the same degree, and intertwines the operators. -/
theorem HomologyEquivOver.exists_linearEquiv_classesIn {G' J : Type*} [Fintype G']
    {T : J → (G → R) →ₗ[R] (G → R)} {d' : (G' → R) →ₗ[R] (G' → R)} {deg' : G' → ι}
    {T' : J → (G' → R) →ₗ[R] (G' → R)} (h : HomologyEquivOver d deg T d' deg' T') :
    ∃ Φ : (ker d ⧸ (range d).submoduleOf (ker d)) ≃ₗ[R]
        (ker d' ⧸ (range d').submoduleOf (ker d')),
      (∀ γ, (classesIn d deg γ).map Φ.toLinearMap = classesIn d' deg' γ) ∧
      ∀ (j : J) (z : ker d) (y : ker d') (hz : d (T j z) = 0) (hy : d' (T' j y) = 0),
        (∀ a, T' j (d' a) ∈ range d') → Φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk y →
          Φ (Submodule.Quotient.mk ⟨T j z, hz⟩) = Submodule.Quotient.mk ⟨T' j y, hy⟩ := by
  obtain ⟨Φ, hΦ, hT⟩ := h.exists_linearEquiv
  refine ⟨Φ, fun γ => Submodule.ext fun c => ?_, hT⟩
  rw [Submodule.mem_map_equiv, mem_classesIn_iff, mem_classesIn_iff, hΦ,
    LinearEquiv.apply_symm_apply]

end Cancellation
