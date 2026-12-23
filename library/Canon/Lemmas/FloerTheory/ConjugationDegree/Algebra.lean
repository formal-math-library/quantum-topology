/-
Maps homotopic to homogeneous ones.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.Involutive.HomogeneousHomotopy
import Canon.Lemmas.HeegaardFloer.Involutive.LocalEquivalence

/-!
# Maps homotopic to homogeneous ones

On complexes over `F[U]` with graded bases, differentials of degree `-1` and variables of degree
`-2`, the maps homotopic to a homogeneous one are closed under composition and under homotopy
inverse, by taking parts of one degree.  A map of this kind whose square is homotopic to the
identity is homotopic to one of degree zero: for a degree `k ≠ 0` the part of degree one of the
homotopy contracts the complex.

## Main definitions

* `FloerTheory.ConjugationDegree.IsHomotopicToHomogeneous`: homotopic to a homogeneous map.

## Main results

* `FloerTheory.ConjugationDegree.IsHomotopicToHomogeneous.homotopyInverse`: homotopy inverses.
* `FloerTheory.ConjugationDegree.exists_homotopic_isHomogeneous_zero`: homotopy involutions.
-/

open KnotFloer (IsHomogeneous)
open FloerAnalysis HeegaardFloer.Involutive.LocalMap

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {P Q R : Type*} {gr : P → ℤ} {gr' : Q → ℤ} {gr'' : R → ℤ}
  {U δ : Module.End (ZMod 2) (P →₀ ZMod 2)} {U' δ' : Module.End (ZMod 2) (Q →₀ ZMod 2)}
  {U'' δ'' : Module.End (ZMod 2) (R →₀ ZMod 2)}
  {φ : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}

/-- The map is equivariantly homotopic to a homogeneous map. -/
def IsHomotopicToHomogeneous (gr : P → ℤ) (gr' : Q → ℤ)
    (U δ : Module.End (ZMod 2) (P →₀ ZMod 2)) (U' δ' : Module.End (ZMod 2) (Q →₀ ZMod 2))
    (φ : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) : Prop :=
  ∃ (k : ℤ) (ψ : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)),
    IsHomogeneous gr gr' k ψ ∧ AreEquivariantlyHomotopic U δ U' δ' φ ψ

/-- A homogeneous equivariant chain map is one of these. -/
theorem IsHomotopicToHomogeneous.of_isHomogeneous {k : ℤ}
    (hc : IsEquivariantChainMap U δ U' δ' φ) (h : IsHomogeneous gr gr' k φ) :
    IsHomotopicToHomogeneous gr gr' U δ U' δ' φ :=
  ⟨k, φ, h, hc.homotopic⟩

/-- The class is one up to homotopy. -/
theorem IsHomotopicToHomogeneous.of_homotopic {φ' : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}
    (e : AreEquivariantlyHomotopic U δ U' δ' φ φ')
    (h : IsHomotopicToHomogeneous gr gr' U δ U' δ' φ') :
    IsHomotopicToHomogeneous gr gr' U δ U' δ' φ :=
  let ⟨k, ψ, hψ, e'⟩ := h
  ⟨k, ψ, hψ, e.trans e'⟩

/-- Composites of these maps are of the kind. -/
theorem IsHomotopicToHomogeneous.comp {φ' : (Q →₀ ZMod 2) →ₗ[ZMod 2] (R →₀ ZMod 2)}
    (h' : IsHomotopicToHomogeneous gr' gr'' U' δ' U'' δ'' φ')
    (h : IsHomotopicToHomogeneous gr gr' U δ U' δ' φ) :
    IsHomotopicToHomogeneous gr gr'' U δ U'' δ'' (φ' ∘ₗ φ) :=
  let ⟨k', ψ', hψ', e'⟩ := h'
  let ⟨k, ψ, hψ, e⟩ := h
  ⟨k + k', ψ' ∘ₗ ψ, isHomogeneous_comp hψ hψ', e'.comp e⟩

/-- The part of one degree of a difference. -/
theorem degreePart_sub {d : ℤ} (K L : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) :
    degreePart gr gr' d (K - L) = degreePart gr gr' d K - degreePart gr gr' d L := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply, degreePart_single,
    Finsupp.filter_sub]

/-- A homogeneous map has no part of another degree. -/
theorem degreePart_eq_zero {k d : ℤ} {K : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}
    (hK : IsHomogeneous gr gr' k K) (hd : d ≠ k) : degreePart gr gr' d K = 0 := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, degreePart_single, LinearMap.zero_apply]
  refine (Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_
  by_contra hne
  exact hd (by have := hK p q (Finsupp.mem_support_iff.2 hne); omega)

/-- The parts of an equivariant chain map are equivariant chain maps. -/
theorem isEquivariantChainMap_degreePart (hU : IsHomogeneous gr gr (-2) U)
    (hU' : IsHomogeneous gr' gr' (-2) U') (hδ : IsHomogeneous gr gr (-1) δ)
    (hδ' : IsHomogeneous gr' gr' (-1) δ') (d : ℤ) (h : IsEquivariantChainMap U δ U' δ' φ) :
    IsEquivariantChainMap U δ U' δ' (degreePart gr gr' d φ) :=
  ⟨by rw [← degreePart_comp_right hU, ← degreePart_comp_left hU', h.1, add_comm],
    by rw [← degreePart_comp_right hδ, ← degreePart_comp_left hδ', h.2, add_comm]⟩

/-- A homotopy to the identity has a part of degree zero. -/
theorem homotopic_degreePart_id (hU : IsHomogeneous gr gr (-2) U) (hδ : IsHomogeneous gr gr (-1) δ)
    {F : (P →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    (h : AreEquivariantlyHomotopic U δ U δ F LinearMap.id) :
    AreEquivariantlyHomotopic U δ U δ (degreePart gr gr 0 F) LinearMap.id := by
  obtain ⟨hF, hi, H, hHU, hH⟩ := h
  refine ⟨isEquivariantChainMap_degreePart hU hU hδ hδ 0 hF, hi, degreePart gr gr 1 H, ?_, ?_⟩
  · rw [← degreePart_comp_right hU, ← degreePart_comp_left hU, hHU, add_comm]
  · rw [← degreePart_comp_right hδ, ← degreePart_comp_left hδ, add_comm (-1 : ℤ) 1,
      ← degreePart_add, ← hH, show (1 : ℤ) + -1 = 0 from rfl, degreePart_sub,
      degreePart_eq_self (isHomogeneous_id gr)]

/-- **Homotopy inverses** of these maps are of the kind. -/
theorem IsHomotopicToHomogeneous.homotopyInverse (hU : IsHomogeneous gr gr (-2) U)
    (hU' : IsHomogeneous gr' gr' (-2) U') (hδ : IsHomogeneous gr gr (-1) δ)
    (hδ' : IsHomogeneous gr' gr' (-1) δ') {g : (Q →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    (hg : IsEquivariantHomotopyInverse U δ U' δ' φ g)
    (h : IsHomotopicToHomogeneous gr gr' U δ U' δ' φ) :
    IsHomotopicToHomogeneous gr' gr U' δ' U δ g := by
  obtain ⟨k, ψ, hψ, e⟩ := h
  obtain ⟨-, hgc, hgφ, hφg⟩ := hg
  have hψg : AreEquivariantlyHomotopic U' δ' U' δ' (ψ ∘ₗ g) LinearMap.id :=
    (e.symm.comp_right hgc).trans hφg
  have hgψ := homotopic_degreePart_id hU hδ ((e.symm.comp_left hgc).trans hgφ)
  set g' := degreePart gr' gr (-k) g
  have hg' : IsEquivariantChainMap U' δ' U δ g' :=
    isEquivariantChainMap_degreePart hU' hU hδ' hδ (-k) hgc
  rw [show (0 : ℤ) = k + -k by omega, degreePart_comp_right hψ g] at hgψ
  refine ⟨-k, g', isHomogeneous_degreePart g,
    (AreEquivariantlyHomotopic.trans (ψ := (g' ∘ₗ ψ) ∘ₗ g) ?_ ?_).symm⟩
  · simpa only [LinearMap.comp_id, LinearMap.comp_assoc] using hψg.symm.comp_left hg'
  · simpa only [LinearMap.id_comp] using hgψ.comp_right hgc

/-- **A homotopy involution of the kind is homotopic to a map of degree zero.** -/
theorem exists_homotopic_isHomogeneous_zero {ι : Module.End (ZMod 2) (P →₀ ZMod 2)}
    (hU : IsHomogeneous gr gr (-2) U) (hδ : IsHomogeneous gr gr (-1) δ)
    (hι : AreEquivariantlyHomotopic U δ U δ (ι ∘ₗ ι) LinearMap.id)
    (h : IsHomotopicToHomogeneous gr gr U δ U δ ι) :
    ∃ ψ, IsHomogeneous gr gr 0 ψ ∧ AreEquivariantlyHomotopic U δ U δ ι ψ := by
  obtain ⟨k, ψ, hψ, e⟩ := h
  by_cases hk : k = 0
  · exact ⟨ψ, hk ▸ hψ, e⟩
  have h0 := homotopic_degreePart_id hU hδ ((e.symm.comp e.symm).trans hι)
  rw [degreePart_eq_zero (isHomogeneous_comp hψ hψ) (by omega)] at h0
  refine ⟨0, fun p q hq => absurd hq (by simp), ?_⟩
  simpa only [LinearMap.id_comp, LinearMap.zero_comp] using h0.symm.comp_right e.1

end FloerTheory.ConjugationDegree
