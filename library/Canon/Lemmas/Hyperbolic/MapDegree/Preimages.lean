/-
The class of a singular tetrahedron that takes a value at finitely many points.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalClass
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.DegreeCovering

/-!
# Local classes and preimages

A singular tetrahedron that takes a value at finitely many interior points only, near each of which
it is injective, has in the local homology at this value the sum of the classes carried there.

## Main results

* `Hyperbolic.map_eq_sum_of_carries`: the case of a class along finitely many points of `ℝ³`.
* `Hyperbolic.relativeClass_single_eq_sum`: the class of the singular tetrahedron.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree
  SingularSubdivision Finsupp CategoryTheory

namespace Hyperbolic

/-- **A class along finitely many points** of `ℝ³`, at each of which it is the same multiple of the
standard class, goes to the sum of the carried classes under a map that takes a value at these
points only. -/
theorem map_eq_sum_of_carries {N : Type} [TopologicalSpace N] (G : C(E3, N)) {y : N}
    {P : Finset E3} (hG : MapsTo G (P : Set E3)ᶜ ({y}ᶜ : Set N)) {a : E3 → ℤ} {μ : ClassFamily 3 N}
    (h : ∀ u ∈ P, G u = y ∧ Carries stdClass (a u • μ) G u) {c : ℤ}
    (α : homologyAlong ℤ (P : Set E3) 3)
    (hα : ∀ u (hu : u ∈ (P : Set E3)),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hu) 3).hom α = c • stdClass u) :
    (relativeHomology.map ℤ G (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hG 3).hom α =
      (c * ∑ u ∈ P, a u) • μ y := by
  classical
  let push : homologyAlong ℤ (P : Set E3) 3 →ₗ[ℤ] homologyAlong ℤ ({y} : Set N) 3 :=
    (relativeHomology.map ℤ G (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hG 3).hom
  have hpiece : ∀ u ∈ P, ∃ δ : homologyAlong ℤ (P : Set E3) 3,
      (∀ v (hv : v ∈ (P : Set E3)), (homologyAlong.restrict ℤ (singleton_subset_iff.2 hv) 3).hom δ =
        if v = u then stdClass v else 0) ∧ push δ = a u • μ y := by
    intro u hu
    obtain ⟨rfl, hc⟩ := h u hu
    obtain ⟨U, hU, ⟨u', huU⟩, hu', hfc, hfi, -, -, -⟩ := id hc
    change u' = u at hu'
    subst hu'
    set W : Set E3 := U ∩ (↑(P.erase u'))ᶜ
    have hW : IsOpen W := hU.inter (P.erase u').finite_toSet.isClosed.isOpen_compl
    have hPW : ∀ v ∈ W, v ∈ P → v = u' := fun v hv hvP => by
      by_contra hne
      exact hv.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hvP⟩))
    let p : W := ⟨u', huU, fun h => (Finset.notMem_erase u' P) (Finset.mem_coe.1 h)⟩
    let ι : C(W, E3) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsOpenEmbedding ι := hW.isOpenEmbedding_subtypeVal
    obtain ⟨w, hw⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : W → E3) hι p 3).2 (stdClass u')
    have hmP : MapsTo ι ({p}ᶜ : Set W) (P : Set E3)ᶜ := fun v hv h =>
      hv (Subtype.ext (hPW v v.2 h))
    let δ : homologyAlong ℤ (P : Set E3) 3 := (relativeHomology.map ℤ ι (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) hmP 3).hom w
    have hδ : ∀ v (hv : v ∈ (P : Set E3)) (hmv : MapsTo ι ({p}ᶜ : Set W) ({v}ᶜ : Set E3)),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hv) 3).hom δ =
          (relativeHomology.map ℤ ι (subset_univ _) (subset_univ ({v}ᶜ : Set E3)) (mapsTo_univ _ _)
            hmv 3).hom w :=
      fun v hv hmv => (congrArg (fun φ => φ.hom w) (relativeHomology.map_comp ℤ ι
        (ContinuousMap.id E3) (subset_univ _) (subset_univ (P : Set E3)ᶜ) (subset_univ _)
        (mapsTo_univ _ _) hmP (mapsTo_univ _ _)
        (fun _ h => compl_subset_compl.2 (singleton_subset_iff.2 hv) h) 3)).symm
    refine ⟨δ, fun v hv => ?_, ?_⟩
    · split_ifs with hvu
      · subst hvu
        exact (hδ v hv fun x hx h => hx (Subtype.ext h)).trans hw
      · have hv' : v ∉ range ι := by
          rintro ⟨x, rfl⟩
          exact hvu (hPW x x.2 hv)
        rw [hδ v hv fun x _ h => hv' ⟨x, h⟩]
        exact relativeHomology.map_compl_singleton_eq_zero_of_notMem_range ι hv' _ w
    · have e := hc.map_eq hι (w := p) (G.continuous.comp continuous_subtype_val)
        (hfi.mono inter_subset_left).injective w hw
      refine Eq.trans ?_ e
      exact (congrArg (fun φ => φ.hom w) (relativeHomology.map_comp ℤ ι G (subset_univ _)
        (subset_univ (P : Set E3)ᶜ) (subset_univ _) (mapsTo_univ _ _) hmP (mapsTo_univ _ _) hG
          3)).symm
  choose! δ hδ hδa using hpiece
  have hsum : α = ∑ u ∈ P, c • δ u := by
    refine sub_eq_zero.1 ((vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
      (fun y => ?_) P.finite_toSet.isCompact).2 _ fun v hv => ?_)
    · obtain ⟨Φ, hΦ⟩ := (IsTopologicalManifold.of_chartedSpace_euclideanSpace
        (X := E3) (n := 3)).exists_halfSpace_chart y
      exact ⟨Φ.source, fun v => Φ v, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
    · rw [map_sub, map_sum, hα v hv, sub_eq_zero]
      refine (Finset.sum_eq_single v (fun u hu hne => ?_) fun h => (h hv).elim).trans ?_ |>.symm
      · rw [map_zsmul, hδ u hu v hv, if_neg hne.symm, zsmul_zero]
      · rw [map_zsmul, hδ v hv v hv, if_pos rfl]
  show push α = _
  rw [hsum, map_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun u hu => ?_).trans
    (map_sum (zmultiplesHom _ (μ y)) (fun u => c * a u) P).symm
  rw [map_zsmul, hδa u hu, smul_smul, zmultiplesHom_apply]

/-- **The class of a singular tetrahedron that takes a value at finitely many points**, all of them
interior and near each of which it carries the standard class to a multiple of the class `μ y`. -/
theorem relativeClass_single_eq_sum {N : Type} [TopologicalSpace N] (σ : C(Splx 3, N)) {y : N}
    {P : Finset E3} (hP : ∀ u ∈ P, u ∈ openSimplex)
    (hσ : ∀ x, σ x = y → ∃ u ∈ P, simplexRetract u = x) {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u) {a : E3 → ℤ} {μ : ClassFamily 3 N}
    (h : ∀ u ∈ P, σ (simplexRetract u) = y ∧
      Carries stdClass (a u • μ) (σ.comp simplexRetract) u) :
    relativeClass ({y}ᶜ : Set N) (single σ 1) = (c * ∑ u ∈ P, a u) • μ y := by
  have hG : MapsTo (σ.comp simplexRetract) (P : Set E3)ᶜ ({y}ᶜ : Set N) := fun v hv e => by
    obtain ⟨u, hu, hx⟩ := hσ _ (mem_singleton_iff.1 e)
    have hvu : v ≠ u := fun h => hv (h ▸ hu)
    exact mapsTo_simplexRetract (hP u hu) hvu hx.symm
  have hface : ∀ τ ∈ (sbdry E3 2 (single affineSimplex3 1)).support,
      range τ ⊆ (P : Set E3)ᶜ := fun τ hτ v hv hvP => notMem_range_face (hP v hvP) τ hτ hv rfl
  rw [← map_eq_sum_of_carries (σ.comp simplexRetract) hG h
    (relativeClass (P : Set E3)ᶜ (single affineSimplex3 1)) fun u hu =>
      (map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hu)) _ hface).trans
        (hc u (hP u hu)),
    map_relativeClass _ hG _ hface, push_single]
  congr 2
  exact ContinuousMap.ext fun x => congrArg σ (simplexRetract_affineSimplex3 x).symm

end Hyperbolic

end
