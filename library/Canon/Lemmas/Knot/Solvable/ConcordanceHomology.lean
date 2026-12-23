/-
The homology of a space glued from the shell of a concordance and a solid torus times an interval.
-/
import Canon.Lemmas.Knot.Solvable.ConcordanceShellHomology

/-!
# The homology of the cobordism of a concordance

A space covered by two open sets, the shell without the cylinder and a solid torus times the
interval, has at each end a subspace covered by the end of the shell and a solid torus. The
inclusion is a map of covers and a homotopy equivalence on the solid tori and on the intersections,
so it is bijective on homology.

## Main results

* `Knot.CylinderTubes.bijective_homology_end`: either end includes bijectively on homology.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function SingularHomology
open scoped unitInterval

noncomputable section

namespace Knot

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- A slice of a product with the interval is bijective on homology. -/
theorem bijective_slice (D : Type) [TopologicalSpace D] (ε : I) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom
      (⟨fun x => (x.1, ε, x.2), by fun_prop⟩ : C(Circle × D, Circle × I × D)))) := by
  refine bijective_map_of_homotopyInverse M _ ⟨fun x => (x.1, x.2.2), by fun_prop⟩
    (ContinuousMap.Homotopic.refl _) ?_ k
  refine ⟨⟨⟨fun r => (r.2.1, ⟨(1 - (r.1 : ℝ)) * ε + r.1 * (r.2.2.1 : ℝ),
    convex_Icc (0 : ℝ) 1 ε.2 r.2.2.1.2 (sub_nonneg.2 r.1.2.2) r.1.2.1 (by ring)⟩, r.2.2.2),
    by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩
  · show (x.1, _, x.2.2) = (x.1, ε, x.2.2)
    simp
  · show (x.1, _, x.2.2) = x
    simp

/-- A subspace that meets a product with the interval in a slice has there the homology of the
product. -/
theorem bijective_of_slice {D V N : Type} [TopologicalSpace D] [TopologicalSpace V]
    [TopologicalSpace N] {j : C(N, V)} (hj : IsEmbedding j) {κ : Circle × I × D → V}
    (hκ : IsEmbedding κ) (ε : I) {S' : Set V} (hS' : S' = range κ) {S : Set N}
    (hmaps : MapsTo j S S') (hSslice : j '' S = range fun x : Circle × D => κ (x.1, ε, x.2))
    (k : ℕ) : Bijective (subspaceHomologyMap M j hmaps k) := by
  subst hS'
  have hsl : IsEmbedding fun x : Circle × D => κ (x.1, ε, x.2) :=
    hκ.comp (.of_leftInverse (f := fun x : Circle × I × D => (x.1, x.2.2))
      (g := fun x : Circle × D => (x.1, ε, x.2)) (fun x => rfl) (by fun_prop) (by fun_prop))
  let e : ↥S ≃ₜ Circle × D :=
    (hj.homeomorphImage S).trans ((Homeomorph.setCongr hSslice).trans hsl.toHomeomorph.symm)
  refine bijective_map_of_conj M _ _ e hκ.toHomeomorph.symm (fun x => ?_)
    (fun k => bijective_slice M D ε k) k
  refine (hκ.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)).symm
  show j x.1 = κ ((e x).1, ε, (e x).2)
  exact (congrArg Subtype.val (hsl.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr hSslice (hj.homeomorphImage S x)))).symm

namespace CylinderTubes

variable {p q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- **The ends of the cobordism are bijective on homology.** Let a space `V` be covered by open
copies of the shell without the cylinder and of a solid torus times the interval that meet in the
latter without its core, and let `j` embed a space onto the union of the two ends at one level. -/
theorem bijective_homology_end {a b : ℝ} (h : T.IsHeights a b) {V N : Type}
    [TopologicalSpace V] [TopologicalSpace N] (φ : C(↥(T.shell a b), V))
    (ψ : C(Circle × I × ↥(ball (0 : ℂ) 1), V)) (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ)
    (hcov : range φ ∪ range ψ = univ) (hmeet : ∀ x, ψ x ∈ range φ ↔ (x.2.2 : ℂ) ≠ 0) {ε : I}
    {c : ℝ} (hend : ε = 0 ∧ c = a ∨ ε = 1 ∧ c = b)
    (hlevel : ∀ x y, ψ x = φ y → (x.2.1 = ε ↔ logNorm y.1 = c)) (j : C(N, V)) (hj : IsEmbedding j)
    (hrange : range j = φ '' {y | logNorm y.1 = c} ∪
      range fun x : Circle × ↥(ball (0 : ℂ) 1) => ψ (x.1, ε, x.2)) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom j)) := by
  obtain ⟨u, s, he⟩ : ∃ u s, IsEnd a b c u s := by
    rcases hend with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨0, -1, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨1, 1, Or.inr ⟨rfl, rfl, rfl⟩⟩]
  -- the two ends
  have hB : j '' (j ⁻¹' range ψ) =
      range fun x : Circle × ↥(ball (0 : ℂ) 1) => ψ (x.1, ε, x.2) := by
    rw [image_preimage_eq_inter_range, hrange]
    ext v
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy, hyx⟩ | ⟨z, hz⟩⟩
      · obtain ⟨x₁, x₂, x₃⟩ := x
        obtain rfl : x₂ = ε := (hlevel _ y hyx.symm).2 hy
        exact ⟨(x₁, x₃), rfl⟩
      · exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨_, rfl⟩, Or.inr ⟨z, rfl⟩⟩
  have hA : j '' (j ⁻¹' range φ) = φ '' {y | logNorm y.1 = c} := by
    rw [image_preimage_eq_inter_range, hrange]
    ext v
    constructor
    · rintro ⟨⟨y, rfl⟩, hy | ⟨z, hz⟩⟩
      · exact hy
      · exact ⟨y, (hlevel _ y hz).1 rfl, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, Or.inl ⟨y, hy, rfl⟩⟩
  refine bijective_map_of_openCover M j (A := j ⁻¹' range φ) (B := j ⁻¹' range ψ)
    (mapsTo_preimage j _) (mapsTo_preimage j _) (hφ.isOpen_range.preimage j.continuous)
    (hψ.isOpen_range.preimage j.continuous) hφ.isOpen_range hψ.isOpen_range
    (by rw [← preimage_union, hcov, preimage_univ]) hcov ?_ ?_
    (bijective_of_slice M hj hψ.isEmbedding ε rfl _ hB) k
  · -- the intersection
    let D := {w : ↥(ball (0 : ℂ) 1) // (w : ℂ) ≠ 0}
    let κ : Circle × I × D → V := fun x => ψ (x.1, x.2.1, x.2.2.1)
    have hκ : IsEmbedding κ :=
      hψ.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap .subtypeVal))
    refine bijective_of_slice M hj hκ ε ?_ _ ?_
    · ext v
      constructor
      · rintro ⟨hv, x, rfl⟩
        exact ⟨(x.1, x.2.1, ⟨x.2.2, (hmeet x).1 hv⟩), rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(hmeet _).2 x.2.2.2, _, rfl⟩
    · rw [image_inter hj.injective, hB, hA]
      ext v
      constructor
      · rintro ⟨⟨y, -, rfl⟩, z, hz⟩
        exact ⟨(z.1, ⟨z.2, (hmeet _).1 ⟨y, hz.symm⟩⟩), hz⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨y, hy⟩ := (hmeet (z.1, ε, z.2.1)).2 z.2.2
        exact ⟨⟨y, (hlevel _ y hy.symm).1 rfl, hy⟩, (z.1, z.2.1), rfl⟩
  · -- the shell
    intro k
    let e : ↥(j ⁻¹' range φ) ≃ₜ {y : ↥(T.shell a b) // logNorm y.1 = c} :=
      (hj.homeomorphImage _).trans ((Homeomorph.setCongr hA).trans
        (hφ.isEmbedding.homeomorphImage _).symm)
    refine bijective_map_of_conj M _ _ e hφ.isEmbedding.toHomeomorph.symm (fun x => ?_)
      (fun k => T.bijective_homology_end_shell M h he k) k
    refine (hφ.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)).symm
    show j x.1 = φ (e x).1
    exact (congrArg Subtype.val ((hφ.isEmbedding.homeomorphImage _).apply_symm_apply
      (Homeomorph.setCongr hA (hj.homeomorphImage _ x)))).symm

end CylinderTubes

end Knot
