/-
The core of a leaf, and loops in a chart of a 3-manifold which misses a knot.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.ExtendOne
import Canon.Manifold3.FiniteType
import Mathlib.Analysis.Convex.Contractible

/-!
# The core of a leaf and loops in a chart which misses a knot

The core circle of a leaf lies in the leaf.  The second component of a link of two components is
null-homologous in the complement of the first one when it lies in the image of an injective map of
`ℝ × ℂ` which misses the first one.

## Main results

* `FurtherTheory.NullMove.core_mem_stdAnnulus`: the core in the standard annulus.
* `FurtherTheory.NullMove.linkingHomology_eq_one_of_range`: a loop in a chart off the knot.
-/

open scoped Manifold ContDiff

namespace FurtherTheory.NullMove

/-- A point of the core circle of a leaf lies in the standard annulus. -/
theorem core_mem_stdAnnulus (t : ℝ) :
    ((0 : ℝ), (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∈ Clasper.stdAnnulus := by
  have hn : ‖(3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 3 / 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  refine ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
  · rw [hn]; norm_num
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, Clasper.norm_slotDir, hn]
    norm_num
  · show 1 / 2 ≤ _
    rw [hn]; norm_num

/-- A loop in a chart which misses a knot is null-homologous in the complement of the knot. -/
theorem linkingHomology_eq_one_of_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {j : ℝ × ℂ → M}
    (hj : Continuous j) (hinj : Function.Injective j) (hK : ∀ x, j x ∉ K.carrier)
    (L : Knot.Link (𝓡 3) M 2) (h0 : ∀ t, L 0 t = K 0 t) (h1 : ∀ t, L 1 t ∈ Set.range j) :
    Manifold3.linkingHomology L (show (0 : Fin 2) ≠ 1 by decide) = 1 := by
  have hav : ∀ x, j x ∈ (Set.range (L 0))ᶜ := fun x ⟨t, ht⟩ =>
    hK x (Set.mem_iUnion.2 ⟨0, t, ((h0 t).symm.trans ht)⟩)
  let φ : C(ℝ × ℂ, ↥(Set.range (L 0))ᶜ) := ⟨fun x => ⟨j x, hav x⟩, hj.subtype_mk _⟩
  choose c hc using h1
  have he : Topology.IsEmbedding j :=
    ((Clasper.isOpenEmbedding_domRestrict_of_injOn isOpen_univ hj.continuousOn hinj.injOn).comp
      (Homeomorph.Set.univ (ℝ × ℂ)).symm.isOpenEmbedding).isEmbedding
  have hcc : Continuous c := by
    rw [he.continuous_iff, show j ∘ c = L 1 from funext hc]
    exact (L.contMDiff 1).continuous
  let p : Path (c 0) (c 0) :=
    { toFun := fun s => c (2 * Real.pi * s)
      continuous_toFun := hcc.comp (by fun_prop)
      source' := by simp
      target' := by
        refine hinj ?_
        rw [hc, hc]
        simpa using L.periodic 1 0 }
  have hp : p.Homotopic (Path.refl (c 0)) := SimplyConnectedSpace.paths_homotopic _ _
  have hb : Manifold3.linkingBase L (show (0 : Fin 2) ≠ 1 by decide) = φ (c 0) :=
    Subtype.ext (hc 0).symm
  have heq : Manifold3.componentLoop L (show (0 : Fin 2) ≠ 1 by decide) =
      (p.map φ.continuous).cast hb hb := by
    ext s
    exact (hc _).symm
  have : (Manifold3.componentLoop L (show (0 : Fin 2) ≠ 1 by decide)).Homotopic (Path.refl _) := by
    rw [heq]
    obtain ⟨F⟩ := hp.map φ
    exact ⟨(F.pathCast hb hb).cast rfl (Path.ext (funext fun _ => hb.symm))⟩
  rw [Manifold3.linkingHomology, Path.Homotopic.Quotient.eq.2 this]
  exact map_one _

end FurtherTheory.NullMove
