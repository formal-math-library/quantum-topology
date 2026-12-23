import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Smooth families over the points of a compact set

A family of maps is smooth if its coordinates are, and a family over the points of a manifold can be
read on the image of a compact set under an embedding.

## Main results

* `CobordismSingularities.exists_continuousOn_leftInverse`: the embedding has, near a point, a
  continuous left inverse.
* `CobordismSingularities.IsSmoothFamily.of_forall_apply`: smoothness in coordinates.
-/

open Set Function

open scoped ContDiff Topology

namespace CobordismSingularities

/-- A continuous map that is injective on a compact set of a manifold has a continuous left inverse
on it, near each of its points. -/
theorem exists_continuousOn_leftInverse {d : ℕ} {A Y : Type*} [TopologicalSpace A] [T2Space A]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [TopologicalSpace Y] [T2Space Y] [NormalSpace Y]
    {f : A → Y} (hf : Continuous f) {K : Set A} (hK : IsCompact K) (hinj : InjOn f K) {a : A}
    (ha : a ∈ K) {U : Set A} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ (V : Set Y) (σ : Y → A), IsOpen V ∧ f a ∈ V ∧ ContinuousOn σ V ∧ MapsTo σ V U ∧
      ∀ x ∈ K, f x ∈ V → σ (f x) = x := by
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) A
  have : TietzeExtension (EuclideanSpace ℝ (Fin d)) := TietzeExtension.of_tvs ℝ
  set φ := chartAt (EuclideanSpace ℝ (Fin d)) a
  obtain ⟨Z, hZ, hZφ, hZc⟩ := local_compact_nhds (φ.open_source.mem_nhds (mem_chart_source _ a))
  have hc : IsCompact (K ∩ Z) := hK.inter hZc
  have := isCompact_iff_compactSpace.1 hc
  have he : Topology.IsClosedEmbedding fun x : ↥(K ∩ Z) => f x :=
    (hf.comp continuous_subtype_val).isClosedEmbedding fun x y h =>
      Subtype.ext (hinj x.2.1 y.2.1 h)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he ⟨fun x : ↥(K ∩ Z) => φ x,
    φ.continuousOn.comp_continuous continuous_subtype_val fun x => hZφ x.2.2⟩
  have hg' : ∀ x ∈ K ∩ Z, g (f x) = φ x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  refine ⟨g ⁻¹' (φ.target ∩ φ.symm ⁻¹' U) \ f '' (K \ interior Z), φ.symm ∘ g,
    ((φ.isOpen_inter_preimage_symm hU).preimage g.continuous).sdiff
      ((hK.diff isOpen_interior).image hf).isClosed, ⟨?_, ?_⟩, ?_, fun y hy => hy.1.2, ?_⟩
  · have haZ := mem_of_mem_nhds hZ
    show g (f a) ∈ φ.target ∩ φ.symm ⁻¹' U
    rw [hg' a ⟨ha, haZ⟩]
    refine ⟨φ.map_source (hZφ haZ), ?_⟩
    rwa [mem_preimage, φ.left_inv (hZφ haZ)]
  · rintro ⟨x, ⟨hx, hxZ⟩, hfx⟩
    rw [hinj hx ha hfx] at hxZ
    exact hxZ (mem_interior_iff_mem_nhds.2 hZ)
  · exact φ.continuousOn_symm.comp g.continuous.continuousOn fun y hy => hy.1.1
  · intro x hx hV
    have hxZ : x ∈ Z := by
      by_contra h
      exact hV.2 ⟨x, ⟨hx, fun h' => h (interior_subset h')⟩, rfl⟩
    rw [comp_apply, hg' x ⟨hx, hxZ⟩, φ.left_inv (hZφ hxZ)]

namespace IsSmoothFamily

variable {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
  {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)}

/-- A family of maps is smooth if its coordinates are. -/
theorem of_forall_apply (h : ∀ p, IsSmoothFamily U fun a e (_ : Fin 1) => Ψ a e p) :
    IsSmoothFamily U Ψ := by
  classical
  have hsum : ∀ s : Finset (Fin r'),
      IsSmoothFamily U fun a e => ∑ p ∈ s, (Pi.single p (Ψ a e p) : Fin r' → ℝ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using of_contDiff contDiff_const
    | insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact ((h p).comp_left ((ContinuousLinearMap.single ℝ (fun _ : Fin r' => ℝ) p).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))).add ih
  have := hsum Finset.univ
  simpa only [Finset.univ_sum_single] using this

end IsSmoothFamily

end CobordismSingularities
