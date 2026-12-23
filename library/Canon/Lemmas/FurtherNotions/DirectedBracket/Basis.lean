/-
The relative skein module of directed framed points in a bundle of intervals.
-/
import Canon.Lemmas.FurtherNotions.DirectedBracket.Equiv

/-!
# The relative skein module of directed framed points in a bundle of intervals

In an oriented bundle of intervals over a surface with boundary the skein module of all links of
directed bands is free, with a basis of framings of relative multicurves in the zero section.  It is
the skein module of the family of the relative framed links that respect the directions of the
framed points, which are transverse to the boundary.

## Main results

* `FurtherNotions.DirectedBracket.exists_linearEquiv`: the two modules of a manifold.
* `FurtherNotions.DirectedBracket.free_and_basis`: Theorem 3.10 (a) of Przytycki, in the words of its
  statement.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace FurtherNotions.DirectedBracket

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The relative skein module of directed framed points of a manifold** is the skein module of all
links of directed bands, whatever their contact with the boundary. -/
theorem exists_linearEquiv [FiniteDimensional ℝ E] (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : FamilySkeinModule o univ ξ R A {K | IsDirectedRelLink I univ ξ K} ≃ₗ[R]
        Directed.RelSkeinModule o univ ξ R A,
      ∀ L, IsDirectedRelLink I univ ξ L →
        e (FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L) =
          Directed.RelSkeinModule.mk o univ ξ R A L :=
  have hK : IsCompact (⋃ i, ξ i '' Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn
  (TransverseEnds.isPushable_univ hK).exists_linearEquiv hξ
    (fun i t ht => mem_iUnion.2 ⟨i, t, ht, rfl⟩) o R A

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **The relative skein module of directed framed points in a bundle of intervals.**  Let `W` be an
oriented bundle of intervals with zero section `s` over a surface `F` every component of which meets
the boundary.  For all directed framed points on the boundary of `W` the skein module of the links
that respect the directions is free.  If the centres of the framed points lie on the zero section
over the boundary of `F`, the classes of any framings of the copies in the zero section of one
smooth relative multicurve in each isotopy class form a basis. -/
theorem free_and_basis (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    (A : Rˣ) (hξ : IsFramedPoints I univ ξ) :
    Module.Free R (FamilySkeinModule o univ ξ R A {K | IsDirectedRelLink I univ ξ K}) ∧
      ((∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) →
        ∀ L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W,
          (∀ c, ∃ C ∈ c, IsRelFramingOf I univ ξ (L c) (s '' C)) →
          LinearIndependent R (fun c =>
            FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} (L c)) ∧
          Submodule.span R (range fun c =>
            FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} (L c)) = ⊤) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hI
  obtain ⟨e, he⟩ := exists_linearEquiv hξ o R A
  obtain ⟨hfree, hbasis⟩ := LinkDirections.free_and_basis hI o hps hF R A hξ
  refine ⟨.of_equiv e.symm, fun hc L hL => ?_⟩
  have hmk : (fun c =>
      FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} (L c)) =
      e.symm ∘ fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c) := funext fun c => by
    obtain ⟨C, -, hlink, n, m, b, a, hp, hab, -⟩ := hL c
    exact (e.symm_apply_eq.2 (he _ ⟨hlink, n, m, b, a, hp, hab⟩).symm).symm
  obtain ⟨hli, hsp⟩ := hbasis hc L fun c => by
    obtain ⟨C, hC, -, n, m, b, a, hp, hab, h⟩ := hL c
    exact ⟨C, hC, ⟨n, m, b, a, hp, hab⟩, n, m, b, a, hp, hab, h⟩
  rw [hmk]
  refine ⟨hli.map' e.symm.toLinearMap e.symm.ker, ?_⟩
  rw [range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span, hsp, Submodule.map_top,
    LinearEquiv.range]

end FurtherNotions.DirectedBracket
