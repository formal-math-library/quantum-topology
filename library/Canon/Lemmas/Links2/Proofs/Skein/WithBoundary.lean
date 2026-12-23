/-
The Kauffman bracket skein modules of manifolds with boundary.
-/
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Lemmas.Links2.Proofs.Skein.LinkClass
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Skein.Module

/-!
# Skein modules of manifolds with boundary

In the proofs the Kauffman bracket skein module is spanned by the classes of closed curves with
vector fields, which may touch the boundary; officially it is spanned by the classes of unions of
annuli in the interior.  For every oriented three-manifold, with or without boundary and corners,
the bijection of the isotopy classes carries the skein relations to the skein relations.  So it
induces an isomorphism of the skein modules, which thickens the links in the interior.

## Main definitions and results

* `Published2.Links.SkeinBoundary.map_relations`: the skein relations agree.
* `Published2.Links.SkeinBoundary.moduleEquiv`: the skein modules are isomorphic.
* `Published2.Links.SkeinBoundary.moduleEquiv_mk`: the isomorphism thickens links.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.SkeinBoundary

open Skein.OtherBridge LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  (R : Type*) [CommRing R]

omit [SecondCountableTopology M] in
/-- The isomorphism of the free modules on the isotopy classes of framed links. -/
def freeEquiv : (Canon.LinkClass I M →₀ R) ≃ₗ[R] (Skein.LinkClass I M →₀ R) :=
  Finsupp.domLCongr (linkClassEquiv o hE)

omit [SecondCountableTopology M] in
/-- It thickens the links in the interior. -/
theorem freeEquiv_single {L : Canon.FramedLink I M} (hL : IsInterior L) (r : R) :
    freeEquiv o hE R (Finsupp.single (Canon.LinkClass.mk L) r) = Finsupp.single (linkClass L) r := by
  rw [freeEquiv, Finsupp.domLCongr_single, linkClassEquiv_mk o hE hL]

omit [SecondCountableTopology M] [T2Space M] in
/-- A link that agrees with a link in the interior outside an embedded ball is in the interior. -/
theorem isInterior_of_subset {o : Canon.ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Canon.Skein.IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : Canon.FramedLink I M}
    (hL : Canon.Skein.AgreesWith φ K S L) {L' : Canon.FramedLink I M} (hK : K ⊆ L'.support)
    (hL' : IsInterior L') : IsInterior L := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hL.2] at hx
  obtain hx | ⟨p, -, rfl⟩ := hx
  · exact hL' _ ⟨x, hK hx, rfl⟩
  · exact hφ.range_subset_interior ⟨p, rfl⟩

variable (A : Rˣ)

/-- **The skein relations agree**: the bijection of the isotopy classes of framed links carries the
submodule of the Kauffman bracket skein relations of the proofs onto the official one. -/
theorem map_relations :
    (Canon.Skein.relations o.toOther R A).map (freeEquiv o hE R).toLinearMap =
      Skein.skeinSubmodule o R A := by
  have key : ∀ (c : Skein.LinkClass I M) (r : R),
      r • Finsupp.single c (1 : R) = Finsupp.single c r :=
    fun c r => by rw [Finsupp.smul_single', mul_one]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)
  · rintro x (⟨L₀, LA₀, LB₀, h₀, rfl⟩ | ⟨L₀, L₀', h₀, rfl⟩)
    · obtain ⟨L, LA, LB, hL, hA, hB, hi, h⟩ := h₀.exists_interior
      have hi : IsInterior L := hi
      obtain ⟨φ, K, hφ, ha, haA, haB⟩ := id h
      have hK : K ⊆ L.support := ha.2 ▸ subset_union_left
      have hiA := isInterior_of_subset hφ haA hK hi
      have hiB := isInterior_of_subset hφ haB hK hi
      obtain ⟨P, P₀, P₁, e, e₀, e₁, hP⟩ := exists_isSkeinTriple_of_isKauffmanTriple o hi hiA hiB h
      show freeEquiv o hE R _ ∈ Skein.skeinSubmodule o R A
      rw [show Canon.LinkClass.mk L₀ = Canon.LinkClass.mk L from Quotient.sound hL,
        show Canon.LinkClass.mk LA₀ = Canon.LinkClass.mk LA from Quotient.sound hA,
        show Canon.LinkClass.mk LB₀ = Canon.LinkClass.mk LB from Quotient.sound hB, map_sub, map_sub,
        freeEquiv_single o hE R hi, freeEquiv_single o hE R hiA, freeEquiv_single o hE R hiB]
      refine Submodule.subset_span (Or.inl ⟨P, P₀, P₁, hP, ?_⟩)
      rw [← e, ← e₀, ← e₁]
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (key _ _).symm) (key _ _).symm
    · obtain ⟨L, L', hL, hL', hi, h⟩ := h₀.exists_interior
      have hi : IsInterior L := hi
      have hi' : IsInterior L' := by
        obtain ⟨φ, hφ, ha⟩ := id h
        exact isInterior_of_subset hφ ha subset_rfl hi
      obtain ⟨P, P', e, e', hP⟩ := exists_isTrivialUnion (o := o) hi h
      show freeEquiv o hE R _ ∈ Skein.skeinSubmodule o R A
      rw [show Canon.LinkClass.mk L₀ = Canon.LinkClass.mk L from Quotient.sound hL,
        show Canon.LinkClass.mk L₀' = Canon.LinkClass.mk L' from Quotient.sound hL', map_add,
        freeEquiv_single o hE R hi, freeEquiv_single o hE R hi']
      refine Submodule.subset_span (Or.inr ⟨P, P', hP, ?_⟩)
      rw [← e, ← e']
      exact congrArg₂ (· + ·) rfl (((key _ _).trans (congrArg _ (by rw [sq, sq]))).symm)
  · rintro x (⟨K, K₀, K₁, h, rfl⟩ | ⟨K, K', h, rfl⟩)
    · obtain ⟨L, LA, LB, hL, ⟨hi, hiA, hiB⟩, e, e₀, e₁⟩ :=
        exists_isKauffmanTriple_isInterior_of_isSkeinTriple o h
      refine ⟨_, Submodule.subset_span (Or.inl ⟨L, LA, LB, hL, rfl⟩), ?_⟩
      show freeEquiv o hE R _ = _
      rw [map_sub, map_sub, freeEquiv_single o hE R hi, freeEquiv_single o hE R hiA,
        freeEquiv_single o hE R hiB, ← e, ← e₀, ← e₁]
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (key _ _).symm) (key _ _).symm
    · obtain ⟨L, L', hL, e, e', hi, hi'⟩ := exists_isTrivialCircleExtension h
      refine ⟨_, Submodule.subset_span (Or.inr ⟨L, L', hL, rfl⟩), ?_⟩
      show freeEquiv o hE R _ = _
      rw [map_add, freeEquiv_single o hE R hi, freeEquiv_single o hE R hi', ← e, ← e']
      exact congrArg₂ (· + ·) rfl (((key _ _).trans (congrArg _ (by rw [sq, sq]))).symm)

/-- **The skein modules are isomorphic**, for every oriented three-manifold, with or without
boundary and corners. -/
def moduleEquiv : Canon.SkeinModule o.toOther R A ≃ₗ[R] Skein.SkeinModule o R A :=
  Submodule.Quotient.equiv _ _ (freeEquiv o hE R) (map_relations o hE R A)

/-- The isomorphism sends the class of a framed link in the interior to the class of the annuli that
thicken it along its vector fields. -/
theorem moduleEquiv_mk {L : Canon.FramedLink I M} (hL : IsInterior L) {U : Skein.FramedLink I M}
    (h : linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid I M) U) :
    moduleEquiv o hE R A (Canon.SkeinModule.mk o.toOther R A L) = Skein.SkeinModule.mk o R A U :=
  (congrArg Submodule.Quotient.mk (freeEquiv_single o hE R hL 1)).trans
    (congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) h)

end Published2.Links.SkeinBoundary
