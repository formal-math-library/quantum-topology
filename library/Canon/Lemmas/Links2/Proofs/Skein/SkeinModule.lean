/-
The Kauffman bracket skein module of a three-manifold with boundary, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Lemmas.Links2.Proofs.Skein.LinkClass
import Canon.Published2.TrivialCircle

/-!
# The Kauffman bracket skein module

In the proofs a framed link consists of closed curves with vector fields along them, and it may
touch the boundary of the manifold; officially it is a union of annuli in the interior.  The
isotopy classes of the two kinds of framed links correspond
(`Published2.Links.LinkClass.linkClassEquiv`).  Under this correspondence the two definitions of a
link with an added trivial circle agree, and so do the two definitions of the three links of a skein
relation.  So the skein modules are isomorphic, and the isomorphism takes the class of a framed link
to the class of the corresponding framed link.  This holds for every oriented three-manifold, with
or without boundary and corners, every commutative ring and every unit of it.

## Main results

* `Published2.Links.SkeinModule.isTrivialCircleExtension_iff`: adding a trivial circle.
* `Published2.Links.SkeinModule.isKauffmanTriple_iff`: the links of a skein relation.
* `Published2.Links.SkeinModule.moduleEquiv`, `moduleEquiv_mk`: the skein modules and the classes
  of links in them.
* `Published2.Links.SkeinModule.moduleEquiv_eq`: without boundary the isomorphism is
  `Skein.OtherBridge.skeinModuleEquiv`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.SkeinModule

open Skein.OtherBridge LinkClass
open Canon.Skein (IsPositiveEmbedding AgreesWith IsKauffmanTriple IsTrivialCircleExtension)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If two framed links differ only inside a coordinate ball, and one lies in the interior of the
manifold, then so does the other. -/
theorem isInterior_of_agreesWith {o : Canon.ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
    {S S' : Set (EuclideanSpace ℝ (Fin 3))} {L L' : Canon.FramedLink I M}
    (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L) (h' : AgreesWith φ K S' L')
    (hL : IsInterior L) : IsInterior L' := by
  rintro _ ⟨p, hp, rfl⟩
  rw [h'.2] at hp
  rcases hp with hp | ⟨q, -, rfl⟩
  · exact hL _ ⟨p, h.2 ▸ Or.inl hp, rfl⟩
  · exact hφ.range_subset_interior ⟨q, rfl⟩

variable [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)

/-- **The two definitions of a framed link with an added trivial circle agree**: a class of framed
links arises from another one by adding a trivial circle, in the sense of the proofs, if and only if
the corresponding official class arises from the other by adding a trivial framed knot. -/
theorem isTrivialCircleExtension_iff (c c' : Canon.LinkClass I M) :
    (∃ L L' : Canon.FramedLink I M, Canon.LinkClass.mk L = c ∧ Canon.LinkClass.mk L' = c' ∧
      IsTrivialCircleExtension o.toOther L L') ↔
    ∃ K K' : Skein.FramedLink I M,
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K = linkClassEquiv o hE c ∧
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K' = linkClassEquiv o hE c' ∧
      TrivialCircle.IsTrivialCircleUnion o K K' := by
  constructor
  · rintro ⟨L, L', rfl, rfl, h⟩
    obtain ⟨L₁, L₁', e, e', hint, h₁⟩ := h.exists_interior
    have hint' : IsInterior L₁' := by
      obtain ⟨φ, hφ, ha⟩ := h₁
      exact isInterior_of_agreesWith hφ (S := ∅) (L := L₁)
        ⟨ha.1, by simp [Canon.Skein.localPiece]⟩ ha hint
    obtain ⟨K, K', hK, hK', hu⟩ := exists_isTrivialUnion hint h₁
    refine ⟨K, K', ?_, ?_, hu⟩
    · rw [show Canon.LinkClass.mk L = Canon.LinkClass.mk L₁ from Quotient.sound e,
        linkClassEquiv_mk o hE hint, hK]
    · rw [show Canon.LinkClass.mk L' = Canon.LinkClass.mk L₁' from Quotient.sound e',
        linkClassEquiv_mk o hE hint', hK']
  · rintro ⟨K, K', hK, hK', hu⟩
    obtain ⟨L, L', h, e, e', hint, hint'⟩ := exists_isTrivialCircleExtension hu
    exact ⟨L, L',
      (linkClassEquiv o hE).injective ((linkClassEquiv_mk o hE hint).trans (e.trans hK)),
      (linkClassEquiv o hE).injective ((linkClassEquiv_mk o hE hint').trans (e'.trans hK')), h⟩

variable [SecondCountableTopology M]

/-- **The two definitions of the three links of a skein relation agree**: three classes of framed
links contain a crossing and its two smoothings, in the sense of the proofs, if and only if the
corresponding official classes contain a skein triple, in the same order. -/
theorem isKauffmanTriple_iff (c c₀ c₁ : Canon.LinkClass I M) :
    (∃ L LA LB : Canon.FramedLink I M, Canon.LinkClass.mk L = c ∧ Canon.LinkClass.mk LA = c₀ ∧
      Canon.LinkClass.mk LB = c₁ ∧ IsKauffmanTriple o.toOther L LA LB) ↔
    ∃ K K₀ K₁ : Skein.FramedLink I M,
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K = linkClassEquiv o hE c ∧
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K₀ = linkClassEquiv o hE c₀ ∧
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K₁ = linkClassEquiv o hE c₁ ∧
      Skein.IsSkeinTriple o K K₀ K₁ := by
  constructor
  · rintro ⟨L, LA, LB, rfl, rfl, rfl, h⟩
    obtain ⟨L', LA', LB', e, eA, eB, hint, h'⟩ := h.exists_interior
    have hint' : IsInterior LA' ∧ IsInterior LB' := by
      obtain ⟨φ, K, hφ, h, hA, hB⟩ := h'
      exact ⟨isInterior_of_agreesWith hφ h hA hint, isInterior_of_agreesWith hφ h hB hint⟩
    obtain ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩ :=
      exists_isSkeinTriple_of_isKauffmanTriple o hint hint'.1 hint'.2 h'
    refine ⟨K, K₀, K₁, ?_, ?_, ?_, ht⟩
    · rw [show Canon.LinkClass.mk L = Canon.LinkClass.mk L' from Quotient.sound e,
        linkClassEquiv_mk o hE hint, hK]
    · rw [show Canon.LinkClass.mk LA = Canon.LinkClass.mk LA' from Quotient.sound eA,
        linkClassEquiv_mk o hE hint'.1, hK₀]
    · rw [show Canon.LinkClass.mk LB = Canon.LinkClass.mk LB' from Quotient.sound eB,
        linkClassEquiv_mk o hE hint'.2, hK₁]
  · rintro ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩
    obtain ⟨L, LA, LB, h, ⟨hint, hintA, hintB⟩, e, eA, eB⟩ :=
      exists_isKauffmanTriple_isInterior_of_isSkeinTriple o ht
    exact ⟨L, LA, LB,
      (linkClassEquiv o hE).injective ((linkClassEquiv_mk o hE hint).trans (e.trans hK)),
      (linkClassEquiv o hE).injective ((linkClassEquiv_mk o hE hintA).trans (eA.trans hK₀)),
      (linkClassEquiv o hE).injective ((linkClassEquiv_mk o hE hintB).trans (eB.trans hK₁)), h⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The isomorphism of the free modules on the isotopy classes takes the submodule of skein
relations of the proofs onto the official one. -/
theorem map_relations :
    (Canon.Skein.relations o.toOther R A).map
        (Finsupp.domLCongr (linkClassEquiv o hE) : _ ≃ₗ[R] _).toLinearMap =
      Skein.skeinSubmodule o R A := by
  have hs : ∀ (c : Canon.LinkClass I M) (r : R),
      (Finsupp.domLCongr (linkClassEquiv o hE) : _ ≃ₗ[R] _) (Finsupp.single c r) =
        r • Finsupp.single (linkClassEquiv o hE c) 1 := fun c r => by
    rw [Finsupp.domLCongr_single, Finsupp.smul_single', mul_one]
  rw [Canon.Skein.relations, Skein.skeinSubmodule, Submodule.map_span]
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨L, LA, LB, h, rfl⟩ | ⟨L, L', h, rfl⟩, rfl⟩
    · obtain ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩ :=
        (isKauffmanTriple_iff o hE _ _ _).1 ⟨L, LA, LB, rfl, rfl, rfl, h⟩
      refine Or.inl ⟨K, K₀, K₁, ht, ?_⟩
      rw [LinearEquiv.coe_coe, map_sub, map_sub, hs, hs, hs, one_smul, hK, hK₀, hK₁]
      rfl
    · obtain ⟨K, K', hK, hK', hu⟩ := (isTrivialCircleExtension_iff o hE _ _).1 ⟨L, L', rfl, rfl, h⟩
      refine Or.inr ⟨K, K', hu, ?_⟩
      rw [LinearEquiv.coe_coe, map_add, hs, hs, one_smul, hK, hK', sq, sq]
      rfl
  · rintro (⟨K, K₀, K₁, ht, rfl⟩ | ⟨K, K', hu, rfl⟩)
    · obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K)
      obtain ⟨c₀, hc₀⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K₀)
      obtain ⟨c₁, hc₁⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K₁)
      obtain ⟨L, LA, LB, rfl, rfl, rfl, h⟩ := (isKauffmanTriple_iff o hE c c₀ c₁).2
        ⟨K, K₀, K₁, hc.symm, hc₀.symm, hc₁.symm, ht⟩
      refine ⟨_, Or.inl ⟨L, LA, LB, h, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, map_sub, map_sub, hs, hs, hs, one_smul, hc, hc₀, hc₁]
      rfl
    · obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K)
      obtain ⟨c', hc'⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K')
      obtain ⟨L, L', rfl, rfl, h⟩ := (isTrivialCircleExtension_iff o hE c c').2
        ⟨K, K', hc.symm, hc'.symm, hu⟩
      refine ⟨_, Or.inr ⟨L, L', h, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, map_add, hs, hs, one_smul, hc, hc', sq, sq]
      rfl

/-- **The two skein modules are isomorphic**, for every oriented three-manifold with or without
boundary and corners. -/
def moduleEquiv : Canon.SkeinModule o.toOther R A ≃ₗ[R] Skein.SkeinModule o R A :=
  Submodule.Quotient.equiv _ (Skein.skeinSubmodule o R A)
    (Finsupp.domLCongr (linkClassEquiv o hE)) (map_relations o hE R A)

/-- **The classes of framed links in the two skein modules agree**: the isomorphism takes the class
of a framed link to the official class of every framed link whose isotopy class corresponds to
its. -/
theorem moduleEquiv_mk (L : Canon.FramedLink I M) (K : Skein.FramedLink I M)
    (h : linkClassEquiv o hE (Canon.LinkClass.mk L) =
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) K) :
    moduleEquiv o hE R A (Canon.SkeinModule.mk o.toOther R A L) =
      Skein.SkeinModule.mk o R A K := by
  refine congrArg (Submodule.Quotient.mk (p := Skein.skeinSubmodule o R A)) ?_
  exact (Finsupp.domLCongr_single _ _ _).trans (by rw [h])

/-- On manifolds without boundary the isomorphism is the one that thickens links. -/
theorem moduleEquiv_eq [BoundarylessManifold I M] :
    moduleEquiv o hE R A = skeinModuleEquiv o hE R A :=
  LinearEquiv.toLinearMap_injective (Canon.SkeinModule.hom_ext fun L => by
    obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClass L)
    exact (moduleEquiv_mk o hE R A L K ((linkClassEquiv_mk o hE fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans hK.symm)).trans
        (skeinModuleEquiv_mk o hE R A L K hK.symm).symm)

end Published2.Links.SkeinModule
