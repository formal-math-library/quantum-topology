/-
The skein module of directed bands maps to the skein module of relative framed links.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Pictures
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes

/-!
# From the skein module of directed bands to the relative skein module

Let `N` be a region which can be pushed inwards near its framed points, and choose directions of the
framed points.  The skein module of the links whose bands respect these directions, whatever their
contact with the boundary, maps to the relative skein module, whose links are transverse to the
boundary and have bands that meet the framed points either way round.  The map sends the class of a
transverse link to its class.

## Main results

* `FurtherNotions.TransverseEnds.IsPushable.exists_linearMap`: the linear map.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {δ : Fin k → ℝ}

/-- **The module of directed bands maps to the relative skein module.** -/
theorem IsPushable.exists_linearMap [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A →ₗ[R] RelSkeinModule o N ξ R A,
      ∀ L, Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L → IsRelLink I N ξ L →
        Φ (Directed.RelSkeinModule.mk o N _ R A L) = RelSkeinModule.mk o N ξ R A L := by
  obtain ⟨f, hf⟩ := hN.exists_classMap hξ hK hδ
  -- the value at a link which is isotopic to a transverse one
  have hf' : ∀ (M : Directed.RelLink I N fun i t => ξ i (δ i * t)) {M' : Set W},
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) M.1 M' → ∀ hM' : IsRelLink I N ξ M',
        f (Quot.mk _ M) = Quot.mk _ ⟨M', hM'⟩ := by
    intro M M' h hM'
    have hd : Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) M' := by
      obtain ⟨n, m, b, a, -, -, hba, -, hL'⟩ := h
      exact ⟨n, m, b 1, a 1, hba 1 (right_mem_Icc.2 zero_le_one), hL'⟩
    rw [← hf ⟨M', hd⟩ hM']
    exact congrArg f (Quot.sound (Relation.EqvGen.rel _ _ h))
  let F : (Directed.RelLinkClass I N (fun i t => ξ i (δ i * t)) →₀ R) →ₗ[R]
      (RelLinkClass I N ξ →₀ R) :=
    Finsupp.lmapDomain R R f
  have hF : ∀ c (r : R), F (Finsupp.single c r) = Finsupp.single (f c) r := fun c r =>
    Finsupp.mapDomain_single
  have hle : Submodule.span R (Directed.relSkeinRelators o N (fun i t => ξ i (δ i * t)) R A) ≤
      (Submodule.span R (relSkeinRelators o N ξ R A)).comap F := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · obtain ⟨Q, hQ, hp, h0, hi⟩ := hN.exists_isRelSkeinTriple hξ hK hδ h
      have hQp : IsRelLink I N ξ (Q '' Lp.1) := by
        obtain ⟨-, -, φ, -, -, ⟨n, m, b, a, hb, hL, -⟩, -⟩ := hQ
        exact ⟨n, m, b, a, hb, hL⟩
      refine Submodule.subset_span (Or.inl ⟨⟨_, hQp⟩, ⟨_, hQ.1⟩, ⟨_, hQ.2.1⟩, hQ, ?_⟩)
      rw [map_sub, map_sub, map_smul, map_smul, hF, hF, hF, hf' Lp hp hQp, hf' L0 h0 hQ.1,
        hf' Li hi hQ.2.1]
    · obtain ⟨Q, hQ, h0, h1⟩ := hN.exists_isRelTrivialUnion hξ hK hδ h
      refine Submodule.subset_span (Or.inr ⟨⟨_, hQ.1⟩, ⟨_, hQ.2.1⟩, hQ, ?_⟩)
      rw [map_add, map_smul, hF, hF, hf' L h0 hQ.1, hf' L' h1 hQ.2.1]
  let Φ : Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A →ₗ[R]
      RelSkeinModule o N ξ R A :=
    Submodule.mapQ _ _ F hle
  refine ⟨Φ, fun L hd hL => ?_⟩
  rw [Directed.RelSkeinModule.mk_eq_quotientMk _ _ _ _ _ hd,
    RelSkeinModule.mk_eq_quotientMk _ _ _ _ _ hL,
    ← hf ⟨L, hd⟩ hL]
  exact congrArg Submodule.Quotient.mk (hF _ _)

end FurtherNotions.TransverseEnds
