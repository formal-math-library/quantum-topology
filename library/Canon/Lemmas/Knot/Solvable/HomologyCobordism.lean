/-
Concordant knots have zero surgeries joined by a homology product.
-/
import Canon.Knot.Concordance
import Canon.Lemmas.Knot.ConcordanceComplement.Framing
import Canon.Lemmas.Knot.Solvable.ConcordanceHomology
import Canon.Lemmas.Knot.Solvable.ConcordanceSlices
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique

/-!
# Zero surgeries of concordant knots

The zero surgeries of two concordant knots bound a compact connected topological `4`-manifold
into which each of them includes bijectively on homology. It is built from the tubes around the
cylinder of the concordance, which are zero-framed at both ends.

## Main results

* `Knot.Concordant.exists_homologyCobordism`.
-/

open scoped Manifold ContDiff unitInterval
open Metric CategoryTheory AlgebraicTopology Topology Function Set Manifold3

namespace Knot

/-- Concordant knots are concordant as links of one component. -/
theorem Concordant.linkConcordant {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {Im : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {K J : Link Im M 1} (h : Concordant K J) : K.Concordant J := by
  obtain ⟨F, hs, hp, ⟨ε, hε, h0⟩, ⟨δ, hδ, h1⟩, hmid, hinj, hd⟩ := h
  refine ⟨fun _ => F, fun _ => hs, fun _ => hp,
    fun i => ⟨ε, hε, fun t u hu => by rw [Subsingleton.elim i 0]; exact h0 t u hu⟩,
    fun i => ⟨δ, hδ, fun t u hu => by rw [Subsingleton.elim i 0]; exact h1 t u hu⟩,
    fun _ => hmid, fun i j s t u v he => ⟨Subsingleton.elim i j, hinj s t u v he⟩, fun _ => hd⟩

/-- **The zero surgeries of concordant knots are homology cobordant.** For a zero surgery on `K`
there are a zero-framed tube of `J`, its surgery, and a compact connected manifold bounded by the
two surgeries into which both include bijectively on homology. -/
theorem Concordant.exists_homologyCobordism
    {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Concordant K J)
    {T : Tube K} (hT : T.IsZeroFramed) {M₀ : Type} [TopologicalSpace M₀]
    (hM₀ : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀) :
    ∃ (T' : Tube J) (M₁ : Type) (_ : TopologicalSpace M₁), T'.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T' (fun _ => 0) (fun _ => 1) M₁ ∧
      ∃ (V : Type) (_ : TopologicalSpace V) (j₀ : C(M₀, V)) (j₁ : C(M₁, V)),
        TopManifold.IsTopologicalManifold 4 V ∧ CompactSpace V ∧ ConnectedSpace V ∧
        IsEmbedding j₀ ∧ IsEmbedding j₁ ∧ Disjoint (Set.range j₀) (Set.range j₁) ∧
        Set.range j₀ ∪ Set.range j₁ = TopManifold.boundary 4 V ∧
        (∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₀))) ∧
        ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₁)) := by
  obtain ⟨C, S, hfr⟩ := h.linkConcordant.exists_zeroFramed_cylinderTubes
  obtain ⟨a, b, hh⟩ := S.exists_isHeights
  have hK : ∀ i t, S.endMap i 0 (t, 0) = K i t := fun i t =>
    S.endMap_zero_core i (fun _ _ => rfl) t
  have hJ : ∀ i t, S.endMap i 1 (t, 0) = J i t := fun i t =>
    S.endMap_one_core i (fun _ _ => rfl) t
  let hu₀ : (0 : ℝ) = 0 ∧ (-1 : ℝ) = -1 ∨ (0 : ℝ) = 1 ∧ (-1 : ℝ) = 1 := Or.inl ⟨rfl, rfl⟩
  let hu₁ : (1 : ℝ) = 0 ∧ (1 : ℝ) = -1 ∨ (1 : ℝ) = 1 ∧ (1 : ℝ) = 1 := Or.inr ⟨rfl, rfl⟩
  obtain ⟨φ₀, hφ₀, hr₀, hc₀, j₀, hj₀, hrange₀⟩ :=
    hh.exists_isEmbedding_end (ε := 0) hu₀ (Or.inl ⟨rfl, rfl, rfl⟩) hK
  obtain ⟨φ₁, hφ₁, hr₁, hc₁, j₁, hj₁, hrange₁⟩ :=
    hh.exists_isEmbedding_end (ε := 1) hu₁ (Or.inr ⟨rfl, rfl, rfl⟩) hJ
  have hS₀ : IsDehnSurgery (S.endLinkTube hu₀ hK) (fun _ => 0) (fun _ => 1)
      (GluedSpace φ₀ torusToSolidTorus) :=
    (isDehnSurgery_iff_nonempty_homeomorph_gluedSpace _ 0 1 φ₀ hφ₀ hr₀ hc₀ _).2
      ⟨Homeomorph.refl _⟩
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT
    (S.isZeroFramed_endLinkTube hu₀ hK fun i => hfr i 0 (-1) hu₀) hM₀ hS₀
  have hinj := hh.isOpenEmbedding_seamPoint.injective
  have hcov : range (GluedSpace.inl hh.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)) ∪
      range (GluedSpace.inr hh.seamPoint Subtype.val) = univ :=
    eq_univ_of_forall fun P => (GluedSpace.exists_inl_or_inr P).imp
      (fun ⟨x, hx⟩ => ⟨x, hx.symm⟩) fun ⟨x, hx⟩ => ⟨x, hx.symm⟩
  have hlevel : ∀ x y, GluedSpace.inr hh.seamPoint Subtype.val x =
      GluedSpace.inl hh.seamPoint Subtype.val y →
      (x.2.1 = 0 ↔ logNorm y.1 = a) ∧ (x.2.1 = 1 ↔ logNorm y.1 = b) := by
    intro x y he
    obtain ⟨z, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff hinj Subtype.val_injective).1 he.symm
    exact ⟨(hh.logNorm_seamPoint z).1.symm, (hh.logNorm_seamPoint z).2.symm⟩
  let φ : C(S.shell a b, hh.Cobordism) := ⟨_, hh.isOpenEmbedding_inl.continuous⟩
  let ψ : C(Circle × I × ball (0 : ℂ) 1, hh.Cobordism) := ⟨_, hh.isOpenEmbedding_inr.continuous⟩
  let i₀ : C(M₀, hh.Cobordism) := j₀.comp (e : C(M₀, _))
  have hi₀ : IsEmbedding i₀ := hj₀.comp e.isEmbedding
  have hrange : range i₀ = hh.cobordismEnd 0 a := (e.surjective.range_comp j₀).trans hrange₀
  refine ⟨S.endLinkTube hu₁ hJ, GluedSpace φ₁ torusToSolidTorus, inferInstance,
    S.isZeroFramed_endLinkTube hu₁ hJ (fun i => hfr i 1 1 hu₁),
    (isDehnSurgery_iff_nonempty_homeomorph_gluedSpace _ 0 1 φ₁ hφ₁ hr₁ hc₁ _).2
      ⟨Homeomorph.refl _⟩,
    hh.Cobordism, inferInstance, i₀, j₁,
    hh.isTopologicalManifold_cobordism, hh.compactSpace_cobordism, hh.connectedSpace_cobordism,
    hi₀, hj₁, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · rw [hrange, hrange₁]
    exact hh.disjoint_cobordismEnd
  · rw [hrange, hrange₁, hh.boundary_cobordism]
  · exact S.bijective_homology_end (ModuleCat.of ℤ (ULift.{0} ℤ)) hh φ ψ hh.isOpenEmbedding_inl
      hh.isOpenEmbedding_inr hcov hh.inr_mem_range_inl (Or.inl ⟨rfl, rfl⟩)
      (fun x y he => (hlevel x y he).1) i₀ hi₀ hrange k
  · exact S.bijective_homology_end (ModuleCat.of ℤ (ULift.{0} ℤ)) hh φ ψ hh.isOpenEmbedding_inl
      hh.isOpenEmbedding_inr hcov hh.inr_mem_range_inl (Or.inr ⟨rfl, rfl⟩)
      (fun x y he => (hlevel x y he).2) j₁ hj₁ hrange₁ k

end Knot
