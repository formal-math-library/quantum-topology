/-
Dehn twists about a cut or a parallel of a boundary circle fix the cuts, up to isotopy.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.BoundaryParallel
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.BordismPresentation.Markings.Lego.TwistSupport
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic

/-!
# Dehn twists which fix the cuts

A Dehn twist about a cut, or about a parallel of a boundary circle, is also one about a nearby
parallel curve which meets no cut.  So some homeomorphism in its class fixes the cuts pointwise.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_rep_fixing`
-/

open scoped Manifold ContDiff
open Set Function Topology Surface BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A curve with a Dehn twist has a parallel in each of its neighbourhoods. -/
theorem exists_coboundAnnulus {o : Manifold.Orientation I S} {c V : Set S}
    {φ : HomeoMod o (∅ : Set S)} (h : IsLeftDehnTwist o c φ) (hV : IsOpen V) (hc : c ⊆ V) :
    ∃ d, CoboundAnnulus c d ∧ d ⊆ V ∧ Disjoint d c := by
  obtain ⟨a, F, f, c₀, -, hf, rfl, -⟩ := h
  obtain ⟨e, -, he, -, -, -, rfl, -, -, -⟩ := hf
  -- the annulus of the twist is thin on one side of the curve
  obtain ⟨u, v, -, hv, hu, hhv, hs⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)))
    ((hV.preimage (a : S ≃ₜ S).continuous).preimage he.continuous) fun p hp =>
      hc (mem_image_of_mem _ ⟨p, congrArg Subtype.val hp.2, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  let σ : unitInterval → Icc (0 : ℝ) 1 := fun t => ⟨1 / 2 + δ * t, by
    have := t.2.1
    have := t.2.2
    constructor <;> nlinarith⟩
  have hσc : Continuous σ := by fun_prop
  have hσi : Injective σ := fun s t h => Subtype.ext <| by
    have := congrArg Subtype.val h
    simp only [σ, add_right_inj] at this
    exact mul_left_cancel₀ hδ0.ne' this
  let G : Circle × unitInterval → S := fun p => (a : S ≃ₜ S) (e (p.1, σ p.2))
  have hGc : Continuous G := (a : S ≃ₜ S).continuous.comp
    (he.continuous.comp (continuous_fst.prodMk (hσc.comp continuous_snd)))
  have hGi : Injective G := fun p q h => by
    have := Prod.mk.inj (he.injective ((a : S ≃ₜ S).injective h))
    exact Prod.ext this.1 (hσi this.2)
  refine ⟨G '' {p | p.2 = 1}, ⟨G, (hGc.isClosedEmbedding hGi).isEmbedding, ?_, rfl⟩, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl, rfl⟩
      exact ⟨_, ⟨(z, σ 0), by simp [σ], rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, t⟩, ht, rfl⟩, rfl⟩
      exact ⟨(z, 0), rfl, congrArg (fun s => (a : S ≃ₜ S) (e (z, s)))
        (Subtype.ext (by simpa [σ] using ht.symm))⟩
  · rintro _ ⟨⟨z, t⟩, rfl, rfl⟩
    refine hs (⟨hu (mem_univ _), hball ?_⟩ : (z, σ 1) ∈ u ×ˢ v)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [σ]
    rw [show (1 / 2 + δ * ((1 : unitInterval) : ℝ) - 1 / 2) = δ by simp, abs_of_pos hδ0]
    linarith [min_le_left (ε / 2) (1 / 2)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨z, t⟩, rfl, rfl⟩ ⟨_, ⟨⟨w, s⟩, hs, rfl⟩, h⟩
    have := congrArg (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ))
      (he.injective ((a : S ≃ₜ S).injective h))
    simp only [σ, show (s : ℝ) = 1 / 2 from hs] at this
    simp at this
    linarith

/-- **Twists which fix the cuts.** -/
theorem exists_rep_fixing (X : ESurface I S) {C : Set (Set S)} {P c : Set S}
    (hC : IsCutSystem I C P) (hc : c ∈ C ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d)
    {h : homeoGroup X.orientation (∅ : Set S)}
    (hh : IsLeftDehnTwist X.orientation c (HomeoMod.mk h)) :
    ∃ F : homeoGroup X.orientation (∅ : Set S), HomeoMod.mk F = HomeoMod.mk h ∧
      ∀ x ∈ ⋃₀ C, (F : S ≃ₜ S) x = x := by
  have hcl : ∀ C' ⊆ C, IsClosed (⋃₀ C') := fun C' hC' => by
    rw [sUnion_eq_biUnion]
    refine (hC.finite.subset hC').isClosed_biUnion fun c hc => ?_
    obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c (hC' hc)
    exact (isCompact_range hγ.continuous).isClosed
  obtain ⟨d, hd, hdC⟩ : ∃ d, CoboundAnnulus c d ∧ Disjoint d (⋃₀ C) := by
    rcases hc with hc | ⟨d, hd, hcd⟩
    · obtain ⟨d, hcd, hdV, hdc⟩ := exists_coboundAnnulus hh
        (hcl (C \ {c}) sdiff_subset).isOpen_compl (disjoint_left.1 (disjoint_sUnion_right.2
          fun c' hc' => hC.pairwise_disjoint hc hc'.1 fun e => hc'.2 e.symm))
      refine ⟨d, hcd, disjoint_sUnion_right.2 fun c' hc' => ?_⟩
      by_cases e : c' = c
      · exact e ▸ hdc
      · exact disjoint_left.2 fun x hx hx' => hdV hx ⟨c', ⟨hc', e⟩, hx'⟩
    · refine ⟨d, hcd, disjoint_sUnion_right.2 fun c' hc' => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hd
      exact ((hC.disjoint_boundary c' hc').mono_right (connectedComponentIn_subset _ _)).symm
  obtain ⟨d', Γ, hΓ, hd'⟩ := exists_isParallelChart_toBoundary X.finrank_eq_two hh hd
    (hcl C Subset.rfl).isOpen_compl (disjoint_left.1 hdC)
  obtain ⟨q, hq, hqc⟩ := exists_isIsotopy_carry X hΓ disjoint_compl_left
  have hh' := isLeftDehnTwist_conj q hh
  rw [hqc, show HomeoMod.mk (q * h * q⁻¹) = HomeoMod.mk h by
    rw [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      show (QuotientGroup.mk q : HomeoMod X.orientation (∅ : Set S)) = 1 from hq]
    simp] at hh'
  obtain ⟨F, hF, hF'⟩ := exists_rep_supported hh' (hcl C Subset.rfl).isOpen_compl hd'
  exact ⟨F, hF, fun x hx => hF' x fun h => h hx⟩

end FurtherTheorems.MaximalMarkings
