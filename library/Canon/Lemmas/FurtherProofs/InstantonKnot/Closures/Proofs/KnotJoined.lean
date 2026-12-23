/-
Closures of a knot are joined by moves that keep the capped Seifert surface.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Genus
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.SurfaceType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Detecting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.DiffeoClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.MatchingExists

/-!
# Closures of a knot are joined

Two closures of a knot of one genus differ by a regluing that keeps the capped Seifert surface and
fixes the points of the odd curve.  Such a regluing is a move, and it takes the class of one capped
surface to that of the other.

## Main results

* `InstantonKnot.joined_of_knotClosure`: closures of a knot of one genus are joined.
-/

open scoped Manifold ContDiff
open Set Topology Function Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [ConnectedSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1} [Fact (∃ F, Knot.IsSeifertSurface K F)]

/-- **Closures of a knot of one genus are joined**, graded by the capped Seifert surfaces and with
the trivial grading, if these surfaces have one class on the exterior and the odd curves one
parity. -/
theorem joined_of_knotClosure {G G' : KnotClosure K oZ} [ConnectedSpace G.Y] [ConnectedSpace G'.Y]
    (hG : SameSeifertClass G G') (hg : G.closure.genus = G'.closure.genus) {w : Set G.Y}
    {w' : Set G'.Y} (hw : MeetsOddly G.closure.fibreSurface w)
    (hw' : MeetsOddly G'.closure.fibreSurface w')
    (hp : ∀ μ : G.M ≃ₜ G'.M, ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ → MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3)
      (𝓡 3) G.closure.inclM w (G'.closure.inclM ∘ μ) w') :
    (Marked.ofClosure G.closure hw (isCircleMap_cappedDual G)).Joined
        (.ofClosure G'.closure hw' (isCircleMap_cappedDual G')) ∧
      (Marked.ofClosure G.closure hw isCircleMap_neg_one).Joined
        (.ofClosure G'.closure hw' isCircleMap_neg_one) := by
  have hodd : Odd (w ∩ {y | G.closure.dual y = 1}).ncard := hw.2
  have hc : {y | G.closure.dual y = 1} = G.closure.surface :=
    Set.ext G.closure.dual_eq_one
  obtain ⟨_, μ, _, _, _, _, _, hm⟩ := exists_isMatching hG (by
    have := GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one G
    have := GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one G'
    omega)
  have hμ := hm.isSuturedHomeomorph
  obtain ⟨P, hP, hPM, hdet⟩ := exists_isCompact_detecting
    (GaugeAnalysis.PreferredClosure.isBalanced_of_isKnotExterior G.isKnotExterior G.closure) G.closure
    (hμ.closure hm.contMDiff hm.preserves G'.closure) hw hw' (hp μ hm.contMDiff)
  obtain ⟨S, _, _, _, _, _, _, oS, u, v, f, Ψ, θ, e, h, hΨ⟩ := hm.exists_isKnotRegluing hw.1
    (hc ▸ finite_of_ncard_ne_zero hodd.pos.ne') hP hPM
  have hu := h.isOpenEmbedding_source
  have hv := h.isOpenEmbedding_target
  obtain ⟨g, hS, hgC⟩ := exists_isOfType_of_isDual oS G.closure hu h.isDual
  have hg0 : 0 < g := by
    have : 0 < G.closure.genus := G.genus_pos
    omega
  have hP : u ⁻¹' w = {p | u (p, 0) ∈ w} ×ˢ univ := by
    ext ⟨p, t⟩
    simpa using h.mem_curve_iff p t
  -- the curves
  obtain ⟨η, h1, h2, h3, -⟩ := exists_isDual hv h.isLocalDiffeomorph_target one_pos
  have hη := h.sameClassOn_dual η h1
  obtain ⟨h4, -, h5⟩ := h.isTransverseCurve h2 h3 h.isDual h1 hw.1 hP fun p hp => (h.curve p hp).1
  let b : C(S, G'.Y) := ⟨fun p => v (p, 0), hv.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  have hcurve (ρ : PathTransport G'.Y ℤˣ)
      (hρ : ∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (b.comp c)) = 1) (ε : ℤˣ)
      (hε : HasSign ρ (Ψ '' w) ε) : HasSign ρ w' ε := by
    obtain ⟨O, hO, hPO, hOΨ⟩ := eventually_nhdsSet_iff_exists.1 hΨ
    refine hdet η (Ψ '' w) h2 hη h4 (h5 ▸ hodd) ⟨O, hO, hPO, fun x hx => ?_⟩ ρ (fun c hcG => ?_) ε
      hε
    · exact (iff_of_eq (congrArg (· ∈ Ψ '' w) (hOΨ x hx).symm)).trans Ψ.injective.mem_set_image
    · exact h.toFun_circleLoop ρ b (fun _ => rfl) hρ c
        (hcG.trans (hμ.surface_closure hm.contMDiff hm.preserves G'.closure).subset)
  refine ⟨?_, h.joined (A := .ofClosure G.closure hw isCircleMap_neg_one)
    (B := .ofClosure G'.closure hw' isCircleMap_neg_one) (e := fun _ => -1) hS hg0 hgC.symm
    (hg.symm.trans hgC.symm) h.preserves_collar h.preserves h.isDual h1 hη hP
    (fun p hp => (h.curve p hp).1) contMDiff_const (fun _ => rfl) (fun _ _ => rfl) (.refl _ _)
    (fun _ => by norm_num) (j := b) (fun _ => rfl) hcurve⟩
  -- the grading of the first closure
  let A₀ : Marked := .ofClosure G.closure hw (isCircleMap_cappedDual G)
  let A₁ : Marked := A₀.change ⟨G.closure.contMDiff_dual, G.closure.norm_dual⟩
    G.closure.dual_regular h.isCircleMap hw.1 hodd
  refine .trans _ A₁ _ (.symm _ _ (Marked.joined_change (B := A₀) _ _ _ _ _ (.refl _ _)
    h.sameClassOn_source fun _ _ h => h)) ?_
  -- it turns once along a curve in the surface
  obtain ⟨E, j, hE, hj⟩ := exists_isUnit_degree_trace G (s := fun p => u (p, 0))
    (hu.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    (Set.ext fun y => (h.isDual.eq_one_iff y).symm.trans (G.closure.dual_eq_one y))
  have he := h.contMDiff
  let E' : C(Circle, Circle) := ⟨fun z => ⟨e (j z), mem_sphere_zero_iff_norm.2
    (h.apply_collar (j z) 0 ▸ h.isCircleMap.norm_eq_one _)⟩,
    (he.continuous.comp j.continuous).subtype_mk _⟩
  have hE' : Odd (Circle.degree E') := by
    have h6 : SameClassOn univ (fun z => (E z : ℂ)) fun z => (E' z : ℂ) :=
      (h.sameClassOn_source.comp (hu.continuous.comp (j.continuous.prodMk
        continuous_const)).continuousOn (mapsTo_univ _ _)).congr (fun z _ => (hj z).symm)
          fun z _ => h.apply_collar (j z) 0
    rw [← sameClassOn_circle_iff.1 h6]
    rcases Int.isUnit_iff.1 hE with h | h <;> rw [h] <;> decide
  exact h.joined_of_isConnected (A := A₁)
    (B := .ofClosure G'.closure hw' (isCircleMap_cappedDual G')) hS hg0 hgC.symm
    (hg.symm.trans hgC.symm) h.preserves_collar h.preserves h.isDual h1 hη hP
    (fun p hp => (h.curve p hp).1) he h.apply_gluing h.apply_collar h.sameClassOn_target
    h.isConnected (fun p hp => ⟨fun h' => (h.curve p h').2 hp, h.regular p hp⟩) (E := E')
    (fun _ => rfl) hE' (j := b) (fun _ => rfl) hcurve

end FurtherProofs.InstantonKnot
