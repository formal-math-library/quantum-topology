/-
Two closures of a knot with one auxiliary genus are matched.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Matching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ProductClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SeifertClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TurnedExteriors
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.AuxiliaryArcs

/-!
# Matchings of two closures of a knot exist

Two closures of a knot whose auxiliary surfaces have one genus, and whose Seifert surfaces have one
class on the exterior, are matched: the exterior of a knot is unique, its sutures can be turned so
that the ends of the arcs correspond, and then the auxiliary surfaces correspond with their arcs.

## Main results

* `InstantonKnot.exists_isCappedFibre`: the capped Seifert surface of a closure.
* `InstantonKnot.exists_isMatching`: the matching.
-/

open Set Topology Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured.SuturedManifold

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Type}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {K : Knot.Link (𝓡 3) Z 1}
  {T : Knot.Tube K} {j : M → Z} {F : Set Z} {a b : C(unitInterval, C.T)} {θ : Y → ℂ}

/-- The capped surface meets the sutures at the ends of the arc. -/
theorem IsCappedFibre.apply_collar_zero (h : IsCappedFibre C T j F a θ) {i : Fin γ.numAnnuli}
    {z : Circle} (hz : C.edge i z ∈ range a) : θ (C.inclM (γ.collar i (z, 0))) = 1 :=
  (h.eq_one_iff _).2 ⟨.inr (⟨0, by norm_num⟩, C.edge i z), hz, C.glue i z ⟨0, by norm_num⟩⟩

/-- The arc may be parametrised in another way. -/
theorem IsCappedFibre.of_range_eq (h : IsCappedFibre C T j F a θ) (hb : IsEmbedding b)
    (hab : ∀ s, b s ∈ TopManifold.boundary 2 C.T ↔ s = 0 ∨ s = 1) (hr : range b = range a) :
    IsCappedFibre C T j F b θ :=
  { h with
    eq_one_iff := by simpa only [cappedPieces, hr] using h.eq_one_iff
    isEmbedding_arc := hb
    arc_mem_boundary_iff := hab }

end

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
  [Fact (∃ F, Knot.IsSeifertSurface K F)]

/-- The Seifert surface of a closure of a knot is capped off over an arc of the auxiliary surface,
which meets each boundary circle. -/
theorem exists_isCappedFibre (G : KnotClosure K oZ) :
    ∃ (T : Knot.Tube K) (a : C(unitInterval, G.closure.T)) (i k : Fin G.sutures.numAnnuli)
      (z : Fin G.sutures.numAnnuli → Circle),
      IsCappedFibre G.closure T G.inclusion G.seifertSurface a G.cappedDual ∧
        T.PreservesOrientation oZ ∧
          TurnsPositively T G.inclusion (fun x => G.cappedDual (G.closure.inclM x)) ∧ i ≠ k ∧
            a 0 = G.closure.edge i (z i) ∧ a 1 = G.closure.edge k (z k) ∧
              ∀ l, G.closure.edge l (z l) ∈ range a := by
  obtain ⟨T, a, i, k, z, w, ha, hT, hg, hik, h0, h1⟩ :=
    exists_isCappedFibre_of_isSeifertCapping G.isSeifertCapping
  have h7 : G.sutures.numAnnuli = 2 := let ⟨_, _, _, _, _, h, _⟩ := G.isKnotExterior; h
  have hl (l : Fin G.sutures.numAnnuli) : l = i ∨ l = k := by
    have := l.2
    have := i.2
    have := k.2
    simp only [Fin.ext_iff, ne_eq] at hik ⊢
    omega
  refine ⟨T, a, i, k, fun l => if l = i then z else w, ha, hT, hg, hik, by simp [h0],
    by simp [hik.symm, h1], fun l => ?_⟩
  rcases hl l with rfl | rfl
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [hik.symm, h1]⟩

/-- **Two closures of a knot with one auxiliary genus are matched** if their Seifert surfaces have
one class on the exterior. -/
theorem exists_isMatching [T2Space Z] {G G' : KnotClosure K oZ} (hG : SameSeifertClass G G')
    (h : G.closure.genusT = G'.closure.genusT) :
    ∃ a μ e c τ l m, IsMatching G G' a μ e c τ l m := by
  obtain ⟨T, a, i, k, z, ha, hT, hg, hik, h0, h1, hz⟩ := exists_isCappedFibre G
  obtain ⟨T', a', -, -, z', ha', hT', hg', -, -, -, hz'⟩ := exists_isCappedFibre G'
  -- the exteriors
  obtain ⟨μ₀, e, hμ₀, hc⟩ := hG
  obtain ⟨μ, c, l, ⟨hμ, hμo, hμs⟩, hcz, hl, hl0⟩ := exists_isSuturedHomeomorph_log hμ₀ hc
    G'.isKnotExterior hT' ha'.range_incl
    (ha'.isCircleMap.contMDiff.continuous.comp G'.closure.inclM.continuous)
    (fun _ => ha'.isCircleMap.norm_eq_one _) hg' (fun i => ha.apply_collar_zero (hz i)) fun i =>
      ha'.apply_collar_zero (hz' i)
  -- the auxiliary surfaces
  obtain ⟨τ, hτ, hτa⟩ := exists_homeomorph_auxiliary_arc
    (meets_annuli_of_isKnotExterior G.isKnotExterior)
    (meets_annuli_of_isKnotExterior G'.isKnotExterior) G.closure G'.closure h
    (let ⟨_, _, _, _, _, h, _⟩ := G.isKnotExterior; h) e c ha.isEmbedding_arc ha'.isEmbedding_arc
    (fun s => (ha.arc_mem_boundary_iff s).1) (fun s => (ha'.arc_mem_boundary_iff s).1) hik h0 h1
    (hcz i ▸ hz' _) (hcz k ▸ hz' _)
  have hb : IsCappedFibre G'.closure T' G'.inclusion G'.seifertSurface
      ((τ : C(G.closure.T, G'.closure.T)).comp a) G'.cappedDual :=
    ha'.of_range_eq (τ.isEmbedding.comp ha.isEmbedding_arc) (fun s => by
      rw [← ha.arc_mem_boundary_iff, ← TopManifold.preimage_boundary τ]
      rfl) ((range_comp τ a).trans hτa)
  -- both maps on the annuli
  have hn (y) : ‖G.cappedDual y‖ = 1 := ha.isCircleMap.norm_eq_one y
  have hann (i : Fin G.sutures.numAnnuli) (u : Circle) (t : Icc (-1 : ℝ) 1) :
      G'.cappedDual (G'.closure.inclT (t, τ (G.closure.edge i u))) =
        G.cappedDual (G.closure.inclT (t, G.closure.edge i u)) *
          Complex.exp (l (G.sutures.collar i (u, (t : ℝ))) * .I) := by
    rw [hτ, G'.closure.glue, G.closure.glue]
    exact (congrArg (G'.cappedDual ∘ G'.closure.inclM) (hμs.apply_collar i u t t.2)).symm.trans
      (hl _)
  have hcol (i : Fin G.sutures.numAnnuli) : Continuous (G.sutures.collar i) :=
    (G.sutures.collar i).contMDiff.continuous
  let E : C(Circle, Circle) := ⟨fun u =>
    ⟨G.cappedDual (G.closure.inclM (G.sutures.collar i (u, 0))),
      mem_sphere_zero_iff_norm.2 (hn _)⟩, (ha.isCircleMap.contMDiff.continuous.comp
      (G.closure.inclM.continuous.comp ((hcol i).comp (by fun_prop)))).subtype_mk _⟩
  let E' : C(Circle, Circle) := ⟨fun u => E u * Circle.exp (l (G.sutures.collar i (u, 0))), by
    have := hcol i
    fun_prop⟩
  have hE : Circle.degree E ≠ 0 := (isUnit_degree_of_turnsPositively G.isKnotExterior hT
    ha.range_incl (ha.isCircleMap.contMDiff.continuous.comp G.closure.inclM.continuous)
      (fun _ => hn _) hg (f := E) fun _ => rfl).ne_zero
  have hEE' : Circle.degree E = Circle.degree E' := Circle.degree_eq_of_homotopic
    ⟨{ toFun := fun p => E p.2 * Circle.exp (p.1 * l (G.sutures.collar i (p.2, 0)))
       continuous_toFun := by
        have := hcol i
        fun_prop
       map_zero_left := fun u => by simp
       map_one_left := fun u => by simp [E'] }⟩
  obtain ⟨m, hm0, hm⟩ := exists_log_product G.closure G'.closure (τ := τ) ha.isCircleMap ha.regular
    hb.isCircleMap hb.regular ha.arc_mem_boundary_iff (fun t ht => ha.eq_one_iff_of_lt ht)
    (fun t ht y => (hb.eq_one_iff_of_lt ht _).trans
      ((range_comp τ a).symm ▸ τ.injective.mem_set_image)) i (E := E) (E' := E')
    (fun u => (congrArg G.cappedDual (G.closure.glue i u ⟨0, by norm_num⟩)).symm) (fun u => by
      rw [hann, G.closure.glue]
      rfl) hE hEE'
  refine ⟨a, μ, e, c, τ, l, m, ⟨i, k, _, _, hik, h0, h1⟩, ⟨T, ha⟩, ⟨T', hb⟩, hμ, hμo, hμs, hτ, hl,
    hm, hm0, fun i u t => ?_⟩
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
  have := hcol i
  refine congrFun (Circle.eq_of_exp_eq (A := Circle × Icc (-1 : ℝ) 1)
    (F := fun p => l (G.sutures.collar i (p.1, p.2))) (G := fun p => m (p.2, G.closure.edge i p.1))
    (by fun_prop) (by fun_prop) (fun p => Circle.ext ?_) (z i, ⟨0, by norm_num⟩) ?_) (u, t)
  · rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [hn]))
      ((hann i p.1 p.2).symm.trans (hm _ _))
  · obtain ⟨s, hs⟩ := hz i
    exact (hl0 i).trans (hs ▸ (hm0 _ s).symm)

end FurtherProofs.InstantonKnot
