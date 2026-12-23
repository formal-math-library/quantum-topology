/-
Monopole knot homology in the extreme degrees of two closures of one genus.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Genus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.MatchingExists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.SecondSurface

/-!
# Monopole homology of the closures of a knot

Two closures of a knot of one genus differ by a regluing that keeps the capped Seifert surface.  So
in the extreme degrees for this surface their monopole groups are isomorphic.

## Main results

* `MonopoleKnot.hasChernValue_star`: the value on a surface with the other orientation.
* `MonopoleKnot.Laws.nonempty_equiv_of_knotClosure`
-/

open scoped Manifold ContDiff Polynomial ComplexConjugate
open Set MonopoleFloer Sutured

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (SameClassOn isCircleMap_cappedDual connectedSpace_knotClosure)
open PropertyP (IsCircleMap)

section Values

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {η η' θ θ' : Y → ℂ} {k a : ℤ}

/-- The value changes its sign with the orientation of the surface. -/
theorem hasChernValue_star {s : Manifold.VectorFieldClass (𝓡 3) Y} (h : HasChernValue o s θ a) :
    HasChernValue o s (fun y => conj (θ y)) (-a) := by
  obtain ⟨-, -, -, -, -, -, -, hθ, hθ1, -⟩ := id h
  obtain ⟨b, hb⟩ := exists_hasChernValue o s (IsCircleMap.star ⟨hθ, hθ1⟩)
  have h1 : (fun y => θ y * conj (θ y)) = fun _ => 1 := funext fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ1, one_pow, Complex.ofReal_one]
  have h2 := hasChernValue_mul h hb
  have h3 := hasChernValue_exp o s (F := fun _ => 0) contMDiff_const
  rw [h1] at h2
  rwa [neg_eq_of_add_eq_zero_right (hasChernValue_unique h2 (by simpa using h3))]

/-- The structures with given values depend only on the classes of the surfaces. -/
theorem structuresWith_congr (hη : IsCircleMap η) (hη' : IsCircleMap η') (hθ : IsCircleMap θ)
    (hθ' : IsCircleMap θ') (h : SameClassOn univ η η') (h' : SameClassOn univ θ θ') :
    structuresWith o η θ k a = structuresWith o η' θ' k a :=
  ext fun _ => ⟨fun hs => ⟨hasChernValue_of_sameClassOn hs.1 hη' h,
    hasChernValue_of_sameClassOn hs.2 hθ' h'⟩, fun hs =>
      ⟨hasChernValue_of_sameClassOn hs.1 hη h.symm, hasChernValue_of_sameClassOn hs.2 hθ h'.symm⟩⟩

/-- The second surface may be given the other orientation. -/
theorem structuresWith_star :
    structuresWith o η (fun y => conj (θ y)) k a = structuresWith o η θ k (-a) := by
  refine ext fun s => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;>
    simpa using hasChernValue_star h

end Values

attribute [local instance] connectedSpace_knotClosure

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The extreme degrees do not depend on the closure.**  If the monopole groups of one closure
vanish in all degrees of larger absolute value for the capped Seifert surface, then the groups of
two closures of one genus in this degree are isomorphic. -/
theorem Laws.nonempty_equiv_of_knotClosure (L : Laws) {G G' : KnotClosure K}
    (hg : G.closure.genus = G'.closure.genus) (hg2 : 2 ≤ G.closure.genus) {a : ℤ}
    (ha : ∀ b, |a| < |b| → ∀ s ∈ structuresWith G.orientation G.closure.dual G.cappedDual
      (2 * G.closure.genus - 2) b, ∀ A : ModuleCat.{0} ℤ[X], IsCheckHomology G.orientation s A →
        Subsingleton A) {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum G.orientation (structuresWith G.orientation G.closure.dual
      G.cappedDual (2 * G.closure.genus - 2) a) V)
    (hW : IsHomologySum G'.orientation (structuresWith G'.orientation G'.closure.dual
      G'.cappedDual (2 * G'.closure.genus - 2) a) W) : Nonempty (V ≃ₗ[ℤ] W) := by
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := InstantonKnot.exists_isMatching
    (InstantonKnot.sameSeifertClass_sphere G G') (by
      have := GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one G
      have := GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one G'
      omega)
  obtain ⟨S, _, _, _, _, _, _, oS, u, v, f, Ψ, θ, e, h, -⟩ := hm.exists_isKnotRegluing (w := ∅)
    ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩ (by simp)
    isCompact_empty (empty_subset _)
  obtain ⟨g, hS, hgG⟩ :=
    InstantonKnot.exists_isOfType_of_isDual oS G.closure h.isOpenEmbedding_source h.isDual
  obtain ⟨η, hηv, hη, -⟩ :=
    InstantonKnot.exists_isDual h.isOpenEmbedding_target h.isLocalDiffeomorph_target one_pos
  have hd (C : KnotClosure K) : IsCircleMap C.closure.dual :=
    ⟨C.closure.contMDiff_dual, C.closure.norm_dual⟩
  have hc' := isCircleMap_cappedDual G'
  rw [← hg, ← hgG, structuresWith_congr (hd G') hη hc' hc' (h.sameClassOn_dual η hηv) (.refl _ _)]
    at hW
  simp only [← hgG, structuresWith_congr (hd G) (hd G) (isCircleMap_cappedDual G) h.isCircleMap
    (.refl _ _) h.sameClassOn_source] at hV ha
  have hlt {b c : ℤ} (hb : 0 ≤ b) (hbc : b < c) : |b| < |c| := by
    rw [abs_of_nonneg hb]
    exact hbc.trans_le (le_abs_self c)
  rcases le_total 0 a with h0 | h0
  · exact L.nonempty_equiv_of_isConnected hS (by omega) h.toIsSmoothlyReglued h.preserves_collar
      h.preserves (hd G) h.isDual hη hηv h.isCircleMap hc' h.apply_gluing h.apply_collar
      h.isConnected h.regular h.sameClassOn_target (fun b hb => ha b (hlt h0 hb)) hV hW
  -- the second surface with the other orientation
  have h1 (z : ℂ) : conj z = 1 ↔ z = 1 := map_eq_one_iff _ (starRingEnd ℂ).injective
  rw [← neg_neg a, ← structuresWith_star] at hV hW
  refine L.nonempty_equiv_of_isConnected hS (by omega) h.toIsSmoothlyReglued h.preserves_collar
    h.preserves (hd G) h.isDual hη hηv h.isCircleMap.star hc'.star (e := fun p => conj (e p))
    (fun p => congrArg conj (h.apply_gluing p)) (fun p t => congrArg conj (h.apply_collar p t))
    (by simpa only [h1] using h.isConnected) (fun p hp => ?_) ?_ (fun b hb => ?_) hV hW
  · obtain ⟨hfp, hp'⟩ := h.regular p ((h1 _).1 hp)
    refine ⟨hfp, fun h3 => hp' ?_⟩
    have h4 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) p
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt
      ((Complex.conjCLE.contDiff.contMDiff.comp h.contMDiff).mdifferentiableAt (by simp))
    rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (Complex.conjCLE ∘ e) p = 0 from h3,
      ContinuousLinearMap.comp_zero] at h4
    rwa [show (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ Complex.conjCLE ∘ e = e from
      funext fun _ => Complex.conj_conj _] at h4
  · obtain ⟨l, hl, hle⟩ := h.sameClassOn_target
    refine ⟨-l, hl.neg, fun y hy => ?_⟩
    show conj (θ (Ψ.symm y)) = _
    rw [show θ (Ψ.symm y) = _ from hle y hy, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, Complex.ofReal_neg, neg_mul_comm]
  · rw [structuresWith_star]
    exact ha (-b) (by rw [abs_neg, ← abs_neg a]; exact hlt (by omega) hb)

end FurtherProofs.MonopoleKnot
