/-
Monopole Floer homology of a three-manifold which is cut and glued again crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Reglued
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.MetricsHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TubeMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.CompositeMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.TopFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Exists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Halves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.OuterDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Parts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.TubeJoin

/-!
# The homology of a crossing

A closed three-manifold is cut along two copies of a surface and glued again crosswise.  In the top
degree of the surface the sum of the monopole Floer homologies of all spin-c structures stays the
same: the maps of the trace, and of the trace that leads back, have composites which add up to
bijections.

## Main result

* `FurtherProofs.MonopoleKnot.Values.exists_addEquiv_of_isCrossing`
-/

open scoped Manifold ContDiff DirectSum
open Set Manifold SeibergWitten
open Manifold3 (IsMappingTorusMap)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y'] [CompactSpace Y'] [T2Space Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {a : ∀ i, (N i).Slice → Y} {a' : ∀ i, (N' i).Slice → Y'}
  {oN : ∀ i, Manifold.Orientation (𝓡 3) (N i).Slice}
  {oN' : ∀ i, Manifold.Orientation (𝓡 3) (N' i).Slice} {c : ℝ} {K : FramedSlice} {D : K.FloerData}
  {A B : Type} {F : A → ∀ i, (N i).FloerData} {G : B → ∀ i, (N' i).FloerData}

omit [CompactSpace Y'] in
/-- The composites of the maps of the halves of a trace add up to bijections. -/
private theorem nonempty_compositeSum_trace (V : Values) (hΨ : IsCrossing oS o o' u v Ψ)
    (ha : IsDivision o a) (ha' : IsDivision o' a') (hN : ∀ i, (N i).metric.IsOriented (oN i))
    (hN' : ∀ i, (N' i).metric.IsOriented (oN' i)) (hD : IsTubeDatum oS c D)
    (hF : IsTopFamily a oN u c F) (hG : IsTopFamily a' oN' v c G) {J : Trace o o' u Ψ}
    {W : Bordism N N'} {W' : Bordism N' N} (hW : J.IsPast a a' W) (hW' : J.IsFuture a a' W') :
    Nonempty (CompositeSum (fun x y (t : W.Classes (F x) (G y)) => V.onHomology t)
      fun y x (t : W'.Classes (G y) (F x)) => V.onHomology t) := by
  obtain ⟨⟨s, hs⟩, oK, q, e, θ, hK, hq, he, hθ, hθq, h1⟩ := hD
  obtain ⟨t⟩ := nonempty_tubeCut hΨ hK hq he
  obtain ⟨L, hL⟩ := t.exists_isOuter (N := N) hΨ ha
  refine V.nonempty_compositeSum (TubeCut.isTubeJoin hΨ hK hq he ha ha' hL hW hW') hs
    hF.eq_of_homologous hG.eq_of_homologous (fun x T hT => ?_) fun x T hT z hz => ?_
  · -- the fields at the outgoing ends
    choose w hw using fun i => T.bundle.exists_hasField (O := Ioi 0) ordConnected_Ioi
      (Set.ext fun p => ((W.outgoing i).mem_source_map p).trans (by simp))
      (T.isIdentification_frame (W.outgoing i).isIdentification)
    obtain ⟨E, hE, hEu, h3⟩ := hF.exists_degree_eq x true
    obtain ⟨y, hy⟩ := hG.exists_homologous w (fun i => (hw i).1) (fun i => (hw i).2.1)
      fun b' E' hE' hEv => (hW.sum_degree_dual hΨ ha ha' hN hN' hT hw hE hEu hE' hEv).symm.trans h3
    exact ⟨y, fun i => (hw i).of_homologous (G y i).contMDiff_field (G y i).field_ne_zero (hy i)⟩
  · -- the fields at the ends of the tubes
    have h2 (b : Bool) (hz : T.bundle.HasField (Y := K)
        (bif b then (L.incoming 0).map else (L.outgoing 0).map) z) :
        IsTuraevClass.degree oK K.isLocalFrameOn θ z = c := by
      obtain ⟨E, hE, hEu, h3⟩ := hF.exists_degree_eq x b
      exact (hL.sum_degree_eq hΨ hK he ha hN hT hE hEu hθ hθq hz).symm.trans h3
    rcases hz with hz | hz
    · exact h1 z hz.1 hz.2.1 (h2 false hz)
    · exact h1 z hz.1 hz.2.1 (h2 true hz)

/-- **The homology of a crossing.**  In the top degree of the surface the sums of the homologies of
all spin-c structures of both manifolds are isomorphic, by maps that belong to spin-c structures on
the trace. -/
theorem Values.exists_addEquiv_of_isCrossing (V : Values) (hΨ : IsCrossing oS o o' u v Ψ)
    (ha : IsDivision o a) (ha' : IsDivision o' a') (hN : ∀ i, (N i).metric.IsOriented (oN i))
    (hN' : ∀ i, (N' i).metric.IsOriented (oN' i)) (hD : IsTubeDatum oS c D)
    (hF : IsTopFamily a oN u c F) (hG : IsTopFamily a' oN' v c G) [DecidableEq A] [DecidableEq B] :
    ∃ (J : Trace o o' u Ψ) (W : Bordism N N'), J.IsPast a a' W ∧
      ∃ E : (⨁ x, Homology (boundary (F x))) ≃+ ⨁ y, Homology (boundary (G y)),
        ∀ x h y, E (DirectSum.of _ x h) y ≠ 0 → Nonempty (W.Structure (F x) (G y)) := by
  obtain ⟨J⟩ := nonempty_trace hΨ
  obtain ⟨J'⟩ := nonempty_trace hΨ.symm
  obtain ⟨W, hW⟩ := J.exists_isPast (N := N) (N' := N') hΨ ha ha'
  obtain ⟨W', hW'⟩ := J.exists_isFuture (N := N) (N' := N') hΨ ha ha'
  obtain ⟨X, hX⟩ := J'.exists_isPast (N := N') (N' := N) hΨ.symm ha' ha
  obtain ⟨X', hX'⟩ := J'.exists_isFuture (N := N') (N' := N) hΨ.symm ha' ha
  obtain ⟨f, hf⟩ := hW.exists_isDiffeomorphism hΨ hX'
  obtain ⟨f', hf'⟩ := hX.exists_isDiffeomorphism hΨ.symm hW'
  obtain ⟨ε, hε⟩ := V.exists_classes_equiv hf
  obtain ⟨ε', hε'⟩ := V.exists_classes_equiv hf'
  choose p hp using hε
  choose p' hp' using hε'
  refine ⟨J, W, hW, ?_⟩
  obtain ⟨E, hE⟩ := exists_addEquiv_of_compositeSum
    (nonempty_compositeSum_trace V hΨ ha ha' hN hN' hD hF hG hW hW')
    (CompositeSum.congr (nonempty_compositeSum_trace V hΨ.symm ha' ha hN' hN hD hG hF hX hX')
      (ε := ε') (ε' := ε) (fun y x => p' (G y) (F x)) (fun y x => hp' (G y) (F x))
      (fun x y => (p (F x) (G y)).symm) fun x y t => by
        have h1 := congrArg ((ε : ℤ) • ·) (hp (F x) (G y) ((p (F x) (G y)).symm t))
        rw [Equiv.apply_symm_apply, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_smul] at h1
        exact h1.symm)
  exact ⟨E, fun x h y h1 => (hE x h y h1).elim fun t => t.exists_rep.elim fun S _ => ⟨S⟩⟩

end FurtherProofs.MonopoleKnot
