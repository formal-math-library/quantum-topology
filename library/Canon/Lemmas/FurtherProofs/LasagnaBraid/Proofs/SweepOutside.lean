/-
Runs of two families of links without a reversed crossing.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepFamily
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinRegular

/-!
# Runs without the pair

Two links with one shadow and the same orders at every double point are drawn by the same diagrams.
So a drawing of both goes along a run with regular shadow by one motion of the plane, two drawings
of both differ by one comparison, and the two runs have one map.

## Main results

* `FurtherProofs.LasagnaBraid.draws_of_sameOrder`: one diagram draws both links.
* `FurtherProofs.LasagnaBraid.exists_commonChange`: one comparison serves both links.
* `FurtherProofs.LasagnaBraid.exists_commonStep`: **runs without the pair have one map.**
* `FurtherProofs.LasagnaBraid.exists_sweepOutsideStep`: the outer stretches of a sweep.
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode Knot CategoryTheory
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' L'' K K' K'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **One diagram draws both links** of one shadow and the same orders. -/
theorem draws_of_sameOrder {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hK : ∀ i s, planeProj (K i s) = planeProj (L i s))
    (hord : ∀ i s j t, planeProj (L i s) = planeProj (L j t) → L i s 2 < L j t 2 →
      K i s 2 < K j t 2)
    (hd : Draws D L h) : Draws D K h :=
  switchAt_empty (D := D) ▸ draws_switchAt hd hK fun _ _ i s j t _ hi hj hlt =>
    iff_of_false (lt_asymm (hord i s j t (hi.trans hj.symm) hlt)) (Finset.notMem_empty _)

/-- **One comparison serves both links.** -/
theorem exists_commonChange (hK : ∀ i s, planeProj (K i s) = planeProj (L i s))
    (hord : ∀ i s j t, planeProj (L i s) = planeProj (L j t) → L i s 2 < L j t 2 →
      K i s 2 < K j t 2)
    {a b : SameLink.Drawing L} (hab : Relation.ReflTransGen (SameLink.Drawing.Step N) a b)
    (ha : Draws a.diagram K a.chart) :
    ∃ (hb : Draws b.diagram K b.chart) (F : GradedChainMap N a.diagram b.diagram 0),
      IsComparison (periodOne a) (periodOne b) (FoamKom.homMk F) ∧
        IsComparison (periodOne (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha))
          (periodOne (SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb))
          (FoamKom.homMk F) := by
  induction hab with
  | refl =>
    obtain ⟨F, -, hFid⟩ := exists_isTracingMap_id (N := N) a.uncoloured
    exact ⟨ha, F, hFid.symm ▸ .refl _, hFid.symm ▸ .refl _⟩
  | @tail b c _ hs ih =>
    obtain ⟨hb, F, hF, hF'⟩ := ih
    obtain ⟨ψ, σ, F₂, H, hF₂, hH, hdraw, h₀, h₁⟩ := hs
    have hc := draws_of_sameOrder hK hord c.draws
    have h₂ : IsComparison (periodOne b) (periodOne c) (FoamKom.homMk F₂) :=
      .step H hF₂ hH (fun t ht => draws_ofPeriodOne_iff.2 (hdraw t ht)) h₀ h₁
    have h₂' : IsComparison
        (periodOne (SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb))
        (periodOne (SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc))
        (FoamKom.homMk F₂) :=
      .step H hF₂ hH (fun t ht => draws_ofPeriodOne_iff.2
        (draws_of_sameOrder hK hord (hdraw t ht))) h₀ h₁
    obtain ⟨F₃, -, e⟩ := exists_compose_zero F F₂
    exact ⟨hc, F₃, e.symm ▸ hF.trans h₂, e.symm ▸ hF'.trans h₂'⟩

/-- One motion of the plane takes a diagram along two isotopies with one regular shadow and the
same orders. -/
theorem exists_commonMotion {f : Link.Isotopy L L'} {g : Link.Isotopy K K'}
    (hf₀ : f.toFun 0 = L) (hf₁ : f.toFun 1 = L') (hg₀ : g.toFun 0 = K) (hg₁ : g.toFun 1 = K')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (f.toFun t))
    (hsh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, planeProj (g.toFun t i s) = planeProj (f.toFun t i s))
    (hord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s j u, planeProj (f.toFun t i s) = planeProj (f.toFun t j u) →
      f.toFun t i s 2 < f.toFun t j u 2 → g.toFun t i s 2 < g.toFun t j u 2)
    (a : SameLink.Drawing L) :
    ∃ (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ψ : Fin n → ℝ → ℝ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧ (∀ p, G 0 p = p) ∧
      (∀ i s, G 1 (planeProj (L i s)) = planeProj (L' i (ψ i s))) ∧
      (∀ i s, G 1 (planeProj (K i s)) = planeProj (K' i (ψ i s))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Draws a.diagram (f.toFun t) (a.chart.trans (G t)) ∧
        Draws a.diagram (g.toFun t) (a.chart.trans (G t)) := by
  obtain ⟨D, h, hu, hap, hd⟩ := a
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i => f.contDiff_apply i
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := PlanarStep.exists_planeMotion hsm hreg
  have hd₀ : Draws D (f.toFun 0) h := hf₀.symm ▸ hd
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hdraws : ∀ t ∈ Icc (0 : ℝ) 1, Draws D (f.toFun t) (h.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hd₀ (fun i => (hsm i).continuous) hreg hG hG0 hφ hφc hφ0 hGF ht
  refine ⟨G, φ 1, hG, hG0, fun i s => ?_, fun i s => ?_, fun t ht =>
    ⟨hdraws t ht, draws_of_sameOrder (hsh t ht) (hord t ht) (hdraws t ht)⟩⟩
  · have := hGF 1 h11 i s
    rwa [hf₀, hf₁] at this
  · have := hGF 1 h11 i s
    rwa [← hsh 0 h01, ← hsh 1 h11, hg₀, hg₁] at this

/-- A drawing of both links goes along two isotopies with one regular shadow and the same orders,
by one map. -/
theorem exists_commonRun (hN : 2 ≤ N) {f : Link.Isotopy L L'} {g : Link.Isotopy K K'}
    (hf₀ : f.toFun 0 = L) (hf₁ : f.toFun 1 = L') (hg₀ : g.toFun 0 = K) (hg₁ : g.toFun 1 = K')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (f.toFun t))
    (hsh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, planeProj (g.toFun t i s) = planeProj (f.toFun t i s))
    (hord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s j u, planeProj (f.toFun t i s) = planeProj (f.toFun t j u) →
      f.toFun t i s 2 < f.toFun t j u 2 → g.toFun t i s 2 < g.toFun t j u 2)
    (a : SameLink.Drawing L) (ha : Draws a.diagram K a.chart) :
    ∃ (b : SameLink.Drawing L') (hb : Draws b.diagram K' b.chart)
      (F : GradedChainMap N a.diagram b.diagram 0),
      IsPowerNormal 0 F ∧ CarriesDots N a b F ∧
      CarriesDots N (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha)
        (SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb) F ∧
      (∀ S : LinkCobordism L L', S.IsTrackOf f →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism K K', S.IsTrackOf g →
        IsMovieMap N k (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha).toDrawnLink
          (SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb).toDrawnLink S
          (F.homologyMap k) :=
  (exists_commonMotion hf₀ hf₁ hg₀ hg₁ hreg hsh hord a).elim fun G h => h.elim fun ψ p =>
  (exists_isotopyMap_refl (N := N) a.uncoloured).elim fun F hF =>
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ⟨⟨a.diagram, a.chart.trans (G 1), a.uncoloured, a.apart,
      hf₁.subst (motive := fun L => Draws a.diagram L (a.chart.trans (G 1)))
        (p.2.2.2.2 1 h11).1⟩,
    hg₁.subst (motive := fun K => Draws a.diagram K (a.chart.trans (G 1))) (p.2.2.2.2 1 h11).2,
    F, isPowerNormal_of_isTracingMap hN hF.1,
    carriesDots_of_motion (g := G 1) (ψ := ψ) p.2.2.1 hF.1,
    carriesDots_of_motion (g := G 1) (ψ := ψ) p.2.2.2.1 hF.1,
    isMovieMap_of_motion f p.1 p.2.1 (fun t ht => (p.2.2.2.2 t ht).1) hF.1,
    isMovieMap_of_motion g p.1 p.2.1 (fun t ht => (p.2.2.2.2 t ht).2) hF.1⟩

/-- **Runs without the pair have one map.**  On a stretch with regular shadow along which two
families have the same orders, any two drawings of both links at its ends have one map, of power
zero, that carries the dots and is the map of both movies. -/
theorem exists_commonStep (hN : 2 ≤ N) {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R) {x y : ℝ} (hxy : x ≤ y)
    (hreg : ∀ u ∈ Icc x y, ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Q u))
    (hsh : ∀ u ∈ Icc x y, ∀ i s, planeProj (R u i s) = planeProj (Q u i s))
    (hord : ∀ u ∈ Icc x y, ∀ i s j t, planeProj (Q u i s) = planeProj (Q u j t) →
      Q u i s 2 < Q u j t 2 → R u i s 2 < R u j t 2)
    (a : SameLink.Drawing (Q x)) (c : SameLink.Drawing (Q y))
    (ha : Draws a.diagram (R x) a.chart) (hc : Draws c.diagram (R y) c.chart) :
    ∃ F : GradedChainMap N a.diagram c.diagram 0,
      IsPowerNormal 0 F ∧ CarriesDots N a c F ∧
      CarriesDots N (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha)
        (SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc) F ∧
      (∀ S : LinkCobordism (Q x) (Q y),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
          IsMovieMap N k a.toDrawnLink c.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism (R x) (R y),
        S.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R x = R x) (rfl : R y = R y)) →
          IsMovieMap N k
            (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha).toDrawnLink
            (SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc).toDrawnLink S
            (F.homologyMap k) := by
  let w : ℝ → ℝ := fun v => x + Link.Isotopy.profile v • (y - x)
  have hw : ∀ v, w v ∈ Icc x y := fun v => by
    obtain ⟨h₀, h₁⟩ := Link.Isotopy.profile_mem_Icc v
    simp only [w, smul_eq_mul, mem_Icc]
    constructor <;> nlinarith
  have hw0 : w 0 = x := by simp [w, Link.Isotopy.profile_of_le]
  have hw1 : w 1 = y := by simp [w, Link.Isotopy.profile_of_ge (t := 1) (by norm_num)]
  have hy : y ∈ Icc x y := right_mem_Icc.2 hxy
  exact (exists_commonRun (k := k) hN (f := Link.Isotopy.alongTo hQ rfl rfl)
    (g := Link.Isotopy.alongTo hR rfl rfl) (congrArg Q hw0) (congrArg Q hw1) (congrArg R hw0)
    (congrArg R hw1) (fun v _ => hreg _ (hw v)) (fun v _ => hsh _ (hw v))
    (fun v _ => hord _ (hw v)) a ha).elim fun b h => h.elim fun hb h => h.elim fun F p =>
    (exists_commonChange (N := N) (hsh y hy) (hord y hy) (SameLink.isJoined N b c).1 hb).elim
    fun _ h => h.elim fun F' q =>
    (exists_compose_piece (a := a) (b := b) (c := c) p.1
      (isPowerNormal_of_isComparison (a := b) (b := c) hN q.1) p.2.1
      (carriesDots_of_isComparison (a := b) (b := c) q.1) p.2.2.2.1
      (isMovieMap_refl_of_isComparison (a := b) (b := c) q.1)).elim fun H u =>
    (exists_compose_piece
      (a := SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha)
      (b := SameLink.Drawing.mk b.diagram b.chart b.uncoloured b.apart hb)
      (c := SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc) p.1
      (isPowerNormal_of_isComparison (a := b) (b := c) hN q.1) p.2.2.1
      (carriesDots_of_isComparison q.2) p.2.2.2.2
      (isMovieMap_refl_of_isComparison q.2)).elim fun H' u' =>
    have e : FoamKom.IsHomotopic H H' := u.1.symm.trans u'.1
    ⟨H, u.2.1, u.2.2.1, u'.2.2.1.of_isHomotopic e,
      isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hQ x y) u.2.2.2,
      isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hR x y) fun S hS =>
        (FoamKom.homologyMap_eq_of_isHomotopic (k := k) e).symm ▸ u'.2.2.2 S hS⟩

open Lasagna.CableBraid in
/-- **The outer stretches of a sweep and of the opposite one have one map**: there the level has
absolute value above one and the two sweeps order every double point alike. -/
theorem exists_sweepOutsideStep {m : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep}
    {η σ γ d : ℝ} (hN : 2 ≤ N) (h : S.IsFine η σ γ d) (h' : S.opposite.IsFine η σ γ d) {x y : ℝ}
    (hxy : x ≤ y) (hev : ∀ u ∈ Icc x y, u ∉ eventTimes h)
    (hlev : ∀ u ∈ Icc x y, 1 < |S.profile.level u|)
    (a : SameLink.Drawing (sweepLink h x)) (c : SameLink.Drawing (sweepLink h y))
    (ha : Draws a.diagram (sweepLink h' x) a.chart)
    (hc : Draws c.diagram (sweepLink h' y) c.chart) :
    ∃ F : GradedChainMap N a.diagram c.diagram 0,
      IsPowerNormal 0 F ∧ CarriesDots N a c F ∧
      CarriesDots N (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha)
        (SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc) F ∧
      (∀ S' : LinkCobordism (sweepLink h x) (sweepLink h y),
        S'.IsTrackOf (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
          (rfl : sweepLink h x = sweepLink h x) (rfl : sweepLink h y = sweepLink h y)) →
          IsMovieMap N k a.toDrawnLink c.toDrawnLink S' (F.homologyMap k)) ∧
      ∀ S' : LinkCobordism (sweepLink h' x) (sweepLink h' y),
        S'.IsTrackOf (Link.Isotopy.alongTo (isLinkFamily_sweepLink h')
          (rfl : sweepLink h' x = sweepLink h' x) (rfl : sweepLink h' y = sweepLink h' y)) →
          IsMovieMap N k
            (SameLink.Drawing.mk a.diagram a.chart a.uncoloured a.apart ha).toDrawnLink
            (SameLink.Drawing.mk c.diagram c.chart c.uncoloured c.apart hc).toDrawnLink S'
            (F.homologyMap k) :=
  exists_commonStep hN (isLinkFamily_sweepLink h) (isLinkFamily_sweepLink h') hxy
    (fun u hu => exists_isProjectionOf_sweepLink h (hev u hu))
    (fun u _ i s => planeProj_curve_opposite S u i s)
    (fun u hu i s j t hij hlt => by
      show (S.opposite.winding u).curve i s 2 < (S.opposite.winding u).curve j t 2
      rw [curve_two, curve_two]
      refine height_lt_opposite h (hlev u hu) hij ?_
      rwa [← curve_two, ← curve_two]) a c ha hc

end FurtherProofs.LasagnaBraid

end
