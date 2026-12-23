import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.FingerTriples
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.NearMaps

/-!
# The signed triangle maps of a small finger

On both triples of a small finger of a diagram with one basepoint let some systems for all tamed
paths carry systems for triangles, let the signed ends of triangles balance and let every short
shift have one rigid triangle from each generator to its image.  As the top crossings of two waves
are a near cycle, there are then the triangle maps of the finger in both directions (Ozsváth and
Szabó, the proof of Theorem 7.3).

## Main definitions

* `FurtherProofs.DInvariant.FarFloer.Based.HasFingerCounts`: the rigid triangles of short shifts.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hasHatFingerMaps_of_counts`: the maps of a finger.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS

open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve topPoint)

open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)

open FarFloer.Signs (IsTangencyAt IsBandShift IsTranslateBy)

open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

open FurtherProofs.DInvariant

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {D : BasedDiagram} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- The top crossings of two small waves are a cycle of some system of the middle pair of an
admissible triple on good paths near the complex structure. -/
private theorem exists_nearCycle {v v' : ℝ × ℝ} {hb : IsDiagramFamily D (bandCurve G v)}
    {hc : IsDiagramFamily D (bandCurve G v')}
    {hab : CurveFamily.Crosses D.lower (bandCurve G v)}
    {hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v')}
    {hac : CurveFamily.Crosses D.lower (bandCurve G v')}
    {h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅}
    (hG : IsBandFamily (range D.w ∪ Q) G) (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v')
    (hθ : SymmetricProductSpace.mk (topPoint G v v') ∈
      torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v'))
    (hadm : (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible)
    (Δ : Based.MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3)) :
    ∃ obc : Systems (Δ.pairData 1 2 (by decide)),
      HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) obc ⟨_, hθ⟩ := by
  obtain ⟨o, ho⟩ := Isotopy.exists_system_topCycle
    (D := (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).pair 1 2 (by decide))
    (G := G) ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl h)⟩
    hv hv' hne (fun _ => rfl) (fun _ => rfl) (Δ.pairData 1 2 (by decide)) ⟨⟨_, hθ⟩, mem_univ _⟩ rfl
  have hgood := Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num)
    (show (1 : Fin 3) ≠ 2 by decide) (hadm.pair (by decide))
  exact ⟨o, fun O hO => (ho _ hgood O hO).imp fun J h => ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

/-- Near the complex structure every generic family on either triple of a small finger has one
rigid triangle through the top crossings from each generator to its image under a short shift, or
to it from the image. -/
def HasFingerCounts (D : BasedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
    ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))) (T : D.Surface → D.Surface),
      IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T →
      (∀ hXY h3, (withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3).IsAdmissible →
        ∀ Δ : Based.MultiAnalyticData (withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3),
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ D.lower)
                (range ∘ bandCurve G (-(c * a), 0)) (range ∘ bandCurve G (c * a, 0))
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧
                ∀ (x : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (-(c * a), 0))))
                  (v : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c * a, 0)))),
                  IsTranslateBy D.lower T x.1 v.1 →
                  (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G (-(c * a), 0))
                    (range ∘ bandCurve G (c * a, 0)) D.w K x.1
                    (SymmetricProductSpace.mk (topPoint G (-(c * a), 0) (c * a, 0)))
                    v.1).ncard = 1) ∧
      ∀ hYX h3, (withTriple (isDiagramFamily_lower D) hY hX hxY hYX hxX h3).IsAdmissible →
        ∀ Δ : Based.MultiAnalyticData (withTriple (isDiagramFamily_lower D) hY hX hxY hYX hxX h3),
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ D.lower)
                (range ∘ bandCurve G (c * a, 0)) (range ∘ bandCurve G (-(c * a), 0))
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧
                ∀ (x : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c * a, 0))))
                  (v : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (-(c * a), 0)))),
                  IsTranslateBy D.lower T v.1 x.1 →
                  (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G (c * a, 0))
                    (range ∘ bandCurve G (-(c * a), 0)) D.w K x.1
                    (SymmetricProductSpace.mk (topPoint G (c * a, 0) (-(c * a), 0)))
                    v.1).ncard = 1

/-- **The triangle maps of a small finger** of a based diagram, from systems for
triangles on admissible triples, signed ends and counts. -/
theorem hasHatFingerMaps_of_counts
    (hbase : ∀ {N : Based.MultiDiagram 3} (Δ : Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2)
    (hends : HasHatSignedEnds)
    (hQ : Q.Finite) (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    (hcount : HasFingerCounts D G a) : HasHatFingerMaps D G a := by
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  obtain ⟨δ, hδ, hcount⟩ := hcount
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hcount, eventually_fingerTriples hQ hwit hG W, hsmall, self_mem_nhdsWithin]
    with c hc htri hca (hc0 : 0 < c) hX hxX hY hxY _ _ T hT
  obtain ⟨hb, hd'⟩ := hc hX hxX hY hxY T hT
  obtain ⟨⟨hXY, h3, M⟩, hYX, h3', M'⟩ := htri hX hxX hY hxY
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e => by
    have : c * a = 0 := by linarith [congrArg Prod.fst e]
    exact mul_ne_zero hc0.ne' ha this
  have hv : |c * a| + |(0 : ℝ)| < 1 := by simpa using hca
  have hv' : |-(c * a)| + |(0 : ℝ)| < 1 := by simpa using hca
  constructor
  · refine ⟨SymmetricProductSpace.mk (topPoint G (-(c * a), 0) (c * a, 0)), ?_⟩
    obtain ⟨Δ⟩ := nonempty_multiAnalyticData
      (withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3)
    obtain ⟨obc, hθ⟩ := exists_nearCycle hG hv' hv hne M.mem M.admissible Δ
    refine ⟨Δ.pairData 0 2 (by decide), Δ.pairData 0 1 (by decide), fun o' => ?_⟩
    obtain ⟨o, ho⟩ := exists_thirdSystem_hatMap (Δ := Δ) M.admissible
      hends (hbase Δ M.admissible) M.joined hθ
      (Or.inr (Signs.hasLoopsIn_bandCurve hG hv' hv)) M.span o'
    exact ⟨o, ho.hasNearHatMaps (hb hXY h3 M.admissible Δ)⟩
  · refine ⟨SymmetricProductSpace.mk (topPoint G (c * a, 0) (-(c * a), 0)), ?_⟩
    obtain ⟨Δ⟩ := nonempty_multiAnalyticData
      (withTriple (isDiagramFamily_lower D) hY hX hxY hYX hxX h3')
    obtain ⟨obc, hθ⟩ := exists_nearCycle hG hv hv' hne.symm M'.mem M'.admissible Δ
    refine ⟨Δ.pairData 0 2 (by decide), Δ.pairData 0 1 (by decide), fun o' => ?_⟩
    obtain ⟨o, ho⟩ := exists_thirdSystem_hatMap (Δ := Δ) M'.admissible
      hends (hbase Δ M'.admissible) M'.joined hθ
      (Or.inr (Signs.hasLoopsIn_bandCurve hG hv hv')) M'.span o'
    exact ⟨o, ho.hasNearHatMaps (R := fun x v => IsTranslateBy D.lower T v x)
      (hd' hYX h3' M'.admissible Δ)⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
