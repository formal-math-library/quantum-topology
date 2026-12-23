/-
The tuples at which the three moves of a sweep start are cycles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThirdCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepCyclesCorner
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPairCycles

/-!
# The cycles of the moves of a sweep

The last pair of each step is the cores with the dipped family, that with the pushed family, or
that with the cores again.  Read at the two points beside the first slot, and in the third step at
`w` with the labels there, the tuple at which the move starts is a cycle in every multiplicity.
In the third step the two points are beside the meridian in the span of the finger or are missed
by its band altogether.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_cycle_move_first`, `exists_cycle_move_second`:
  the first two moves.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_cycle_move_third`: the third.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FloerAnalysis.Weighted HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

namespace IsTwistedSystem

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν ρ' : ℝ} {γ δ : Circle → S} {i : ℤ}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hG : IsCurveBand T ι q
    (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hz : F.zPoint ∈ Z)
  (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
  (hκ : 0 ≤ κ) (hν : 0 < ν)

include D hG P hz hfree hκ hν

/-- **The move of the first step starts at a cycle.** -/
theorem exists_cycle_move_first (hκν : κ + ν < 1 / 8) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F ![(1 / 4, 0), 0, dipWave]
        ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)])
      (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
        ![(1 / 4, 0), 0, dipWave]
        ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] l))
      (Δ : MultiAnalyticData (W.diagram _ hp)) (θ : Gen F.core (dipFamily F κ)) (Z₁ : ℝ),
      Z₁ ∈ Ioo (8 / 5 : ℝ) 2 → dippedHeight κ Z₁ = 0 →
      θ.1 = moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z₁, 0)) →
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
          ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
        ∀ N m' y, discSum (twistedValue N m') F.core (dipFamily F κ)
          ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
            G (windowParam a₀ δ₀ q 0 (1 / 4), v)] J θ y = 0 := by
  obtain ⟨ρ, hρ, hrow, hseg, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν
  refine ⟨ρ, hρ, fun v hv W hp Δ θ Z₁ hZ hZ0 hθ => ?_⟩
  obtain ⟨R, hR, hzR, hleft, hRC⟩ := hrow v hv
  obtain ⟨⟨s₁, -, hs₁⟩, -⟩ := hpts v hv.1.ne' (by rw [abs_of_pos hv.1]; exact hv.2) _ rfl
  obtain ⟨R', hR', hRC', -, hm, hpl⟩ := exists_isPreconnected_across
    (C := circleSet F.core ∪ circleSet (dipFamily F κ)) P.isBand.contMDiff.continuous hv.1.le hR
    (fun x hx h => (hRC x hx).2 (by
      rcases h with h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h))]))
    hzR hleft fun u hu h => (hseg u (hu.trans hv.2)).2 (by
      rcases h with h | h
      exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h)])
  exact holdsForGenericPath_cycle_dip hκ (by linarith)
    (W.isMovePair (i := 1) (j := 2) (by decide)) hs₁.symm
    (fun h => h.elim (hp 2) (hp 3)) hZ hZ0 hθ rfl hR' hRC' hm hpl (Δ.pairData 2 3 (by decide))

/-- **The move of the second step starts at a cycle.** -/
theorem exists_cycle_move_second (hκν : κ + ν < 1 / 8)
    (hdip : ∀ u, e (graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F
        ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
          ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)])
      (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
        ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
          ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] l))
      (Δ : MultiAnalyticData (W.diagram _ hp))
      (θ : Gen (dipFamily F κ) (pushedFamily F κ ν e)) (Z₂ : ℝ),
      Z₂ ∈ Ioo (1 / 2 : ℝ) (3 / 4) → loweredHeight κ ν Z₂ = dippedHeight κ Z₂ →
      θ.1 = moveTuple F dipWave lowWave (F.band F.μ (F.s₀ + π + Z₂, -(1 / 8))) →
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
          ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
        ∀ N m' y, discSum (twistedValue N m') (dipFamily F κ) (pushedFamily F κ ν e)
          ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
            G (windowParam a₀ δ₀ q 0 (1 / 4), v)] J θ y = 0 := by
  obtain ⟨ρ, hρ, hrow, hseg, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν
  refine ⟨ρ, hρ, fun v hv W hp Δ θ Z₂ hZ hZ0 hθ => ?_⟩
  have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  obtain ⟨R, hR, hzR, hleft, hRC⟩ := hrow v hv
  obtain ⟨⟨s₁, -, hs₁⟩, -⟩ := hpts v hv.1.ne' hv' _ rfl
  obtain ⟨R', hR', hRC', -, hm, hpl⟩ := exists_isPreconnected_across
    (C := circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e))
    P.isBand.contMDiff.continuous hv.1.le hR
    (fun x hx h => (hRC x hx).2 (by
      rcases h with h | h
      exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h)]))
    hzR hleft fun u hu h => (hseg u (hu.trans hv.2)).2 (by
      rcases h with h | h
      exacts [Or.inl (Or.inr h), Or.inr h])
  exact P.holdsForGenericPath_cycle_low hκ hν hκν
    (W.isMovePair (i := 1) (j := 2) (by decide)) hdip hs₁.symm (hseg v hv').1
    (fun h => h.elim (hp 2) (hp 3)) hZ hZ0 hθ rfl hR' hRC' hm hpl (Δ.pairData 2 3 (by decide))

end IsTwistedSystem

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K₀} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The move of the third step starts at a cycle.**  If `q` divides `i + 1` the labels are cut
beside the meridian in the span of the finger; else its band misses the two points. -/
theorem exists_cycle_move_third
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (I : BP.MoveInputs)
    {m a : ℕ} {b c η φ κ ν ρ' : ℝ} {γ δ : Circle → G.S}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε b c η φ γ δ)
    {i : ℤ} {Z : Set G.S} {P : ℝ × ℝ → G.S} {e : G.S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ G.S}
    (hP : IsCurveBand T (level G.collar ∘ G.Φ) q (stackedLevel (n + q * m) G.a₀ G.δ₀
      (angleStrands G.σ (twistLevel q n m a G.ε (b + c)))) ρ' P)
    (hpush : IsFingerPush G.F G.a₀ G.δ₀ q i κ ν δ Z P e) (hz : G.F.zPoint ∈ Z)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
    (hrad : ∀ r : ℝ, |r| ≤ 1 / 4 → G.F.band G.F.μ (G.F.s₀, r) ∈ Z) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple G.F
        ![(1 / 4, 0), lowWave, 0]
        ![δ, ⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀), G.F.core G.F.μ])
      (hw : ∀ l, G.F.wPoint ∉ circleSet (waveFamilies G.F ![(1 / 4, 0), lowWave, 0]
        ![δ, ⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀), G.F.core G.F.μ] l))
      (Δ : MultiAnalyticData (W.diagram _ hw)) (θ : Gen (pushedFamily G.F κ ν e) G.F.core) (u₁ : ℝ),
      u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2) →
      fingerEdge G.a₀ G.δ₀ q i ν u₁ = windowParam G.a₀ G.δ₀ q (i + 1) 0 →
      θ.1 = moveTuple G.F lowWave 0 (P (windowParam G.a₀ G.δ₀ q (i + 1) 0, u₁)) →
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
          ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
        ∀ N m' y, discSum (twistedValue N m') (pushedFamily G.F κ ν e) G.F.core
          ![G.F.wPoint, P (windowParam G.a₀ G.δ₀ q 0 (1 / 4), -v),
            P (windowParam G.a₀ G.δ₀ q 0 (1 / 4), v)] J θ y = 0 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hP hpush hz G.free hκ hν hκν
  refine ⟨ρ, hρ, fun v hv W hw Δ θ u₁ hu₁ hgu hθ => ?_⟩
  set y₀ := windowParam G.a₀ G.δ₀ q 0 (1 / 4) with hy₀
  set w : Fin 3 → G.S := ![G.F.wPoint, P (y₀, -v), P (y₀, v)] with hwdef
  have hq := D.second.strands.pos
  have hν8 : ν < 1 / 8 := by linarith
  have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  have hpos := hpts v hv.1.ne' hv' _ rfl
  have hneg := hpts (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) _ rfl
  obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν G.F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν G.F.s₀ s
  have hb : ∀ s, |lowHeight κ ν G.F.s₀ s| < 3 / 4 := fun s => (hm s).2.1.trans (by norm_num)
  have hb1 : ∀ s, |lowHeight κ ν G.F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hlow : lowHeight κ ν G.F.s₀ G.F.s₀ = -(1 / 4) - κ - ν := by
    rw [lowHeight, show G.F.s₀ - (G.F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
  have hr : (-(1 / 4) : ℝ) ∈ Ioo (lowHeight κ ν G.F.s₀ G.F.s₀) 0 :=
    ⟨by rw [hlow]; linarith, by norm_num⟩
  have hr₁ : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hv0 : lowWave ≠ 0 := by simp [lowWave]
  have hlw : |lowWave.1| + |lowWave.2| ≤ 1 / 4 := by norm_num [lowWave]
  suffices ∀ C, C = waveFamily G.F 0 (G.F.core G.F.μ) →
      ∀ θ : Gen (pushedFamily G.F κ ν e) C,
      θ.1 = moveTuple G.F lowWave 0 (P (windowParam G.a₀ G.δ₀ q (i + 1) 0, u₁)) →
      ∀ N m', (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
          ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
        ∀ y, discSum (twistedValue N m') (pushedFamily G.F κ ν e) C w J θ y = 0 from
    (Δ.pairData 2 3 (by decide)).holdsForGenericPath_forall fun N =>
      (Δ.pairData 2 3 (by decide)).holdsForGenericPath_forall fun m' =>
        this _ waveFamily_core.symm θ hθ N m'
  rintro _ rfl θ hθ N m'
  have hp₀ : w 0 ∉ circleSet (pushedFamily G.F κ ν e) ∪
      circleSet (waveFamily G.F 0 (G.F.core G.F.μ)) := fun h => h.elim (hw 2) (hw 3)
  rcases D.row_label hpush hν hν8 ⟨hv.1, hv.2.trans_lt hρ.2⟩ (w := w) rfl rfl (fun k hk => by
      fin_cases k
      · exact absurd rfl hk
      · exact hneg.2.2.2.2.2.2.2
      · exact hpos.2.2.2.2.2.2.2) with ⟨-, y₁, v₁, hy₁, hv₁, h1, h2⟩ | ⟨-, hout⟩
  · exact hpush.holdsForGenericPath_thirdCycle hq D.second.frame.pos D.second.frame.le_one hν hν8
      hlw hv0 hb (fun s => (hm s).2.2) hr hr₁ (hrad _ (by norm_num)) (hrad _ (by norm_num))
      hu₁ hgu hy₁ (by rw [abs_of_pos hv₁.1]; exact hv₁.2) rfl h1 h2 hθ I D.second.frame
      G.isCollar ho G.isTunnel G.isHandlebody hp₀ (Δ.pairData 2 3 (by decide)) N m'
  -- the band of the finger misses the two points
  have hmiss : ∀ k, k ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan G.a₀ G.δ₀ q i ν → |p.2| < 1 →
      P p ≠ w k := by
    intro k hk p hp1 hp2 he
    obtain ⟨u, hu, hue⟩ : ∃ u : ℝ, |u| ≤ ρ ∧ w k = P (y₀, u) := by
      fin_cases k
      exacts [absurd rfl hk, ⟨-v, by rwa [abs_neg], rfl⟩, ⟨v, hv', rfl⟩]
    have he2 : p.2 = u :=
      (hpush.isBand.injective p (y₀, u) hp2 (hu.trans_lt (by linarith [hρ.2])) (he.trans hue)).1
    exact (hout k hk).2
      ⟨p, ⟨hp1, by constructor <;> linarith [(abs_le.1 hu).1, (abs_le.1 hu).2, hρ.2]⟩, he⟩
  have hpush' : IsFingerPush G.F G.a₀ G.δ₀ q i κ ν δ (Z ∪ {w 1, w 2}) P e :=
    { hpush with
      misses := fun p hp1 hp2 => by
        rintro (h | h | h)
        exacts [hpush.misses p hp1 hp2 h, hmiss 1 (by decide) p hp1 hp2 h,
          hmiss 2 (by decide) p hp1 hp2 h] }
  have hwt : ∀ k, w k ∈ tunnelOutside G.F (pushedFamily G.F κ ν e)
      (waveFamily G.F 0 (G.F.core G.F.μ)) := fun k => by
    have hside : k ≠ 0 → w k ∈ tunnelOutside G.F (pushedFamily G.F κ ν e)
        (waveFamily G.F 0 (G.F.core G.F.μ)) := fun hk => by
      obtain ⟨⟨h, ht⟩, -⟩ := hout k hk
      refine ⟨?_, ht⟩
      rw [waveFamily_core]
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun l hl => h (Or.inl (Or.inr (mem_iUnion.2 ⟨l, hl⟩))),
        fun l hl => h (Or.inr (mem_iUnion.2 ⟨l, hl⟩))⟩
    rcases eq_or_ne k 0 with rfl | hk
    exacts [hpush.band_mem_tunnelOutside hν hν8 hlw hb (by norm_num) (by norm_num) hr.1.ne'
      (hrad _ (by norm_num)), hside hk]
  have hwZ : ∀ k, w k ∈ Z ∪ {w 1, w 2} := fun k => by
    fin_cases k
    exacts [Or.inl (hrad _ (by norm_num)), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  refine hpush'.holdsForGenericPath_discSum_eq_zero hq D.second.frame.pos D.second.frame.le_one
    hν hν8 hlw hv0 hb (fun s => (hm s).2.2.ne) hu₁ hgu hwt (fun k => Or.inl (hwZ k))
    (fun y => hpush'.hasMeridianClasses_pushed hq D.second.frame.pos D.second.frame.le_one hν hν8
      hlw hv0 hb (fun s => (hm s).2.2) ⟨_, _, hr, rfl⟩ (hwZ 0)
      (band_notMem_belowCore hb1 (s := G.F.s₀) ⟨hr₁.1.le, hr₁.2⟩)
      (Or.inl (hrad _ (by norm_num))) y)
    (fun y χ g hg => hpush'.eq_of_periodic_pushed hq D.second.frame.pos D.second.frame.le_one hν
      hν8 hlw hv0 hb (fun s => (hm s).2.2) hg (hwt 1) (hwt 2) ?_)
    hθ I D.second.frame G.isCollar ho G.isTunnel G.isHandlebody hp₀
    (hpush.isAdmissible_pushed hq D.second.frame.pos D.second.frame.le_one hν hν8 hlw hv0 hb
      (fun s => (hm s).2.2) hr hr₁ (hrad _ (by norm_num)) (hrad _ (by norm_num)) hp₀)
    (Δ.pairData 2 3 (by decide)) N m'
  obtain ⟨⟨s₁, -, hs₁⟩, -⟩ := hneg
  obtain ⟨⟨s₂, -, hs₂⟩, -⟩ := hpos
  have hoff : ∀ {x : G.S} {s : ℝ}, x = G.F.band G.F.μ (s, 1 / 4) → x ∉ belowCore G.F κ ν :=
    fun h => h ▸ band_notMem_belowCore hb1 (by norm_num)
  rw [hpush'.fingerPeriodic_of_mem hq D.second.frame.pos D.second.frame.le_one hν hν8 (hwZ 1),
    hpush'.fingerPeriodic_of_mem hq D.second.frame.pos D.second.frame.le_one hν hν8 (hwZ 2)]
  exact (indicator_of_notMem (show w 1 ∉ _ from hoff hs₁) _).trans
    (indicator_of_notMem (show w 2 ∉ _ from hoff hs₂) _).symm

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
