/-
Gauges read in another chart family along a map of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Transition
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTransition

/-!
# Gauges read along maps of rectangles

A map of the strip of one rectangle into that of another that permutes the edges and the ends and
in the coordinates of the ends tends with its derivative to affine maps of the abscissa carries a
gauge to a gauge: the fibre derivative of the change of the two chart families between a point and
its image keeps the frames on the edges, and deep in the ends it depends only on the two abscissas
and fixes zero, so it tends to the identity of the tangent spaces of the vertices.

## Main results

* `FloerTheory.RectangleSigns.fibreDeriv_mul_turnField`: the field through the fibre derivatives.
* `FloerTheory.RectangleSigns.tendsto_turnField_end`: the field deep in an end.
* `FloerTheory.RectangleSigns.IsRectangleGauge.read_change`: the gauge read along the map.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h h' : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td Ta' Tb' Tc' Td' : Set X} {x y z v x' y' z' v' : X}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (H' : IsRectangleChart Ta' Tb' Tc' Td' h' x' y' z' v' Φ' Ψ' V' W' ρ' R')
include H H'

/-- **The fibre derivative of a family is that of the other one after the derivative of the
change** between two points with one image. -/
theorem fibreDeriv_mul_turnField {p q : ℝ × ℝ} (hp : p ∈ rectangleStrip h')
    (hq : q ∈ rectangleStrip h) {u u' : Fin d → ℂ} (hu : u ∈ ball (0 : Fin d → ℂ) ρ)
    (hu' : u' ∈ ball (0 : Fin d → ℂ) ρ') (he : Φ' (p, u') = Φ (q, u)) :
    ((p, q), u) ∈ turnDomain Φ V W' ∧ IsUnit (fibreDeriv Φ' (p, u')) ∧
      fibreDeriv Φ' (p, u') * turnField Φ Ψ' ((p, q), u) = fibreDeriv Φ (q, u) := by
  have hV' : (p, u') ∈ V' := H'.subset_source (mk_mem_prod hp hu')
  obtain ⟨hW, hΨ⟩ := H'.left_inv _ hV'
  simp only [he] at hW hΨ
  have hm : ((p, q), u) ∈ turnDomain Φ V W' := ⟨H.subset_source (mk_mem_prod hq hu), hW⟩
  have hτ : turnTransition Φ Ψ' ((p, q), u) = u' := hΨ
  refine ⟨hm, isUnit_of_isInvertible (H'.isInvertible _ hV'), ?_⟩
  rw [fibreDeriv_pairChange H.isChartFamily H'.isChartFamily hm, hτ]
  rfl

omit H H' in
/-- The derivatives of a map of the strip after a change of the point that tends with its
derivative to a limit. -/
theorem tendsto_fderivWithin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {Q : ℝ × ℝ → ℝ × ℝ} {l l' : Filter (ℝ × ℝ)} {D : ℝ × ℝ →L[ℝ] E}
    {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hQ : Tendsto Q l l')
    (hd : Tendsto (fderivWithin ℝ g strip) l' (𝓝 D))
    (hQd : Tendsto (fderivWithin ℝ Q strip) l (𝓝 A))
    (he : ∀ᶠ w in l, w ∈ strip ∧ DifferentiableWithinAt ℝ Q strip w ∧
      DifferentiableWithinAt ℝ g strip (Q w) ∧ ∀ᶠ u in 𝓝[strip] w, Q u ∈ strip) :
    (∀ᶠ w in l, DifferentiableWithinAt ℝ (fun u => g (Q u)) strip w) ∧
      Tendsto (fderivWithin ℝ (fun u => g (Q u)) strip) l (𝓝 (D.comp A)) := by
  have key : ∀ᶠ w in l, HasFDerivWithinAt (fun u => g (Q u))
      ((fderivWithin ℝ g strip (Q w)).comp (fderivWithin ℝ Q strip w)) strip w ∧ w ∈ strip :=
    he.mono fun w hw => ⟨hw.2.2.1.hasFDerivWithinAt.comp_of_tendsto w hw.2.1.hasFDerivWithinAt
      (tendsto_nhdsWithin_iff.2 ⟨hw.2.1.continuousWithinAt, hw.2.2.2⟩), hw.1⟩
  exact ⟨key.mono fun w hw => hw.1.differentiableWithinAt,
    ((isBoundedBilinearMap_comp.continuous.tendsto (D, A)).comp
      ((hd.comp hQ).prodMk_nhds hQd)).congr' (key.mono fun w hw => (hw.1.fderivWithin
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w hw.2)).symm)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {f f' : ℝ × ℝ → Fin d → ℂ} {T Q : ℝ × ℝ → ℝ × ℝ}

/-- **The field deep in an end.** Along a map of the coordinate of an end to that of one with the
same vertex that tends, with its derivative, to an affine map of the abscissa, the field of the
change between a point and its image tends, read at the vertex, to the identity with derivative
tending to zero. -/
theorem tendsto_turnField_end (hf : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin d → ℂ) ρ)
    (hf' : ∀ p ∈ rectangleStrip h', f' p ∈ ball (0 : Fin d → ℂ) ρ')
    (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
    {K κ : ℝ} (hκ : 0 < κ) (hfd : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)
    (he : ∀ p ∈ rectangleStrip h', Φ' (p, f' p) = Φ (T p, f (T p)))
    {i j : Fin 4} (hvert : ![x', y', z', v'] j = ![x, y, z, v] i)
    {U : Set ℝ} (hUo : IsOpen U) (hUl : U ∈ rectangleEndFilter j)
    (hline : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, (Q w).1 ∈ Icc (0 : ℝ) 1 ∧
      T (rectangleEndLine h' j w) = rectangleEndLine h i (Q w))
    (hQs : ContDiffOn ℝ ∞ Q (Icc (0 : ℝ) 1 ×ˢ U)) {a c : ℝ}
    (hac : ∀ t ∈ Icc (0 : ℝ) 1, a * t + c ∈ Icc (0 : ℝ) 1) {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : ∀ e, (A e).1 = a * e.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hQt : Tendsto Q (rectangleEndNhds j s) (rectangleEndNhds i (a * s + c)))
    (hQd : Tendsto (fderivWithin ℝ Q strip) (rectangleEndNhds j s) (𝓝 A)) :
    ∃ N : Set (ℝ × ℝ), IsOpen N ∧ (∀ᶠ w in rectangleEndNhds j s, w ∈ strip ∩ N) ∧
      let P := fun w => fibreDeriv Φ' (rectangleEndLine h' j w, 0) *
        turnField Φ Ψ' ((rectangleEndLine h' j w, rectangleEndLine h i (Q w)),
          f (rectangleEndLine h i (Q w))) *
        Ring.inverse (fibreDeriv Φ (rectangleEndLine h i (Q w), 0))
      DifferentiableOn ℝ P (strip ∩ N) ∧ Tendsto P (rectangleEndNhds j s) (𝓝 1) ∧
        Tendsto (fderivWithin ℝ P strip) (rectangleEndNhds j s) (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine H.height_pos (R + 1)
  obtain ⟨M', -, hM'⟩ := exists_rectangleEndLine H'.height_pos (R' + 1)
  obtain ⟨hTo, hTl, t₀, ht₀⟩ := rectangleEndTimes_mem M i
  obtain ⟨hTo', hTl', t₀', ht₀'⟩ := rectangleEndTimes_mem M' j
  have hQc : ContinuousOn Q (strip ∩ Prod.snd ⁻¹' (U ∩ rectangleEndTimes M' j)) :=
    hQs.continuousOn.mono fun w hw => ⟨hw.1.1, hw.2.1⟩
  obtain ⟨O₁, hO₁, hO₁e⟩ :=
    continuousOn_iff'.1 hQc (Prod.snd ⁻¹' rectangleEndTimes M i) (hTo.preimage continuous_snd)
  set N := Prod.snd ⁻¹' (U ∩ rectangleEndTimes M' j) ∩ O₁
  have hN : IsOpen N := ((hUo.inter hTo').preimage continuous_snd).inter hO₁
  have hmem : ∀ w ∈ strip ∩ N, w ∈ Icc (0 : ℝ) 1 ×ˢ U ∧
      w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M' j ∧
      Q w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M i := fun w hw => by
    have hwU : w ∈ Icc (0 : ℝ) 1 ×ˢ U := ⟨hw.1.1, hw.2.1.1⟩
    have h0 : w ∈ O₁ ∩ (strip ∩ Prod.snd ⁻¹' (U ∩ rectangleEndTimes M' j)) :=
      ⟨hw.2.2, hw.1, hw.2.1⟩
    rw [← hO₁e] at h0
    exact ⟨hwU, ⟨hw.1.1, hw.2.1.2⟩, (hline w hwU).1, h0.1⟩
  have hsI : ∀ {k : Fin 4} {b : ℝ}, ∀ᶠ w in rectangleEndNhds k b, w.1 ∈ Icc (0 : ℝ) 1 :=
    fun {k b} => (eventually_mem_nhdsWithin (a := b) (s := Icc (0 : ℝ) 1)).prod_inl _
  have htI : ∀ {k : Fin 4} {b : ℝ} {S : Set ℝ}, S ∈ rectangleEndFilter k →
      ∀ᶠ w in rectangleEndNhds k b, w.2 ∈ S :=
    fun {k b S} hS => Filter.Eventually.prod_inr (p := (· ∈ S)) hS _
  have hlN : ∀ᶠ w in rectangleEndNhds j s, w ∈ strip ∩ N := by
    filter_upwards [hsI, htI hUl, htI hTl', hQt.eventually (htI hTl)] with w h1 h2 h3 h4
    have h0 : w ∈ Q ⁻¹' (Prod.snd ⁻¹' rectangleEndTimes M i) ∩
        (strip ∩ Prod.snd ⁻¹' (U ∩ rectangleEndTimes M' j)) :=
      ⟨h4, ⟨h1, trivial⟩, h2, h3⟩
    rw [hO₁e] at h0
    exact ⟨⟨h1, trivial⟩, ⟨h2, h3⟩, h0.1⟩
  set L := rectangleEndLine h i with hL
  set L' := rectangleEndLine h' j with hL'
  set ψ : ℝ → ℝ × ℝ := fun b => L (b, t₀) with hψ
  set ψ' : ℝ → ℝ × ℝ := fun b => L' (b, t₀') with hψ'
  have hψs : ContDiffOn ℝ ∞ ψ (Icc 0 1) := fun b hb =>
    ((hM i (b, t₀) ⟨hb, ht₀⟩).2.2.2.comp b
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hψs' : ContDiffOn ℝ ∞ ψ' (Icc 0 1) := fun b hb =>
    ((hM' j (b, t₀') ⟨hb, ht₀'⟩).2.2.2.comp b
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hψm : ∀ b ∈ Icc (0 : ℝ) 1, ψ b ∈ rectangleStrip h ∧ Φ (ψ b, 0) = ![x, y, z, v] i :=
    fun b hb => by
      obtain ⟨e1, -, e3, -⟩ := hM i (b, t₀) ⟨hb, ht₀⟩
      exact ⟨e1, H.zero_end e1 i (by linarith)⟩
  have hψm' : ∀ b ∈ Icc (0 : ℝ) 1,
      ψ' b ∈ rectangleStrip h' ∧ Φ' (ψ' b, 0) = ![x, y, z, v] i := fun b hb => by
    obtain ⟨e1, -, e3, -⟩ := hM' j (b, t₀') ⟨hb, ht₀'⟩
    exact ⟨e1, hvert ▸ H'.zero_end e1 j (by linarith)⟩
  -- the field over the two abscissas
  obtain ⟨hDo, -, hTF⟩ := contDiffOn_pairChange H.isChartFamily H'.isChartFamily
  set D : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (univ : Set (Fin d → ℂ))) ∩
      {q | ((ψ' q.1.1, ψ q.1.2), q.2) ∈ turnDomain Φ V W'}
  set G₀ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d := fun q =>
    fibreDeriv Φ' (ψ' q.1.1, 0) * turnField Φ Ψ' ((ψ' q.1.1, ψ q.1.2), q.2) *
      Ring.inverse (fibreDeriv Φ (ψ q.1.2, 0))
  have hψq : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((ψ' q.1.1, ψ q.1.2), q.2))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (univ : Set (Fin d → ℂ))) :=
    ((hψs'.comp contDiff_fst.fst.contDiffOn fun q hq => hq.1.1).prodMk
      (hψs.comp contDiff_fst.snd.contDiffOn fun q hq => hq.1.2)).prodMk contDiffOn_snd
  have hDu : UniqueDiffOn ℝ D := fun q hq =>
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ q
      hq.1).inter' ((hψq.continuousOn q hq.1).preimage_mem_nhdsWithin (hDo.mem_nhds hq.2))
  have hfs₁ : ContDiffOn ℝ ∞ (fun b => fibreDeriv Φ (ψ b, 0)) (Icc 0 1) :=
    contDiffOn_fibreDeriv_of_const H.isOpen_source H.contMDiffOn hψs
      (fun b hb => H.zero_mem (hψm b hb).1) fun b hb => (hψm b hb).2
  have hfs₂ : ContDiffOn ℝ ∞ (fun b => fibreDeriv Φ' (ψ' b, 0)) (Icc 0 1) :=
    contDiffOn_fibreDeriv_of_const H'.isOpen_source H'.contMDiffOn hψs'
      (fun b hb => H'.zero_mem (hψm' b hb).1) fun b hb => (hψm' b hb).2
  have hu₁ : ∀ b ∈ Icc (0 : ℝ) 1, IsUnit (fibreDeriv Φ (ψ b, 0)) := fun b hb =>
    isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem (hψm b hb).1))
  have hG₀ : ContDiffOn ℝ ∞ G₀ D :=
    ((hfs₂.comp contDiff_fst.fst.contDiffOn fun q hq => hq.1.1.1).mul
      (hTF.comp (hψq.mono inter_subset_left) fun q hq => hq.2)).mul
        ((contDiffOn_ringInverse hfs₁ hu₁).comp contDiff_fst.snd.contDiffOn
          fun q hq => hq.1.1.2)
  have hzero : ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc (0 : ℝ) 1,
      ((b', b), (0 : Fin d → ℂ)) ∈ D ∧ G₀ ((b', b), 0) = 1 := fun b hb b' hb' => by
    obtain ⟨hm, -, e⟩ := fibreDeriv_mul_turnField H H' (hψm' b' hb').1 (hψm b hb).1
      (mem_ball_self H.radius_pos) (mem_ball_self H'.radius_pos)
      ((hψm' b' hb').2.trans (hψm b hb).2.symm)
    refine ⟨⟨⟨⟨hb', hb⟩, trivial⟩, hm⟩, ?_⟩
    simp only [G₀, e]
    exact Ring.mul_inverse_cancel _ (hu₁ b hb)
  have hpt : ∀ w ∈ strip ∩ N, ((w.1, (Q w).1), f (L (Q w))) ∈ D ∧
      fibreDeriv Φ' (L' w, 0) * turnField Φ Ψ' ((L' w, L (Q w)), f (L (Q w))) *
        Ring.inverse (fibreDeriv Φ (L (Q w), 0)) = G₀ ((w.1, (Q w).1), f (L (Q w))) := by
    intro w hw
    obtain ⟨hwU, hwM', hwM⟩ := hmem w hw
    obtain ⟨p1, p2, p3, -⟩ := hM' j w hwM'
    obtain ⟨q1, q2, q3, -⟩ := hM i (Q w) hwM
    obtain ⟨r1, r2, r3, -⟩ := hM' j (w.1, t₀') ⟨hw.1.1, ht₀'⟩
    obtain ⟨o1, o2, o3, -⟩ := hM i ((Q w).1, t₀) ⟨hwM.1, ht₀⟩
    have hE' : RectangleEndEquiv h' (R' + 1) (L' w) (ψ' w.1) :=
      rectangleEndEquiv_iff.2 ⟨j, p3.le, r3.le, p2.trans r2.symm⟩
    have hE : RectangleEndEquiv h (R + 1) (L (Q w)) (ψ (Q w).1) :=
      rectangleEndEquiv_iff.2 ⟨i, q3.le, o3.le, q2.trans o2.symm⟩
    have hTL : T (L' w) = L (Q w) := (hline w hwU).2
    have hu := hf _ q1
    have hu' := hf' _ p1
    have e0 : Φ' (L' w, f' (L' w)) = Φ (L (Q w), f (L (Q w))) := by rw [← hTL]; exact he _ p1
    obtain ⟨a1, a2, -⟩ := H.endEquiv_static (lt_add_one R) q1 o1 hE hu
    obtain ⟨b1, b2, -⟩ := H'.endEquiv_static (lt_add_one R') p1 r1 hE' hu'
    have a0 := (H.endEquiv_static (lt_add_one R) q1 o1 hE (mem_ball_self H.radius_pos)).2.1
    have b0 := (H'.endEquiv_static (lt_add_one R') p1 r1 hE' (mem_ball_self H'.radius_pos)).2.1
    obtain ⟨hm, hv, e⟩ := fibreDeriv_mul_turnField H H' r1 o1 hu hu'
      (b1.symm.trans (e0.trans a1))
    obtain ⟨-, -, e'⟩ := fibreDeriv_mul_turnField H H' p1 q1 hu hu' e0
    refine ⟨⟨⟨⟨hw.1.1, hwM.1⟩, trivial⟩, hm⟩, ?_⟩
    have hF : turnField Φ Ψ' ((L' w, L (Q w)), f (L (Q w))) =
        turnField Φ Ψ' ((ψ' w.1, ψ (Q w).1), f (L (Q w))) :=
      hv.mul_left_cancel ((b2 ▸ e').trans (a2.trans e.symm))
    show _ = fibreDeriv Φ' (ψ' w.1, 0) * turnField Φ Ψ' ((ψ' w.1, ψ (Q w).1), f (L (Q w))) *
      Ring.inverse (fibreDeriv Φ (ψ (Q w).1, 0))
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) b0 hF) (congrArg Ring.inverse a0)
  have hEn : ∀ w ∈ strip ∩ N, strip ∩ N ∈ 𝓝[strip] w := fun w hw =>
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hN.mem_nhds hw.2))
  have hsd : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hfL : ContDiffOn ℝ ∞ (fun w => f (L w)) (Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M i) :=
    hfs.comp (fun w hw => (hM i w hw).2.2.2.contDiffWithinAt) fun w hw => (hM i w hw).1
  have hQN : ContDiffOn ℝ ∞ Q (strip ∩ N) := hQs.mono fun w hw => (hmem w hw).1
  have hu₀ : ContDiffOn ℝ ∞ (fun w => f (L (Q w))) (strip ∩ N) :=
    hfL.comp hQN fun w hw => (hmem w hw).2.2
  set δ : ℝ × ℝ → ℝ × (Fin d → ℂ) := fun w => ((Q w).1 - (a * w.1 + c), f (L (Q w)))
  have hδs : ContDiffOn ℝ ∞ δ (strip ∩ N) :=
    ((contDiff_fst.comp_contDiffOn hQN).sub
      ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffOn).prodMk hu₀
  obtain ⟨hf₀, hf₁⟩ : Tendsto (fun w => f (L w)) (rectangleEndNhds i (a * s + c)) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ (fun w => f (L w)) strip) (rectangleEndNhds i (a * s + c)) (𝓝 0) := by
    obtain ⟨hinf, hcor⟩ := hfd.tendsto_zero hκ (a * s + c)
    fin_cases i
    exacts [hinf atBot (Or.inr rfl), hcor 0 (by simp), hcor h (by simp), hinf atTop (Or.inl rfl)]
  have hδ₀ : Tendsto δ (rectangleEndNhds j s) (𝓝 0) := by
    have h1 : Tendsto (fun w => (Q w).1) (rectangleEndNhds j s) (𝓝 (a * s + c)) :=
      (tendsto_fst.mono_right nhdsWithin_le_nhds).comp hQt
    have h2 : Tendsto (fun w : ℝ × ℝ => a * w.1 + c) (rectangleEndNhds j s) (𝓝 (a * s + c)) :=
      ((tendsto_const_nhds.mul (tendsto_fst.mono_right nhdsWithin_le_nhds)).add tendsto_const_nhds)
    exact (by simpa using h1.sub h2 :
      Tendsto (fun w => (Q w).1 - (a * w.1 + c)) _ (𝓝 0)).prodMk_nhds
      (hf₀.comp hQt)
  have hδ₁ : Tendsto (fderivWithin ℝ δ strip) (rectangleEndNhds j s) (𝓝 0) := by
    set ℓ : ℝ × ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hQd' : ∀ w ∈ strip ∩ N, DifferentiableWithinAt ℝ Q strip w := fun w hw =>
      (hQN.differentiableOn (by simp) w hw).mono_of_mem_nhdsWithin (hEn w hw)
    obtain ⟨hcd, hct⟩ := tendsto_fderivWithin_comp hQt hf₁ hQd (hlN.mono fun w hw => ⟨hw.1,
      hQd' w hw, (hfL.differentiableOn (by simp) (Q w) (hmem w hw).2.2).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
          ((hTo.preimage continuous_snd).mem_nhds (hmem w hw).2.2.2))) fun u hu => ⟨hu.1.1, hu.2⟩),
      mem_of_superset (hEn w hw) fun u hu => ⟨(hmem u hu).2.2.1, trivial⟩⟩)
    have hfst : Tendsto (fun w => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderivWithin ℝ Q strip w) -
        ℓ) (rectangleEndNhds j s) (𝓝 0) := by
      have h1 := (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.tendsto A).comp hQd).sub_const ℓ
      have hz : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A - ℓ = 0 :=
        ContinuousLinearMap.ext fun u => by simp [ℓ, hA]
      simpa [hz, Function.comp_def] using h1
    rw [ContinuousLinearMap.zero_comp] at hct
    have hl := ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp (hfst.prodMk_nhds hct)
    rw [Prod.mk_zero_zero, map_zero] at hl
    refine hl.congr' ((hlN.and hcd).mono fun w hw => Eq.symm ?_)
    exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt w
      (hQd' w hw.1).hasFDerivWithinAt).sub (ℓ.hasFDerivWithinAt.add_const c)).prodMk
        hw.2.hasFDerivWithinAt).fderivWithin (hsd w hw.1.1)
  set B : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (Fin d → ℂ) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (a • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod 0
  set ι : ℝ × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × (Fin d → ℂ) :=
    (((0 : ℝ × (Fin d → ℂ) →L[ℝ] ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℂ))).prod
      (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℂ))
  set b₀ : (ℝ × ℝ) × (Fin d → ℂ) := ((0, c), 0)
  have hB : ∀ w : ℝ × ℝ, b₀ + B w = ((w.1, a * w.1 + c), 0) := fun w => by
    simp [b₀, B, add_comm]
  have hkey : ∀ w : ℝ × ℝ, b₀ + B w + ι (δ w) = ((w.1, (Q w).1), f (L (Q w))) := fun w => by
    rw [hB]
    simp [ι, δ]
  obtain ⟨h1, h2⟩ := Punctured.tendsto_comp_end (Dom := strip) (F := G₀)
    (K := fun w => fibreDeriv Φ' (L' w, 0) * turnField Φ Ψ' ((L' w, L (Q w)), f (L (Q w))) *
      Ring.inverse (fibreDeriv Φ (L (Q w), 0)))
    (z := ((s, 0) : ℝ × ℝ)) hsd hN hDu hG₀ B b₀ ι (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (mapsTo_id _)
    (fun w hw => by rw [hB]; exact (hzero _ (hac _ hw.1) _ hw.1).1) (δ := δ)
    (fun w hw => (hδs.differentiableOn (by simp) w hw).mono_of_mem_nhdsWithin (hEn w hw))
    (fun w hw => by
      rw [ContinuousLinearMap.id_apply, hkey]
      exact ⟨(hpt w hw).2, (hpt w hw).1⟩)
    (lf := rectangleEndNhds j s) hlN ⟨hs, trivial⟩ ((B.continuous.tendsto _).comp
      ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds) |>.congr
        fun w => by simp [B]) hδ₀ hδ₁
  rw [hB, (hzero _ (hac _ hs) _ hs).2] at h1
  rw [fderivWithin_congr' (f := fun _ => (1 : RealLinearMaps d))
    (fun (w : ℝ × ℝ) (hw : w ∈ strip) => by rw [hB]; exact (hzero _ (hac _ hw.1) _ hw.1).2)
    (⟨hs, trivial⟩ : ((s, 0) : ℝ × ℝ) ∈ strip), fderivWithin_const_apply] at h2
  refine ⟨N, hN, hlN, ?_, h1, h2⟩
  exact ((hG₀.comp (((contDiff_fst.contDiffOn.prodMk (contDiff_fst.comp_contDiffOn hQN)).prodMk
    hu₀)) fun w hw => (hpt w hw).1).differentiableOn (by simp)).congr fun w hw => (hpt w hw).2

variable {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {F' : FramedQuadruple (d := d) Ta' Tb' Tc' Td'} {G : ℝ × ℝ → RealLinearMaps d} {k k' : ℤ}

/-- **A gauge read along a map of rectangles** in another chart family is a gauge. -/
theorem IsRectangleGauge.read_change (hG : IsRectangleGauge F h Φ x y z v k f G)
    (hf : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin d → ℂ) ρ)
    (hf' : ∀ p ∈ rectangleStrip h', f' p ∈ ball (0 : Fin d → ℂ) ρ')
    (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
    {K κ : ℝ} (hκ : 0 < κ) (hfd : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)
    (hTs : ContDiffOn ℝ ∞ T (rectangleStrip h'))
    (hTm : MapsTo T (rectangleStrip h') (rectangleStrip h))
    (he : ∀ p ∈ rectangleStrip h', Φ' (p, f' p) = Φ (T p, f (T p)))
    {σ : Fin 4 → Fin 4}
    (hedge : ∀ i p, IsRectangleEdge h' i p → IsRectangleEdge h (σ i) (T p) ∧
      F'.edgeFrame i (Φ' (p, f' p)) = F.edgeFrame (σ i) (Φ' (p, f' p)))
    {e : Fin 4 → Fin 4} (hvert : ∀ j, ![x', y', z', v'] j = ![x, y, z, v] (e j))
    {a c : Fin 4 → ℝ} (hac : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j * t + c j ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ j (t : ℝ),
      F'.endFrames x' y' z' v' j * TR.endRotation (F'.angles x' y' z' v' k' j) t =
      F.endFrames x y z v (e j) * TR.endRotation (F.angles x y z v k (e j)) (a j * t + c j))
    (hend : ∀ j, ∃ (Q : ℝ × ℝ → ℝ × ℝ) (U : Set ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, (Q w).1 ∈ Icc (0 : ℝ) 1 ∧
        T (rectangleEndLine h' j w) = rectangleEndLine h (e j) (Q w)) ∧
      ContDiffOn ℝ ∞ Q (Icc (0 : ℝ) 1 ×ˢ U) ∧ (∀ u, (A u).1 = a j * u.1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto Q (rectangleEndNhds j s)
          (rectangleEndNhds (e j) (a j * s + c j)) ∧
        Tendsto (fderivWithin ℝ Q strip) (rectangleEndNhds j s) (𝓝 A)) :
    IsRectangleGauge F' h' Φ' x' y' z' v' k' f'
      fun p => turnField Φ Ψ' ((p, T p), f (T p)) * G (T p) := by
  have hfib : ∀ p ∈ rectangleStrip h', ((p, T p), f (T p)) ∈ turnDomain Φ V W' ∧
      IsUnit (fibreDeriv Φ' (p, f' p)) ∧
      fibreDeriv Φ' (p, f' p) * turnField Φ Ψ' ((p, T p), f (T p)) = fibreDeriv Φ (T p, f (T p)) :=
    fun p hp =>
      fibreDeriv_mul_turnField H H' hp (hTm hp) (hf _ (hTm hp)) (hf' p hp) (he p hp)
  refine ⟨(((contDiffOn_pairChange H.isChartFamily H'.isChartFamily).2.2.comp
      ((contDiffOn_id.prodMk hTs).prodMk (hfs.comp hTs hTm)) fun p hp => (hfib p hp).1).mul
      (hG.contDiffOn.comp hTs hTm)), fun p hp => ?_, fun i p hi => ?_, fun j s hs => ?_⟩
  · obtain ⟨-, hu', hN⟩ := hfib p hp
    obtain ⟨hGu, hGI⟩ := hG.frame _ (hTm hp)
    have hu : IsUnit (fibreDeriv Φ (T p, f (T p))) := isUnit_of_isInvertible
      (H.isInvertible _ (H.subset_source (mk_mem_prod (hTm hp) (hf _ (hTm hp)))))
    have hN' : turnField Φ Ψ' ((p, T p), f (T p)) =
        Ring.inverse (fibreDeriv Φ' (p, f' p)) * fibreDeriv Φ (T p, f (T p)) := by
      rw [← hN, ← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]
    refine ⟨(hN' ▸ hu'.ringInverse.mul hu).mul hGu, ?_⟩
    rw [mul_assoc, hGI, hN']
    simp only [chartI_eq, mul_assoc]
    congr 1
    rw [← mul_assoc (fibreDeriv Φ (T p, f (T p))) (Ring.inverse _) _,
      Ring.mul_inverse_cancel _ hu, one_mul,
      ← mul_assoc (fibreDeriv Φ' (p, f' p)) (Ring.inverse _) _,
      Ring.mul_inverse_cancel _ hu', one_mul]
  · obtain ⟨hp, -⟩ := hi.mem H'.height_pos
    obtain ⟨hTi, hfr⟩ := hedge i p hi
    rw [← mul_assoc, (hfib p hp).2.2, hfr, he p hp]
    exact hG.edge _ _ hTi
  obtain ⟨Q, U, A, hUo, hUl, hline, hQs, hA, hQ⟩ := hend j
  obtain ⟨hQt, hQd⟩ := hQ s hs
  obtain ⟨N, hN, hlN, hPd, hP₀, hP₁⟩ := tendsto_turnField_end H H' hf hf' hfs hκ hfd he
    (hvert j) hUo hUl hline hQs (hac j) hA hs hQt hQd
  set L := rectangleEndLine h (e j)
  set L' := rectangleEndLine h' j
  set P := fun w => fibreDeriv Φ' (L' w, 0) *
    turnField Φ Ψ' ((L' w, L (Q w)), f (L (Q w))) * Ring.inverse (fibreDeriv Φ (L (Q w), 0))
  set S := fun u => fibreDeriv Φ (L u, 0) * G (L u)
  set g : ℝ → RealLinearMaps d :=
    fun b => F.endFrames x y z v (e j) * TR.endRotation (F.angles x y z v k (e j)) b with hg
  obtain ⟨hS₀, hS₁⟩ := hG.tendsto (e j) _ (hac j s hs)
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine H.height_pos (R + 1)
  obtain ⟨hTo, hTl, t₀, ht₀⟩ := rectangleEndTimes_mem M (e j)
  set E := strip ∩ {u : ℝ × ℝ | u.2 ∈ rectangleEndTimes M (e j)}
  have hEm : ∀ u ∈ E, u ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M (e j) := fun u hu =>
    ⟨hu.1.1, hu.2⟩
  have hLs : ContDiffOn ℝ ∞ L E := fun u hu => (hM (e j) u (hEm u hu)).2.2.2.contDiffWithinAt
  have hLm : MapsTo L E (rectangleStrip h) := fun u hu => (hM (e j) u (hEm u hu)).1
  set ψ : ℝ → ℝ × ℝ := fun b => L (b, t₀)
  have hψs : ContDiffOn ℝ ∞ ψ (Icc 0 1) := fun b hb =>
    ((hM (e j) (b, t₀) ⟨hb, ht₀⟩).2.2.2.comp b
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hfib₀ : ∀ u ∈ E, fibreDeriv Φ (L u, 0) = fibreDeriv Φ (ψ u.1, 0) := fun u hu => by
    obtain ⟨o1, o2, o3, -⟩ := hM (e j) u (hEm u hu)
    obtain ⟨r1, r2, r3, -⟩ := hM (e j) (u.1, t₀) ⟨hu.1.1, ht₀⟩
    exact (H.endEquiv_static (lt_add_one R) o1 r1
      (rectangleEndEquiv_iff.2 ⟨e j, o3.le, r3.le, o2.trans r2.symm⟩)
      (mem_ball_self H.radius_pos)).2.1
  have hSd : DifferentiableOn ℝ S E := by
    refine DifferentiableOn.congr (f := fun u => fibreDeriv Φ (ψ u.1, 0) * G (L u)) ?_
      fun u hu => by simp only [S, hfib₀ u hu]
    refine (((contDiffOn_fibreDeriv_of_const (z := ![x, y, z, v] (e j))
      H.isOpen_source H.contMDiffOn hψs
      (fun b hb => H.zero_mem (hM (e j) (b, t₀) ⟨hb, ht₀⟩).1) fun b hb => ?_).comp
        contDiffOn_fst fun u (hu : u ∈ E) => hu.1.1).mul
        (hG.contDiffOn.comp hLs hLm)).differentiableOn (by simp)
    obtain ⟨r1, -, r3, -⟩ := hM (e j) (b, t₀) ⟨hb, ht₀⟩
    exact H.zero_end r1 (e j) (by linarith)
  have hev : ∀ᶠ w in rectangleEndNhds j s, w ∈ strip ∩ N ∧ w ∈ Icc (0 : ℝ) 1 ×ˢ U ∧ Q w ∈ E := by
    filter_upwards [hlN, Filter.Eventually.prod_inr (p := (· ∈ U)) hUl (𝓝[Icc (0 : ℝ) 1] s),
      hQt.eventually (Filter.Eventually.prod_inr (p := (· ∈ rectangleEndTimes M (e j))) hTl
        (𝓝[Icc (0 : ℝ) 1] (a j * s + c j)))] with w h1 h2 h3
    exact ⟨h1, ⟨h1.1.1, h2⟩, ⟨(hline w ⟨h1.1.1, h2⟩).1, trivial⟩, h3⟩
  set Y := fun w => fibreDeriv Φ' (L' w, 0) *
    (turnField Φ Ψ' ((L' w, T (L' w)), f (T (L' w))) * G (T (L' w)))
  have hval : ∀ w, w ∈ Icc (0 : ℝ) 1 ×ˢ U → Q w ∈ E → Y w = P w * S (Q w) := fun w hw hQw => by
    have hu := isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem (hLm hQw)))
    simp only [Y, P, S, (hline w hw).2, mul_assoc]
    rw [← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hlim]
    exact (by simpa using hP₀.mul (hS₀.comp hQt) :
      Tendsto (fun w => P w * S (Q w)) _ (𝓝 (g (a j * s + c j)))).congr'
        (hev.mono fun w hw => (hval w hw.2.1 hw.2.2).symm)
  have hsd : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hdg : deriv (fun b => F'.endFrames x' y' z' v' j *
      TR.endRotation (F'.angles x' y' z' v' k' j) b) s = a j • deriv g (a j * s + c j) := by
    rw [show (fun b => F'.endFrames x' y' z' v' j *
      TR.endRotation (F'.angles x' y' z' v' k' j) b) = fun b => g (a j * b + c j) from
        funext (hlim j)]
    have hgd : DifferentiableAt ℝ g (a j * s + c j) :=
      (((TR.contDiff_endRotation (F.angles x y z v k (e j)) (n := 1)).differentiable (by simp)
        _).const_mul (F.endFrames x y z v (e j)))
    refine HasDerivAt.deriv ?_
    simpa [Function.comp_def] using
      hgd.hasDerivAt.scomp s (((hasDerivAt_id s).const_mul (a j)).add_const (c j))
  have hUn : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := fun w hw =>
    mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((hUo.preimage continuous_snd).mem_nhds hw.2))) fun u hu => ⟨hu.1.1, hu.2⟩
  have hQn : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Q w ∈ E → ∀ᶠ u in 𝓝[strip] w, Q u ∈ E := fun w hw hQw => by
    filter_upwards [hUn w hw, (((hQs.continuousOn w hw).mono_of_mem_nhdsWithin
      (hUn w hw)).eventually_mem ((hTo.preimage continuous_snd).mem_nhds hQw.2))] with u h1 h2
    exact ⟨⟨(hline u h1).1, trivial⟩, h2⟩
  obtain ⟨hSc, hSt⟩ := tendsto_fderivWithin_comp hQt hS₁ hQd (hev.mono fun w hw => ⟨hw.1.1,
    (hQs.differentiableOn (by simp) w hw.2.1).mono_of_mem_nhdsWithin (hUn w hw.2.1),
    (hSd (Q w) hw.2.2).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hTo.preimage continuous_snd).mem_nhds hw.2.2.2))),
    (hQn w hw.2.1 hw.2.2).mono fun u hu => hu.1⟩)
  set C := ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
  have h5 := ((((C.precompR (ℝ × ℝ)).continuous₂.tendsto _).comp (hP₀.prodMk_nhds hSt)).add
    (((C.precompL (ℝ × ℝ)).continuous₂.tendsto _).comp (hP₁.prodMk_nhds (hS₀.comp hQt))))
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h5
  rw [show ∀ (D : ℝ × ℝ →L[ℝ] RealLinearMaps d) (Z : RealLinearMaps d),
      C.precompR (ℝ × ℝ) 1 D + C.precompL (ℝ × ℝ) 0 Z = D from fun D Z =>
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => by simp [C]] at h5
  rw [hdg, show (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a j • deriv g (a j * s + c j)) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g (a j * s + c j))).comp A from
    ContinuousLinearMap.ext fun u => by simp [hA, smul_smul, mul_comm]]
  refine h5.congr' ((hev.and hSc).mono fun w hw => ?_)
  obtain ⟨⟨hwN, hwU, hwE⟩, hSw⟩ := hw
  have hPw : HasFDerivWithinAt P (fderivWithin ℝ P strip w) strip w :=
    ((hPd w hwN).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hN.mem_nhds hwN.2)))).hasFDerivWithinAt
  have hnb : ∀ᶠ u in 𝓝[strip] w, Y u = P u * S (Q u) := by
    filter_upwards [hUn w hwU, hQn w hwU hwE] with u h1 h2
    exact hval u h1 h2
  exact (((C.hasFDerivWithinAt_of_bilinear hPw hSw.hasFDerivWithinAt).congr_of_eventuallyEq
    hnb (hval w hwU hwE)).fderivWithin (hsd w hwN.1)).symm

end FloerTheory.RectangleSigns

end
