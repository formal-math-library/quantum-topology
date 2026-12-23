/-
The limit tuples of twisted curves over the edge at one off the exceptional heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitEdge
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitPuncture

/-!
# The edge at one for limits of twisted curves

Over the edge at one the limit of tautological maps of twisted curves has its points on the
α-curves, one on each α-circle and, the puncture aside, at most one on each circle and arc.  So
they are distinct where it misses the puncture.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.mem_alphaSet`: the points are on α-curves.
* `BorderedFloer.Isotopy.IsLimitMap.exists_mem_alpha`: one is on each α-circle.
* `BorderedFloer.Isotopy.IsLimitMap.subsingleton_piece`: at most one on each circle and arc.
* `BorderedFloer.Isotopy.IsLimitMap.nodup_edge`: off the exceptional heights they are distinct.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : TwistedDiagram Z)

variable {H} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {M : ℕ} {V : Set H.Surface}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Over the edge at one a curve has at most one point other than the puncture on each α-circle
and arc. -/
theorem IsCurveMap.subsingleton_piece (hw : IsCurveMap H J x y ρs M w) {t : ℝ}
    {P : Fin H.genus → H.Surface} (hP : SymmetricProductSpace.mk P = stripForm w (1, t))
    (a : Fin H.alphaCount ⊕ Fin (2 * k)) :
    {i | P i ∈ alphaPiece H.1 a ∧ P i ≠ H.puncture}.Subsingleton := by
  classical
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', -, hedge, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  obtain ⟨s, hs, hsw⟩ := hedge (1, t) (.inr rfl)
  rw [← hT.unique hw', ← hP, SymmetricProductSpace.points_mk, ← Fin.univ_val_map] at hsw
  have hcnt := congrArg (Multiset.countP fun p => p ∈ alphaPiece H.1 a ∧ p ≠ H.puncture) hsw
  rw [Multiset.countP_map, Multiset.countP_map] at hcnt
  have hle : (s.filter fun q => u q ∈ alphaPiece H.1 a ∧ u q ≠ H.puncture).card ≤ 1 := by
    refine Finset.card_le_one.2 fun q hq q' hq' => ?_
    simp only [Finset.mem_filter, hs, Complex.ofReal_one] at hq hq'
    have hE : ∀ r, u r ≠ H.puncture → r ∉ E := fun r hr hrE => hr ((h.eq_puncture_iff r).2 hrE)
    rcases a with i | i
    · exact ((h.monotone t).2.1 i).unique ⟨hq.1.1, hq.1.2, hq.2.1⟩ ⟨hq'.1.1, hq'.1.2, hq'.2.1⟩
    · exact (h.monotone t).2.2 i
        ⟨fun h' => h'.elim hq.1.1 (hE q hq.2.2), hq.1.2, hq.2.1⟩
        ⟨fun h' => h'.elim hq'.1.1 (hE q' hq'.2.2), hq'.1.2, hq'.2.1⟩
  rw [Finset.card, Finset.filter_val, ← hcnt] at hle
  have hcard : (Finset.univ.filter fun l =>
      P l ∈ alphaPiece H.1 a ∧ P l ≠ H.puncture).card ≤ 1 := by
    rw [Finset.card, Finset.filter_val]
    exact hle
  exact fun i hi j hj =>
    Finset.card_le_one.1 hcard i (by simpa using hi) j (by simpa using hj)

/-- Over the edge at one a curve has a point on each α-circle. -/
theorem IsCurveMap.exists_mem_alpha (hw : IsCurveMap H J x y ρs M w) (t : ℝ)
    (i : Fin H.alphaCount) :
    ∃ a ∈ SymmetricProductSpace.points (stripForm w (1, t)), a ∈ range (H.alpha i) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  obtain ⟨q, ⟨hq, hv, hu⟩, -⟩ := (h.monotone t).2.1 i
  refine ⟨u q, ?_, hu⟩
  rw [hT.unique hw', hpts (1, t) (by simp)]
  exact ⟨q, hq, by simp [hv], rfl⟩

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- The tuples over one point of the closed strip converge. -/
theorem tendsto_point (h : IsLimitMap H J M w W B) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    Tendsto (fun n => stripForm (w n) p) atTop (𝓝 (W p)) := by
  have h1 : Tendsto (fun n : ℕ => (n, p)) atTop (atTop ×ˢ 𝓝[closedStrip] p) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ => hp⟩)
  have h2 := Filter.Tendsto.comp (h.tendsto p hp) h1
  simp only [Function.comp_def] at h2
  exact h2

/-- Over the edge at one the points of the limit are on α-curves. -/
theorem mem_alphaSet (h : IsLimitMap H J M w W B) (τ : ℝ) {a : H.Surface}
    (ha : a ∈ SymmetricProductSpace.points (W (1, τ))) : a ∈ H.alphaSet := by
  have h1 : ((1 : ℝ), τ) ∈ closedStrip := ⟨by simp, mem_univ _⟩
  set K : Set (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk '' {P | ∀ i, P i ∈ H.alphaSet}
  have hK : IsClosed K := by
    refine SymmetricProductSpace.isClosedMap_mk _ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      (DomainFiniteness.isClosed_alphaSet H.1).preimage (continuous_apply i)
  obtain ⟨P, hP, hPW⟩ := hK.mem_of_tendsto (h.tendsto_point h1) (.of_forall fun n => by
    obtain ⟨_, _, _, x, y, ρs, hc⟩ := h.exists_curve n
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (stripForm (w n) (1, τ))
    refine ⟨P, fun i => hc.mem_alphaSet (z := 1 + τ * Complex.I) (by simp) ?_, hP⟩
    show P i ∈ SymmetricProductSpace.points
      (stripForm (w n) ((1 + τ * Complex.I : ℂ).re, (1 + τ * Complex.I : ℂ).im))
    rw [show ((1 + τ * Complex.I : ℂ).re, (1 + τ * Complex.I : ℂ).im) = ((1 : ℝ), τ) by simp, ← hP]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)
  rw [← hPW, SymmetricProductSpace.mem_points_mk] at ha
  obtain ⟨i, rfl⟩ := ha
  exact hP i

/-- Over the edge at one the limit has a point on each α-circle. -/
theorem exists_mem_alpha (h : IsLimitMap H J M w W B) (τ : ℝ) (i : Fin H.alphaCount) :
    ∃ a ∈ SymmetricProductSpace.points (W (1, τ)), a ∈ range (H.alpha i) := by
  set U : Set (SymmetricProductSpace H.Surface H.genus) :=
    {s | ∀ a ∈ SymmetricProductSpace.points s, a ∈ (range (H.alpha i))ᶜ}
  have hU : IsOpen U := SymmetricProductSpace.isOpen_setOf_forall_mem
    (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed.isOpen_compl
  by_contra hno
  have hmem : W (1, τ) ∈ U := fun a ha hai => hno ⟨a, ha, hai⟩
  obtain ⟨n, hn⟩ :=
    ((h.tendsto_point ⟨by simp, mem_univ _⟩).eventually (hU.mem_nhds hmem)).exists
  obtain ⟨_, _, _, x, y, ρs, hc⟩ := h.exists_curve n
  obtain ⟨a, ha, hai⟩ := hc.exists_mem_alpha τ i
  exact hn a ha hai

/-- Over the edge at one the limit has at most one point other than the puncture on each α-circle
and arc. -/
theorem subsingleton_piece (h : IsLimitMap H J M w W B) {τ : ℝ} {P : Fin H.genus → H.Surface}
    (hP : SymmetricProductSpace.mk P = W (1, τ)) (a : Fin H.alphaCount ⊕ Fin (2 * k)) :
    {i | P i ∈ alphaPiece H.1 a ∧ P i ≠ H.puncture}.Subsingleton := by
  obtain ⟨hcl, hcov, huniq⟩ := alphaPiece_spec H.1
  intro i hi j hj
  by_contra hne
  have h1 : ((1 : ℝ), τ) ∈ closedStrip := ⟨by simp, mem_univ _⟩
  -- a neighbourhood of the two points that meets one piece only
  set O : Set H.Surface := (({H.puncture} : Set H.Surface) ∪
    ⋃ b ∈ {b | b ≠ a}, alphaPiece H.1 b)ᶜ
  have hO : IsOpen O := (isClosed_singleton.union
    ((toFinite {b | b ≠ a}).isClosed_biUnion fun b _ => hcl b)).isOpen_compl
  have hmem : ∀ q, q ∈ alphaPiece H.1 a → q ≠ H.puncture → q ∈ O := by
    rintro q hq hqp (e | e)
    · exact hqp e
    · obtain ⟨b, hb, hm⟩ := mem_iUnion₂.1 e
      exact hb (huniq b a _ hm hq hqp)
  set Ω : Set (Fin H.genus → H.Surface) := {Q | Q i ∈ O ∧ Q j ∈ O}
  have hΩ : IsOpen Ω :=
    (hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) i)).inter
      (hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) j))
  obtain ⟨n, hn⟩ := ((h.tendsto_point h1).eventually
    ((SymmetricProductSpace.isOpenMap_mk _ hΩ).mem_nhds
      ⟨P, ⟨hmem _ hi.1 hi.2, hmem _ hj.1 hj.2⟩, hP⟩)).exists
  obtain ⟨Q, ⟨hQi, hQj⟩, hQn⟩ := hn
  obtain ⟨_, _, _, x, y, ρs, hc⟩ := h.exists_curve n
  have hin : ∀ l, Q l ∈ O → Q l ∈ alphaPiece H.1 a ∧ Q l ≠ H.puncture := fun l hl => by
    have hne' : Q l ≠ H.puncture := fun e => hl (.inl e)
    have hα : Q l ∈ H.alphaSet := hc.mem_alphaSet (z := 1 + τ * Complex.I) (by simp) (by
      show Q l ∈ SymmetricProductSpace.points
        (stripForm (w n) ((1 + τ * Complex.I : ℂ).re, (1 + τ * Complex.I : ℂ).im))
      rw [show ((1 + τ * Complex.I : ℂ).re, (1 + τ * Complex.I : ℂ).im) = ((1 : ℝ), τ) by simp,
        ← hQn]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨l, rfl⟩)
    obtain ⟨b, hb⟩ := hcov _ hα hne'
    by_cases hba : b = a
    · exact ⟨hba ▸ hb, hne'⟩
    · exact absurd (mem_biUnion (show b ∈ {b | b ≠ a} from hba) hb) fun h' => hl (.inr h')
  exact hne (hc.subsingleton_piece hQn a (hin i hQi) (hin j hQj))

/-- **The points over the edge at one are distinct** off the exceptional heights. -/
theorem nodup_edge (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {τ : ℝ} (hτ : (1 + τ * Complex.I : ℂ) ∉ B) :
    H.puncture ∉ SymmetricProductSpace.points (W (1, τ)) ∧
      (SymmetricProductSpace.points (W (1, τ))).Nodup := by
  obtain ⟨η, hη, hev⟩ := h.eventually_ne_puncture τ hτ
  have hp := h.puncture_notMem_edge hJ hV hpV hη hev
  refine ⟨hp, ?_⟩
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (W (1, τ))
  rw [← hP, SymmetricProductSpace.nodup_points_mk]
  intro i j hij
  have hPi : P i ∈ SymmetricProductSpace.points (W (1, τ)) :=
    hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩
  have hPp : P i ≠ H.puncture := fun e => hp (e ▸ hPi)
  obtain ⟨a, ha⟩ := (alphaPiece_spec H.1).2.1 _ (h.mem_alphaSet τ hPi) hPp
  exact h.subsingleton_piece hP a ⟨ha, hPp⟩ ⟨hij ▸ ha, hij ▸ hPp⟩

end IsLimitMap

end BorderedFloer.Isotopy
