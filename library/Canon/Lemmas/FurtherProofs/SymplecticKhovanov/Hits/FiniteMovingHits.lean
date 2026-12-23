/-
Finitely many of the discs with conditions meet the zeros of a function on a moving segment.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.MovingTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleChains

/-!
# Finitely many hits on a moving segment

Let discs with conditions converge up to breaking.  If a limit lowers the degree by one more when it
meets a closed set, then the discs that meet this set do not break where the degree falls by one
more than the conditions ask: the point at which a disc meets the set stays with one member of the
chain, wherever the conditions hold.  So there are finitely many hits on a segment that moves with
the disc.

## Main results

* `FloerAnalysis.IsChainLimit.exists_mem_of_isClosed`: a member of the chain meets the closed set.
* `SeidelSmith.HasLimits.exists_tendsto_of_isClosed`: the discs do not break.
* `SeidelSmith.HasLimits.finite_movingHits`: **finitely many hits**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal unitInterval

noncomputable section

namespace FloerAnalysis

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ} {p : Fin (m + 1) → W}
  {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}

/-- **Points of a chain.**  If the maps of a chain take values in a closed set, then so does one of
its members, or one of the points between them. -/
theorem IsChainLimit.exists_mem_of_isClosed (h : IsChainLimit f m p v c)
    (hv : ∀ i, ContinuousOn (v i) (Icc (0 : ℝ) 1 ×ˢ univ)) {B : Set W} (hB : IsClosed B)
    {q : ℕ → ℝ × ℝ} (hq : ∀ n, (q n).1 ∈ Icc (0 : ℝ) 1) (hqB : ∀ n, f n (q n) ∈ B) :
    (∃ i, ∃ b ∈ Icc (0 : ℝ) 1 ×ˢ univ, v i b ∈ B) ∨ ∃ j, p j ∈ B := by
  have h1 := h.comp_shift (g := fun n z => f n (z.1, z.2 + (q n).2)) (θ := fun n => -(q n).2)
    fun n z _ => by simp
  obtain ⟨ψ, hψ, ⟨k, a, ha⟩ | ⟨j, hj⟩⟩ := h1.exists_subseq_dist_lt
  · obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => hq (ψ n)
    have hsa : (s, 0 - a) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hs, trivial⟩
    refine .inl ⟨k, _, hsa, hB.mem_of_tendsto (f := fun n => f (ψ (φ n)) (q (ψ (φ n)))) (b := atTop)
      ?_ (.of_forall fun n => hqB _)⟩
    have h2 : Tendsto (fun n => v k ((q (ψ (φ n))).1, 0 - a)) atTop (𝓝 (v k (s, 0 - a))) :=
      (hv k _ hsa).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.prodMk_nhds tendsto_const_nhds,
        .of_forall fun n => ⟨hq _, trivial⟩⟩)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 h2 _ (half_pos hε), hφ.tendsto_atTop.eventually
      ((h1.comp_strictMono hψ).eventually_dist_lt k ha (hv k) 0 (half_pos hε))] with n hn hn'
    have h3 := hn' ((q (ψ (φ n))).1, 0) ⟨hq _, by simp⟩
    simp only [zero_add, Prod.mk.eta] at h3
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h3 hn).trans_eq (add_halves ε))
  · refine .inr ⟨j, hB.mem_of_tendsto (f := fun n => f (ψ n) (q (ψ n))) (b := atTop)
      (Metric.tendsto_nhds.2 fun ε hε => (hj 0 ε hε).mono fun n hn => ?_)
        (.of_forall fun n => hqB _)⟩
    simpa using hn ((q (ψ n)).1, 0) ⟨hq _, by simp⟩

end FloerAnalysis

namespace SeidelSmith

variable {W : Type*} [MetricSpace W] {d : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {deg : X → ℤ} {m : ℤ}
  {S P Q : Set C(closedBall (0 : ℂ) 1, X)} {x z : X} {B : Set X}

/-- **Discs that meet a closed set.**  Let the limits lower the degree by one more if they meet a
closed set.  Then the discs that meet it do not break where the degree falls by one more than the
conditions ask. -/
theorem HasLimits.exists_tendsto_of_isClosed (h : HasLimits Tα Tβ J e deg m S P Q)
    (hJ : IsTamedPath Tα Tβ J) (hm : 0 < m) (he : Topology.IsInducing e) (hB : IsClosed B)
    (hB0 : ∀ q ∈ Tα ∩ Tβ, q ∉ B)
    (hP : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ P →
      (∃ b ∈ HeegaardFloer.strip, stripForm v b ∈ B) → deg y' + m < deg y)
    (hQ : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ Q →
      (∃ b ∈ HeegaardFloer.strip, stripForm v b ∈ B) → deg y' + 1 < deg y)
    (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) (hxz : deg x - deg z = m + 1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hu : ∀ n, u n ∈ S ∩ {u | IsDiscBetween Tα Tβ J x z u})
    (huB : ∀ n, ∃ b ∈ HeegaardFloer.strip, stripForm (u n) b ∈ B) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v ∈ P, IsDiscBetween Tα Tβ J x z v ∧
      Tendsto (u ∘ k) atTop (𝓝 v) := by
  obtain ⟨j, hj, l, q, v, t, k, rfl, rfl, hl, hv, hk, hi, ht, hlim⟩ :=
    (h.hasChains x hx z hz).exists_marked_chain hJ hx hm (fun _ _ _ _ => h.mem_of_tendsto)
      (fun _ _ _ => h.add_le) (fun _ _ _ _ _ => h.mem_of_tendsto_translate) (fun _ _ _ => h.lt)
        he.continuous hu
  choose b hb hbB using huB
  have hcl : ∀ {p}, e p ∈ closure (e '' B) → p ∈ B := fun {p} hp => by
    rw [← hB.closure_eq, he.closure_eq_preimage_closure_image]
    exact hp
  have hq : ∀ i, q i ∈ Tα ∩ Tβ := fun i => by
    induction i using Fin.cases with
    | zero => exact hx
    | succ i => exact (hv i).right_mem
  obtain ⟨i, b', hb', hiB⟩ | ⟨i, hi'⟩ := hlim.exists_mem_of_isClosed (B := closure (e '' B))
    (fun i => he.continuous.comp_continuousOn (StripDisc.continuousOn_stripForm _)) isClosed_closure
      (fun n => (hb (j n)).1) fun n => subset_closure (mem_image_of_mem e (hbB (j n)))
  swap
  · exact absurd (hcl hi') (hB0 _ (hq i))
  have hiB' : ∃ b ∈ HeegaardFloer.strip, stripForm (v i) b ∈ B := ⟨b', hb', hcl hiB⟩
  match l, k, i with
  | 1, 0, 0 =>
    have hlim' := hlim.tendsto_translate he
    simp only [ht, FarFloer.Signs.translate_zero_eq] at hlim'
    exact ⟨j, hj, v 0, hk, hv 0, hlim'⟩
  | 2, k, i =>
    exfalso
    have h2 : ∀ i, i ≠ k → deg (q i.succ) < deg (q i.castSucc) := fun i hik =>
      h.lt (hv i) (hi i hik).1 (hi i hik).2
    rcases eq_or_ne i k with rfl | hik
    · have h1 := hP (hv i) hk hiB'
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · have h3 : deg (q (Fin.last 2)) < deg (q 1) := h2 1 (by decide)
        exact absurd h1 (not_lt.2 (by change deg (q 0) ≤ deg (q 1) + m; omega))
      · have h3 : deg (q 1) < deg (q 0) := h2 0 (by decide)
        exact absurd h1 (not_lt.2 (by change deg (q 1) ≤ deg (q (Fin.last 2)) + m; omega))
    · have h1 := h.add_le (hv k) hk
      have h3 := hQ (hv i) (hi i hik).1 hiB'
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by omega
      · change deg (q (Fin.last 2)) + m ≤ deg (q 1) at h1
        change deg (q 1) + 1 < deg (q 0) at h3
        omega
      · change deg (q 1) + m ≤ deg (q 0) at h1
        change deg (q (Fin.last 2)) + 1 < deg (q 1) at h3
        omega
  | l + 3, k, i => omega

end SeidelSmith

namespace SymplecticKhovanov

variable {W : Type*} [MetricSpace W] {d k : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [T2Space X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {deg : X → ℤ}
  {m : ℤ} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {T : C(closedBall (0 : ℂ) 1, X) → ℝ}
  {S P Q : Set C(closedBall (0 : ℂ) 1, X)} {x z : ↥(Tα ∩ Tβ)} {B : Set X}

/-- **Finitely many hits on a moving segment.**  Let the discs in `S` have limits up to breaking,
and let a closed set `B` that contains their hits cost one more degree.  If the conditions `G` cut
out the discs in `S` from `x` to `z`, and each of them meets the zeros of `E` transversely on the
segment at the height `τ - T w`, then there are finitely many hits. -/
theorem _root_.SeidelSmith.HasLimits.finite_movingHits (h : HasLimits Tα Tβ J e deg m S P Q)
    (hm : 0 < m) (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hPS : ∀ v ∈ P, IsDiscBetween Tα Tβ J (x : X) z v → v ∈ S)
    (hG : ∀ χ, IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    (hTg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ∃ g : MeanCondition d X 1,
        g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (fun w _ => T w) w)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1) (hB : IsClosed B) (hB0 : ∀ q ∈ Tα ∩ Tβ, q ∉ B)
    (hP : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ P →
      (∃ b ∈ HeegaardFloer.strip, stripForm v b ∈ B) → deg y' + m < deg y)
    (hQ : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ Q →
      (∃ b ∈ HeegaardFloer.strip, stripForm v b ∈ B) → deg y' + 1 < deg y)
    (hxz : deg x - deg z = m + 1)
    (hSB : ∀ w ∈ S, IsDiscBetween Tα Tβ J (x : X) z w → ∀ s ∈ Icc s₀ s₁,
      E (stripForm w (s, τ - T w)) = 0 → stripForm w (s, τ - T w) ∈ B)
    {b b' : ℂ}
    (hhit : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      0 < (planeForm E (stripForm w) ⟨s₀, τ - T w⟩ / b).re ∧
      0 < (planeForm E (stripForm w) ⟨s₁, τ - T w⟩ / b').re ∧
      ∀ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w) c = 0 →
        deriv (planeForm E (stripForm w)) c ≠ 0 ∧ ∃ ε ≠ 0, HasMovingHitSign o J χ G T E c w ε) :
    {b : C(closedBall (0 : ℂ) 1, X) × ℝ × I | b.1 ∈ S ∧ IsDiscBetween Tα Tβ J (x : X) z b.1 ∧
      b.2.1 = τ - T b.1 ∧ (b.2.2 : ℝ) ∈ Icc s₀ s₁ ∧
        E (stripForm b.1 (b.2.2, b.2.1)) = 0}.Finite := by
  have hmem := fun {u : C(closedBall (0 : ℂ) 1, X)} {φ : WhitneyClass Tα Tβ (x : X) z} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hne : ∀ {z c : ℂ}, 0 < (z / c).re → z ≠ 0 := fun h h0 => by simp [h0] at h
  -- the hits of one disc
  have hT' : ∀ w ∈ S, IsDiscBetween Tα Tβ J (x : X) z w →
      {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w) c = 0}.Finite := fun w hw hwd =>
    finite_setOf_planeForm_eq_zero hE.continuous hs₀ hs₁ fun c hc h2 =>
      ((hhit _ w ⟨hw, hmem.2 ⟨hwd, rfl⟩⟩).2.2 c hc h2).1
  -- no other disc near one of them has a hit
  have hiso : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ∀ᶠ u in 𝓝[S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ] w,
        (∃ s ∈ Icc s₀ s₁, E (stripForm u (s, τ - T u)) = 0) → u = w := fun χ w hw => by
    obtain ⟨hC, hM⟩ := (hG χ).isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF
      h𝒥 (hreg χ)
    obtain ⟨-, κ, Z, L, hκ, -⟩ := (hG χ).exists_isPassage_movingHits (o := o) hp hp' hα hβ hT hJ hF
      h𝒥 (hreg χ) (hTg χ) ⟨w, hw⟩ hE hs₀ hs hs₁ (hhit χ w hw).2.2 (hne (hhit χ w hw).1)
        (hne (hhit χ w hw).2.1)
    have h1 := (eventually_nhds_subtype_iff _ _ fun u => u ≠ w → ∀ t ∈ Icc (0 : ℝ) 1,
      planeForm E (stripForm u) (segmentPoint s₀ s₁ (τ - T u) t) ≠ 0).1 ((hκ.eventually_ne_zero
        hM hC).mono fun u hu hne => hu fun h => hne (congrArg Subtype.val h))
    refine h1.mono fun u hu ⟨s, hs', h0⟩ => by_contra fun hne => ?_
    obtain ⟨t, ht, hts⟩ := (Set.ext_iff.1 (image_segmentPoint hs (τ - T u) fun _ => True)
      ⟨s, τ - T u⟩).2 ⟨⟨hs', rfl⟩, trivial⟩
    refine hu hne t ht.1 ?_
    rw [hts]
    exact h0
  -- the discs with a hit
  have hfin : {w ∈ S | IsDiscBetween Tα Tβ J (x : X) z w ∧ ∃ s ∈ Icc s₀ s₁,
      E (stripForm w (s, τ - T w)) = 0}.Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding _ hinf
    obtain ⟨j, hj, v, hv, hxv, hlim⟩ := h.exists_tendsto_of_isClosed hJ hm he.isInducing hB hB0 hP
      hQ x.2 z.2 hxz (u := fun n => (f n).1) (fun n => ⟨(f n).2.1, (f n).2.2.1⟩) fun n => by
        obtain ⟨hn, hn', s, hs, h0⟩ := (f n).2
        exact ⟨_, ⟨⟨hs₀.le.trans hs.1, hs.2.trans hs₁.le⟩, trivial⟩, hSB _ hn hn' s hs h0⟩
    have hvS := hPS v hv hxv
    set χ : WhitneyClass Tα Tβ (x : X) z := Quot.mk _ ⟨v, hxv.isWhitneyDisk⟩
    have hvM : v ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ := ⟨hvS, hmem.2 ⟨hxv, rfl⟩⟩
    have hev : ∀ᶠ n in atTop, (f (j n)).1 = v := by
      refine (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩).eventually (hiso χ v hvM) |>.mono fun n hn => ?_
      · filter_upwards [hlim.eventually (hT.eventually_mk_eq hJ hxv)] with n hn
        exact ⟨(f (j n)).2.1, hmem.2 ⟨(f (j n)).2.2.1, hn _⟩⟩
      · exact hn (f (j n)).2.2.2
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    exact (hj n.lt_succ_self).ne
      (f.injective (Subtype.ext ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm)))
  refine .of_finite_fibers Prod.fst (hfin.subset ?_) ?_
  · rintro _ ⟨⟨w, t, s⟩, ⟨hw, hwd, ht, hs, h0⟩, rfl⟩
    exact ⟨hw, hwd, s, hs, ht ▸ h0⟩
  · rintro _ ⟨⟨w, t, s⟩, ⟨hw, hwd, -⟩, rfl⟩
    refine .of_injOn (f := fun b => (⟨b.2.2, b.2.1⟩ : ℂ)) ?_ ?_ (hT' w hw hwd)
    · rintro ⟨_, t, s⟩ ⟨⟨-, -, ht, hs, h0⟩, rfl⟩
      exact ⟨⟨hs, ht⟩, h0⟩
    · rintro c ⟨-, hc⟩ c' ⟨-, hc'⟩ h
      exact Prod.ext (hc.trans hc'.symm) (Prod.ext (congrArg Complex.im h)
        (Subtype.ext (congrArg Complex.re h)))

end SymplecticKhovanov
