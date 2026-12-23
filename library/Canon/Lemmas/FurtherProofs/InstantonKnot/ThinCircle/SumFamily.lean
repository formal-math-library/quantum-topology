/-
Families of metrics and perturbations on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Carried
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Images
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CarriedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OuterTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumEnds

/-!
# Families on a sum along a circle

A cylinder is joined to a closed four-manifold along a circle.  Metrics on the closed manifold which
agree in a flat tube about the circle give metrics on the sum, and the term of the parallel circles
of the tube is one of the equation on the sum.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsInside P O`: the terms lie in a compact part of `O`.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.exists_family`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The terms of the family whose coefficients change lie in a compact subset of `O`. -/
def Family.IsInside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) (O : Set M) : Prop :=
  ∃ K ⊆ O, IsCompact K ∧ ∀ j, (P.localTerm j).support ⊆ K ∧
    ∀ π : M → ℝ, (∀ x ∈ K, ∀ y ∈ K, π x = π y) → (P.localTerm j).IsLocalOver π

namespace CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {F' : QuaternionBundle T'}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {b : ℝ}

/-- The sides of a sum with the perturbation of the slices and another one on the other side. -/
private theorem isSplit_add {G : T.Stretch}
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer)
    (hS' : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle S.inner)
    (hG : ∀ q ∉ tubeBox S.tube (S.size 2), G.toFun (S.outer q) = 1) (h2 : S.size 2 < 1)
    (hW : ∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2))
    (hW' : ∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2)) (hb : S.size 2 < b)
    (hN : DependsOn N.term.majorant.toFun (S.tube '' {p | ‖p.2‖ ≤ b})ᶜ) {Q : Perturbation F}
    (hQ : Q.support = S.outer '' S.offTube b)
    (hQ' : ∀ A B q, F.IsConnection A → N.bundle.cylinder.IsConnection B → q ∈ S.outer.source →
      (∀ q' ∈ S.offTube b, q'.1 = q.1 → A (S.outer q') = B q') →
        Q.toFun A (S.outer q) = liftForm (N.term.toFun (timeSlice B q.1) q.2))
    {P : (M → FormSpace) → M → FormSpace} {P' : (L → FormSpace) → L → FormSpace}
    (hP : ∀ A, ∀ x ∉ S.inner.target, P A x = 0)
    (hP' : ∀ A B p, F.IsConnection A → (∀ p ∉ u '' {v | ‖v.2‖ ≤ S.radius 2},
      G.components A (S.inner p) = B p) → p ∈ S.inner.source → P A (S.inner p) = P' B p) :
    S.IsSplit W G (fun A x => Q.toFun A x + P A x) F' P' where
  isIdentification_outer := hS
  isIdentification_inner := hS'
  metric_eq_one hq := hG _ hq
  exists_endAt_eq := ⟨1, h2, fun _ _ _ => hW _, fun _ _ _ => hW' _⟩
  term_outer {A B q} hA hB hAB hq := by
    rw [hP A _ (S.outer_notMem hq), add_zero]
    exact hQ' A B q hA hB (S.source_outer.ge fun h => hq (tubeBox_mono
      (S.strictMono_size.monotone (Fin.zero_le _)) h)) fun q' hq' _ =>
        hAB q' (notMem_tubeBox_of_mem_offTube hb hq')
  term_inner {A B p} hA hB hAB hp := by
    rw [hP' A B p hA hAB hp, Q.eq_zero, zero_add]
    rw [hQ]
    rintro ⟨q, hq, hqp⟩
    exact S.outer_notMem (notMem_tubeBox_of_mem_offTube hb hq) (hqp ▸ S.inner.map_source hp)
  term_eq_zero {A x} hA hx hx' := by
    rw [hP A _ hx', add_zero, Q.eq_zero]
    rw [hQ]
    rintro ⟨q, hq, hqx⟩
    exact hx q (notMem_tubeBox_of_mem_offTube hb hq) hqx
  sliceTerm_eq_zero {B p} hB hp := N.term.toFun_eq_zero_of_dependsOn hN hB
    (S.isTube.image_subset_interior b ⟨p, hp.trans_lt hb, rfl⟩)
  majorant_congr {f g} hfg := hN fun y hy => hfg y fun p hp hpy =>
    hy ⟨p, hp.trans hb.le, hpy⟩

section Time

variable (hW : ∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2))
  (hW' : ∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2))
include hW hW'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The time on the late parts of the cylinder. -/
private theorem time_outer {q : ℝ × N.Slice} (hq : 1 < |q.1|) :
    W.time (S.outer q) = |q.1| - 1 := by
  rcases lt_abs.1 hq with h | h
  · have h1 : W.time ((W.endAt (.inr 0)).map (q.1 - 1, q.2)) = 1 * (q.1 - 1) :=
      W.isEndSystem.apply_map (.inr 0) _ (((W.endAt (.inr 0)).mem_source_map _).2
        (show 0 < 1 * (q.1 - 1) by linarith))
    rw [abs_of_pos (by linarith), ← one_mul (q.1 - 1)]
    rwa [hW', sub_add_cancel] at h1
  · have h1 : W.time ((W.endAt (.inl 0)).map (q.1 + 1, q.2)) = -1 * (q.1 + 1) :=
      W.isEndSystem.apply_map (.inl 0) _ (((W.endAt (.inl 0)).mem_source_map _).2
        (show 0 < -1 * (q.1 + 1) by linarith))
    rw [abs_of_neg (by linarith), show -q.1 - 1 = -1 * (q.1 + 1) by ring]
    rwa [hW, add_sub_cancel_right] at h1

/-- From some time on the perturbations only depend on the slices. -/
private theorem exists_isLocalOver (hb : S.size 0 < b) {Q : Perturbation F}
    (hQ : ∀ π : M → ℝ, (∀ q ∈ S.offTube b, ∀ q' ∈ S.offTube b, q.1 = q'.1 →
      π (S.outer q) = π (S.outer q')) → Q.IsLocalOver π) {C : Set M} (hC : IsCompact C) :
    ∃ R, Q.IsLocalOver (fun x => max R (W.time x)) ∧ ∀ P : Perturbation F,
      DependsOn P.majorant.toFun C → (∀ f, ∀ x ∉ C, P.majorant.toFun f x = 0) →
        P.IsLocalOver fun x => max R (W.time x) := by
  have ht := W.isEndSystem.contMDiff.continuous
  have h1 : IsCompact (S.outer '' (S.offTube b ∩ Icc (-1) 1 ×ˢ univ)) := by
    refine ((isCompact_Icc.prod isCompact_univ).inter_left
      ((S.isTube.isOpen_image b).isClosed_compl.preimage continuous_snd)).image_of_continuousOn
        (S.outer.continuousOn.mono fun q hq => S.source_outer.ge
          (notMem_tubeBox_of_mem_offTube hb hq.1))
  obtain ⟨R, hR⟩ := (hC.union h1).bddAbove_image ht.continuousOn
  have hR' (x) (hx : x ∈ C ∪ S.outer '' (S.offTube b ∩ Icc (-1) 1 ×ˢ univ)) :
      max R (W.time x) = R := max_eq_left (hR (mem_image_of_mem _ hx))
  refine ⟨R, hQ _ fun q hq q' hq' hqq' => ?_, fun P hP hP' f g x hfg => ?_⟩
  · by_cases h : 1 < |q.1|
    · rw [time_outer hW hW' h, time_outer hW hW' (hqq' ▸ h), hqq']
    · have h2 := abs_le.1 (not_lt.1 h)
      rw [hR' _ (.inr ⟨q, ⟨hq, h2, trivial⟩, rfl⟩),
        hR' _ (.inr ⟨q', ⟨hq', hqq' ▸ h2, trivial⟩, rfl⟩)]
  · by_cases hx : x ∈ C
    · exact congrFun (hP fun y hy => hfg y ((hR' y (.inl hy)).trans (hR' x (.inl hx)).symm)) x
    · rw [hP' f x hx, hP' g x hx]

variable [T2Space M]

/-- **On the ends** the perturbation is that of the slices. -/
private theorem isSliceTermAfter
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer)
    (h2 : S.size 2 < 1) {Q : Perturbation F}
    (hQ : ∀ A B q, F.IsConnection A → N.bundle.cylinder.IsConnection B → q ∈ S.outer.source →
      (∀ q' ∈ S.offTube b, q'.1 = q.1 → A (S.outer q') = B q') →
        Q.toFun A (S.outer q) = liftForm (N.term.toFun (timeSlice B q.1) q.2)) (k) :
    (W.toEnd k).IsSliceTermAfter Q.toFun 0 := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := S.exists_isConnection_outer hS
    (S.strictMono_size (by decide : (0 : Fin 3) < 2)) hA
  have key (c : ℝ) (hc : 1 < |c|) (y : N.Slice) : Q.toFun A (S.outer (c, y)) =
      liftForm (N.term.toFun (fun y => WithLp.toLp 2 fun i => A (S.outer (c, y)) i.succ) y) := by
    have h1 (y) : A (S.outer (c, y)) = B (c, y) := hAB _ fun h => (h.1.trans_lt h2).not_gt hc
    rw [hQ A B (c, y) hA hB (S.mem_source_outer_of_lt (h2.trans hc)) fun q' _ hq' =>
      (congrArg (fun c => A (S.outer (c, q'.2))) hq').trans ((h1 _).trans
        (congrArg (fun c => B (c, q'.2)) hq'.symm))]
    simp only [h1]
    rfl
  rcases k with k | k <;> obtain rfl : k = 0 := Subsingleton.elim _ _
  · intro t y (ht : 0 < -1 * t)
    refine (congrArg (Q.toFun A) (hW (t, y))).trans ((key (t - 1) ?_ y).trans ?_)
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact congrArg (fun B => liftForm (N.term.toFun B y)) (funext fun y => congrArg
        (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (hW (t, y)).symm)
  · intro t y (ht : 0 < 1 * t)
    refine (congrArg (Q.toFun A) (hW' (t, y))).trans ((key (t + 1) ?_ y).trans ?_)
    · rw [abs_of_pos (by linarith)]
      linarith
    · exact congrArg (fun B => liftForm (N.term.toFun B y)) (funext fun y => congrArg
        (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (hW' (t, y)).symm)

end Time

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space L] [CompactSpace L]
  [BoundarylessManifold I' L] {ρ R r : ℝ} {G : ℝ → T'.Stretch} {a : ℝ → ℝ} {g : T'.Index}

/-- **Metrics and terms on a sum** which come from those on the closed four-manifold. -/
theorem exists_family
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer)
    (hS' : F'.IsIdentification F.toMetricBundle S.inner)
    (hW : ∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2))
    (hW' : ∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2))
    (h2 : S.size 2 < 1) (hb : S.size 2 < b)
    (hN : DependsOn N.term.majorant.toFun (S.tube '' {p | ‖p.2‖ ≤ b})ᶜ)
    (U : ∀ s, FlatTube (T'.stretch (G s)) ℓ 1 (-1) ρ) (hU : ∀ s, (U s).map = u ∧ (U s).gauge = g)
    (hG : MetricFrame.IsSmoothFamily G) (hG' : ∀ s x, ((G s).toFun x).PosDef)
    (hGU : ∀ s s' v, ‖v.2‖ ≤ ρ → (G s).toFun (u v) = (G s').toFun (u v)) (ha : ContDiff ℝ ∞ a)
    (hℓ : 0 < ℓ) (hR : R < ρ) (hSR : S.radius 2 < R / 2) (hr : S.radius 0 < r)
    (hr' : r < S.radius 1) (hu : IsClosed (u '' {v | ‖v.2‖ ≤ r})) {φ : L → ℝ}
    (hφ : ContMDiff I' 𝓘(ℝ) ∞ φ) (hφ' : ∀ p, φ p ∈ Icc 0 1) (hφS : tsupport φ ⊆ S.inner.source)
    (hφ1 : ∀ p ∉ u '' {v | ‖v.2‖ ≤ r}, φ p = 1) :
    ∃ (G' : ℝ → T.Stretch) (Q : Perturbation F),
      (∀ s, (∀ p ∈ S.inner.source, (G' s).toFun (S.inner p) =
        φ p • (G s).toFun p + (1 - φ p) • 1) ∧ ∀ x ∉ S.inner.target, (G' s).toFun x = 1) ∧
      (∀ c > 0, ∃ P : Family F ℝ, P.metric = G' ∧ P.IsOver W Q ∧
        (∀ C ⊆ (u '' {v | ‖v.2‖ ≤ R})ᶜ, P.IsOff (S.inner '' C)) ∧
        P.IsInside (S.inner '' (u '' {v | ‖v.2‖ ≤ S.radius 2})ᶜ) ∧ ∀ s,
        (S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu).IsSplit W (G' s) (P.term s)
          (F'.stretch (G s)) fun A p => a s • (U s).circleTerm (F'.stretch (G s)) R c A p) ∧
      (∀ s, (S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu).IsSplit W (G' s) Q.toFun
        (F'.stretch (G s)) fun _ _ => 0) ∧
      ∀ s s' x, x ∉ S.inner '' ((U 0).core ρ)ᶜ → (G' s).toFun x = (G' s').toFun x := by
  set S' := S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu
  have hrR : r < R / 2 := hr'.trans ((S.strictMono_radius (by decide)).trans hSR)
  have hR0 : 0 < R := by linarith [S.radius_pos]
  have hu' {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  have hO : IsOpen (u '' {v | ‖v.2‖ < ρ}) := by
    rw [← (hU 0).1]
    exact (U 0).isOpen_image one_ne_zero (isOpen_lt continuous_snd.norm continuous_const)
      fun v hv => hu' hv
  -- the metrics
  have hφc : HasCompactSupport φ := (isClosed_tsupport φ).isCompact
  obtain ⟨G', k1, k2, k5, k6⟩ :=
    hS'.toIsIdentification.exists_isSmoothFamily hG hG' hφ hφ' hφc hφS
  set C := S.inner '' tsupport φ
  have k3 : IsCompact C := hφc.isCompact.image_of_continuousOn (S.inner.continuousOn.mono hφS)
  have k4 : C ⊆ S.inner.target := image_subset_iff.2 fun p hp => S.inner.map_source (hφS hp)
  have k7 (s s' : ℝ) {p : L} (hp : p ∈ S.inner.source) (h : (G s).toFun p = (G s').toFun p) :
      (G' s).toFun (S.inner p) = (G' s').toFun (S.inner p) := by rw [k5 s p hp, k5 s' p hp, h]
  have k8 {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 2)) : S.outer q ∉ C :=
    fun h => S.outer_notMem hq (k4 h)
  have k9 (s : ℝ) {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 2)) :
      (G' s).toFun (S.outer q) = 1 := k6 s _ (k8 hq)
  have k10 (s : ℝ) {p : L} (hp : p ∈ S'.inner.source) :
      (G' s).toFun (S.inner p) = (G s).toFun p := by
    rw [k5 s p hp.1, hφ1 p hp.2, one_smul, sub_self, zero_smul, add_zero]
  have hin (s : ℝ) : (F'.stretch (G s)).IsIdentification (F.stretch (G' s)).toMetricBundle
      S'.inner :=
    MetricBundle.IsIdentification.stretch (hS'.restrOpen hu.isOpen_compl) fun p hp => k10 s hp
  have k11 (s s' : ℝ) {x : M} (hx : x ∉ S.inner '' ((U 0).core ρ)ᶜ) :
      (G' s).toFun x = (G' s').toFun x := by
    by_cases hxC : x ∈ C
    · obtain ⟨p, hp, rfl⟩ := hxC
      obtain ⟨v, hv, rfl⟩ : p ∈ (U 0).core ρ := not_not.1 fun h => hx ⟨_, h, rfl⟩
      refine k7 s s' (hφS hp) ?_
      rw [(hU 0).1]
      exact hGU s s' v hv
    · rw [k6 s x hxC, k6 s' x hxC]
  -- the perturbation of the slices
  have hb' : S.size 0 < b := (S.strictMono_size.monotone (Fin.zero_le 2)).trans_lt hb
  have hS₁ : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S'.outer :=
    hS.restrOpen (S.isTube.isClosed_tubeBox _).isOpen_compl
  obtain ⟨Q, hQ, hQπ, hQA⟩ := S'.exists_outerTerm hS₁ hb' hN
  have hQc : IsClosed Q.support := hQ ▸ S'.isClosed_image_outer
    ((S.isTube.isOpen_image b).isClosed_compl.preimage continuous_snd) fun q hq =>
      S'.source_outer.ge (notMem_tubeBox_of_mem_offTube hb' hq)
  have hQC {x : M} (hx : x ∈ Q.support) : x ∉ C := by
    obtain ⟨q, hq, rfl⟩ := hQ ▸ hx
    exact k8 (notMem_tubeBox_of_mem_offTube hb hq)
  refine ⟨G', Q, fun s => ⟨k5 s, fun x hx => k6 s x fun h => hx (k4 h)⟩, fun c hc => ?_,
    fun s => ?_, k11⟩
  swap
  · have h1 := isSplit_add hS₁ (hin s) (fun q hq => k9 s hq) h2 hW hW' hb hN hQ hQA
      (P := fun _ _ => 0) (P' := fun _ _ => 0) (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
    simpa only [add_zero] using h1
  -- the parallel circles
  have hsh {t : ℝ} (ht : t < R / 2) {p : L} (hp : p ∈ (U 0).shell R) :
      p ∉ u '' {v | ‖v.2‖ ≤ t} := by
    obtain ⟨v, hv, rfl⟩ := hp
    rintro ⟨w, hw : ‖w.2‖ ≤ t, hwv⟩
    rw [← (hU 0).1] at hwv
    rw [(((U 0).map_eq_iff (hu' (by linarith)) (hu' (hv.2.trans_lt hR))).1 hwv).1] at hw
    linarith [hv.1]
  have hs' : (U 0).shell R ⊆ S'.inner.source := fun p hp => S'.source_inner.ge (hsh hrR hp)
  have hs : (U 0).shell R ⊆ S.inner.source := fun p hp => (hs' hp).1
  obtain ⟨P, hP, hP1, hP2, hP3⟩ := (U 0).exists_carriedTerm hS' hℓ one_pos hR0
    (by linarith : -1 < R / 2) hR hc hs
  have hC : IsCompact (S.inner '' (U 0).shell R) := ((U 0).isCompact_shell hℓ
    (by linarith : -1 < R / 2) hR).image_of_continuousOn (S.inner.continuousOn.mono hs)
  have hCs {C' : Set L} (hC' : C' ⊆ (u '' {v | ‖v.2‖ ≤ R})ᶜ) : C' ⊆ S.inner.source := fun p hp =>
    S.source_inner.ge fun ⟨v, hv, hvp⟩ =>
      hC' hp ⟨v, le_trans (b := S.radius 0) hv (by linarith), hvp⟩
  let R' : Family F ℝ :=
    { metric := G'
      isSmoothFamily_metric := k1
      core := C ∪ S.inner '' (U 0).shell R
      isCompact_core := k3.union hC
      metric_eq_one := fun s x hx => k6 s x fun h => hx (.inl h)
      fixedTerm := Q
      Index := Unit
      localTerm := fun _ => P
      hasCompactDomain := fun _ => ⟨_, hC, hP1⟩
      support_subset := fun _ => hP.trans_subset subset_union_right
      coefficient := fun _ => a
      contDiff_coefficient := fun _ => ha
      isSeparated := fun l x => by
        by_cases hx : x ∈ Q.support ∪ S.inner '' (U 0).shell R
        · have h1 : ∀ᶠ y in 𝓝 x, (G' · |>.toFun y) = fun _ => (G' l).toFun y := by
            rcases hx with hx | ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            · filter_upwards [k3.isClosed.isOpen_compl.mem_nhds (hQC hx)] with y hy
              exact funext fun s => (k6 s y hy).trans (k6 l y hy).symm
            · filter_upwards [(S.inner.isOpen_image_source_inter hO).mem_nhds
                ⟨_, ⟨hs ⟨v, hv, rfl⟩, v, hv.2.trans_lt hR, congrFun (hU 0).1.symm v⟩, rfl⟩]
              rintro _ ⟨_, ⟨h1, w, hw, rfl⟩, rfl⟩
              exact funext fun s => k7 s l h1 (hGU s l w (le_of_lt (a := ‖w.2‖) hw))
          exact .inl ((h1.prod_inr_nhds l).mono fun z hz => congrFun hz z.1)
        · refine .inr ?_
          filter_upwards [Filter.Eventually.prod_inr_nhds
            ((hQc.union hC.isClosed).isOpen_compl.mem_nhds hx) l] with z hz
          exact ⟨fun h => hz (.inl h), fun _ => .inr fun h => hz (.inr (hP ▸ h))⟩ }
  refine ⟨R', rfl, ⟨⟨k2, ?_, ?_⟩, rfl, fun l x hx => ?_⟩,
    fun C' hC' => Family.isOff ?_ fun _ => ?_,
    ⟨_, image_mono fun p hp => hsh hSR hp, hC, fun _ => ⟨hP.subset, fun π hπ f g x hfg => ?_⟩⟩,
    fun s => ?_⟩
  · exact ⟨0, S'.isSliceTermAfter hW hW' hS₁ h2 hQA⟩
  · obtain ⟨r, h1, h2⟩ := S'.exists_isLocalOver hW hW' hb' hQπ hC
    exact ⟨r, h1, fun _ => h2 P hP1 hP2⟩
  · rw [hQc.closure_eq] at hx
    filter_upwards [k3.isClosed.isOpen_compl.mem_nhds (hQC hx)] with y hy using k6 l y hy
  · have h1 (q) (hq : q ∈ S.offTube b) : S.outer q ∉ S.inner '' C' := fun ⟨p, hp, hpq⟩ =>
      S.outer_notMem (notMem_tubeBox_of_mem_offTube hb hq) (hpq ▸ S.inner.map_source (hCs hC' hp))
    refine ⟨?_, fun {A B} hA hB hAB => funext fun x => ?_⟩
    · rw [hQc.closure_eq, hQ]
      exact disjoint_left.2 (forall_mem_image.2 h1)
    · by_cases hx : x ∈ Q.support
      · rw [hQ] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        have hq' := S'.source_outer.ge (notMem_tubeBox_of_mem_offTube hb' hq)
        obtain ⟨B', hB', h3⟩ := S'.exists_isConnection_outer hS₁
          (S.strictMono_size (by decide : (0 : Fin 3) < 2)) hA
        have h4 (q) (hq : q ∈ S.offTube b) : A (S.outer q) = B' q :=
          h3 q (notMem_tubeBox_of_mem_offTube hb hq)
        exact (hQA A B' q hA hB' hq' fun q' h _ => h4 q' h).trans (hQA B B' q hB hB' hq'
          fun q' h _ => (hAB _ (h1 q' h)).symm.trans (h4 q' h)).symm
      · rw [Q.eq_zero hx, Q.eq_zero hx]
  · have h1 (p) (hp : p ∈ (U 0).shell R) : S.inner p ∉ S.inner '' C' := fun ⟨p', hp', h2⟩ => by
      obtain ⟨v, hv, rfl⟩ := S.inner.injOn (hCs hC' hp') (hs hp) h2 ▸ hp
      exact hC' hp' ⟨v, hv.2, congrFun (hU 0).1.symm v⟩
    refine ⟨?_, fun {A B} hA hB hAB => funext fun x => ?_⟩
    · rw [hP, hC.isClosed.closure_eq]
      exact disjoint_left.2 (forall_mem_image.2 h1)
    · by_cases hx : x ∈ P.support
      · rw [hP] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        refine (hP3 A hA p (hs hp)).trans (Eq.trans (congrFun ((U 0).circleTerm_congr
          (by linarith) hR fun y hy => ?_) p) (hP3 B hB p (hs hp)).symm)
        exact congrArg (fun a : FormSpace => WithLp.toLp 2 fun i => ∑ l, (G 0).toFun y i l • a l)
          (hAB _ (h1 y hy))
      · rw [P.eq_zero hx, P.eq_zero hx]
  · by_cases hx : x ∈ S.inner '' (U 0).shell R
    · exact congrFun (hP1 fun y hy => hfg y (hπ y hy x hx)) x
    · exact (hP2 f x hx).trans (hP2 g x hx).symm
  · have h1 := isSplit_add hS₁ (hin s) (fun q hq => k9 s hq) h2 hW hW' hb hN hQ hQA
      (P := fun A x => a s • P.toFun A x)
      (P' := fun A p => a s • (U s).circleTerm (F'.stretch (G s)) R c A p) (fun A x hx => ?_)
        fun A B p hA hAB hp => ?_
    · have h2 : R'.term s = fun A x => Q.toFun A x + a s • P.toFun A x :=
        funext₂ fun A x => congrArg (_ + ·) (Fintype.sum_unique _)
      exact h2 ▸ h1
    · show a s • P.toFun A x = 0
      rw [P.eq_zero, smul_zero]
      rw [hP]
      rintro ⟨p, hp, rfl⟩
      exact hx (S'.inner.map_source (hs' hp))
    · have h3 (y) (hy : y ∈ (U 0).shell R) : (G s).toFun y = (G 0).toFun y := by
        obtain ⟨v, hv, rfl⟩ := hy
        rw [(hU 0).1]
        exact hGU s 0 v (hv.2.trans hR.le)
      refine congrArg (a s • ·) ((hP3 A hA p hp.1).trans (congrFun (((U 0).circleTerm_congr
        (by linarith) hR fun y hy => ?_).trans (FlatTube.circleTerm_stretch_congr
          ((hU s).1.trans (hU 0).1.symm) ((hU s).2.trans (hU 0).2.symm) (by linarith) hR h3 B).symm)
            p))
      refine Eq.trans (PiLp.ext fun i => ?_) (hAB y (hsh hSR hy))
      show ∑ l, (G 0).toFun y i l • _ = ∑ l, (G' s).toFun (S.inner y) i l • _
      rw [k10 s (hs' hy), h3 y hy]
      rfl

end CircleSum

end FurtherProofs.InstantonKnot
