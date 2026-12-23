/-
Discs on a link and the classes of their boundary arcs.
-/
import Canon.Lemmas.KnotContact.LinkArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UnitCovectors
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Official

/-!
# Discs on a link

A disc on the link of a conormal torus and a fibre sphere tends to the chords at its punctures.
With frames for these chords the classes of its boundary arcs are the arc classes by which discs on
a link are counted, and arcs on the fibre have none.

## Main results

* `KnotContact.IsDisc.isFramedDisc`: discs with given cylinders at their ends are framed discs.
* `KnotContact.LinkCoordinates.exists_isChordFraming`: the chords of the link have frames.
* `KnotContact.LinkDisc.hasArcClass_of_hasClasses`, `KnotContact.LinkDisc.eq_zero_of_hasClasses`:
  the classes of discs on a link.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- A function that decays exponentially along an end tends to zero there. -/
theorem IsExpDecaying.tendsto_log {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ x : ℝ}
    {g : ℂ → V} (h : IsExpDecaying σ g) {F : Filter ℂ}
    (hF : ∀ R : ℝ, ∀ᶠ z : ℂ in F, 0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ σ * Real.log ‖z - x‖) :
    Tendsto (fun z => g (Complex.log (z - x))) F (𝓝 0) := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  refine squeeze_zero_norm' (a := fun z : ℂ => C * Real.exp (-δ * (σ * Real.log ‖z - x‖))) ?_ ?_
  · filter_upwards [hF R] with z ⟨h₁, h₂, h₃⟩
    obtain ⟨hm, -, hre⟩ := exists_log_near h₁ (sub_ne_zero.2 h₂)
    have := hC _ hm (by rwa [hre])
    rwa [norm_iteratedFDerivWithin_zero, hre] at this
  · have ht : Tendsto (fun z : ℂ => σ * Real.log ‖z - x‖) F atTop :=
      tendsto_atTop.2 fun R => (hF R).mono fun z hz => hz.2.2
    simpa using (Real.tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C

namespace LinkCoordinates

/-- Along an end a map tends to the framed chord of its cylinder. -/
theorem FramedChord.IsOver.tendsto {e : S.FramedChord} {U u : ℂ → Phase} (he : e.IsOver U)
    {x σ : ℝ} (h : IsAsymptoticToCylinder u x σ U) {F : Filter ℂ}
    (hF : ∀ R : ℝ, ∀ᶠ z : ℂ in F, 0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ σ * Real.log ‖z - x‖) :
    Tendsto (fun z => dist (unitCovector (u z)) (e.curve (z - x).arg)) F (𝓝 0) := by
  obtain ⟨a, ha, hd⟩ := h
  have h₁ := (hd.tendsto_log hF).norm.const_mul (max 1 (2 / a))
  rw [norm_zero, mul_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun z => dist_nonneg) ?_ h₁
  filter_upwards [hF 0] with z ⟨h₁, h₂, _⟩
  obtain ⟨hm, hz, -⟩ := exists_log_near h₁ (sub_ne_zero.2 h₂)
  obtain ⟨hU, hc⟩ := he _ hm
  rw [hz, add_sub_cancel, ← Complex.log_im, ← hc]
  exact dist_unitCovector_le hU ha

end LinkCoordinates

/-- A disc with given cylinders at its ends is a framed disc. -/
theorem IsDisc.isFramedDisc {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
    (h : IsDisc (conormalCone K ∪ fibreCone p) J x u top ends) {e : Fin k → S.FramedChord}
    {c : S.FramedChord} (hc : c.IsOver top) (he : ∀ i, (e i).IsOver (ends i)) :
    S.IsFramedDisc u x e c where
  continuousOn := h.contDiffOn.continuousOn
  fibre_ne_zero z hz hx := h.fibre_ne_zero z ⟨hz, hx⟩
  boundary := h.boundary
  tendsto_top := by
    have h := hc.tendsto h.asymptotic_top eventually_farEnd_log
    simp only [Complex.ofReal_zero, sub_zero] at h
    exact h
  tendsto i := (he i).tendsto (h.asymptotic i) (eventually_puncture_log _)

namespace LinkCoordinates

/-- A frame over the covector of a point of the link has given coordinates there. -/
theorem exists_hasCoordinates_of_adPair {y : Phase} (hy : y ∈ unitConormal K ∪ unitFibre p)
    {q : sphere (0 : ℍ[ℝ]) 1} (hq : (adPair q).1 = imQuat y.2) {a : ℝ × ℝ}
    (ha : y ∈ unitConormal K → torusPoint K S.normal a.1 a.2 = y) :
    ∃ v, S.HasCoordinates y q v ∧ (y ∈ unitConormal K → (v 0, v 1) = a) := by
  obtain ⟨s, hs, h₁, h₂⟩ | ⟨h, h₁⟩ := hy
  · have hy : y ∈ unitConormal K := ⟨s, hs, h₁, h₂⟩
    obtain ⟨t, ht⟩ := exists_eq_mul_halfTurn (p := q) (q := S.frameAt ![a.1, a.2, 0]) (by
      rw [hq, adPair_frameAt]
      exact congrArg (fun y => imQuat y.2) (ha hy).symm)
    refine ⟨![a.1, a.2, t / 2], hasCoordinates_of_eq ?_ ?_, fun _ => rfl⟩
    · simpa [unitCovector, h₁] using ha hy
    · rw [ht, frameAt, frameAt, mul_assoc, ← halfTurn_add]
      simp [mul_div_cancel₀]
  · refine ⟨0, Or.inl ⟨h, rfl⟩, fun ⟨s, hs, _⟩ => absurd (hs.trans h) (S.ne s)⟩

/-- The chords of the link have frames. -/
theorem exists_isChordFraming {coord : LinkChord K p → Bool → ℝ × ℝ}
    (h : IsEndCoordinates K S.normal p coord) : ∃ F, S.IsChordFraming coord F := by
  suffices h' : ∀ c : LinkChord K p, ∃ e : S.FramedChord, e.IsExact ∧ e.IsOver (c.cylinder false) ∧
      (c.start ∈ unitConormal K → (e.right 0, e.right 1) = coord c false) ∧
        (c.finish ∈ unitConormal K → (e.left 0, e.left 1) = coord c true) from
    ⟨fun c => (h' c).choose, fun c => (h' c).choose_spec⟩
  intro c
  have hm (b : Bool) : c.endAt b ∈ unitConormal K ∪ unitFibre p := by
    cases b
    exacts [c.start_mem, c.finish_mem]
  have he (b : Bool) : (c.endAt b).2 = c.start.2 := by
    cases b <;> rfl
  obtain ⟨q, hq⟩ : ∃ q, (adPair q).1 = imQuat c.start.2 := by
    have key (b : Bool) (hb : c.endAt b ∈ unitConormal K) :
        ∃ q, (adPair q).1 = imQuat c.start.2 := by
      obtain ⟨a, ha⟩ := exists_torusPoint S.isSeifertNormal hb
      exact ⟨S.frame a, by rw [S.isTorusFrame.adPair_eq, ha, he]⟩
    obtain h₀ | h₀ := hm false
    · exact key _ h₀
    obtain h₁ | h₁ := hm true
    · exact key _ h₁
    have h₂ : c.start.1 + c.length • c.start.2 = c.start.1 := h₁.1.trans h₀.1.symm
    have h₃ := c.norm_start
    rw [(smul_eq_zero.1 (add_eq_left.1 h₂)).resolve_left c.length_pos.ne', norm_zero] at h₃
    exact absurd h₃ zero_ne_one
  choose v hv hv' using fun b => exists_hasCoordinates_of_adPair (S := S) (hm b) (q := q)
    (a := coord c b) (by rw [hq, he]) (h.torusPoint_eq c b)
  refine ⟨{
    curve t := reebFlow (t / Real.pi * c.length) c.start
    continuousOn := by
      unfold reebFlow
      fun_prop
    norm_eq_one _ _ := c.norm_start
    frame := q
    ne _ _ h := by
      have h₁ : (adPair q).1 + imQuat c.start.2 = 0 := eq_neg_iff_add_eq_zero.1 h
      rw [← hq, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h₁
      simpa [h₁] using (adPair_mem q).1
    right := v false
    right_mem := by simpa [reebFlow, LinkChord.endAt] using hv false
    left := v true
    left_mem := by simpa [Real.pi_ne_zero, LinkChord.endAt, LinkChord.finish] using hv true },
    fun _ _ => hq, fun w _ => ?_, hv' false, hv' true⟩
  have h₁ : c.cylinder false w = scaleFibre (Real.exp (c.length / Real.pi * w.re))
      (reebFlow (w.im / Real.pi * c.length) c.start) := rfl
  have h₂ : ‖(reebFlow (w.im / Real.pi * c.length) c.start).2‖ = 1 := c.norm_start
  rw [h₁, unitCovector_scaleFibre (Real.exp_pos _)]
  refine ⟨smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (h₂.trans_ne one_ne_zero)), ?_⟩
  simp [unitCovector, h₂]

/-- A framed chord in the other direction is that of the cylinder turned about. -/
theorem FramedChord.IsOver.reverse {e : S.FramedChord} {c : LinkChord K p}
    (h : e.IsOver (c.cylinder false)) : e.reverse.IsOver (c.cylinder true) := fun w hw => by
  have h₁ : (Real.pi * Complex.I - w).im = Real.pi - w.im := by simp
  have h₂ := h (Real.pi * Complex.I - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rw [h₁] at h₂
  exact h₂

/-- The end of a framed chord where it ends (`true`) or begins (`false`). -/
def FramedChord.endAt (e : S.FramedChord) (b : Bool) : Phase × (Fin 3 → ℝ) :=
  bif b then (e.curve Real.pi, e.left) else (e.curve 0, e.right)

/-- The ends have the given coordinates. -/
theorem FramedChord.hasCoordinates_endAt (e : S.FramedChord) (b : Bool) :
    S.HasCoordinates (e.endAt b).1 e.frame (e.endAt b).2 := by
  cases b
  exacts [e.right_mem, e.left_mem]

/-- The ends of a framed chord of the link are those of the chord. -/
theorem FramedChord.IsOver.endAt_fst {e : S.FramedChord} {c : LinkChord K p}
    (h : e.IsOver (c.cylinder false)) (b : Bool) : (e.endAt b).1 = c.endAt b := by
  have h₁ := c.norm_start
  cases b
  · simpa [FramedChord.endAt, LinkChord.endAt, LinkChord.cylinder, flowCylinder, unitCovector, h₁]
      using (h 0 (by simp [endStrip, Real.pi_pos.le])).2.symm
  · simpa [FramedChord.endAt, LinkChord.endAt, LinkChord.cylinder, flowCylinder, unitCovector, h₁,
      LinkChord.finish, reebFlow, Real.pi_ne_zero]
      using (h (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2.symm

variable {u : ℂ → Phase} {ι : Type*} {x : ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

/-- The limits of the boundary of a framed disc at infinity. -/
theorem IsFramedDisc.tendsto_atBot_atTop (h : S.IsFramedDisc u x e c) :
    Tendsto (fun t : ℝ => unitCovector (u t)) atBot (𝓝 (c.curve Real.pi)) ∧
      Tendsto (fun t : ℝ => unitCovector (u t)) atTop (𝓝 (c.curve 0)) := by
  constructor
  · refine tendsto_iff_dist_tendsto_zero.2
      ((h.tendsto_top.comp tendsto_ofReal_farEnd.2).congr' ?_)
    filter_upwards [eventually_lt_atBot 0] with t ht
    rw [Function.comp_apply, Complex.arg_ofReal_of_neg ht]
  · refine tendsto_iff_dist_tendsto_zero.2
      ((h.tendsto_top.comp tendsto_ofReal_farEnd.1).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Function.comp_apply, Complex.arg_ofReal_of_nonneg ht]

/-- The limits of the boundary of a framed disc at a puncture. -/
theorem IsFramedDisc.tendsto_left_right (h : S.IsFramedDisc u x e c) (i : ι) :
    Tendsto (fun t : ℝ => unitCovector (u t)) (𝓝[<] x i) (𝓝 ((e i).curve Real.pi)) ∧
      Tendsto (fun t : ℝ => unitCovector (u t)) (𝓝[>] x i) (𝓝 ((e i).curve 0)) := by
  have key {s : Set ℝ} (hs : x i ∉ s) :
      Tendsto ((↑) : ℝ → ℂ) (𝓝[s] x i) (𝓝[upperHalf \ {(x i : ℂ)}] x i) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨by simp [upperHalf], fun h => hs (Complex.ofReal_injective h ▸ ht)⟩⟩
  constructor
  · refine tendsto_iff_dist_tendsto_zero.2 (((h.tendsto i).comp (key self_notMem_Iio)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < x i)
    rw [Function.comp_apply, ← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 ht)]
  · refine tendsto_iff_dist_tendsto_zero.2 (((h.tendsto i).comp (key self_notMem_Ioi)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : x i < t)
    rw [Function.comp_apply, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_pos.2 ht).le]

end LinkCoordinates

namespace LinkDisc

variable {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)
  {coord : LinkChord K p → Bool → ℝ × ℝ} {F : LinkChord K p → S.FramedChord}

/-- A disc on the link is a framed disc. -/
theorem isFramedDisc (hF : S.IsChordFraming coord F) :
    S.IsFramedDisc D.toFun D.puncture (D.framedEnd F) (F D.top) :=
  D.isDisc.isFramedDisc (hF D.top).2.1 fun i => by
    rw [framedEnd]
    cases D.isPositive i
    exacts [(hF _).2.1, (hF _).2.1.reverse]

/-- The limits at the beginning of an arc. -/
theorem tendsto_arcBegin {X : Type*} [TopologicalSpace X] {f : ℝ → X} {g : Phase × (Fin 3 → ℝ) → X}
    (h : Tendsto f atBot (𝓝 (g ((F D.top).endAt true))))
    (h' : ∀ i, Tendsto f (𝓝[>] D.puncture i) (𝓝 (g ((D.framedEnd F i).endAt false))))
    (j : Fin (D.arity + 1)) :
    Tendsto f (D.arcBegin j) (𝓝 (g ((F (D.arcSource j).1).endAt (D.arcSource j).2))) := by
  rw [arcBegin, arcSource]
  split_ifs with hj
  · have h₁ := h' ⟨(j : ℕ) - 1, by omega⟩
    rw [framedEnd] at h₁
    dsimp only
    cases hb : D.isPositive ⟨(j : ℕ) - 1, by omega⟩ <;> rw [hb] at h₁
    · exact h₁
    · simpa [LinkCoordinates.FramedChord.reverse, LinkCoordinates.FramedChord.endAt] using h₁
  · exact h

/-- The limits at the end of an arc. -/
theorem tendsto_arcEnd {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {g : Fin (D.arity + 1) → Phase × (Fin 3 → ℝ) → X}
    (h : Tendsto f atTop (𝓝 (g (Fin.last _) ((F D.top).endAt false))))
    (h' : ∀ i, Tendsto f (𝓝[<] D.puncture i) (𝓝 (g i.castSucc ((D.framedEnd F i).endAt true))))
    (j : Fin (D.arity + 1)) :
    Tendsto f (D.arcEnd j) (𝓝 (g j ((F (D.arcTarget j).1).endAt (D.arcTarget j).2))) := by
  rw [arcEnd, arcTarget]
  split_ifs with hj
  · have h₁ := h' ⟨j, hj⟩
    rw [framedEnd] at h₁
    dsimp only
    cases hb : D.isPositive ⟨j, hj⟩ <;> rw [hb] at h₁
    · exact h₁
    · simpa [LinkCoordinates.FramedChord.reverse, LinkCoordinates.FramedChord.endAt] using h₁
  · obtain rfl : j = Fin.last _ := by
      ext
      simp only [Fin.val_last]
      omega
    exact h

/-- An arc avoids the punctures. -/
theorem ne_puncture_of_mem_arc {j : Fin (D.arity + 1)} {t : ℝ} (ht : t ∈ D.arc j)
    (i : Fin D.arity) : t ≠ D.puncture i := by
  obtain h | h := lt_or_ge (i : ℕ) j
  exacts [((ht i).1 h).ne', ((ht i).2 h).ne]

/-- An arc is on the torus or on the fibre. -/
theorem forall_mem_range_or (hp : ∀ s, K 0 s ≠ p) (j : Fin (D.arity + 1)) :
    (∀ t ∈ D.arc j, (D.toFun t).1 ∈ range (K 0)) ∨ ∀ t ∈ D.arc j, (D.toFun t).1 = p := by
  have hc : ContinuousOn (fun t : ℝ => (D.toFun t).1) (D.arc j) :=
    continuous_fst.comp_continuousOn (D.contDiffOn.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun t ht => ⟨by simp, fun i h =>
        D.ne_puncture_of_mem_arc ht i (Complex.ofReal_injective h)⟩)
  have h := isPreconnected_iff_subset_of_disjoint_closed.1 ((D.isPreconnected_arc j).image _ hc)
    (range (K 0)) {p} ((K.periodic 0).compact_of_continuous (by positivity)
      (K.contDiff 0).continuous).isClosed isClosed_singleton ?_ ?_
  · exact h.imp (fun h t ht => h (mem_image_of_mem _ ht)) fun h t ht => h (mem_image_of_mem _ ht)
  · rintro _ ⟨t, ht, rfl⟩
    exact (D.boundary t (D.ne_puncture_of_mem_arc ht)).imp (fun h => h.2.imp fun s hs => hs.1)
      And.left
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨-, ⟨s, rfl⟩, h⟩
    exact hp s h

/-- The ends of an arc are on the torus or on the fibre, as the arc is. -/
theorem fst_mem_of_tendsto {j : Fin (D.arity + 1)} {l : Filter ℝ} [l.NeBot] (hl : D.arc j ∈ l)
    {y : Phase} (h : Tendsto (fun t : ℝ => unitCovector (D.toFun t)) l (𝓝 y)) {s : Set Space}
    (hs : IsClosed s) (hj : ∀ t ∈ D.arc j, (D.toFun t).1 ∈ s) : y.1 ∈ s :=
  hs.mem_of_tendsto ((continuous_fst.tendsto y).comp h) (mem_of_superset hl hj)

/-- **The classes of a disc are its arc classes.** -/
theorem hasArcClass_of_hasClasses (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A) (j : Fin (D.arity + 1))
    (hj : ∀ t ∈ D.arc j, (D.toFun t).1 ≠ p) :
    D.HasArcClass S.normal coord j (Multiplicative.ofAdd (A j 0, A j 1)) := by
  obtain ⟨G, lift, -, -, -, -, hlift, hbot, htop, hpunc⟩ := hA
  have hu := D.isFramedDisc hF
  have h₁ := D.tendsto_arcBegin (F := F) (g := Prod.fst) (f := fun t => unitCovector (D.toFun t))
    hu.tendsto_atBot_atTop.1 (fun i => (hu.tendsto_left_right i).2) j
  have h₂ := D.tendsto_arcEnd (F := F) (g := fun _ => Prod.fst)
    (f := fun t => unitCovector (D.toFun t))
    hu.tendsto_atBot_atTop.2 (fun i => (hu.tendsto_left_right i).1) j
  have h₃ := D.tendsto_arcBegin (F := F) (g := Prod.snd) hbot (fun i => (hpunc i).2) j
  have h₄ := D.tendsto_arcEnd (F := F) (g := fun j y => y.2 + turns (A j)) htop
    (fun i => (hpunc i).1) j
  rw [(hF _).2.1.endAt_fst] at h₁ h₂
  have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  have hj' : ∀ t ∈ D.arc j, (D.toFun t).1 ∈ range (K 0) := by
    obtain h | h := D.forall_mem_range_or S.ne j
    · exact h
    · exact fun t ht => absurd (h t ht) (hj t ht)
  -- the ends of the arc are on the torus
  have key (c : LinkChord K p) (b : Bool) (h : (c.endAt b).1 ∈ range (K 0)) :
      (((F c).endAt b).2 0, ((F c).endAt b).2 1) = coord c b := by
    have hm : c.endAt b ∈ unitConormal K ∪ unitFibre p := by
      cases b
      exacts [c.start_mem, c.finish_mem]
    replace hm := hm.resolve_right fun h' => S.ne h.choose (h.choose_spec.trans h'.1)
    cases b
    exacts [(hF c).2.2.1 hm, (hF c).2.2.2 hm]
  have := D.arcBegin_neBot j
  have := D.arcEnd_neBot j
  have h₅ := key _ _ (D.fst_mem_of_tendsto (D.arc_mem_arcBegin j) h₁ hK hj')
  have h₆ := key _ _ (D.fst_mem_of_tendsto (D.arc_mem_arcEnd j) h₂ hK hj')
  have hr : Continuous fun v : Fin 3 → ℝ => (v 0, v 1) := by fun_prop
  refine ⟨S.isSeifertNormal, hc, fun t => (lift t 0, lift t 1), fun t ht =>
    (hr.continuousAt.comp (hlift t (D.ne_puncture_of_mem_arc ht)).1).continuousWithinAt,
    fun t ht => ((hlift t (D.ne_puncture_of_mem_arc ht)).2.resolve_left fun h => hj t ht h.1).1,
    ?_, ?_⟩
  · rw [← h₅]
    exact (hr.tendsto _).comp h₃
  · rw [← h₆]
    exact (hr.tendsto _).comp h₄

/-- Arcs on the fibre have no class. -/
theorem eq_zero_of_hasClasses (hF : S.IsChordFraming coord F) {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A) (j : Fin (D.arity + 1))
    {t : ℝ} (ht : t ∈ D.arc j) (hj : (D.toFun t).1 = p) : A j = 0 := by
  obtain ⟨G, lift, -, -, -, -, hlift, hbot, htop, hpunc⟩ := hA
  have hu := D.isFramedDisc hF
  have h₂ := D.tendsto_arcEnd (F := F) (g := fun _ => Prod.fst)
    (f := fun t => unitCovector (D.toFun t))
    hu.tendsto_atBot_atTop.2 (fun i => (hu.tendsto_left_right i).1) j
  have h₄ := D.tendsto_arcEnd (F := F) (g := fun j y => y.2 + turns (A j)) htop
    (fun i => (hpunc i).1) j
  have hj' : ∀ t ∈ D.arc j, (D.toFun t).1 = p := by
    obtain h | h := D.forall_mem_range_or S.ne j
    · obtain ⟨s, hs⟩ := h t ht
      exact absurd (hs.trans hj) (S.ne s)
    · exact h
  have := D.arcEnd_neBot j
  have h₅ := (LinkCoordinates.FramedChord.hasCoordinates_endAt _ _).eq_zero
    (mem_singleton_iff.1 (D.fst_mem_of_tendsto (D.arc_mem_arcEnd j) h₂ isClosed_singleton hj'))
  have h₆ := tendsto_nhds_unique (tendsto_const_nhds.congr' (mem_of_superset (D.arc_mem_arcEnd j)
    fun t ht => ((hlift t (D.ne_puncture_of_mem_arc ht)).2.eq_zero (hj' t ht)).symm)) h₄
  rw [h₅, zero_add] at h₆
  ext l
  simpa [turns, Real.pi_ne_zero] using (congrFun h₆ l).symm

end LinkDisc

end KnotContact
