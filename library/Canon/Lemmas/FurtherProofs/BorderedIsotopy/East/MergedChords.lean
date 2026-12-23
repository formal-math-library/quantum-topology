/-
The chords of a limit at a height to which heights of unbranched late twisted curves tend.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.CollisionChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.MatchedSheets
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SheetChords

/-!
# Merged chords without branching

Let late twisted curves consist of sheets over a half disc at `1 + i t`, and let their punctures
there lie at increasing heights `s n l` that all tend to `t`.  Along a subsequence each sheet
carries fixed chords at fixed levels, consecutive ones composable, composable chords of neighbouring
levels lie on one sheet, and the chords of the limit at `t` are those from the initial point of the
first chord of a sheet to the final point of its last.

## Main results

* `BorderedFloer.Isotopy.East.exists_merged_chords`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {X₀ : Type} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 2) X₀] {x₀ y₀ : H.Generator}
  {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm₀ Pp₀ E₀ : Set X₀} {u₀ : X₀ → H.Surface}
  {v₀ : X₀ → ℂ} {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {x y : ℕ → H.Generator}
  {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : ∀ n, Set (X n)}
  {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {V : Set H.Surface}

/-- **The merged chords.** -/
theorem exists_merged_chords (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsTwistedCurve H.1 J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H.1 (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H.1 Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hfull : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus)
    {K : ℕ} {s : ℕ → Fin K → ℝ} (hs : ∀ n, StrictMono (s n))
    (hst : ∀ l, Tendsto (fun n => s n l) atTop (𝓝 t))
    (hnear : ∀ n, ∀ q ∈ E n, |(v n q).im - t| < R → ∃ l, (v n q).im = s n l) :
    ∃ (ψ : ℕ → ℕ) (m : Fin H.genus → ℕ) (c : ∀ i, Fin (m i) → Fin (4 * k) × Fin (4 * k))
      (lev : ∀ i, Fin (m i) → Fin K), StrictMono ψ ∧ (∀ i, StrictMono (lev i)) ∧
      (∀ n l d, (∃ q ∈ E (ψ n), v (ψ n) q = 1 + s (ψ n) l * Complex.I ∧
        H.HasChord (u (ψ n)) q d) ↔ ∃ i j, lev i j = l ∧ c i j = d) ∧
      (∀ i i' j j', lev i j = lev i' j' → c i j = c i' j' → i = i') ∧
      (∀ i (j j' : Fin (m i)), (j : ℕ) + 1 = j' → (c i j).2 = (c i j').1) ∧
      (∀ i i' j j', (lev i j : ℕ) + 1 = lev i' j' → (c i j).2 = (c i' j').1 → i = i') ∧
      (∀ d, (∃ q ∈ E₀, v₀ q = 1 + t * Complex.I ∧ H.HasChord u₀ q d) ↔
        ∃ i, ∃ hm : 0 < m i, d = ((c i ⟨0, hm⟩).1, (c i ⟨m i - 1, by omega⟩).2)) ∧
      ∀ i i', ∀ (hm : 0 < m i) (hm' : 0 < m i'),
        (c i ⟨0, hm⟩).1 = (c i' ⟨0, hm'⟩).1 →
        (c i ⟨m i - 1, by omega⟩).2 = (c i' ⟨m i' - 1, by omega⟩).2 → i = i' := by
  classical
  obtain ⟨φ, R', S, S₀, hφ, hR'0, hR'R, hS, hS₀, hinj, hall, hinj₀, hall₀, hne₀, hlim⟩ :=
    exists_matched_sheets h hJ hV hpV hc hT h₀ hwW hW hR0 hR hfull
  have hcT := hc
  choose _ _ _ hc using hc
  set D : Set ℂ := ball (0 : ℂ) R' ∩ {ζ | 0 ≤ ζ.im}
  have hreal : ∀ r : ℝ, |r| < R' → (r : ℂ) ∈ D := fun r hr =>
    ⟨by simpa using hr, show (0 : ℝ) ≤ (r : ℂ).im by simp⟩
  have hval : ∀ r : ℝ, eastPoint t r = 1 + ((t + r : ℝ) : ℂ) * Complex.I := fun r => by
    simp [eastPoint]; ring
  have hJ' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ e : ℂ, (J r a e : ℂ) = Complex.I * e :=
    fun r hr a ha e => (hJ.2 r hr).2 a ha e
  have hEh : ∀ n i (r : ℝ), |r| < R' → S n i r ∈ E (φ n) → ∃ l, s (φ n) l = t + r := by
    intro n i r hr he
    have hv := ((hS n i).lifts _ (hreal r hr)).2
    rw [hval] at hv
    have him : (v (φ n) (S n i r)).im = t + r := by rw [hv]; simp
    obtain ⟨l, hl⟩ := hnear (φ n) _ he (by
      rw [him, add_sub_cancel_left]; exact hr.trans_le hR'R)
    exact ⟨l, hl.symm.trans him⟩
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ l, |s (φ n) l - t| < ε := fun ε hε =>
    eventually_all.2 fun l => (Metric.tendsto_nhds.1 ((hst l).comp hφ.tendsto_atTop) ε hε).mono
      fun n hn => by simpa [Real.dist_eq] using hn
  -- the chords of each sheet
  have hsheets : ∀ T : Finset (Fin H.genus), ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i ∈ T,
      ∃ (r : ℝ) (m : ℕ) (c : Fin m → Fin (4 * k) × Fin (4 * k)) (q : ℕ → Fin m → ℝ),
      0 < r ∧ r ≤ R' ∧
      (∀ n, StrictMono (q n) ∧ (∀ j, |q n j| < r ∧
        H.HasChord (u (φ (χ n))) (S (χ n) i (q n j)) (c j)) ∧
        ∀ s : ℝ, |s| < r → (S (χ n) i s ∈ E (φ (χ n)) ↔ ∃ j, q n j = s)) ∧
      (∀ j j' : Fin m, (j : ℕ) + 1 = j' → (c j).2 = (c j').1) ∧
      (S₀ i 0 ∈ E₀ ↔ 0 < m) ∧
      (∀ hm : 0 < m, H.HasChord u₀ (S₀ i 0) ((c ⟨0, hm⟩).1, (c ⟨m - 1, by omega⟩).2)) ∧
      (0 < m → ∀ n, ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
        u (φ (χ n)) (S (χ n) i ζ) ∈ V ∩ H.endChart.source) := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i T _ ih =>
      obtain ⟨χ, hχ, hT'⟩ := ih
      obtain ⟨ψ, r, m, c, q, hψ, hr, hrR, hq, hl, hiff, hch, hsrc⟩ :=
        exists_sheet_chords (X := fun n => X (φ (χ n))) (σ := fun n => S (χ n) i)
          (fun n => hcT _) h₀ hR'0 (hR'R.trans hR) (fun n => hS _ i) (hS₀ i) (hne₀ i)
          (fun ζ hζ => (hlim i ζ hζ).comp (f := fun a : ℕ × ℂ => (χ a.1, a.2))
            ((hχ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
          (fun ε hε => (hχ.tendsto_atTop.eventually (hclose ε hε)).mono fun n hn r hr he => by
            obtain ⟨l, hl⟩ := hEh (χ n) i r hr he
            simpa [hl] using hn l)
          (hV.mem_nhds hpV) hJ'
      refine ⟨χ ∘ ψ, hχ.comp hψ, fun i' hi' => ?_⟩
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact ⟨r, m, c, q, hr, hrR, hq, hl, hiff, hch, hsrc⟩
      · obtain ⟨r', m', c', q', h1, h2, h3, h4, h5, h6, h7⟩ := hT' i' hi'
        exact ⟨r', m', c', fun n => q' (ψ n), h1, h2, fun n => h3 (ψ n), h4, h5, h6,
          fun hm n => h7 hm (ψ n)⟩
  obtain ⟨χ, hχ, hdata⟩ := hsheets Finset.univ
  choose r m c q hr hrR hq hlink hiff hch hsrc using fun i => hdata i (Finset.mem_univ i)
  -- one radius, and the heights inside it
  obtain ⟨r₀, hr₀, hr₀le, hr₀R⟩ : ∃ r₀ > 0, (∀ i, r₀ ≤ r i) ∧ r₀ ≤ R' := by
    obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ a ∈ insert R' (Finset.univ.image r), ε ≤ a :=
      ⟨(insert R' (Finset.univ.image r)).min' (Finset.insert_nonempty _ _),
        (Finset.lt_min'_iff _ _).2 fun a ha => by
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact hR'0
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
            exact hr i,
        fun a ha => Finset.min'_le _ a ha⟩
    exact ⟨ε, hε, fun i => hεle _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨i, Finset.mem_univ i, rfl⟩)), hεle _ (Finset.mem_insert_self _ _)⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hχ.tendsto_atTop.eventually (hclose r₀ hr₀))
  have hlev : ∀ n i j, ∃ l, s (φ (χ (n₀ + n))) l = t + q i (n₀ + n) j := fun n i j =>
    hEh _ i _ (((hq i _).2.1 j).1.trans_le (hrR i))
      (((hq i _).2.2 _ ((hq i _).2.1 j).1).2 ⟨j, rfl⟩)
  choose lv hlv using hlev
  obtain ⟨lev, hinf⟩ := Finite.exists_infinite_fiber lv
  rw [Set.infinite_coe_iff] at hinf
  obtain ⟨θ, hθ, hθl⟩ := extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => lv n = lev)).2 hinf)
  set N : ℕ → ℕ := fun n => n₀ + θ n
  have hN : StrictMono N := fun a b hab => Nat.add_lt_add_left (hθ hab) n₀
  have hlevs : ∀ n i j, s (φ (χ (N n))) (lev i j) = t + q i (N n) j := fun n i j => by
    rw [← hθl n]; exact hlv (θ n) i j
  have hin : ∀ n l, |s (φ (χ (N n))) l - t| < r₀ := fun n l =>
    hn₀ _ (Nat.le_add_right _ _) l
  have hmem : ∀ n i l, S (χ (N n)) i ((s (φ (χ (N n))) l - t : ℝ)) ∈ E (φ (χ (N n))) ↔
      ∃ j, lev i j = l := fun n i l => by
    rw [(hq i _).2.2 _ ((hin n l).trans_le (hr₀le i))]
    refine exists_congr fun j => ?_
    rw [← (hs (φ (χ (N n)))).injective.eq_iff, hlevs]
    exact ⟨fun e => by linarith, fun e => by linarith⟩
  have hpoint : ∀ n l, ((s (φ (χ (N n))) l - t : ℝ) : ℂ) ∈ D ∧
      eastPoint t ((s (φ (χ (N n))) l - t : ℝ) : ℂ) = 1 + s (φ (χ (N n))) l * Complex.I :=
    fun n l => ⟨hreal _ ((hin n l).trans_le hr₀R), by rw [hval]; congr; ring⟩
  have hchord : ∀ n i j, H.HasChord (u (φ (χ (N n))))
      (S (χ (N n)) i ((s (φ (χ (N n))) (lev i j) - t : ℝ))) (c i j) := fun n i j => by
    rw [hlevs, add_sub_cancel_left]
    exact ((hq i (N n)).2.1 j).2
  have hpts₀ : ∀ i, S₀ i 0 ∉ Pm₀ ∪ Pp₀ ∧ v₀ (S₀ i 0) = 1 + t * Complex.I := fun i => by
    obtain ⟨h1, h2⟩ := (hS₀ i).lifts 0 ⟨mem_ball_self hR'0, le_refl (0 : ℝ)⟩
    exact ⟨h1, h2.trans (by simp [eastPoint])⟩
  refine ⟨fun n => φ (χ (N n)), m, c, lev, hφ.comp (hχ.comp hN), fun i j j' hjj => ?_,
    fun n l d => ⟨?_, ?_⟩, fun i i' j j' hl he => ?_, hlink, fun i i' j j' hl hcomp => ?_,
    fun d => ⟨?_, ?_⟩, fun i i' hm hm' h1 h2 => hinj₀ ?_⟩
  · rw [← (hs (φ (χ (N 0)))).lt_iff_lt, hlevs, hlevs]
    linarith [(hq i (N 0)).1 hjj]
  · rintro ⟨a, ha, hav, had⟩
    obtain ⟨hζ, hv⟩ := hpoint n l
    obtain ⟨i, hi⟩ := hall _ _ hζ a (fun hh => disjoint_left.1 (hc _).punctures.2.2.2 hh ha)
      (hav.trans hv.symm)
    obtain ⟨j, rfl⟩ := (hmem n i l).1 (hi ▸ ha)
    exact ⟨i, j, rfl, (hc _).eq_of_hasChord (hchord n i j) (hi ▸ had)⟩
  · rintro ⟨i, j, rfl, rfl⟩
    exact ⟨_, (hmem n i _).2 ⟨j, rfl⟩, (((hS _ i).lifts _ (hpoint n _).1).2).trans (hpoint n _).2,
      hchord n i j⟩
  · obtain ⟨-, -, -, -, huniq⟩ := (hc (φ (χ (N 0)))).exists_chords_iff
    refine hinj _ _ (hpoint 0 (lev i j)).1 (huniq _ ((hmem 0 i _).2 ⟨j, rfl⟩) _
      ((hmem 0 i' _).2 ⟨j', hl.symm⟩) ?_ _ (hchord 0 i j) ?_)
    · rw [((hS _ i).lifts _ (hpoint 0 _).1).2, ((hS _ i').lifts _ (hpoint 0 _).1).2]
    · rw [hl, he]
      exact hchord 0 i' j'
  · -- composable chords of neighbouring levels
    have hm : ∀ {i}, Fin (m i) → 0 < m i := fun {i} j => (Nat.zero_le _).trans_lt j.2
    set n' := χ (N 0) with hn'
    obtain ⟨t', lab, -, -, hlab⟩ := (hc (φ n')).chords
    have hne : Nonempty (Fin (4 * k) × Fin (4 * k)) := ⟨c i j⟩
    have key : ∀ i, 0 < m i → ∃ (Q : Finset ℝ) (θ : ℝ) (g : ℂ → ℂ)
        (cn : ℝ → Fin (4 * k) × Fin (4 * k)),
        (∀ a : ℝ, a ∈ Q ↔ |a| < r₀ ∧ S n' i a ∈ E (φ n')) ∧
          IsSheetLog H.1 (u (φ n')) (S n' i) r₀ θ Q cn g ∧
          ∀ j, cn (s (φ n') (lev i j) - t) = c i j := fun i hi => by
      let cn : ℝ → Fin (4 * k) × Fin (4 * k) := fun a =>
        if ha : S n' i a ∈ E (φ n') then (lab ⟨_, ha⟩).2 else Classical.arbitrary _
      have hcn : ∀ a : ℝ, S n' i a ∈ E (φ n') → H.HasChord (u (φ n')) (S n' i a) (cn a) :=
        fun a ha => by simp only [cn, dif_pos ha]; exact (hlab ⟨_, ha⟩).2
      obtain ⟨Q, θ, g, hQ, hlog⟩ := IsSheet.exists_log ((hS n' i).mono hr₀R)
        (hc (φ n')).toIsCurveData (hr₀R.trans (hR'R.trans hR)) (V := V) hJ'
        (fun ζ hζ => hsrc i hi (N 0) ζ ⟨ball_subset_ball (hr₀le i) hζ.1, hζ.2⟩)
        fun a _ ha => hcn a ha
      exact ⟨Q, θ, g, cn, hQ, hlog, fun j => (hc (φ n')).eq_of_hasChord
        (hcn _ ((hmem 0 i _).2 ⟨j, rfl⟩)) (hchord 0 i j)⟩
    obtain ⟨Q, θ, g, cn, hQ, hlog, hcn⟩ := key i (hm j)
    obtain ⟨Q', θ', g', cn', hQ', hlog', hcn'⟩ := key i' (hm j')
    have hQmem : ∀ (i : Fin H.genus) (a : ℝ), |a| < r₀ → S n' i a ∈ E (φ n') →
        ∃ l, s (φ n') l = t + a := fun i a ha he => hEh n' i a (ha.trans_le hr₀R) he
    have hlt : s (φ n') (lev i j) < s (φ n') (lev i' j') :=
      hs _ (show lev i j < lev i' j' by rw [Fin.lt_def]; omega)
    obtain ⟨a, ha, hab⟩ := IsSheetLog.eq_of_composable (hc (φ n')) ((hS n' i).mono hr₀R)
      ((hS n' i').mono hr₀R) hlog hlog'
      ((hQ _).2 ⟨hin 0 (lev i j), (hmem 0 i _).2 ⟨j, rfl⟩⟩)
      ((hQ' _).2 ⟨hin 0 (lev i' j'), (hmem 0 i' _).2 ⟨j', rfl⟩⟩) (by linarith)
      (fun a ha hlt' => by
        obtain ⟨ha₁, ha₂⟩ := (hQ a).1 ha
        obtain ⟨l, hla⟩ := hQmem i a ha₁ ha₂
        have h1 : lev i j < l := (hs (φ n')).lt_iff_lt.1 (by linarith)
        have h2 := (hs (φ n')).monotone (show lev i' j' ≤ l by
          rw [Fin.le_def]; rw [Fin.lt_def] at h1; omega)
        linarith)
      (fun a ha hlt' => by
        obtain ⟨ha₁, ha₂⟩ := (hQ' a).1 ha
        obtain ⟨l, hla⟩ := hQmem i' a ha₁ ha₂
        have h1 : l < lev i' j' := (hs (φ n')).lt_iff_lt.1 (by linarith)
        have h2 := (hs (φ n')).monotone (show l ≤ lev i j by
          rw [Fin.le_def]; rw [Fin.lt_def] at h1; omega)
        linarith)
      (by rw [hcn j, hcn' j']; exact hcomp)
      (fun a ha => ⟨(hsrc i (hm j) (N 0) a ⟨by simpa using ha.trans_le (hr₀le i),
          show (0 : ℝ) ≤ (a : ℂ).im by simp⟩).2,
        (hsrc i' (hm j') (N 0) a ⟨by simpa using ha.trans_le (hr₀le i'),
          show (0 : ℝ) ≤ (a : ℂ).im by simp⟩).2⟩)
      fun a h1 h2 => by
        have hno : ∀ i'' : Fin H.genus, S n' i'' a ∈ E (φ n') → False := fun i'' he => by
          have hin₁ := abs_lt.1 (hin 0 (lev i j))
          have hin₂ := abs_lt.1 (hin 0 (lev i' j'))
          obtain ⟨l, hla⟩ := hQmem i'' a (abs_lt.2 ⟨by linarith, by linarith⟩) he
          have e1 : lev i j < l := (hs (φ n')).lt_iff_lt.1 (by linarith)
          have e2 : l < lev i' j' := (hs (φ n')).lt_iff_lt.1 (by linarith)
          rw [Fin.lt_def] at e1 e2
          omega
        exact ⟨hno i, hno i'⟩
    exact hinj n' _ (hreal a (ha.trans_le hr₀R)) hab
  · rintro ⟨a, ha, hav, had⟩
    obtain ⟨i, rfl⟩ := hall₀ a (fun hh => disjoint_left.1 h₀.punctures.2.2.2 hh ha)
      (hav.trans (by simp [eastPoint]))
    exact ⟨i, (hiff i).1 ha, h₀.eq_of_hasChord had (hch i _)⟩
  · rintro ⟨i, hm, rfl⟩
    exact ⟨_, (hiff i).2 hm, (hpts₀ i).2, hch i hm⟩
  · obtain ⟨-, -, -, -, huniq⟩ := h₀.exists_chords_iff
    exact huniq _ ((hiff i).2 hm) _ ((hiff i').2 hm') ((hpts₀ i).2.trans (hpts₀ i').2.symm) _
      (hch i hm) (by rw [h1, h2]; exact hch i' hm')

end BorderedFloer.Isotopy.East

end
