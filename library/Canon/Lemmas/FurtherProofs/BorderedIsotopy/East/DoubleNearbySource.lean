/-
The sources of late twisted curves near two merging sheets are glued surfaces.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbySource
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearbyCover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearbyForm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearbyFull
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearbyPieces
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearbyValues
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Universality

/-!
# The sources of late twisted curves near two merging sheets

Let embedded twisted curves converge to one with the pair of punctures of a join or an odd shuffle
at one height, so that one branch value of theirs runs into that height.  For a small pair of discs
their sources are, late, the surfaces glued at small numbers tending to zero, and near the seam the
value is the exponential of the logarithm of the double cover and of the function of a pair.

## Main results

* `BorderedFloer.Isotopy.East.exists_nearby_transfer`: the transfer.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

/-- What holds near each point of a compact set for late indices holds late on all of it. -/
private theorem eventually_forall_of_compact {Y : Type*} [TopologicalSpace Y] {L : Set Y}
    (hL : IsCompact L) {F : ℕ → Y → Prop}
    (h : ∀ r ∈ L, ∀ᶠ a : ℕ × Y in atTop ×ˢ 𝓝[L] r, F a.1 a.2) :
    ∀ᶠ n in atTop, ∀ r ∈ L, F n r := by
  refine hL.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ r ∈ s, F n r)
    (.of_forall fun n r hr => hr.elim) (fun s t hst h' => h'.mono fun n hn r hr => hn r (hst hr))
    (fun s t hs ht => (hs.and ht).mono fun n hn r hr => hr.elim (hn.1 r) (hn.2 r)) fun r hr => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (h r hr)
  exact ⟨{a | pb a}, hpb, hpa.mono fun n hn a ha => hab hn ha⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}
  {ι : Type} [Fintype ι] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The transfer.**  Late embedded curves near the curve of the model, with one branch value
running into the height of a small pair, are glued surfaces of the pair. -/
theorem exists_nearby_transfer (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin ρs.length))
    (hc : H.IsCurve Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hord : ∀ i, 2 ≤ M.data.order i) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, M.data.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = M.data.centre l) (i₀ : Fin ρs.length) :
    ∃ R₀ > 0, ∀ (D : DoublePair M (t i₀)) {σ' τ' : Finset (Fin (4 * k) × Fin (4 * k))}
      {cs : Bool → Fin (4 * k) × Fin (4 * k)}, D.radius ≤ R₀ → D.HasChords σ' τ' cs →
      (∀ l, H.HasChord u (D.puncture l) (cs l)) →
      ∀ {x' y' : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
        {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {Xn : ℕ → Type}
        [∀ n, TopologicalSpace (Xn n)] [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
        {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ},
      IsEmbeddedApproximationOn H.const (closedBall 0 1) Js (fun _ => Js) x y ρs x' y' ρs' Pm Pp E
        u v w Pmn Ppn En un vn →
      ∀ {tn : ℕ → Fin ρs.length → ℝ} {b : ℕ → ℂ} {Rb : ℝ},
      (∀ l, Tendsto (fun n => tn n l) atTop (𝓝 (t l))) → Tendsto b atTop (𝓝 0) → 0 < Rb →
      (∀ᶠ n in atTop, (∀ q ∈ En n, ∃ l, vn n q = 1 + tn n l * Complex.I) ∧
        (∀ q ∈ En n, vn n q = 1 + tn n i₀ * Complex.I → ∀ c, H.HasChord (un n) q c → c ∈ σ') ∧
        0 < (b n).im ∧
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (tn n i₀) (b n)}.ncard + 1 = H.genus ∧
        ∀ (l : Fin ρs.length) (ζ : ℂ), ‖ζ‖ < Rb → 0 ≤ ζ.im → (l = i₀ → ζ ≠ b n) →
          {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (tn n l) ζ}.ncard = H.genus) →
      ∃ (bb : ℕ → M.data.Parameter) (β : ℕ → ℝ) (s : ℕ → ℝ × ℝ) (Φ : ∀ n, X → Xn n)
        (τ : ∀ n, ℂ → Xn n),
        Tendsto bb atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,
          D.IsGlued (bb n) (β n) (s n) (completion (vn n) (Pmn n) (Ppn n)) (Φ n) (τ n) ∧
          D.gluedEast (s n) (Φ n) (τ n) = En n ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
          ∃ η : Bool → ℂ → ℂ, D.IsTransfer (bb n) (β n) (s n) η (un n) (vn n) (Pmn n) (Ppn n)
              (En n) (Φ n) ∧
            ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖doubleCover (s n).1 (s n).2 z‖ < D.radius →
              un n (τ n z) ∈ H.endChart.source ∧
              (z ≠ (s n).1 → z ≠ -((s n).2 : ℂ) →
                H.endChart (un n (τ n z)) = Complex.exp ((D.angle : ℂ) * Complex.I +
                  doubleLog (s n).1 (s n).2 D.left D.right D.lower z +
                  pairFunction (η true) (η false) (s n).1 (s n).2 z))) ∧
        ∀ r ∈ D.outer, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2))
          (atTop ×ˢ 𝓝[D.outer] r) (𝓝 (u r)) := by
  classical
  set Q := M.data with hQ
  have hsc : IsSimpleCurve H Js x y ρs Pm Pp E u v := isSimpleCurve_of_isCurve hc
  have := hsc.source.1
  have := hsc.source.2
  -- the radii
  obtain ⟨R₁, hR₁, hR₁1, hR₁b, -, hgap, hfull₁⟩ :=
    DeformationData.exists_levelRadius (H := H.const) Q hsc ht.injective
  choose S hS hSi hSall using fun l => exists_sheets hsc.toIsCurveData hR₁ hR₁1 (hfull₁ l)
  have hmem : ∀ {R : ℝ}, R ≤ R₁ → ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} ⊆
      ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun hR =>
    inter_subset_inter_left _ (ball_subset_ball hR)
  have h0 : ∀ {R : ℝ}, 0 < R → (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun hR =>
    ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have hlevel : ∀ {l l' : Fin ρs.length} {ζ : ℂ}, ‖ζ‖ < R₁ →
      eastPoint (t l) ζ = 1 + t l' * Complex.I → l = l' ∧ ζ = 0 := fun {l l' ζ} hζ he => by
    have h1 := congrArg Complex.im he
    have h2 := congrArg Complex.re he
    simp only [eastPoint_im, eastPoint_re] at h1 h2
    simp at h1 h2
    have hll : l = l' := by
      by_contra hne
      have h3 := hgap l l' hne
      rw [show t l - t l' = -ζ.re by linarith, abs_neg] at h3
      linarith [(Complex.abs_re_le_norm ζ).trans_lt hζ]
    subst hll
    exact ⟨rfl, Complex.ext (by simp; linarith) (by simp; linarith)⟩
  have hSE : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}, S l i ζ ∈ E → ζ = 0 := by
    intro l i ζ hζ hE
    obtain ⟨l', hl'⟩ := hEt _ hE
    rw [hcentre, ((hS l i).lifts ζ hζ).2] at hl'
    exact (hlevel (mem_ball_zero_iff.1 hζ.1) hl').2
  have hEsheet : ∀ q ∈ E, ∃ l i, S l i 0 = q := fun q hq => by
    obtain ⟨l, hl⟩ := hEt q hq
    obtain ⟨i, hi⟩ := hSall l 0 (h0 hR₁) q (fun h => disjoint_left.1 hsc.punctures.2.2.2 h hq)
      (by rw [hl, hcentre, eastPoint, mul_zero, add_zero])
    exact ⟨l, i, hi⟩
  obtain ⟨R₂, ⟨hR₂, hR₂le⟩, N₀, N₁, hN₀o, hN₁o, hN01, hN₀V, hNval, hlog⟩ :=
    exists_valueRadius hsc hV hJ (half_pos hR₁) (by linarith)
      fun i => (hS i₀ i).mono (half_le_self hR₁.le)
  have hR₂1 : R₂ ≤ 1 := by linarith
  have hR₂₁ : R₂ < R₁ := by linarith
  refine ⟨R₂ / 8, by linarith, fun D σ' τ' cs hDR hD hch => ?_⟩
  intro x' y' ρs' w Xn _ _ Pmn Ppn En un vn hA tn b Rb htn hb hRb hlate
  have hsn := hA.curves
  have := fun n => (hsn n).source.1
  have := fun n => (hsn n).source.2
  obtain ⟨hr, hr3, hrD⟩ := D.gluingRadius_spec
  set r := D.gluingRadius
  have hDR₁ : D.radius ≤ R₁ := by linarith
  -- the pair among the sheets
  have hvp : ∀ l, v (D.puncture l) = eastPoint (t i₀) 0 := fun l => by
    rw [(D.spec l).puncture.2.2, eastPoint, mul_zero, add_zero]
  choose ix hix using fun l => hSall i₀ 0 (h0 hR₁) (D.puncture l)
    (fun h => disjoint_left.1 hsc.punctures.2.2.2 h (D.spec l).puncture.1) (hvp l)
  have hix_ne : ix true ≠ ix false := fun e => D.puncture_ne (by rw [← hix, ← hix, e])
  have hpair : ∀ l, EqOn (D.sheet l) (S i₀ (ix l)) (ball (0 : ℂ) D.radius ∩ {ζ | 0 ≤ ζ.im}) :=
    fun l => (D.isSheet l).eqOn ((hS i₀ (ix l)).mono hDR₁) (h0 (D.spec l).radius.1)
      (by rw [D.sheet_zero, hix])
  have hixE : ∀ l, S i₀ (ix l) 0 ∈ E := fun l => by rw [hix]; exact (D.spec l).puncture.1
  -- which points of the sheets are outer
  have houter : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      (l = i₀ → i ∈ range ix → r ≤ ‖ζ‖) → S l i ζ ∈ D.outer := by
    rintro l i ζ hζ hcond m ⟨w', hw', he⟩
    have hw'D : w' ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨ball_subset_ball (by linarith) hw'.1, hw'.2⟩
    have hv' := congrArg v he
    rw [(D.sheet_spec m hw'D).2.2, ((hS l i).lifts ζ hζ).2] at hv'
    have hll : l = i₀ := by
      by_contra hne
      have h3 := hgap l i₀ hne
      have h1 := congrArg Complex.im hv'
      simp only [eastPoint_im] at h1
      rw [show t l - t i₀ = w'.re - ζ.re by linarith] at h3
      linarith [abs_sub w'.re ζ.re, (Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.1),
        (Complex.abs_re_le_norm w').trans_lt (mem_ball_zero_iff.1 hw'.1)]
    subst hll
    obtain rfl := eastPoint_injective _ hv'
    rw [hpair m hw'D] at he
    exact ((mem_ball_zero_iff.1 hw'.1).trans_le
      (hcond rfl ⟨m, hSi l w' hζ he⟩)).false
  -- the sheets are told apart by their values
  have hsep' : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}, S l i ζ ∉ E → ∀ q,
      completion v Pm Pp q = completion v Pm Pp (S l i ζ) → u q = u (S l i ζ) → q = S l i ζ :=
    fun l i ζ _ hE q hf hu => (eq_of_completion_eq hc hu.symm hf.symm hE).symm
  have hdist : ∀ l, ∀ ζ ∈ (ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
      Function.Injective fun i => u (S l i ζ) := fun l ζ hζ i j hu =>
    hSi l ζ hζ.1 (hsep' l j ζ hζ.1 (fun hE => hζ.2 (hSE l j ζ hζ.1 hE)) _ (by
      rw [IsStripMap.completion_of_notMem ((hS l i).lifts ζ hζ.1).1,
        IsStripMap.completion_of_notMem ((hS l j).lifts ζ hζ.1).1, ((hS l i).lifts ζ hζ.1).2,
        ((hS l j).lifts ζ hζ.1).2]) hu)
  -- the late heights
  set δ : ℕ → Fin ρs.length → ℝ := fun n l => tn n l - t l with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun l => by simpa [δ] using (htn l).sub_const (t l)
  have hδl : ∀ l, Tendsto (fun n => δ n l) atTop (𝓝 0) := fun l => tendsto_pi_nhds.1 hδ l
  have htδ : ∀ n l, t l + δ n l = tn n l := fun n l => by simp [δ]
  have hδsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ l, |δ n l| < ε := fun ε hε => eventually_all.2 fun l =>
    by simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (hδl l) ε hε
  have hheights : ∀ᶠ n in atTop, ∀ l, ∀ q ∈ En n, |(vn n q).im - t l| < R₁ →
      vn n q = 1 + (t l + δ n l : ℝ) * Complex.I := by
    filter_upwards [hlate, hδsmall R₁ hR₁] with n hn hsm l q hq hlt
    obtain ⟨l', hl'⟩ := hn.1 q hq
    have hll : l' = l := by
      by_contra hne
      have h1 := hgap l' l hne
      rw [hl'] at hlt
      simp at hlt
      linarith [abs_sub_le (t l') (tn n l') (t l), hsm l',
        show |t l' - tn n l'| = |δ n l'| from abs_sub_comm _ _]
    rw [hl', hll, htδ]
  have hfulln : ∀ l, ∀ ρ < R₁, ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → 0 ≤ ζ.im →
      (l = i₀ → ζ ≠ b n) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t l + δ n l) ζ}.ncard = H.genus := by
    intro l ρ hρ
    have h1 := hA.eventually_full_halfDisc Q hR₁1
      (fun ζ hζ => mem_closedBall_zero_iff.2 (norm_toDisc_le (eastPoint_mem_strip (t l)
        ((mem_ball_zero_iff.1 hζ.1).le.trans hR₁1) hζ.2)))
      (hS l) (hSi l) (hSE l) (hδl l) (b := b) hRb (hlate.mono fun n hn ζ hζ hi hne => by
        rw [htδ]; exact hn.2.2.2.2 l ζ hζ hi fun _ => hne) hρ
    filter_upwards [h1, hlate, Metric.tendsto_nhds.1 hb Rb hRb] with n hn hn' hbn ζ hζ hi hne
    by_cases hζb : ζ = b n
    · rw [htδ]
      exact hn'.2.2.2.2 l ζ (by rwa [hζb, ← dist_zero_right]) hi hne
    · exact hn ζ hζ hi hζb
  -- the parameters
  obtain ⟨rb, bb₀, Ψb, hrb, hbb₀, hΨb, hlimb⟩ := hA.exists_branchLifts (D := Q)
    (fun c hc => mem_closedBall_zero_iff.2 (norm_toDisc_le (Ioo_subset_Icc_self hc))) hJ
    (fun _ => hJ) hord
  set bb : ℕ → Q.Parameter := fun n => (bb₀ n, δ n)
  have hbb : Tendsto bb atTop (𝓝 0) := hbb₀.prodMk_nhds hδ
  have hdef : ∀ n l i, ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Q.deform (bb n) (S l i ζ) = eastPoint (t l + δ n l) ζ := fun n l i ζ hζ => by
    rw [(Q.deform_sheet hsep hcentre (bb n) ((hS l i).lifts ζ hζ).2
      ((mem_ball_zero_iff.1 hζ.1).le.trans (hR₁b l))).2, eastPoint, eastPoint]
    push_cast
    ring
  have hshift : ∀ n l, ∀ z ∈ ball (0 : ℂ) D.radius ∩ {z : ℂ | 0 ≤ z.im},
      Q.deform (bb n) (D.sheet l z) = eastPoint (t i₀ + δ n i₀) z := fun n l z hz => by
    rw [hpair l hz, hdef n i₀ _ z (hmem hDR₁ hz)]
  -- the sheets at the level of the pair
  have hO : ∀ {R : ℝ}, R ≤ 1 → ∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      toDisc (eastPoint (t l) ζ) ∈ closedBall (0 : ℂ) 1 := fun hR l ζ hζ =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le
      (eastPoint_mem_strip (t l) ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2))
  obtain ⟨p, q, τ, σ, hp, hq, hmerged, hσlim, hτlim⟩ := hA.exists_merged_sheets hV hJ Q hbb hR₂
    hR₂1 (hO hR₂1 i₀) (fun i => (hS i₀ i).mono hR₂₁.le) (fun ζ hζ => hSi i₀ ζ (hmem hR₂₁.le hζ))
    (fun ζ hζ => hSall i₀ ζ (hmem hR₂₁.le hζ))
    (fun i ζ hζ => hSE i₀ i ζ (hmem hR₂₁.le hζ)) (hδl i₀)
    (Eventually.of_forall fun n i ζ hζ => hdef n i₀ i ζ (hmem hR₂₁.le hζ)) hb
    (by
      filter_upwards [hlate, hfulln i₀ R₂ hR₂₁] with n hn hfn
      exact ⟨hn.2.2.1, by rw [htδ]; exact hn.2.2.2.1,
        fun ζ hζ hi hne => hfn ζ hζ.le hi fun _ => hne⟩)
    (hheights.mono fun n hn a ha hlt => hn i₀ a ha (hlt.trans hR₂₁))
    hix_ne
    (fun l => ⟨cs l, hixE l, by rw [hix]; exact hch l, hlate.mono fun n hn a ha hv hc' =>
      hD.notMem l (hn.2.1 a ha (by rwa [← htδ]) _ hc')⟩)
  -- the sheets at the levels
  set sel : Set (Fin ρs.length × Fin H.genus) := {a | a.1 = i₀ → a.2 ∉ range ix}
  have hR' : (0 : ℝ) < R₂ / 2 := half_pos hR₂
  have hR'₁ : R₂ / 2 ≤ R₁ := by linarith
  have hpiece : ∀ l, ∃ T : ∀ n, Fin H.genus → ℂ → Xn n,
      (∀ᶠ n in atTop,
        (∀ i, (l, i) ∈ sel → IsSheet (Pmn n) (Ppn n) (vn n) (t l) (R₂ / 2) (T n i)) ∧
        (∀ ζ ∈ ball (0 : ℂ) (R₂ / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im},
          InjOn (fun i => T n i ζ) {i | (l, i) ∈ sel}) ∧
        (l ≠ i₀ → ∀ ζ ∈ ball (0 : ℂ) (R₂ / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pmn n ∪ Ppn n →
          vn n a = eastPoint (t l) ζ → ∃ i, T n i ζ = a)) ∧
      (∀ i, (l, i) ∈ sel → ∀ ζ ∈ ball (0 : ℂ) (R₂ / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (T a.1 i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) (R₂ / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ)))) ∧
      (l = i₀ → T = fun n i ζ => σ n i (ζ - δ n i₀)) := by
    intro l
    rcases eq_or_ne l i₀ with rfl | hne
    · refine ⟨fun n i ζ => σ n i (ζ - δ n l), ?_, fun i hi ζ hζ => ?_, fun _ => rfl⟩
      · filter_upwards [hmerged, hδsmall (R₂ / 4) (by linarith)] with n hn hsm
        refine ⟨fun i hi => (hn.2.1 i (hi rfl)).translate (by linarith [hsm l]),
          fun ζ hζ i hi j hj he => hn.2.2.1 (ζ - δ n l) ⟨?_, ?_⟩ (hi rfl) (hj rfl) he,
          fun h => absurd rfl h⟩
        · refine mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt ?_)
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [mem_ball_zero_iff.1 hζ.1, hsm l]
        · show (0 : ℝ) ≤ (ζ - (δ n l : ℂ)).im
          simpa using hζ.2
      · exact tendsto_translate (f := fun n z => un n (σ n i z)) (half_lt_self hR₂) (hδl l)
          (hσlim i (hi rfl) ζ ⟨ball_subset_ball (by linarith) hζ.1, hζ.2⟩)
    · obtain ⟨T, hT, hTlim⟩ := hA.exists_matched_sheets_shift Q hR' (by linarith)
        (half_lt_self hR₂) (hO (by linarith) l) (fun i => (hS l i).mono hR'₁)
        (fun ζ hζ => hSi l ζ (hmem hR'₁ hζ))
        (fun ζ hζ => hSall l ζ (hmem hR'₁ hζ)) (fun ζ hζ i => hSE l i ζ (hmem hR'₁ hζ)) (hδl l)
        ((hfulln l R₂ hR₂₁).mono fun n hn ζ hζ hi => hn ζ hζ hi fun h => absurd h hne)
      exact ⟨T, hT.mono fun n hn => ⟨fun i _ => hn.1 i, fun ζ hζ => (hn.2.1 ζ hζ).injOn,
        fun _ => hn.2.2⟩, fun i _ => hTlim i, fun h => absurd h hne⟩
  choose T hT hTlim hTi₀ using hpiece
  obtain ⟨K', Ψ', hK'c, hK'S, hK', hΨ', hval⟩ := hA.toIsApproximationOn.exists_pieces_of_selected
    hcentre hsep hR' (half_lt_self hR₂) (fun l => hR'₁.trans (hR₁b l))
    (fun l i => (hS l i).mono hR'₁) (fun l ζ hζ => hSi l ζ (hmem hR'₁ hζ)) (sel := sel)
    (Sn := fun n l => T l n)
    ((eventually_all.2 hT).mono fun n hn l => ⟨(hn l).1, (hn l).2.1⟩) hTlim hδ hbb₀
  obtain ⟨K, Ψ, hK, hK'K, hKc, hΨ, heq⟩ :=
    hA.exists_lifts_of_pieces hrb hbb₀ hδ hΨb hlimb hK'c (fun a ha => (hK' a ha).2.1) hΨ'
  -- the transfer
  set Sexc : Set X := E ∪ range fun i => (Q.disc i).symm 0
  obtain ⟨Φ, hΦ, hΦlim⟩ := hA.toIsApproximationOn.exists_transfer_on hbb hK (S := Sexc)
    (A := fun _ => D.outer) (by
      rintro a (ha | ⟨i, rfl⟩)
      · obtain ⟨l, i, rfl⟩ := hEsheet a ha
        by_cases hli : (l, i) ∈ sel
        · exact .inl (mem_of_superset (hK'S l i hli).1 hK'K)
        · simp only [sel, mem_ofPred_eq, Classical.not_imp, not_not] at hli
          obtain ⟨rfl, m, rfl⟩ := hli
          refine .inr ((tendsto_snd (f := (atTop : Filter ℕ))).eventually
            (p := fun a' => a' ∉ D.outer) ?_)
          have hopen := D.isOpen_sheet_image m (R := r) (by linarith) isOpen_univ
          have hin : S l (ix m) 0 ∈ D.sheet m '' (ball 0 r ∩ {w | 0 ≤ w.im} ∩ univ) :=
            ⟨0, ⟨h0 hr, trivial⟩, by rw [D.sheet_zero, hix]⟩
          filter_upwards [hopen.mem_nhds hin] with a ha hout
          obtain ⟨w', ⟨hw', -⟩, rfl⟩ := ha
          exact hout m ⟨w', hw', rfl⟩
      · exact .inl (hKc i))
    (fun a ha => hsc.isSimplePoint_of_ne_centres (H := H.const) Q
      fun i h => ha (.inr ⟨i, h.symm⟩))
    (fun a ha p' hf hu => (eq_of_completion_eq hc hu.symm hf.symm fun h => ha (.inl h)).symm)
    (fun i a ha h0' => .inr ⟨i, by
      show (Q.disc i).symm 0 = a
      rw [← h0', (Q.disc i).left_inv ha]⟩)
    hΨ.lifts hΨ.tendsto (Eventually.of_forall fun _ => D.isClosed_outer)
    fun r₀ h => absurd (mem_closedBall_zero_iff.2 (hsc.isStripMap.isDiscMap.norm_le r₀)) h
  -- the transfer on the chosen sheets
  have hΦsheet : ∀ᶠ n in atTop, ∀ l i, (l, i) ∈ sel →
      ∀ ζ ∈ closedBall (0 : ℂ) (R₂ / 4) ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Φ n (S l i ζ) = T l n i (ζ + δ n l) := by
    filter_upwards [hΦ] with n hn l i hli ζ hζ
    have hζ' : ζ ∈ closedBall (0 : ℂ) (R₂ / 2 / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} := by
      rwa [show R₂ / 2 / 2 = R₂ / 4 by ring]
    have hmemK : S l i ζ ∈ K' := (hK'S l i hli).2 (mem_image_of_mem _ hζ')
    rw [hn.2.2.1 (hK'K hmemK), heq n hmemK, hval n l i hli ζ hζ']
  -- the punctures on the chosen sheets
  have hiff : ∀ᶠ n in atTop, ∀ l i, (l, i) ∈ sel → (T l n i (δ n l) ∈ En n ↔ S l i 0 ∈ E) := by
    refine eventually_all.2 fun l => eventually_all.2 fun i => ?_
    by_cases hli : (l, i) ∈ sel
    · exact (hA.toIsApproximationOn.eventually_puncture_iff hV hJ hR' (by linarith)
        ((hS l i).mono hR'₁)
        ((hT l).mono fun n hn => hn.1 i hli) (hTlim l i hli) (hδl l)
        (hheights.mono fun n hn a ha hlt => hn l a ha (by linarith))).mono fun n hn _ => hn
    · exact .of_forall fun n h => absurd h hli
  -- the values at the pair
  have hnear : ∀ᶠ n in atTop, ∀ z ∈ annulus (p n * q n / (R₂ / 4)) (R₂ / 4) ∩ {z : ℂ | 0 ≤ z.im},
      un n (τ n z) ∈ N₀ := by
    refine hA.toIsApproximationOn.eventually_doubleSheet_values hR₂1 (hδl i₀) (hO hR₂1 i₀)
      (fun ζ hζ => hSall i₀ ζ (hmem hR₂₁.le hζ)) le_rfl
      hN₀o hN₁o hN01 hNval hp hq (hmerged.mono fun n hn => hn.1) (hixE true) (hτlim true)
      (by linarith) (by linarith)
  choose g hgd hgr hgform using fun l => hlog (ix l) (hixE l) (cs l) (by rw [hix]; exact hch l)
  set ρ₀ : ℝ := R₂ / 7 with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  choose W hW hW₁ hW₂ hWval using fun l => exists_semicircle_log hρ₀
    (show ρ₀ < R₂ by linarith) (hgd l) (hgr l) (hgform l)
  have hform := exists_pair_form hsn hV (fun s hs a ha z => (hJ.2 s hs).2 a ha z)
    (R := R₂) (r := R₂ / 4) (ρ := R₂ / 6) (ρ₀ := ρ₀)
    (tn := fun n => t i₀ + δ n i₀) (hmerged.mono fun n hn => hn.1) hp hq hρ₀
    (by linarith) (by linarith) (by linarith) hR₂1
    (hnear.mono fun n hn z hz => hN₀V (hn z hz))
    (IsDoubleSheet.eventually_eq_root_of_mem (hmerged.mono fun n hn => hn.1) hp hq (hδl i₀)
      (by linarith) (by linarith) hR₂₁.le (hheights.mono fun n hn => hn i₀))
    (A := D.angle) (L := D.left) (Rt := D.right) (Lo := D.lower)
    ⟨D.exponents.1, hD.left_lt_two⟩ hW
    (by rw [hW₁ true, hW₂ true, hD.exponent_sheet.1, ← hD.angle_eq.1]; exact ⟨rfl, rfl⟩)
    (by rw [hW₁ false, hW₂ false, hD.exponent_sheet.2, ← hD.angle_eq.2]
        exact ⟨rfl, by ring⟩)
    fun l z hz => by
      have hzR : z ∈ ball (0 : ℂ) R₂ ∩ {z : ℂ | 0 ≤ z.im} :=
        ⟨sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hz.1, hz.2⟩
      have hsrc : u (S i₀ (ix l) z) ∈ H.endChart.source :=
        (hN₀V ((hNval (ix l) z hzR).1 (hixE l))).2
      rw [← hWval l z hz]
      exact ((H.endChart.continuousAt hsrc).tendsto.comp (hτlim l z ⟨hzR,
        norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hz.1).symm ▸ hρ₀)⟩)).mono_left
        (prod_mono_right _ (nhdsWithin_mono _ fun a ha =>
          ⟨sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) ha.1, ha.2⟩))
  -- the collar
  set L : Set ℂ := closedBall (0 : ℂ) (R₂ / 8) ∩ {z | 0 ≤ z.im} ∩ {z | r ≤ ‖z‖}
  have hL : IsCompact L := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hLmem : ∀ {R : ℝ}, R₂ / 8 < R → ∀ z ∈ L, z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} :=
    fun hR z hz => ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1.1).trans_lt hR), hz.1.2⟩
  have hL0 : ∀ z ∈ L, z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans_le hz.2)
  have hLout : ∀ l, ∀ z ∈ L, S i₀ (ix l) z ∈ D.outer := fun l z hz =>
    houter _ _ z (hLmem (by linarith) z hz) fun _ _ => hz.2
  have hother : ∀ᶠ n in atTop, ∀ z ∈ L, ∀ l,
      un n (Φ n (S i₀ (ix l) z)) ≠ un n (τ n (sheetRoot (p n) (q n) (!l) z)) := by
    refine eventually_forall_of_compact hL fun z hz => eventually_all.2 fun l => ?_
    have hne : u (S i₀ (ix l) z) ≠ u (S i₀ (ix !l) z) := fun e => by
      have := hdist i₀ z ⟨hLmem (by linarith) z hz, hL0 z hz⟩ e
      cases l
      exacts [hix_ne this.symm, hix_ne this]
    have hLR₂ : L ⊆ ball (0 : ℂ) R₂ ∩ {z : ℂ | 0 ≤ z.im} := hLmem (by linarith)
    have h1 : Tendsto (fun a : ℕ × ℂ => un a.1 (Φ a.1 (S i₀ (ix l) a.2))) (atTop ×ˢ 𝓝[L] z)
        (𝓝 (u (S i₀ (ix l) z))) := by
      refine (hΦlim _).comp (tendsto_inf.2 ⟨tendsto_fst.prodMk ?_, tendsto_principal.2 ?_⟩)
      · exact ((((hS i₀ (ix l)).continuousOn.mono (hLmem (by linarith))) z hz).tendsto).comp
          tendsto_snd
      · filter_upwards [tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z))] with a ha
        exact hLout l _ ha
    have h2 := (hτlim (!l) z ⟨hLR₂ hz, hL0 z hz⟩).mono_left
      (prod_mono_right atTop (nhdsWithin_mono z hLR₂))
    exact (h1.prodMk_nhds h2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  -- all together
  have hbound' : ∀ᶠ n in atTop, 8 * p n < r ∧ 8 * q n < r :=
    (hp.eventually (gt_mem_nhds (show (0 : ℝ) < r / 8 by linarith))).and
      (hq.eventually (gt_mem_nhds (show (0 : ℝ) < r / 8 by linarith))) |>.mono fun n hn =>
        ⟨by linarith [hn.1], by linarith [hn.2]⟩
  refine ⟨bb, fun n => δ n i₀, fun n => (p n, q n), Φ, τ, hbb, hδl i₀, hp.prodMk_nhds hq, ?_,
    fun a _ => (hΦlim a).mono_left (le_inf (prod_mono_right _ nhdsWithin_le_nhds)
      (le_principal_iff.2 (tendsto_snd.eventually eventually_mem_nhdsWithin)))⟩
  filter_upwards [hmerged, eventually_all.2 hT, hΦ, hΦsheet, hiff, hnear, hform, hother, hbound',
    hheights, hlate, hδsmall (R₂ / 4) (by linarith),
      hbb.eventually (Q.eventually_over hsc.isStripMap),
    hbb.eventually (Q.eventually_re_deform_mem hsc.isStripMap),
    hbb.eventually (Q.eventually_deform_fibre hsc.isStripMap)]
    with n ⟨hτn, hσn, hσinj, hστ, hall⟩ hTn ⟨hΦc, hΦi, _, hcomm⟩ hΦS hiffn hnearn
      ⟨hpE, hqE, η₁, η₂, hη₁, hη₂, hη0, hηc, hηval⟩ hothern ⟨hpr, hqr⟩ hheightn hlaten hsm
      hover hstrip hfib
  obtain ⟨hp0, hq0⟩ := hτn.pos
  have hover' := fun a (ha : a ∈ D.outer) =>
    hover (Xn n) (vn n) (Pmn n) (Ppn n) (hsn n).isStripMap (Φ n a) a (hcomm a ha)
  have hPm : Pm.ncard = H.genus := hsc.ncard_ends.1
  obtain ⟨hle, B, hB, hdeg⟩ := hfib
  rw [hPm] at hdeg hle
  -- a point over the moved inner half disc is on a sheet
  have hon : ∀ a, a ∉ Pm ∪ Pp → ∀ ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Q.deform (bb n) a = eastPoint (t i₀ + δ n i₀) ζ → ∃ i, S i₀ i ζ = a := fun a ha ζ hζ hda => by
    obtain ⟨hfin, hcard⟩ := hle (eastPoint (t i₀ + δ n i₀) ζ)
      (eastPoint_mem_strip _ ((mem_ball_zero_iff.1 hζ.1).le.trans hR₁1) hζ.2)
    have hrange : range (fun i => S i₀ i ζ) =
        {a | a ∉ Pm ∪ Pp ∧ Q.deform (bb n) a = eastPoint (t i₀ + δ n i₀) ζ} := by
      refine eq_of_subset_of_ncard_le ?_ ?_ hfin
      · rintro _ ⟨i, rfl⟩
        exact ⟨((hS i₀ i).lifts ζ hζ).1, hdef n i₀ i ζ hζ⟩
      · rwa [← image_univ, ncard_image_of_injective _ (hSi i₀ ζ hζ), ncard_univ, Nat.card_fin]
    exact hrange.ge ⟨ha, hda⟩
  have hselσ : ∀ i, i ∉ range ix → ∀ ζ ∈ closedBall (0 : ℂ) (R₂ / 4) ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Φ n (S i₀ i ζ) = σ n i ζ := fun i hi ζ hζ => by
    rw [hΦS i₀ i (fun _ => hi) ζ hζ, hTi₀ i₀ rfl]
    simp
  have hroot : ∀ (l : Bool) (z : ℂ), r ≤ ‖z‖ → ‖z‖ < R₂ → 0 ≤ z.im →
      sheetRoot (p n) (q n) l z ∈ doubleDomain (p n) (q n) R₂ := fun l z h1 h2 h3 => by
    obtain ⟨hi, hne, he, -⟩ := sheetRoot_spec hp0 hq0 (by linarith) (by linarith) h3 l
    exact ⟨hne, hi, by rw [he]; exact mem_ball_zero_iff.2 h2⟩
  have hcollar : ∀ l, ∀ z ∈ L, Φ n (S i₀ (ix l) z) = τ n (sheetRoot (p n) (q n) l z) := by
    intro l z hz
    have hz₁ := hLmem (show R₂ / 8 < R₁ by linarith) z hz
    have hz₂ := hLmem (show R₂ / 8 < R₂ by linarith) z hz
    have hzP := ((hS i₀ (ix l)).lifts z hz₁).1
    obtain ⟨hP', hv'⟩ := (hover' _ (hLout l z hz)).2.2.1 hzP
    rw [hdef n i₀ _ z hz₁] at hv'
    rcases hall z hz₂ _ hP' hv' with ⟨y', hy', hye, hya⟩ | ⟨i, hi, hia⟩
    · have hy := eq_sheetRoot hp0 hq0 hy'.2.1 hy'.1
        (by rw [hye]; linarith [show r ≤ ‖z‖ from hz.2])
        (by rw [hye]; linarith [show r ≤ ‖z‖ from hz.2])
      rw [hye] at hy
      rcases Bool.eq_or_eq_not (sheetIndex (p n) (q n) y') l with hl | hl
      · rw [← hya, hy, hl]
      · exact absurd (by rw [← hya, hy, hl]) (hothern z hz l)
    · exfalso
      rw [← hselσ i hi z ⟨closedBall_subset_closedBall (by linarith) hz.1.1, hz.1.2⟩] at hia
      exact hi ⟨l, (hSi i₀ z hz₁ (hΦi (houter _ _ z hz₁ fun _ h => absurd h hi)
        (hLout l z hz) hia)).symm⟩
  have hcollar' : ∀ l, ∀ z ∈ ball (0 : ℂ) D.radius ∩ {z : ℂ | 0 ≤ z.im}, r ≤ ‖z‖ →
      Φ n (D.sheet l z) = τ n (sheetRoot (p n) (q n) l z) := fun l z hz hrz => by
    rw [hpair l hz]
    exact hcollar l z ⟨⟨ball_subset_closedBall (ball_subset_ball hDR hz.1), hz.2⟩, hrz⟩
  have hglue : D.IsGlued (bb n) (δ n i₀) (p n, q n) (completion (vn n) (Pmn n) (Ppn n))
      (Φ n) (τ n) := by
    refine D.isGlued_of_transfer ⟨hp0, hq0, hpr, hqr⟩ (by linarith) (hshift n) hstrip
      hsc.isStripMap.disjoint hB hdeg (hsn n) hΦc hΦi hcomm (by linarith) hτn
      (fun l z hz1 hz2 hzi => hcollar' l z
        ⟨mem_ball_zero_iff.2 (hz2.trans_lt (by linarith)), hzi⟩ hz1) fun a ha z hz hzr e => ?_
    set ζ := doubleCover (p n) (q n) z
    have hzd : z ∈ doubleDomain (p n) (q n) R₂ :=
      ⟨hz.2.1, hz.1, mem_ball_zero_iff.2 (hzr.trans (by linarith))⟩
    have hζi : 0 ≤ ζ.im := doubleCover_im_nonneg hp0.le hq0.le hz.1
    obtain ⟨hzP, hzv⟩ := hτn.lifts z hzd
    have haP : a ∉ Pm ∪ Pp := fun h' => hzP (e ▸ h'.imp (hover' a ha).1.2 (hover' a ha).2.1.2)
    have hda : Q.deform (bb n) a = eastPoint (t i₀ + δ n i₀) ζ := by
      rw [← ((hover' a ha).2.2.1 haP).2, e, hzv]
    have hζ₁ : ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨mem_ball_zero_iff.2 (hzr.trans (by linarith)), hζi⟩
    obtain ⟨i, rfl⟩ := hon a haP ζ hζ₁ hda
    by_cases hi : i ∈ range ix
    · obtain ⟨l, rfl⟩ := hi
      exact ha l ⟨ζ, ⟨mem_ball_zero_iff.2 hzr, hζi⟩,
        hpair l ⟨mem_ball_zero_iff.2 (hzr.trans (by linarith)), hζi⟩⟩
    · rw [hselσ i hi ζ ⟨mem_closedBall_zero_iff.2 (hzr.le.trans (by linarith)), hζi⟩] at e
      exact hστ ζ ⟨mem_ball_zero_iff.2 (hzr.trans (by linarith)), hζi⟩ z hzd i hi e
  have hselE : ∀ l i, S l i 0 ∈ E → S l i 0 ∈ D.outer → (l, i) ∈ sel := fun l i hE hout hl hi => by
    obtain ⟨m, rfl⟩ := hi
    obtain rfl : l = i₀ := hl
    exact hout m ⟨0, h0 hr, by rw [D.sheet_zero, hix]⟩
  have hδmem : ∀ l, (δ n l : ℂ) ∈ ball (0 : ℂ) (R₂ / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun l =>
    ⟨mem_ball_zero_iff.2 (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hsm l]),
      show (0 : ℝ) ≤ (δ n l : ℂ).im by simp⟩
  have h0c : (0 : ℂ) ∈ closedBall (0 : ℂ) (R₂ / 4) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨mem_closedBall_self (by linarith), le_refl (0 : ℝ)⟩
  have hΦ0 : ∀ l i, (l, i) ∈ sel → Φ n (S l i 0) = T l n i (δ n l) := fun l i hli => by
    rw [hΦS l i hli 0 h0c, zero_add]
  have hqE' : τ n (-(q n : ℂ)) ∈ En n ↔ D.right ≠ 0 := by
    simpa using hqE
  have heast : D.gluedEast (p n, q n) (Φ n) (τ n) = En n := by
    refine Subset.antisymm ?_ fun a ha => ?_
    · rintro _ (⟨e, ⟨heE, heo⟩, rfl⟩ | ⟨z, hz, rfl⟩)
      · obtain ⟨l, i, rfl⟩ := hEsheet e heE
        have hli := hselE l i heE heo
        rw [hΦ0 l i hli]
        exact (hiffn l i hli).2 heE
      · rcases hz with rfl | ⟨hr0, rfl⟩
        exacts [hpE, hqE'.2 hr0]
    · have haP : a ∉ Pmn n ∪ Ppn n := fun h => disjoint_left.1 (hsn n).punctures.2.2.2 h ha
      obtain ⟨l, hl⟩ := hlaten.1 a ha
      by_cases hli : l = i₀
      · subst hli
        rcases hall 0 (h0 hR₂) a haP (by rw [htδ, hl, eastPoint, mul_zero, add_zero]) with
          ⟨z, hz, hze, rfl⟩ | ⟨i, hi, rfl⟩
        · refine .inr (mem_image_of_mem _ ?_)
          rcases (doubleCover_eq_zero_iff hz.1).1 hze with hz' | hz'
          · exact .inl hz'
          · exact .inr ⟨hqE'.1 (hz' ▸ ha), hz'⟩
        · rw [← hselσ i hi 0 h0c]
          rw [← hselσ i hi 0 h0c, hΦ0 _ i fun _ => hi] at ha
          exact .inl (mem_image_of_mem _ ⟨(hiffn _ i fun _ => hi).1 ha,
            houter _ i 0 (h0 hR₁) fun _ h => absurd h hi⟩)
      · obtain ⟨i, rfl⟩ := (hTn l).2.2 hli _ (hδmem l) a haP (by
          rw [hl, ← htδ, eastPoint]; push_cast; ring)
        have hsel : (l, i) ∈ sel := fun h => absurd h hli
        rw [← hΦ0 l i hsel]
        exact .inl (mem_image_of_mem _ ⟨(hiffn l i hsel).1 ha,
          houter l i 0 (h0 hR₁) fun h => absurd h hli⟩)
  have hPsub : ∀ {A : Set X} {A' : Set (Xn n)}, A ⊆ D.outer →
      (∀ a ∈ D.outer, Φ n a ∈ A' ↔ a ∈ A) → A.ncard = A'.ncard → A'.Finite → Φ n '' A = A' :=
    fun {A A'} hsub hiffA hcard hfin => eq_of_subset_of_ncard_le
      (image_subset_iff.2 fun a ha => (hiffA a (hsub ha)).2 ha)
      (by rw [(hΦi.mono hsub).ncard_image, hcard]) hfin
  have hfinP := (hsn n).isStripMap.finite
  have hfar : D.far r ⊆ D.outer := fun a ha m hm =>
    ha m (image_mono (inter_subset_inter_left _ ball_subset_closedBall) hm)
  have hform' : ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖doubleCover (p n) (q n) z‖ < D.radius →
      un n (τ n z) ∈ H.endChart.source ∧ (z ≠ p n → z ≠ -(q n : ℂ) →
        H.endChart (un n (τ n z)) = Complex.exp ((D.angle : ℂ) * Complex.I +
          doubleLog (p n) (q n) D.left D.right D.lower z +
          pairFunction η₁ η₂ (p n) (q n) z)) := fun z hi hne hlt => by
    obtain ⟨hlo, hhi⟩ := norm_bounds_of_doubleCover hp0 hq0 (show (0 : ℝ) < R₂ / 4 by linarith)
      (ρ := D.radius) (by
        have hpq : p n * q n / (R₂ / 4) ≤ q n := (div_le_iff₀ (by linarith)).2
          (by nlinarith [mul_le_mul_of_nonneg_right (show p n ≤ R₂ / 4 by linarith) hq0.le])
        linarith) hne hlt
    exact ⟨(hN₀V (hnearn _ ⟨⟨hlo, hhi⟩, hi⟩)).2, fun hzp hzq =>
      hηval z hi hne hzp (by push_cast; exact hzq) (hlt.trans (by linarith))⟩
  refine ⟨hglue, heast,
    hPsub (fun a ha => D.mem_outer_of_puncture (.inl ha)) (fun a ha => (hover' a ha).1)
      (by rw [hPm, (hsn n).ncard_ends.1]) (hfinP.subset subset_union_left),
    hPsub (fun a ha => D.mem_outer_of_puncture (.inr ha)) (fun a ha => (hover' a ha).2.1)
      (by rw [hsc.ncard_ends.2, (hsn n).ncard_ends.2]) (hfinP.subset subset_union_right),
    fun j => bif j then η₁ else η₂,
    ⟨⟨hp0, hq0, hpr, hqr⟩, hΦc.mono hfar, hΦi.mono hfar,
      fun A hA' hAo => hglue.isOpen_left A hAo fun m => disjoint_left.2 fun a ha => hA' ha m,
      fun a ha => ⟨(hover' a (hfar ha)).1, (hover' a (hfar ha)).2.1,
        heast ▸ hglue.apply_mem_iff (hfar ha)⟩,
      fun a ha => (hover' a (hfar ha)).2.2.2,
      fun a ha h => ((hover' a (hfar ha)).2.2.1 h).2, hshift n, ⟨?_, hη0, ?_⟩,
      fun l z hz hrz => ?_⟩, hform'⟩
  · rintro (_ | _)
    exacts [hη₂.mono (ball_subset_ball (by linarith)), hη₁.mono (ball_subset_ball (by linarith))]
  · rintro (_ | _) z hz
    exacts [(hηc z (ball_subset_ball (by linarith) hz)).2,
      (hηc z (ball_subset_ball (by linarith) hz)).1]
  · obtain ⟨hi, hne, he, hidx⟩ := sheetRoot_spec hp0 hq0 (w := z) (by linarith) (by linarith) hz.2 l
    rw [hcollar' l z hz hrz.le]
    obtain ⟨h1, h2⟩ := hform' _ hi hne (by rw [he]; exact mem_ball_zero_iff.1 hz.1)
    refine ⟨h1, h2 (fun e => ?_) (fun e => ?_)⟩
    all_goals rw [e] at he
    · rw [(doubleCover_eq_zero_iff (Complex.ofReal_ne_zero.2 hp0.ne')).2 (.inl rfl)] at he
      rw [← he, norm_zero] at hrz
      linarith
    · rw [(doubleCover_eq_zero_iff (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq0.ne'))).2
        (.inr rfl)] at he
      rw [← he, norm_zero] at hrz
      linarith

end BorderedFloer.Isotopy.East

