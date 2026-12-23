/-
Nearby twisted curves near their punctures at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbyEast
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SheetLog

/-!
# Nearby twisted curves at east infinity

Nothing is twisted in the chart at the puncture.  So when sheets of twisted curves converge to a
sheet of a simple one and each meets east infinity at the centre alone, late sheets carry the chord
of the limit, and their values in the chart at the puncture are those of the limit times
exponentials that tend to one.

## Main results

* `BorderedFloer.Isotopy.East.exists_quotient_log`: the exponentials.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy.East

open BorderedFloer.Strips BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The form on a sheet that meets east infinity at the centre alone. -/
theorem exists_log_single {J : H.StructureFamily} (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t R : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) {σ : ℂ → X} (hσ : IsSheet Pm Pp v t R σ)
    (hnear : ∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, u (σ z) ∈ V ∩ H.endChart.source)
    (hE : ∀ s : ℝ, |s| < R → (σ s ∈ E ↔ s = 0)) {c : Fin (4 * k) × Fin (4 * k)}
    (hc : H.HasChord u (σ 0) c) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, g (conj z) = conj (g z)) ∧
      ∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
        H.endChart (u (σ z)) = Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
          (exponent H.toAnalyticBorderedDiagram c : ℂ) * upperLog z + g z) := by
  obtain ⟨Q, θ, g, hQ, hgd, hgs, hge, hgc⟩ := IsSheet.exists_log hσ h.toIsCurveData hR1
    (fun s hs a ha w => (hJ.2 s hs).2 a ha w) hnear (c := fun _ => c)
    fun s hs hsE => by rw [(hE s hs).1 hsE, Complex.ofReal_zero]; exact hc
  have hQ0 : Q = {0} := Finset.ext fun s => by
    rw [hQ, Finset.mem_singleton]
    exact ⟨fun hs => (hE s hs.1).1 hs.2, fun hs => hs ▸
      ⟨abs_zero.trans_lt hR0, (hE 0 (abs_zero.trans_lt hR0)).2 rfl⟩⟩
  subst hQ0
  refine ⟨g, hgd, hgs, fun z hz hz0 => ?_⟩
  have he := (hgc 0 (Finset.mem_singleton_self 0)).2.2
  simp only [Finset.filter_singleton, lt_self_iff_false, if_false, Finset.sum_empty, mul_zero,
    add_zero] at he
  rw [hge z hz (by simpa using hz0), Finset.sum_singleton, Complex.ofReal_zero, sub_zero,
    Complex.exp_add, Complex.exp_add, ← he, ← Complex.exp_add, ← Complex.exp_add]

/-- **Late sheets are the limit times small exponentials.** -/
theorem exists_quotient_log {J : H.StructureFamily} (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t R : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) {σ : ℂ → X} (hσ : IsSheet Pm Pp v t R σ) (hq : σ 0 ∈ E)
    {Jn : ℕ → H.StructureFamily}
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
    {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    {xn yn : ℕ → H.Generator} {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {Tn : ℕ → Twist H.1} {cn : ∀ n, IsConnected (H.alphaSet ∪ (Tn n).support)ᶜ ∧
      IsConnected ({H.puncture} ∪ H.betaSet ∪ (Tn n).support)ᶜ}
    {fn : ∀ n, ∀ a ∈ H.alphaSet, a ∈ (Tn n).bot 0 '' H.betaSet → a ∉ (Tn n).support}
    (hn : ∀ n, IsSimpleCurve ⟨H.1, Tn n, cn n, fn n⟩ (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n)
      (En n) (un n) (vn n))
    {tn : ℕ → ℝ} {σn : ∀ n, ℂ → Xn n}
    (hσn : ∀ᶠ n in atTop, IsSheet (Pmn n) (Ppn n) (vn n) (tn n) R (σn n))
    (hEn : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < R → (σn n s ∈ En n ↔ s = 0))
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (σn a.1 a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}] ζ) (𝓝 (u (σ ζ)))) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ d : ℕ → ℂ → ℂ,
      TendstoUniformlyOn d 0 atTop (closedBall 0 r) ∧ ∀ᶠ n in atTop,
        DifferentiableOn ℂ (d n) (ball 0 r) ∧
        (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (d n z).im = 0) ∧
        ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, u (σ z) ∈ H.endChart.source ∧
          un n (σn n z) ∈ H.endChart.source ∧ (z ≠ 0 →
            H.endChart (un n (σn n z)) = H.endChart (u (σ z)) * Complex.exp (d n z)) := by
  have := h.source.1
  have := h.source.2
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} with hDsc
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  have hreal : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ Dsc := fun s hs =>
    ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
  have hp : u (σ 0) = H.puncture := (h.eq_puncture_iff _).2 hq
  -- a radius within which the limit is near the puncture and meets east infinity at the centre
  obtain ⟨R₁, hR₁, hR₁R, hin⟩ : ∃ R₁ > (0 : ℝ), R₁ ≤ R ∧
      ∀ z ∈ ball (0 : ℂ) R₁ ∩ {z : ℂ | 0 ≤ z.im},
        u (σ z) ∈ interior V ∩ H.endChart.source ∧ (σ z ∈ E → σ z = σ 0) := by
    have hfin : (E \ {σ 0}).Finite :=
      h.punctures.1.subset (sdiff_subset.trans subset_union_right)
    have hev : ∀ᶠ q in 𝓝 (σ 0), u q ∈ interior V ∩ H.endChart.source ∧ (q ∈ E → q = σ 0) := by
      refine (h.continuous.1.continuousAt.eventually_mem (by
        rw [hp]
        exact inter_mem (interior_mem_nhds.2 hV)
          (H.endChart.open_source.mem_nhds H.endChart_spec.1))).and ?_
      filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun hh : σ 0 ∈ _ \ _ => hh.2 rfl]
        with q hq' hqE
      by_contra hne
      exact hq' ⟨hqE, hne⟩
    obtain ⟨r₀, hr₀, hball⟩ :=
      Metric.mem_nhdsWithin_iff.1 ((hσ.continuousOn 0 h0D).eventually hev)
    exact ⟨min r₀ R, lt_min hr₀ hR0, min_le_right _ _, fun z hz => hball
      ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
  have hQ : ∀ s : ℝ, |s| < R₁ → σ s ∈ E → s = 0 := fun s hs hE => by
    have he := (hin (s : ℂ) ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩).2 hE
    have := eastPoint_injective t (((hσ.lifts _ (hreal s (hs.trans_le hR₁R))).2.symm.trans
      (congrArg v he)).trans (hσ.lifts 0 h0D).2)
    exact_mod_cast this
  obtain ⟨⟨c, hc⟩⟩ : Nonempty {c // H.HasChord u (σ 0) c} := by
    obtain ⟨t', lab, -, -, hlab⟩ := h.chords
    exact ⟨⟨_, (hlab ⟨σ 0, hq⟩).2⟩⟩
  obtain ⟨g₀, hg₀d, hg₀c, hform₀⟩ := exists_log_single h hJ hR₁ (hR₁R.trans hR1)
    (hσ.mono hR₁R) (fun z hz => inter_subset_inter_left _ interior_subset (hin z hz).1)
    (fun s hs => ⟨hQ s hs, fun hs0 => by simpa [hs0] using hq⟩) hc
  set R₂ := R₁ with hR₂_def
  have hR₂ : 0 < R₂ := hR₁
  have hR₂R : R₂ ≤ R₁ := le_rfl
  set r := R₂ / 2 with hr_def
  set r' := 3 * R₂ / 4 with hr'_def
  have hr : 0 < r := half_pos hR₂
  have hrr' : r < r' := by linarith
  have hr'R₂ : r' < R₂ := by linarith
  -- late sheets stay near the puncture
  set K : Set ℂ := closedBall (0 : ℂ) r' ∩ {z | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hK1 : K ⊆ ball (0 : ℂ) R₁ ∩ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    ⟨closedBall_subset_ball (hr'R₂.trans_le hR₂R) hz.1, hz.2⟩
  have hKD : K ⊆ Dsc := fun z hz => ⟨ball_subset_ball hR₁R (hK1 hz).1, hz.2⟩
  have hjoint : ∀ z ∈ K, Tendsto (fun a : ℕ × ℂ => un a.1 (σn a.1 a.2)) (atTop ×ˢ 𝓝[K] z)
      (𝓝 (u (σ z))) := fun z hz =>
    (hlim z (hKD hz)).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono _ hKD))
  have hlate : ∀ᶠ n in atTop, ∀ z ∈ K, un n (σn n z) ∈ interior V ∩ H.endChart.source := by
    refine hK.induction_on (p := fun A => ∀ᶠ n in atTop,
      ∀ z ∈ A, z ∈ K → un n (σn n z) ∈ interior V ∩ H.endChart.source) ?_ ?_ ?_ ?_ |>.mono
        fun n hn z hz => hn z hz hz
    · exact Eventually.of_forall fun n z hz => hz.elim
    · exact fun A B hAB hB => hB.mono fun n hn z hz => hn z (hAB hz)
    · exact fun A B hA hB => (hA.and hB).mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z)
    intro z hz
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hjoint z hz).eventually
      ((isOpen_interior.inter H.endChart.open_source).mem_nhds (hin z (hK1 hz)).1))
    exact ⟨{z' | pb z'}, hpb, hpa.mono fun n hn z' hz' _ => hab hn hz'⟩
  -- the forms of late sheets
  have hforms : ∀ᶠ n in atTop, ∃ (cn : Fin (4 * k) × Fin (4 * k)) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball 0 r') ∧ (∀ z ∈ ball (0 : ℂ) r', g (conj z) = conj (g z)) ∧
      ∀ z ∈ ball (0 : ℂ) r' ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
        H.endChart (un n (σn n z)) = Complex.exp ((H.angle cn.2 : ℂ) * Complex.I +
          (exponent H.toAnalyticBorderedDiagram cn : ℂ) * upperLog z + g z) := by
    filter_upwards [hlate, hσn, hEn] with n hl hs hE
    have hr'R : r' ≤ R := (hr'R₂.le.trans hR₂R).trans hR₁R
    obtain ⟨t', lab, -, -, hlab⟩ := (hn n).chords
    have h0 : σn n 0 ∈ En n := by
      simpa using (hE 0 (by simpa using hR0)).2 rfl
    set cn := (lab ⟨σn n 0, h0⟩).2
    obtain ⟨g, hg⟩ := exists_log_single (hn n) (hJn n) (hr.trans hrr') (hr'R.trans hR1)
      (hs.mono hr'R) (fun z hz => inter_subset_inter_left _ interior_subset
        (hl z ⟨ball_subset_closedBall hz.1, hz.2⟩))
      (fun s hs' => hE s (hs'.trans_le hr'R)) (hlab ⟨σn n 0, h0⟩).2
    exact ⟨cn, g, hg⟩
  have : Nonempty (Fin (4 * k) × Fin (4 * k)) := ⟨c⟩
  choose! cn g hgd hgs hgf using fun n (hn' : ∃ (cn : Fin (4 * k) × Fin (4 * k)) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball 0 r') ∧ (∀ z ∈ ball (0 : ℂ) r', g (conj z) = conj (g z)) ∧
      ∀ z ∈ ball (0 : ℂ) r' ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
        H.endChart (un n (σn n z)) = Complex.exp ((H.angle cn.2 : ℂ) * Complex.I +
          (exponent H.toAnalyticBorderedDiagram cn : ℂ) * upperLog z + g z)) => hn'
  have hg₀d' : DifferentiableOn ℂ g₀ (ball 0 r') := hg₀d.mono (ball_subset_ball hr'R₂.le)
  have hg₀s : ∀ z ∈ ball (0 : ℂ) r', g₀ (conj z) = conj (g₀ z) := fun z hz =>
    hg₀c z (ball_subset_ball hr'R₂.le hz)
  have hg₀i : ∀ z ∈ ball (0 : ℂ) R₂, z.im = 0 → (g₀ z).im = 0 := fun z hz hi => by
    have h1 := congrArg Complex.im (hg₀c z hz)
    rw [Complex.conj_eq_iff_im.2 hi, Complex.conj_im] at h1
    linarith
  -- convergence on the semicircle
  have hKS : sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im} ⊆ K := fun z hz =>
    ⟨closedBall_subset_closedBall hrr'.le (sphere_subset_closedBall hz.1), hz.2⟩
  have hS0 : ∀ z ∈ sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im},
      z ∈ ball (0 : ℂ) r' ∩ {z : ℂ | 0 ≤ z.im} ∧ z ≠ 0 := fun z hz =>
    ⟨⟨(mem_sphere_zero_iff_norm.1 hz.1).trans_lt hrr' |> mem_ball_zero_iff.2, hz.2⟩,
      norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)⟩
  have hval : ∀ z ∈ sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}, H.endChart (u (σ z)) =
      Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
        (exponent H.toAnalyticBorderedDiagram c : ℂ) * upperLog z + g₀ z) :=
    fun z hz => hform₀ z ⟨ball_subset_ball hr'R₂.le (hS0 z hz).1.1, hz.2⟩ (hS0 z hz).2
  have hconv : TendstoUniformlyOn (fun n z => H.endChart (un n (σn n z)))
      (fun z => H.endChart (u (σ z))) atTop (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
    refine tendstoUniformlyOn_of_joint (isCompact_isPreconnected_semicircle hr.le).1 ?_
      fun z hz => ((H.endChart.continuousAt (hin z (hK1 (hKS hz))).1.2).tendsto.comp
        ((hjoint z (hKS hz)).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono _ hKS))))
    exact H.endChart.continuousOn.comp
      (h.continuous.1.comp_continuousOn (hσ.continuousOn.mono (hKS.trans hKD)))
      fun z hz => (hin z (hK1 (hKS hz))).1.2
  have hexps : ∀ {l : Filter ℕ}, l ≤ atTop → ∀ c' : Fin (4 * k) × Fin (4 * k),
      (∀ᶠ n in l, cn n = c') → TendstoUniformlyOn
        (fun n z => Complex.exp ((H.angle c'.2 : ℂ) * Complex.I +
          (∑ _j : Fin 1, (exponent H.toAnalyticBorderedDiagram c' : ℂ) *
            upperLog (z - ((0 : ℝ) : ℂ))) + g n z))
        (fun z => Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
          (exponent H.toAnalyticBorderedDiagram c : ℂ) * upperLog z + g₀ z)) l
        (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) := by
    intro l hl c' hc'
    refine (TendstoUniformlyOn.congr (fun ε hε => (hconv ε hε).filter_mono hl) ?_).congr_right hval
    filter_upwards [hc', hforms.filter_mono hl] with n hn' hf z hz
    show H.endChart (un n (σn n z)) = _
    simp only [Fin.sum_univ_one, Complex.ofReal_zero, sub_zero]
    rw [hgf n hf z (hS0 z hz).1 (hS0 z hz).2, hn']
  -- the chord is that of the limit
  have hcn : ∀ᶠ n in atTop, cn n = c := by
    have hne : ∀ c' : Fin (4 * k) × Fin (4 * k), c' ≠ c → ∀ᶠ n in atTop, cn n ≠ c' := by
      intro c' hne
      by_contra hcon
      set l := atTop ⊓ 𝓟 {n | cn n = c'}
      have : l.NeBot := frequently_mem_iff_neBot.1
        ((Filter.not_eventually.1 hcon).mono fun n hn' => not_not.1 hn')
      obtain ⟨hexp, kk, hθ, -⟩ := limit_exponent (l := l) (R := r')
        (κ := fun _ : Fin 1 => exponent H.toAnalyticBorderedDiagram c')
        (γ := exponent H.toAnalyticBorderedDiagram c) (q := fun _ _ => (0 : ℝ))
        (θ := fun _ => H.angle c'.2) (θ₀ := H.angle c.2) (g := g) (g₀ := g₀) hr hrr'
        (fun _ => tendsto_const_nhds)
        ((hforms.filter_mono inf_le_left).mono fun n hf => ⟨hgd n hf, hgs n hf⟩) hg₀d' hg₀s
        (hexps inf_le_left c' (eventually_inf_principal.2 (Eventually.of_forall fun n hn' => hn')))
      have h2 : c'.2 = c.2 := by
        refine injective_exp_angle (H := H.toAnalyticBorderedDiagram) (tendsto_nhds_unique (l := l)
          (f := fun n => Complex.exp ((((H.angle c'.2) - kk n * (2 * π) : ℝ) : ℂ) * Complex.I))
          ?_ ?_)
        · refine tendsto_const_nhds.congr fun n => ?_
          push_cast
          rw [sub_mul, Complex.exp_sub, show (kk n : ℂ) * (2 * (π : ℂ)) * Complex.I =
            (kk n : ℂ) * (2 * (π : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I,
            div_one]
        · exact ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hθ
      have h1 : H.angle c'.1 = H.angle c.1 := by
        rw [Fin.sum_univ_one, exponent, exponent, div_left_inj' Real.pi_ne_zero, h2] at hexp
        linarith
      exact hne (Prod.ext (H.angle_spec.1.injective h1) h2)
    filter_upwards [eventually_all.2 fun c' => (em (c' = c)).elim
      (fun he => Eventually.of_forall fun n (_ : c' ≠ c) => absurd he ‹_›)
      (fun he => (hne c' he).mono fun n hn' (_ : c' ≠ c) => hn')] with n hn'
    by_contra hne'
    exact hn' (cn n) hne' rfl
  obtain ⟨-, -, -, hg⟩ := limit_exponent (R := r')
    (κ := fun _ : Fin 1 => exponent H.toAnalyticBorderedDiagram c)
    (γ := exponent H.toAnalyticBorderedDiagram c) (q := fun _ _ => (0 : ℝ))
    (θ := fun _ => H.angle c.2) (θ₀ := H.angle c.2) (g := g) (g₀ := g₀) hr hrr'
    (fun _ => tendsto_const_nhds)
    (hforms.mono fun n hf => ⟨hgd n hf, hgs n hf⟩) hg₀d' hg₀s (hexps le_rfl c hcn)
  have hdisc := tendstoUniformlyOn_regular_part hr hrr'
    (hforms.mono fun n hf => ⟨hgd n hf, hgs n hf⟩) hg₀d' hg₀s hg
  refine ⟨r, hr, ((half_le_self hR₂.le).trans hR₂R).trans hR₁R, fun n z => g n z - g₀ z, ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hdisc ε hε] with n hn' z hz
    simpa [dist_eq_norm, norm_sub_rev] using hn' z hz
  filter_upwards [hforms, hlate, hcn] with n hf hl hc'
  refine ⟨((hgd n hf).sub hg₀d').mono (ball_subset_ball hrr'.le), fun z hz hi => ?_,
    fun z hz => ?_⟩
  · have h1 := congrArg Complex.im (hgs n hf z (ball_subset_ball hrr'.le hz))
    rw [Complex.conj_eq_iff_im.2 hi, Complex.conj_im] at h1
    rw [Complex.sub_im, hg₀i z (ball_subset_ball (hrr'.trans hr'R₂).le hz) hi, sub_zero]
    linarith
  have hzK : z ∈ K := ⟨ball_subset_closedBall (ball_subset_ball hrr'.le hz.1), hz.2⟩
  refine ⟨(hin z (hK1 hzK)).1.2, (hl z hzK).2, fun hz0 => ?_⟩
  rw [hgf n hf z ⟨ball_subset_ball hrr'.le hz.1, hz.2⟩ hz0, hc',
    hform₀ z ⟨ball_subset_ball (hrr'.trans hr'R₂).le hz.1, hz.2⟩ hz0, ← Complex.exp_add]
  congr 1
  ring

end BorderedFloer.Isotopy.East
