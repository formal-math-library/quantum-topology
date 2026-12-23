/-
Transported signs of framings which are carried along a gauge transformation that depends on the
time.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherNotions.InstantonSigns.EndSigns
import Canon.Lemmas.FurtherNotions.MovingGauge.NearGauges

/-!
# Moving gauge transformations and signs

Let a gauge transformation depend on the time and converge at both ends.  Then transport along the
operators of a constant path gives framings of the ends the same sign when they are carried along
the gauge transformation and when they are carried along its limits: near the ends the two differ
little.

## Main results

* `FurtherNotions.MovingGauge.eq_of_transportSign`: **equal signs**.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction ContDiff
open Filter Metric Set SingularInstanton FurtherProofs.Orbifold FurtherNotions.InstantonSigns

noncomputable section

namespace FurtherNotions.MovingGauge

set_option maxSynthPendingDepth 3

section Abstract

variable {X T : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup T] [Module ℝ T]
  {D : ℝ → X → T} {X₀ : Set X} {T₀ : Set T} {Q₀ : Set (X → ℝ)} {f₀ f₁ g₀ g₁ : Border X T} {s σ : ℤ}

private theorem isFraming_of_relSign {L : X → T} (h : relSign L X₀ T₀ Q₀ f₀ g₀ = 1) :
    f₀.IsFraming L X₀ T₀ Q₀ ∧ g₀.IsFraming L X₀ T₀ Q₀ := by
  unfold relSign at h
  split_ifs at h with h1
  exacts [⟨h1.1, h1.2.1⟩, absurd h zero_ne_one]

/-- Transported signs are equal when the borders give the same orientations at both ends. -/
theorem eq_of_relSign_eq_one (h : TransportSign D X₀ T₀ Q₀ f₀ f₁ σ)
    (h' : TransportSign D X₀ T₀ Q₀ g₀ g₁ s) (h₀ : relSign (D 0) X₀ T₀ Q₀ f₀ g₀ = 1)
    (h₁ : relSign (D 1) X₀ T₀ Q₀ f₁ g₁ = 1) : σ = s := by
  obtain ⟨⟨E, rfl, hlin⟩, F, rfl⟩ := h'.1 0 ⟨le_rfl, zero_le_one⟩
  have hl (t) (ht : t ∈ Icc (0 : ℝ) 1) := (h'.1 t ht).isLinearMap
  obtain ⟨hc, n, r, g, hr0, hr1, hm, hfr, hcont, rfl⟩ := h'
  have hg := hfr 0 0 ⟨le_of_eq hr0, hr0.symm.le.trans (hm (Fin.succ_pos 0)).le⟩
  have hg' := hfr (Fin.last n) 1 ⟨(hm Fin.castSucc_lt_succ).le.trans
    (le_of_eq (by rw [Fin.succ_last, hr1])), by rw [Fin.succ_last, hr1]⟩
  obtain ⟨a1, a2⟩ := isFraming_of_relSign h₀
  obtain ⟨a4, a3⟩ := isFraming_of_relSign h₁
  have e0 := hl 0 ⟨le_rfl, zero_le_one⟩
  have e1 := hl 1 ⟨zero_le_one, le_rfl⟩
  refine h.eq_sign ⟨hc, n, r, g, hr0, hr1, hm, hfr, hcont, ?_⟩
  rw [← relSign_mul e0 a1 a2 hg (a1.index_eq e0 a2) (a2.index_eq e0 hg), h₀, one_mul,
    ← relSign_mul e1 hg' a3 a4 (hg'.index_eq e1 a3) (a3.index_eq e1 a4), relSign_comm e1 (f := g₁),
    h₁, mul_one]

end Abstract

variable {U V : Set ℍ[ℝ]} {G R : Gram} {A₀ β : Form} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ}
  {k : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- Translations in time carry the operators of a constant path to each other. -/
theorem intertwines_shift (s : ℝ → ℝ) (c : ℝ) :
    (shiftMove V G c).Intertwines (transitionOperator V G f w (fun _ => β) s)
      (transitionOperator V G f w (fun _ => β) fun t => s (t - c)) := by
  refine fun φ _ => funext fun t => ?_
  change transitionOperator V G f w (fun _ => β) (fun t => s (t - c)) (shift c φ) t =
    transitionOperator V G f w (fun _ => β) s φ (t - c)
  have h1 : timeDeriv (shift c φ) t = timeDeriv φ (t - c) :=
    Prod.ext (funext fun x => deriv_comp_sub_const (fun t => (φ t).1 x) c t)
      (funext fun a => funext fun x => deriv_comp_sub_const (fun t => (φ t).2 a x) c t)
  simp only [transitionOperator, h1, shift]

/-- The gauge transformations at later times. -/
theorem IsGaugePath.later (hk : IsGaugePath (fun _ => V) k) (c : ℝ) :
    IsGaugePath (fun _ => V) fun t => k (t + c) :=
  hk.comp (by fun_prop)

/-- Gauge transformations and translations in time. -/
theorem push_push_shift (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hk : IsGaugePath (fun _ => V) k) (c : ℝ) (b : Border SectionClass SectionClass) :
    (hk.move (G := G) hU hV).push ((shiftMove V G c).push b) = (shiftMove V G c).push
      (((hk.later c).move (G := G) hU hV).push b) := by
  have k' := hk.later c
  have h1 : (shiftMove V G c).cls.trans (hk.move (G := G) hU hV).cls =
      (k'.move (G := G) hU hV).cls.trans (shiftMove V G c).cls := by
    refine LinearEquiv.ext fun u => MeasureTheory.AEEqFun.ext ?_
    change (hk.isUnitPath hU hV).conj (mapClass (shift c) u) =ᵐ[cylinderMeasure]
      mapClass (shift c) ((k'.isUnitPath hU hV).conj u)
    filter_upwards [(hk.isUnitPath hU hV).coeFn_conj (mapClass (shift c) u),
      coeFn_mapClass_shift c u, coeFn_mapClass_shift c ((k'.isUnitPath hU hV).conj u),
      (measurePreserving_cylinderMeasure c).quasiMeasurePreserving.ae
        ((k'.isUnitPath hU hV).coeFn_conj u)] with p e1 e2 e3 e4
    rw [e1, e2, e3, e4, sub_add_cancel]
  have h2 := congrArg LinearEquiv.symm h1
  exact congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border SectionClass SectionClass))
    (funext fun j => LinearEquiv.congr_fun h1 (b.ψ j))
      (funext fun u => congrArg b.Q (LinearEquiv.congr_fun h2 u))

section Ends

variable {N : SliceDatum (𝓡 3)} [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]
  {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} {ε : ℝ}
  (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
  (hβ : β ∈ configurationSpace V G A₀)

include h h𝒮 hβ

/-- The operator which orients a connection, at another time. -/
theorem isLine_later (p : ℝ) :
    𝒮.IsLine (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p))
      ((endPath v (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))).compContinuous
        ⟨fun t => t - p, by fun_prop⟩) :=
  h𝒮.isLine_transitionOperator h.isSphere h.isTermOf h.smoothOn_field h.toFun_eq
    (fun _ => hβ) (h.isSphere.isConnection_toForm hβ).path
    (Real.smoothTransition.continuous.comp (by fun_prop)) fun _ => rfl

/-- Translations in time carry framings and relative signs along. -/
private theorem push_shift (p : ℝ) (b b' : Border SectionClass SectionClass) :
    (((shiftMove V G p).push b).IsFraming ((cylinderData V G).extend
      (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms ↔
      b.IsFraming ((cylinderData V G).extend (endOperator V G f w β) ε) (𝒮.unknowns ε)
        (𝒮.values ε) (cylinderData V G).forms) ∧
    relSign ((cylinderData V G).extend
      (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms
          ((shiftMove V G p).push b) ((shiftMove V G p).push b') =
      relSign ((cylinderData V G).extend (endOperator V G f w β) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms b b' := by
  have h1 := intertwines_shift (V := V) (G := G) (β := β) (f := f) (w := w) endTransition p
  have hU' (u : SectionClass) : (shiftMove V G p).cls u ∈ (𝒮.unknowns ε : Set SectionClass) ↔
      u ∈ (𝒮.unknowns ε : Set SectionClass) := by
    have h2 := h1.mem_domain_iff (ε := ε) (u := u)
    rw [(isLine_later h h𝒮 hβ p).domain_eq] at h2
    exact h2.trans (Set.ext_iff.1 ((h.isLine h𝒮 hβ).domain_eq ε) u)
  have hT : ∀ w ∈ (cylinderData V G).values ε, ∀ w' ∈ (cylinderData V G).values ε,
      w - w' ∈ (cylinderData V G).values ε := by
    rw [← 𝒮.coe_values]
    exact fun w hw w' hw' => sub_mem hw hw'
  have h0 : (0 : SectionClass) ∈ (cylinderData V G).values ε := by
    rw [← 𝒮.coe_values]
    exact zero_mem _
  rw [𝒮.coe_values]
  exact ⟨((shiftMove V G p).borderEquiv ε hU').isFraming_push_iff (fun u => h1.extend_eq u) b,
    ((shiftMove V G p).borderEquiv ε hU').relSign_push (fun u => h1.extend_eq u) hT h0 b b'⟩

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
  (hN : (cylinderData V G).IsQuadratic (cylinderData V G).norm)

include hN in
/-- Gauge transformations which converge at one end carry a border to framings that orient the
operator alike. -/
private theorem eventually_relSign_end (hF : (N.pairLine (endPath v (N.term.limitTerm
      (h.isSphere.isConnection_toForm hβ)) - .const ℝ (ε • .id ℝ _))).IsFredholm)
    {b : Border PairPath PairPath} (hb : (cylinderData V G).IsTestBorder b)
    {k : ℕ → ℝ → ℍ[ℝ] → ℍ[ℝ]} (hk : ∀ i, IsGaugePath (fun _ => V) (k i)) {l : ℍ[ℝ] → ℍ[ℝ]}
    (hl : IsGaugePath (fun _ => V) fun _ => l)
    (hkl : ∀ t, ∀ x ∈ V, Tendsto (fun i => k i t x) atTop (𝓝 (l x))) (p : ℕ → ℝ)
    (hfk : ∀ i, ((shiftMove V G (p i)).push (((hk i).move (G := G) hU hV).push
      (classBorder b))).IsFraming ((cylinderData V G).extend
        (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p i)) ε)
          (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms)
    (hfl : ∀ i, ((shiftMove V G (p i)).push ((hl.move (G := G) hU hV).push
      (classBorder b))).IsFraming ((cylinderData V G).extend
        (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p i)) ε)
          (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms) :
    ∀ᶠ i in atTop, relSign ((cylinderData V G).extend
      (transitionOperator V G f w (fun _ => β) fun t => endTransition (t - p i)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms
          ((shiftMove V G (p i)).push (((hk i).move (G := G) hU hV).push (classBorder b)))
          ((shiftMove V G (p i)).push ((hl.move (G := G) hU hV).push (classBorder b))) = 1 := by
  refine (eventually_relSign_push hU hV hk hl h𝒮 h.isSphere hN (h.isLine h𝒮 hβ) hF hb hkl
    (fun i => (push_shift h h𝒮 hβ (p i) _ (classBorder b)).1.1 (hfk i))
    ((push_shift h h𝒮 hβ (p 0) _ (classBorder b)).1.1 (hfl 0))).mono fun i hi => ?_
  rw [(push_shift h h𝒮 hβ (p i) _ _).2, hi]

include hN in
/-- **Equal signs.**  Transport along the operators of a constant path gives framings which are
carried along a gauge transformation that depends on the time the same sign as framings which are
carried along its limits. -/
theorem eq_of_transportSign {k : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hk : IsGaugePath (fun _ => V) k)
    {l₁ l₀ : ℍ[ℝ] → ℍ[ℝ]} (hl₁ : IsGaugePath (fun _ => V) fun _ => l₁)
    (hl₀ : IsGaugePath (fun _ => V) fun _ => l₀)
    (h₁ : ∀ x, Tendsto (fun t => k t x) atBot (𝓝 (l₁ x)))
    (h₀ : ∀ x, Tendsto (fun t => k t x) atTop (𝓝 (l₀ x))) {o o' : Border PairPath PairPath}
    (ho : (cylinderData V G).IsTestBorder o) (ho' : (cylinderData V G).IsTestBorder o') {σ s : ℤ}
    (hσ : σ ≠ 0) (hs : s ≠ 0)
    (hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (fun r =>
      (cylinderData V G).extend (transitionOperator V G f w (fun _ => β) (gluingCutoff T r)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms
          ((hk.move (G := G) hU hV).push ((shiftMove V G (-T)).push (classBorder o)))
          ((hk.move (G := G) hU hV).push ((shiftMove V G T).push (classBorder o'))) σ)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (fun r =>
      (cylinderData V G).extend (transitionOperator V G f w (fun _ => β) (gluingCutoff T r)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms
          ((shiftMove V G (-T)).push ((hl₁.move (G := G) hU hV).push (classBorder o)))
          ((shiftMove V G T).push ((hl₀.move (G := G) hU hV).push (classBorder o'))) s) :
    σ = s := by
  set κ := N.term.limitTerm (h.isSphere.isConnection_toForm hβ)
  have hκ := N.term.inner_limitTerm (h.isSphere.isConnection_toForm hβ)
  obtain ⟨τ, hτ⟩ := SliceDatum.exists_areSmallSigns (v.inner_complexPart hκ) hκ
  obtain ⟨ε, ⟨T₀, hA⟩, ⟨T₁, hB⟩, i₀, i₁⟩ := (hA.and (hB.and hτ.eventually_isInvertible)).exists
  have ht := tendsto_stepPath (v.complexPart κ) κ
  have hF : (N.pairLine (endPath v κ - .const ℝ (ε • .id ℝ _))).IsFredholm :=
    SliceDatum.isFredholm_pairLine (ht.1.sub_const _) (ht.2.sub_const _) i₀ i₁
  have e₀ (T : ℝ) : gluingCutoff T 0 = fun t => endTransition (t - -T) :=
    funext fun t => congrArg endTransition (by ring)
  have e₁ (T : ℝ) : gluingCutoff T 1 = fun t => endTransition (t - T) :=
    funext fun t => congrArg endTransition (by ring)
  let T (i : ℕ) : ℝ := max T₀ T₁ + i
  have hT (i : ℕ) : max T₀ T₁ ≤ T i := le_add_of_nonneg_right i.cast_nonneg
  have hT' : Tendsto T atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have a (i : ℕ) := hA (T i) ((le_max_left _ _).trans (hT i))
  have b (i : ℕ) := hB (T i) ((le_max_right _ _).trans (hT i))
  simp only [push_push_shift hU hV hk] at a
  have a₀ (i : ℕ) := not_imp_comm.1 (a i).eq_zero_left hσ
  have a₁ (i : ℕ) := not_imp_comm.1 (a i).eq_zero_right hσ
  have b₀ (i : ℕ) := not_imp_comm.1 (b i).eq_zero_left hs
  have b₁ (i : ℕ) := not_imp_comm.1 (b i).eq_zero_right hs
  simp only [e₀, e₁] at a₀ a₁ b₀ b₁
  have c₀ := eventually_relSign_end h h𝒮 hβ hU hV hN hF ho (fun i => hk.later (-T i)) hl₁
    (fun t x _ => (h₁ x).comp (tendsto_atBot_add_const_left _ t
      (tendsto_neg_atTop_atBot.comp hT'))) (fun i => -T i) a₀ b₀
  have c₁ := eventually_relSign_end h h𝒮 hβ hU hV hN hF ho' (fun i => hk.later (T i)) hl₀
    (fun t x _ => (h₀ x).comp (tendsto_atTop_add_const_left _ t hT')) T a₁ b₁
  obtain ⟨i, d₀, d₁⟩ := (c₀.and c₁).exists
  refine eq_of_relSign_eq_one (a i) (b i) ?_ ?_
  · simpa only [e₀] using d₀
  · simpa only [e₁] using d₁

end Ends

end FurtherNotions.MovingGauge
