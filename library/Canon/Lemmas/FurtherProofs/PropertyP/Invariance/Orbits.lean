/-
Signed counts of the orbits of an isometric action along oriented arcs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Arcs
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrbitSpace
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Signed counts of orbits along arcs

Let a group act by isometries on a space `S` of solutions.  Suppose that the orbits near any
solution `z` are those of the points of a curve through `z`, one orbit for each point, and that
the curves are oriented by functions `ω z` on `S` which, to first order at `z`, do not change along
orbits.  Here speeds and errors are measured by an invariant function `σ` of two solutions.  If `τ`
is an invariant function for which the orbits over `[a, b]` are compact, the orbits over `a` and
over `b` have the same signed number.

No linear structure on `S` enters, and no differentiability of the action.

## Main definitions and results

* `Invariance.IsOrientedArc`: an oriented curve of orbits.
* `Invariance.sum_sign_eq`: the signed counts agree.
-/

open Set Filter Topology
open scoped NNReal ENNReal

namespace FurtherProofs.PropertyP.Invariance

variable {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]

/-- An oriented arc of orbits at `z`: a continuous curve `γ` on `(-δ, δ)` through `z`, of finite
speed for `σ` and positive for `ω`, which meets every orbit at most once, and meets the orbits of
the points near `z` near `z`. -/
structure IsOrientedArc (G : Type*) [Group G] [MulAction G S] (σ : S → S → ℝ≥0∞) (ω : S → S → ℝ)
    (γ : ℝ → S) (δ : ℝ) (z : S) : Prop where
  pos : 0 < δ
  centre : γ 0 = z
  continuousOn : ContinuousOn γ (Ioo (-δ) δ)
  injective : ∀ s ∈ Ioo (-δ) δ, ∀ s' ∈ Ioo (-δ) δ, (∃ g : G, g • γ s = γ s') → s = s'
  absorbing : ∀ η > 0, ∀ᶠ y in 𝓝 z, ∃ s ∈ Ioo (-η) η, ∃ g : G, g • γ s = y
  speed : ∀ s ∈ Ioo (-δ) δ, ∃ C : ℝ≥0, ∀ᶠ u in 𝓝 s, σ (γ u) (γ s) ≤ C * edist u s
  velocity : ∀ s ∈ Ioo (-δ) δ, ∃ d > 0, HasDerivAt (fun u => ω (γ s) (γ u)) d s

variable {σ : S → S → ℝ≥0∞} {ω : S → S → ℝ} {γ γ' : ℝ → S} {δ δ' : ℝ} {z z' : S}

theorem IsOrientedArc.continuousAt (h : IsOrientedArc G σ ω γ δ z) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) :
    ContinuousAt γ s :=
  h.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs)

variable [IsIsometricSMul G S]

/-- An oriented arc is an arc of the space of orbits. -/
theorem IsOrientedArc.isArc (h : IsOrientedArc G σ ω γ δ z) :
    IsArc (fun s => (.mk (γ s) : OrbitSpace G S)) δ (.mk z) where
  pos := h.pos
  centre := by rw [h.centre]
  continuousOn := OrbitSpace.continuous_mk.comp_continuousOn h.continuousOn
  injOn s hs s' hs' he := h.injective s hs s' hs' (OrbitSpace.mk_eq_iff.1 he)
  image_mem_nhds η hη := by
    rw [← OrbitSpace.map_mk_nhds, mem_map]
    filter_upwards [h.absorbing η hη] with y ⟨s, hs, hg⟩
    exact ⟨s, hs, OrbitSpace.mk_eq_iff.2 hg⟩

/-- Where every point has an arc, the space of orbits is Hausdorff. -/
theorem t2Space_orbitSpace (h : ∀ z, ∃ γ δ, IsOrientedArc G σ ω γ δ z) :
    T2Space (OrbitSpace G S) := by
  have : T0Space (OrbitSpace G S) := ⟨fun ζ ζ' hζ => by
    obtain ⟨x, rfl⟩ := ζ.exists_mk_eq
    obtain ⟨y, rfl⟩ := ζ'.exists_mk_eq
    obtain ⟨γ, δ, hγ⟩ := h x
    have harc := hγ.isArc
    have key : ∀ η > 0, ∃ s ∈ Ioo (-η) η, (.mk (γ s) : OrbitSpace G S) = .mk y := fun η hη => by
      have h1 := harc.image_mem_nhds η hη
      rw [hζ.nhds_eq] at h1
      exact (mem_image _ _ _).1 (mem_of_mem_nhds h1)
    obtain ⟨s, hs, hsy⟩ := key δ hγ.pos
    by_contra hne
    have hs0 : s ≠ 0 := fun h0 => hne (by rw [← hsy, h0, hγ.centre])
    obtain ⟨s', hs', hsy'⟩ := key (min δ |s|) (lt_min hγ.pos (abs_pos.2 hs0))
    have hlt : |s'| < min δ |s| := abs_lt.2 hs'
    have h1 := harc.injOn (abs_lt.1 (hlt.trans_le (min_le_left _ _))) hs (hsy'.trans hsy.symm)
    exact absurd (hlt.trans_le (min_le_right _ _)) (by rw [h1]; exact lt_irrefl _)⟩
  infer_instance

/-- The functions `ω z` do not change along orbits to first order at `z`. -/
def IsFirstOrderInvariant (G : Type*) [Group G] [MulAction G S] (σ : S → S → ℝ≥0∞)
    (ω : S → S → ℝ) : Prop :=
  ∀ z : S, ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
    ENNReal.ofReal |ω z p.1 - ω z p.2| ≤ c * (σ p.1 z + σ p.2 z)

/-- **Two oriented arcs run the same way where they meet.** -/
theorem IsOrientedArc.eventually_pos (hinv : ∀ (g : G) (y y' : S), ω (g • y) (g • y') = ω y y')
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hfirst : IsFirstOrderInvariant G σ ω) (h : IsOrientedArc G σ ω γ δ z) {s : ℝ}
    (hs : s ∈ Ioo (-δ) δ) (h' : IsOrientedArc G σ ω γ' δ' z') {g₀ : G} (hg₀ : g₀ • γ s = z') :
    ∀ᶠ u in 𝓝[>] s, ∃ v ∈ Ioo 0 δ', (.mk (γ u) : OrbitSpace G S) = .mk (γ' v) := by
  obtain ⟨C, hC⟩ := h.speed s hs
  have h0 : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith [h'.pos], h'.pos⟩
  obtain ⟨C', hC'⟩ := h'.speed 0 h0
  obtain ⟨d, hd, hder⟩ := h.velocity s hs
  obtain ⟨d', hd', hder'⟩ := h'.velocity 0 h0
  rw [h'.centre] at hC' hder'
  -- a constant for which the first order error is small
  obtain ⟨c, hc, hcC, hcC'⟩ : ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ) * C ≤ d / 4 ∧ (c : ℝ) * C' ≤ d' / 4 := by
    have hC0 : (0 : ℝ) ≤ C := C.2
    have hC0' : (0 : ℝ) ≤ C' := C'.2
    refine ⟨⟨min (d / (4 * (C + 1))) (d' / (4 * (C' + 1))), by positivity⟩, ?_, ?_, ?_⟩
    · exact NNReal.coe_pos.1 (lt_min (by positivity) (by positivity))
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hC0).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC0').trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_prod_iff.1 (nhds_prod_eq (x := z') (y := z') ▸ hfirst z' c hc)
  -- the other arc near its centre
  have hnear : ∀ᶠ v in 𝓝 (0 : ℝ), v ∈ Ioo (-δ') δ' ∧ γ' v ∈ V ∧ σ (γ' v) z' ≤ C' * edist v 0 ∧
      |ω z' (γ' v) - ω z' z' - d' * v| ≤ d' / 4 * |v| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 hder').def (c := d' / 4) (by positivity)
    have h2 : γ' ⁻¹' V ∈ 𝓝 0 := (h'.continuousAt h0).preimage_mem_nhds (by rwa [h'.centre])
    filter_upwards [isOpen_Ioo.mem_nhds h0, h2, hC', h1] with v hv hvV hvC hvd
    refine ⟨hv, hvV, hvC, ?_⟩
    simpa [h'.centre, mul_comm] using hvd
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnear
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hcont : Tendsto (fun u => g₀ • γ u) (𝓝 s) (𝓝 z') :=
    hg₀ ▸ ((isometry_smul S g₀).continuous.tendsto _).comp (h.continuousAt hs).tendsto
  have hu := (hasDerivAt_iff_isLittleO.1 hder).def (c := d / 4) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (hcont.eventually (h'.absorbing η hη)),
    nhdsWithin_le_nhds (hcont hV'), nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hu,
    self_mem_nhdsWithin] with u ⟨v, hv, g, hg⟩ huV huC hud hus
  obtain ⟨hvI, hvV, hvC, hvd⟩ := hball hv
  have hus : s < u := hus
  refine ⟨v, ⟨?_, hvI.2⟩, OrbitSpace.mk_eq_iff.2 ⟨g⁻¹ * g₀, by rw [mul_smul, ← hg, inv_smul_smul]⟩⟩
  -- the two points of one orbit near `z'`
  have hp : ENNReal.ofReal |ω z' (γ' v) - ω z' (g₀ • γ u)| ≤
      c * (σ (γ' v) z' + σ (g₀ • γ u) z') :=
    hVV (show (γ' v, g₀ • γ u) ∈ V ×ˢ V' from ⟨hvV, huV⟩) ⟨g, hg⟩
  have hp' : |ω z' (γ' v) - ω (γ s) (γ u)| ≤ c * (C' * |v| + C * |u - s|) := by
    have e1 : ω z' (g₀ • γ u) = ω (γ s) (γ u) := by rw [← hg₀, hinv]
    have e2 : σ (g₀ • γ u) z' = σ (γ u) (γ s) := by rw [← hg₀, hσ]
    rw [e1, e2] at hp
    have h1 : (c : ℝ≥0∞) * (σ (γ' v) z' + σ (γ u) (γ s)) ≤
        ENNReal.ofReal (c * (C' * |v| + C * |u - s|)) := by
      have h2 : (C' : ℝ≥0∞) * edist v 0 = ENNReal.ofReal (C' * |v|) := by
        rw [ENNReal.ofReal_mul C'.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist, Real.dist_eq,
          sub_zero]
      have h3 : (C : ℝ≥0∞) * edist u s = ENNReal.ofReal (C * |u - s|) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist, Real.dist_eq]
      rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_add (by positivity) (by positivity), ← h2, ← h3]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hp.trans h1)
  have e3 : ω (γ s) (γ s) = ω z' z' := by rw [← hg₀, hinv]
  rw [e3, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.2 hus)] at hud
  rw [abs_of_pos (sub_pos.2 hus)] at hp'
  by_contra hv0
  rw [abs_of_nonpos (not_lt.1 hv0)] at hp' hvd
  have h1 := (abs_le.1 hp').1
  have h2 := (abs_le.1 hvd).2
  have h3 := (abs_le.1 hud).1
  have h4 := mul_le_mul_of_nonneg_right hcC (sub_pos.2 hus).le
  have h5 := mul_le_mul_of_nonneg_right hcC' (neg_nonneg.2 (not_lt.1 hv0))
  have h6 := mul_pos hd (sub_pos.2 hus)
  have h7 := mul_nonneg hd'.le (neg_nonneg.2 (not_lt.1 hv0))
  nlinarith

/-- A map with positive derivative is larger just after a point and smaller just before it. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {s d : ℝ} (hf : HasDerivAt f d s) (hd : 0 < d) :
    (∀ᶠ u in 𝓝[<] s, f u < f s) ∧ ∀ᶠ u in 𝓝[>] s, f s < f u := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hf).def (c := d / 2) (by positivity)
  constructor
  · filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu hus
    have hus : u < s := hus
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_neg (sub_neg.2 hus)] at hu
    nlinarith [(abs_le.1 hu).2, mul_pos hd (sub_pos.2 hus)]
  · filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu hus
    have hus : s < u := hus
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.2 hus)] at hu
    nlinarith [(abs_le.1 hu).1, mul_pos hd (sub_pos.2 hus)]

/-- **Signed counts of orbits.**  Let every point have an arc of orbits oriented by `ω`, and let `τ`
be an invariant continuous function for which the orbits over `[a, b]` are compact.  If over the
ends `τ` has non-zero derivative along the arcs, with sign `ε`, then finite sets of representatives
of the orbits over `a` and over `b` have the same sum of signs. -/
theorem sum_sign_eq (hinv : ∀ (g : G) (y y' : S), ω (g • y) (g • y') = ω y y')
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hfirst : IsFirstOrderInvariant G σ ω) {τ : S → ℝ} (hτc : Continuous τ)
    (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z)) {ε : S → ℤ}
    (harc : ∀ z, ∃ (γ : ℝ → S) (δ : ℝ), IsOrientedArc G σ ω γ δ z ∧ (τ z = a ∨ τ z = b →
      (ε z = 1 ∨ ε z = -1) ∧ ∃ d : ℝ, HasDerivAt (τ ∘ γ) d 0 ∧ 0 < (ε z : ℝ) * d))
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, ε r = ∑ r ∈ Rb, ε r := by
  classical
  choose γ δ hγ hend using harc
  choose rep hrep using OrbitSpace.exists_mk_eq (G := G) (S := S)
  have : T2Space (OrbitSpace G S) := t2Space_orbitSpace fun z => ⟨γ z, δ z, hγ z⟩
  set φ : S → ℝ → OrbitSpace G S := fun z s => .mk (γ z s) with hφ
  have hφarc : ∀ z, IsArc (φ z) (δ z) (.mk z) := fun z => (hγ z).isArc
  have hφ0 : ∀ z, φ z 0 = .mk z := fun z => (hφarc z).centre
  have hdir : ∀ z, ∀ s ∈ Ioo (-δ z) (δ z), ∃ᶠ u in 𝓝[>] s, ∃ v ∈ Ioo 0 (δ (rep (φ z s))),
      φ z u = φ (rep (φ z s)) v := fun z s hs => by
    obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 (hrep (φ z s)).symm
    exact ((hγ z).eventually_pos hinv hσ hfirst hs (hγ _) hg).frequently
  have hrepArc : ∀ ζ : OrbitSpace G S, IsArc (φ (rep ζ)) (δ (rep ζ)) ζ := fun ζ => by
    have := hφarc (rep ζ)
    rwa [hrep] at this
  have hcurve := isOrientedCurve_of_isArc hrepArc fun ζ s hs => hdir (rep ζ) s hs
  set L : OrbitSpace G S → Filter (OrbitSpace G S) := fun ζ => map (φ (rep ζ)) (𝓝[<] 0)
  set R : OrbitSpace G S → Filter (OrbitSpace G S) := fun ζ => map (φ (rep ζ)) (𝓝[>] 0)
  have h0 : ∀ z, (0 : ℝ) ∈ Ioo (-δ z) (δ z) := fun z => ⟨by linarith [(hγ z).pos], (hγ z).pos⟩
  have hLR : ∀ z, map (φ z) (𝓝[<] 0) = L (.mk z) ∧ map (φ z) (𝓝[>] 0) = R (.mk z) := fun z => by
    have h := (hφarc z).map_eq (h0 z) (hrepArc (φ z 0)) (hdir z 0 (h0 z))
    rwa [hφ0] at h
  -- the function on the space of orbits
  set T : OrbitSpace G S → ℝ := fun ζ => τ (rep ζ)
  have hT : ∀ y : S, T (.mk y) = τ y := fun y => by
    obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 (hrep (.mk y))
    exact (hτ g _).symm.trans (congrArg τ hg)
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun ζ => by
    obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
    rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff, hT]
    exact (hτc.tendsto y).congr fun w => (hT w).symm
  have hsigns : ∀ y : S, τ y = a ∨ τ y = b →
      (ε y = 1 ∧ (∀ᶠ w in L (.mk y), T w < τ y) ∧ ∀ᶠ w in R (.mk y), τ y < T w) ∨
        (ε y = -1 ∧ (∀ᶠ w in L (.mk y), τ y < T w) ∧ ∀ᶠ w in R (.mk y), T w < τ y) := by
    intro y hy
    obtain ⟨hε, d, hd, hdε⟩ := hend y hy
    obtain ⟨h1, h2⟩ := hLR y
    rw [← h1, ← h2]
    simp only [eventually_map, hφ, hT]
    have hγ0 : τ (γ y 0) = τ y := by rw [(hγ y).centre]
    rcases hε with hε | hε <;> rw [hε] at hdε <;> push_cast at hdε
    · obtain ⟨hl, hr⟩ := eventually_lt_of_hasDerivAt_pos hd (by linarith)
      exact Or.inl ⟨hε, by simpa [hγ0] using hl, by simpa [hγ0] using hr⟩
    · obtain ⟨hl, hr⟩ := eventually_lt_of_hasDerivAt_pos hd.neg (by linarith)
      exact Or.inr ⟨hε, by simpa [hγ0] using hl, by simpa [hγ0] using hr⟩
  set εQ : OrbitSpace G S → ℤ := fun ζ => ε (rep ζ)
  have hεQ : ∀ y : S, τ y = a ∨ τ y = b → εQ (.mk y) = ε y := by
    intro y hy
    have hy' : τ (rep (.mk y)) = τ y := hT y
    have hout := hsigns (rep (.mk y)) (by rwa [hy'])
    rw [hrep, hy'] at hout
    have hne := (hcurve.neBot (.mk y)).1
    rcases hsigns y hy with ⟨e, hl, -⟩ | ⟨e, hl, -⟩ <;> rcases hout with ⟨e', hl', -⟩ | ⟨e', hl', -⟩
    · exact e'.trans e.symm
    · obtain ⟨w, hw, hw'⟩ := (hl.and hl').exists
      exact absurd hw' (lt_asymm hw)
    · obtain ⟨w, hw, hw'⟩ := (hl.and hl').exists
      exact absurd hw' (lt_asymm hw)
    · exact e'.trans e.symm
  have hC : IsCompact (T ⁻¹' Icc a b) := OrbitSpace.isCompact_of_seq fun y hy => by
    have hy' : ∀ n, τ (y n) ∈ Icc a b := fun n => hT (y n) ▸ hy n
    obtain ⟨z, ψ, g, hψ, hlim⟩ := hcompact y hy'
    refine ⟨z, ψ, g, ?_, hψ, hlim⟩
    rw [mem_preimage, hT]
    exact isClosed_Icc.mem_of_tendsto ((hτc.tendsto z).comp hlim)
      (Eventually.of_forall fun n => by rw [Function.comp_apply, hτ]; exact hy' _)
  obtain ⟨hfa, hfb, hsum⟩ := hcurve.finsum_mem_fibre_eq hTc hab hC (ε := εQ) fun ζ hζ => by
    obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
    rw [hT] at hζ
    rw [hεQ y hζ, hT]
    exact hsigns y hζ
  -- the representatives list the fibres
  have hlist : ∀ (R₀ : Finset S) (v : ℝ), (v = a ∨ v = b) → (∀ r ∈ R₀, τ r = v) →
      (∀ y, τ y = v → ∃! r, r ∈ R₀ ∧ ∃ g : G, g • y = r) →
      ∑ᶠ ζ ∈ T ⁻¹' {v}, εQ ζ = ∑ r ∈ R₀, ε r := by
    intro R₀ v hv hR hR'
    rw [← Finset.sum_attach]
    set f : R₀ → OrbitSpace G S := fun r => .mk r
    have hf : Function.Injective f := by
      intro r r' h
      obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 h
      obtain ⟨w, -, huniq⟩ := hR' r (hR r r.2)
      exact Subtype.ext ((huniq r ⟨r.2, 1, one_smul _ _⟩).trans (huniq r' ⟨r'.2, g, hg⟩).symm)
    have hrange : T ⁻¹' {v} = range f := by
      ext ζ
      constructor
      · intro hζ
        obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
        obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hR' y ((hT y).symm.trans hζ)
        exact ⟨⟨r, hr⟩, (OrbitSpace.mk_eq_iff.2 ⟨g, hg⟩).symm⟩
      · rintro ⟨r, rfl⟩
        exact (hT _).trans (hR r r.2)
    rw [hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun r _ => hεQ r (by rw [hR r r.2]; exact hv)
  rw [← hlist Ra a (Or.inl rfl) hRa hRa', ← hlist Rb b (Or.inr rfl) hRb hRb']
  exact hsum

end FurtherProofs.PropertyP.Invariance
