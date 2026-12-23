/-
Framed tangles are made vertical near given levels.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FramedCarried
import Canon.Lemmas.Kirby.EmbeddedTangle.RegularLevels
import Canon.Lemmas.Kirby.EmbeddedTangle.StrandGerm
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.MorsePieces.Real

/-!
# Vertical strands near given levels

If the points of a framed tangle at given regular levels lie in the plane `y = 0`, an isotopy which
keeps these levels makes the tangle vertical near them and turns its framing to `(0, -1, 0)`.

## Main results

* `Kirby.exists_graph`: near a regular point a framed tangle is a graph over the height.
* `Kirby.exists_framedCarries_vertical`: the isotopy.
-/

open Set Function Filter Metric Topology TangleB Manifold
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c m : ℕ}

/-- The points of a tangle near a point of a component are points of this component with nearby
parameters. -/
theorem eventually_comp_eq_imp (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (T.comp κ t₀), ∀ κ', ∀ t ∈ familyDomain (a := a) (c := c) κ', T.comp κ' t = p →
      κ' = κ ∧ ∃ n : ℤ, (κ.isLeft = true → n = 0) ∧ |t - n - t₀| < ε := by
  rcases κ with i | k
  · obtain ⟨U, hU, hUarc, hUcirc⟩ := T.arc_separated i ht₀ hε
    filter_upwards [hU] with p hp
    rintro (i' | k) t ht rfl
    · obtain ⟨rfl, h1⟩ := hUarc i' t ht hp
      exact ⟨rfl, 0, fun _ => rfl, by simpa using h1⟩
    · exact absurd hp (hUcirc k t)
  · obtain ⟨U, hU, hUarc, hUcirc⟩ := T.circle_separated k t₀ hε
    filter_upwards [hU] with p hp
    rintro (i | k') t ht rfl
    · exact absurd hp (hUarc i t ht)
    · obtain ⟨rfl, n, hn⟩ := hUcirc k' t hp
      exact ⟨rfl, n, fun h => absurd h (by simp), hn⟩

/-- Near a point at which the height is not critical, a framed tangle is, in the coordinates
`(z, x + i y)`, the graph of a smooth function `γ` of the height, and its framing is a smooth
function `υ` of the height, up to multiples of the velocity. -/
theorem exists_graph (T : FramedTangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj0 : j.2.2.2 ≠ 0) :
    ∃ γ υ : ℝ → ℂ, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ υ ∧ ∀ᶠ p in 𝓝 j.1,
      (∀ v, (p, v) ∈ T.jets → discCoords.symm p = (p.2.2, γ p.2.2) ∧
        discCoords.symm v = v.2.2 • (1, deriv γ p.2.2)) ∧
      ∀ ν, (p, ν) ∈ T.framing →
        discCoords.symm ν = ν.2.2 • (1, deriv γ p.2.2) + (0, υ p.2.2) := by
  obtain ⟨κ, t₀, ht₀, rfl⟩ := T.mem_jets_iff_comp.1 hj
  have hh : ContDiff ℝ ∞ fun t => (T.comp κ t).2.2 := T.contDiff_comp_height κ
  obtain ⟨σ, u, v, hσ, -, hu, hv, -, hσh, -⟩ := MorsePieces.exists_localInverse hh (s₀ := t₀)
    (by rw [T.deriv_comp_height]; exact hj0) one_pos
  have hg : ContDiff ℝ ∞ fun z => T.comp κ (σ z) := (T.comp_contDiff κ).comp hσ
  have hn : ContDiff ℝ ∞ fun z => T.compFrame κ (σ z) := (T.compFrame_contDiff κ).comp hσ
  have hγ : ContDiff ℝ ∞ fun z => (discCoords.symm (T.comp κ (σ z))).2 :=
    (discCoords.symm.contDiff.comp hg).snd
  have hγ' : ∀ z, deriv (fun z => (discCoords.symm (T.comp κ (σ z))).2) z =
      (discCoords.symm (deriv (fun z => T.comp κ (σ z)) z)).2 := fun z =>
    (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (discCoords.symm : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ)).hasFDerivAt
      |>.comp_hasDerivAt z (hg.differentiable (by simp) z).hasDerivAt).deriv
  refine ⟨_, fun z => (discCoords.symm (T.compFrame κ (σ z))).2 - (T.compFrame κ (σ z)).2.2 •
    deriv (fun z => (discCoords.symm (T.comp κ (σ z))).2) z, hγ,
    (discCoords.symm.contDiff.comp hn).snd.sub (hn.snd.snd.smul (contDiff_infty_iff_deriv.1 hγ).2),
    ?_⟩
  filter_upwards [eventually_comp_eq_imp T.toTangleB κ ht₀ (lt_min (sub_pos.2 hu) (sub_pos.2 hv))]
  intro p hp
  have hσt : ∀ t, |t - t₀| < min (t₀ - u) (v - t₀) → ∀ᶠ s in 𝓝 t, σ (T.comp κ s).2.2 = s := by
    intro t ht
    have h1 := abs_lt.1 (ht.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (ht.trans_le (min_le_right _ _))
    filter_upwards [Ioo_mem_nhds (a := u) (b := v) (by linarith [h1.1]) (by linarith [h2.2])]
      with s hs using hσh s (Ioo_subset_Icc_self hs)
  constructor
  · intro w hw
    obtain ⟨κ', t, ht, e⟩ := T.mem_jets_iff_comp.1 hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, n, hn, ht'⟩ := hp κ' t (by rcases κ' with i | k; exacts [ht, mem_univ t]) rfl
    obtain ⟨e₁, e₂⟩ := T.comp_sub_int κ' t hn
    rw [← e₁, ← e₂]
    have h0 := hσt _ ht'
    refine ⟨Prod.ext rfl (by simp only [h0.self_of_nhds]), ?_⟩
    have h1 := ((hg.differentiable (by simp) (T.comp κ' (t - n)).2.2).hasDerivAt).scomp (t - n)
      (hh.differentiable (by simp) (t - n)).hasDerivAt
    rw [T.deriv_comp_height] at h1
    have h2 := (h1.congr_of_eventuallyEq (h0.mono fun s hs => congrArg (T.comp κ') hs.symm)).deriv
    refine Prod.ext (mul_one _).symm ?_
    rw [hγ']
    conv_lhs => rw [h2, map_smul]
    rfl
  · intro ν hν
    obtain ⟨κ', t, ht, e⟩ := T.mem_framing_iff_comp.1 hν
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, n, hn, ht'⟩ := hp κ' t ht rfl
    rw [← (T.comp_sub_int κ' t hn).1, ← T.compFrame_sub_int κ' t hn]
    refine Prod.ext (by simp [RibbonGraphB.discCoords]) ?_
    simp only [(hσt _ ht').self_of_nhds]
    exact (add_sub_cancel _ _).symm

/-- **Vertical strands.**  If the points of a framed tangle at given regular levels lie in the plane
`y = 0`, an isotopy of the box makes the tangle vertical near these levels and turns the horizontal
part of its framing to `(0, -1)`.  It keeps disks in these levels whose boundaries miss the
tangle. -/
theorem exists_framedCarries_vertical {T : FramedTangleB a c} {H x r : Fin m → ℝ}
    (hH : Injective H) (hHI : ∀ i, H i ∈ Ioo 0 T.height)
    (hreg : ∀ i, ∀ j ∈ T.jets, j.1.2.2 = H i →
      j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 ∧ |j.1.1 - x i| ≠ r i) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T₁ : FramedTangleB a c),
      Carries Θ T.toTangleB T₁.toTangleB ∧ T₁.framing = pushPair (Θ 1) '' T.framing ∧
      ∀ i, Θ 1 '' ((fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i)) =
          (fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i) ∧
        T₁.toTangleB.IsVerticalAt (H i) ∧ (∀ p ∈ T₁.carrier, p.2.2 = H i → |p.1 - x i| ≠ r i) ∧
        ∃ δ > 0, ∀ q ∈ T₁.framing, |q.1.2.2 - H i| < δ → q.2.1 = 0 ∧ q.2.2.1 = -1 := by
  let S : Set (ℝ × ℝ × ℝ) := ⋃ i, Prod.fst '' {j | j ∈ T.jets ∧ j.1.2.2 = H i}
  have hS : S.Finite := finite_iUnion fun i => (T.finite_jets_height_eq fun κ t ht hz => ⟨0, by
    rw [zero_add, iteratedDeriv_one, T.deriv_comp_height]
    exact (hreg i _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) hz).1⟩).image _
  have := hS.to_subtype
  have hSj : ∀ p : S, ∃ i, ∃ j ∈ T.jets, j.1.2.2 = H i ∧ j.1 = p := fun p => by
    obtain ⟨i, j, ⟨hj, hz⟩, h⟩ := mem_iUnion.1 p.2
    exact ⟨i, j, hj, hz, h⟩
  choose i₀ j₀ hj₀ hj₀z hj₀p using hSj
  choose γ υ hγ hυ hγυ using fun p => exists_graph T (hj₀ p) (hreg _ _ (hj₀ p) (hj₀z p)).1
  have hpγ : ∀ p : S, discCoords.symm (p : ℝ × ℝ × ℝ) = (H (i₀ p), γ p (H (i₀ p))) := fun p => by
    have h := ((hγυ p).self_of_nhds.1 (j₀ p).2 (hj₀ p)).1
    rwa [hj₀z p, hj₀p p] at h
  have hυ0 : ∀ p, υ p (H (i₀ p)) ≠ 0 := fun p h0 => by
    obtain ⟨κ, t, ht, e⟩ := T.mem_jets_iff_comp.1 (hj₀ p)
    have hν : ((j₀ p).1, T.compFrame κ t) ∈ T.framing :=
      T.mem_framing_iff_comp.2 ⟨κ, t, by rcases κ with i | k; exacts [ht, mem_univ t], by rw [e]⟩
    have h1 := (hγυ p).self_of_nhds.2 _ hν
    have h2 := ((hγυ p).self_of_nhds.1 (j₀ p).2 (hj₀ p)).2
    have h3 := (hreg _ _ (hj₀ p) (hj₀z p)).1
    rw [hj₀z p] at h1 h2
    refine T.ne_smul_of_mem_framing hν (T.jets_subset_orientedCarrier (hj₀ p))
      ((T.compFrame κ t).2.2 / (j₀ p).2.2.2) (discCoords.symm.injective ?_)
    rw [map_smul, h1, h2, h0, smul_smul, div_mul_cancel₀ _ h3]
    simp
  -- disjoint neighbourhoods of the points, which meet no other level and no boundary of a disk
  let N : S → Set (ℝ × ℂ) := fun p => {q | (∀ k, q.1 = H k → k = i₀ p) ∧
    0 < (dist q.2 (x (i₀ p)) - r (i₀ p)) * (dist (γ p (H (i₀ p))) (x (i₀ p)) - r (i₀ p))}
  have hN : ∀ p, IsOpen (N p) := fun p => by
    have h1 : IsOpen {q : ℝ × ℂ | ∀ k, q.1 = H k → k = i₀ p} := by
      rw [ofPred_forall]
      refine isOpen_iInter_of_finite fun k => ?_
      by_cases h : k = i₀ p
      · simp [h]
      · simp only [h, imp_false]
        exact isOpen_ne_fun continuous_fst continuous_const
    exact h1.inter (isOpen_lt continuous_const
      (((continuous_snd.dist continuous_const).sub continuous_const).mul continuous_const))
  have hpN : ∀ p : S, discCoords.symm (p : ℝ × ℝ × ℝ) ∈ N p := fun p => by
    obtain ⟨-, h1, h2⟩ := hreg _ _ (hj₀ p) (hj₀z p)
    rw [hpγ p]
    refine ⟨fun k h => hH h.symm, mul_self_pos.2 (sub_ne_zero.2 ?_)⟩
    rw [hj₀p p] at h1 h2
    have h3 : γ p (H (i₀ p)) = ⟨(p : ℝ × ℝ × ℝ).1, (p : ℝ × ℝ × ℝ).2.1⟩ :=
      (congrArg Prod.snd (hpγ p)).symm
    rwa [h3, Complex.dist_of_im_eq (h1.trans (Complex.ofReal_im _).symm), Real.dist_eq,
      Complex.ofReal_re]
  obtain ⟨U, hU, hUd⟩ := exists_isOpen_disjoint
    (K := fun p : S => {discCoords.symm (p : ℝ × ℝ × ℝ)})
    ((isOpen_openBox T.width T.height).preimage discCoords.continuous) (fun _ => isClosed_singleton)
    (fun _ => singleton_nonempty _)
    (fun p q hpq => disjoint_singleton.2 fun h => hpq (Subtype.ext (discCoords.symm.injective h)))
    (fun p => by
      refine singleton_subset_iff.2 ?_
      rw [mem_preimage, discCoords.apply_symm_apply, ← hj₀p p]
      exact mem_openBox_of_mem_jets (hj₀ p) (hj₀z p ▸ hHI _))
  choose Θ' hΘ' hΘ'z hΘ'γ using fun p => exists_isSupportedFamily_strand (hγ p) (hυ p) (hυ0 p)
    ((hU p).1.inter (hN p)) (hpγ p ▸ ⟨singleton_subset_iff.1 (hU p).2.1, hpN p⟩)
  obtain ⟨Θ₀, hΘ₀, hΘ₀O⟩ := exists_supportedFamily_iUnion (fun p q hpq =>
    (hUd hpq).mono inter_subset_left inter_subset_left) hΘ'
  -- the levels and the disks are kept
  have hdisk : ∀ i q, ((Θ₀ 1 q).1 = H i ↔ q.1 = H i) ∧
      (q.1 = H i → (dist (Θ₀ 1 q).2 (x i) ≤ r i ↔ dist q.2 (x i) ≤ r i)) := fun i q => by
    by_cases hq : ∃ p, q ∈ U p ∩ N p
    · obtain ⟨p, hp⟩ := hq
      have hp' := (hΘ' p).mapsTo 1 hp
      rw [hΘ₀O p 1 q hp]
      by_cases hi : i = i₀ p
      · subst hi
        refine ⟨hΘ'z p 1 q, fun _ => ?_⟩
        have h1 := hp.2.2
        have h2 := hp'.2.2
        rcases lt_or_ge 0 (dist (γ p (H (i₀ p))) (x (i₀ p)) - r (i₀ p)) with h | h
        · exact iff_of_false (not_le.2 (sub_pos.1 ((mul_pos_iff_of_pos_right h).1 h2)))
            (not_le.2 (sub_pos.1 ((mul_pos_iff_of_pos_right h).1 h1)))
        · exact iff_of_true (sub_nonpos.1 (neg_of_mul_pos_left h2 h).le)
            (sub_nonpos.1 (neg_of_mul_pos_left h1 h).le)
      · exact ⟨iff_of_false (fun h => hi (hp'.2.1 i h)) fun h => hi (hp.2.1 i h),
          fun h => absurd (hp.2.1 i h) hi⟩
    · rw [hΘ₀.eq_of_notMem 1 fun h => hq (mem_iUnion.1 h)]
      exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  have hpU : ∀ p : S, discCoords.symm (p : ℝ × ℝ × ℝ) ∈ U p ∩ N p := fun p =>
    ⟨singleton_subset_iff.1 (hU p).2.1, hpN p⟩
  have hfix : ∀ p : S, Θ₀ 1 (discCoords.symm (p : ℝ × ℝ × ℝ)) = discCoords.symm (p : ℝ × ℝ × ℝ) :=
    fun p => by
      rw [hΘ₀O p 1 _ (hpU p), hpγ p]
      exact ((hΘ'γ p).self_of_nhds rfl).1
  let Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => discCoords (Θ₀ t (discCoords.symm y))
  have hΘ : IsSupportedFamily (openBox T.width T.height) Θ :=
    (isSupportedFamily_conj discCoords hΘ₀).mono (image_subset_iff.2
      (iUnion_subset fun p => inter_subset_left.trans (hU p).2.2))
  have hΘd : ∀ y v, fderiv ℝ (Θ 1) y v =
      discCoords (fderiv ℝ (Θ₀ 1) (discCoords.symm y) (discCoords.symm v)) := fun y v =>
    DFunLike.congr_fun (discCoords.hasFDerivAt.comp y
      (((hΘ₀.contDiff 1).differentiable (by simp) (discCoords.symm y)).hasFDerivAt.comp y
        discCoords.symm.hasFDerivAt)).fderiv v
  obtain ⟨T₁, hT₁, hf₁⟩ := exists_framedCarries (T := T) hΘ
  -- the image is vertical near the points at the levels
  let P : ℝ × ℝ × ℝ → Prop := fun y => ∀ v, (y, v) ∈ T.jets → (Θ 1 y).2.1 = 0 ∧
    (fderiv ℝ (Θ 1) y v).1 = 0 ∧ (fderiv ℝ (Θ 1) y v).2.1 = 0 ∧ ∀ ν, (y, ν) ∈ T.framing →
      (fderiv ℝ (Θ 1) y ν).1 = 0 ∧ (fderiv ℝ (Θ 1) y ν).2.1 = -1
  have hP : ∀ p : S, ∀ᶠ y in 𝓝 (p : ℝ × ℝ × ℝ), P y := fun p => by
    have h1 := discCoords.symm.continuous.continuousAt.eventually (hpγ p ▸ hΘ'γ p)
    have h2 := discCoords.symm.continuous.continuousAt.eventually
      (((hU p).1.inter (hN p)).mem_nhds (hpU p))
    filter_upwards [h1, h2, hj₀p p ▸ hγυ p] with y hy1 hy2 hy3 v hv
    obtain ⟨e1, e2⟩ := hy3.1 v hv
    obtain ⟨e3, e4, e5⟩ := hy1 (by rw [e1])
    have e6 : fderiv ℝ (Θ₀ 1) (discCoords.symm y) = fderiv ℝ (Θ' p 1) (discCoords.symm y) :=
      EventuallyEq.fderiv_eq (eventually_of_mem (((hU p).1.inter (hN p)).mem_nhds hy2)
        fun q hq => hΘ₀O p 1 q hq)
    have e7 : (γ p (H (i₀ p))).im = 0 := (congrArg (fun q => q.2.im) (hpγ p)).symm.trans (by
      have h := (hreg _ _ (hj₀ p) (hj₀z p)).2.1
      rwa [hj₀p p] at h)
    have e8 : fderiv ℝ (Θ 1) y v = (0, 0, v.2.2) := by
      rw [hΘd, e2, e6, map_smul]
      exact (congrArg (fun w => discCoords (v.2.2 • w)) e4).trans
        (by simp [RibbonGraphB.discCoords_apply])
    refine ⟨?_, by rw [e8], by rw [e8], fun ν hν => ?_⟩
    · simp only [Θ]
      rw [hΘ₀O p 1 _ hy2, e3]
      exact e7
    · have e9 : fderiv ℝ (Θ 1) y ν = (0, -1, ν.2.2) := by
        rw [hΘd, hy3.2 ν hν, e6, map_add, map_smul]
        exact (congrArg₂ (fun w w' => discCoords (ν.2.2 • w + w')) e4 e5).trans
          (by simp [RibbonGraphB.discCoords_apply])
      rw [e9]
      exact ⟨rfl, rfl⟩
  have hlevel : ∀ i, ∀ j ∈ T.jets, (Θ 1 j.1).2.2 = H i → ∃ p : S, j.1 = p ∧ j.1.2.2 = H i :=
    fun i j hj hz => by
      have h := (hdisk i (discCoords.symm j.1)).1.1 hz
      exact ⟨⟨j.1, mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hj, h⟩⟩⟩, rfl, h⟩
  have hδ : ∀ i, ∃ δ > 0, ∀ j ∈ T.jets, |(Θ 1 j.1).2.2 - H i| < δ → P j.1 := fun i => by
    have hPo : IsOpen {y | ∀ᶠ y' in 𝓝 y, P y'} := isOpen_setOfPred_eventually_nhds
    obtain ⟨δ, hδ, hfar⟩ := exists_pos_forall_le_abs_sub (ζ := H i)
      ((isCompact_jets T.toTangleB).diff (hPo.preimage continuous_fst))
      (f := fun q => (Θ 1 q.1).2.2)
      (((hΘ.contDiff 1).continuous.comp continuous_fst).snd.snd.continuousOn) (by
        rintro q ⟨hq, hqU⟩ hz
        obtain ⟨p, hp, -⟩ := hlevel i q hq hz
        exact hqU (show ∀ᶠ y in 𝓝 q.1, P y from hp ▸ hP p))
    refine ⟨δ, hδ, fun j hj hz => ?_⟩
    by_contra h
    exact absurd (hfar j ⟨hj, fun h' => h (Eventually.self_of_nhds h')⟩) (not_le.2 hz)
  refine ⟨Θ, T₁, hT₁, hf₁, fun i => ⟨?_, ?_, fun p hp hz => ?_, ?_⟩⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hdisk i (H i, u)
      refine ⟨_, (h2 rfl).2 hu, ?_⟩
      simp only [Θ, discCoords.symm_apply_apply]
      exact congrArg discCoords (Prod.ext (h1.2 rfl).symm rfl)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq⟩ := (hΘ₀.bijective 1).2 (H i, u)
      obtain ⟨h1, h2⟩ := hdisk i q
      rw [hq] at h1 h2
      have h3 := h1.1 rfl
      refine ⟨_, mem_image_of_mem _ ((h2 h3).1 hu), ?_⟩
      simp only [Θ, discCoords.symm_apply_apply, ← h3, Prod.mk.eta, hq]
  · obtain ⟨δ, hδ, h⟩ := hδ i
    refine ⟨δ, hδ, fun j hj hz => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hT₁.mem_jets_iff.1 hj
    obtain ⟨h1, h2, h3, -⟩ := h q hq hz q.2 hq
    exact ⟨h1, h2, h3⟩
  · rw [T₁.carrier_eq_image_jets] at hp
    obtain ⟨_, hj, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hT₁.mem_jets_iff.1 hj
    obtain ⟨p, hp, hz'⟩ := hlevel i q hq hz
    have e : Θ 1 q.1 = q.1 := by
      simp only [Θ, hp, hfix, discCoords.apply_symm_apply]
    simp only [e]
    exact (hreg i q hq hz').2.2
  · obtain ⟨δ, hδ, h⟩ := hδ i
    refine ⟨δ, hδ, fun q' hq' hz => ?_⟩
    rw [hf₁] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨j, hj, e, -⟩ := T.exists_mem_jets_of_mem_framing hq
    have h1 := (h j hj (by rwa [e]) j.2 hj).2.2.2 q.2 (by rwa [e])
    rwa [e] at h1

end Kirby

end
