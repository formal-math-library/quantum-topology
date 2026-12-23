/-
The first pieces of the two standard cobordisms in the join.
-/
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.FurtherNotions.KirbySlide.ImplantedIsotopy
import Canon.Lemmas.FurtherProofs.Excision.OtherIsotopy
import Canon.Lemmas.FurtherProofs.Excision.StraightBody
import Canon.Lemmas.FurtherProofs.Excision.TorusIsotopy
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Halves
import Canon.Lemmas.Tangle.Reparam

/-!
# The first pieces of the standard cobordisms in the join

The standard cobordisms of an excision along tori and of the one back are the halves of a join.  Off
the tori the join is the line times the first manifold.  There the first pieces of both cobordisms
are, up to an isotopy, the products which are given by the times.

## Main result

* `FarTopology.Excision.TorusExcision.exists_isotopy_join`: **the isotopy.**
-/

open scoped Manifold ContDiff
open Set FurtherProofs.Orbifold.Join
open TangleB (IsIncrDiffeo)

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  {S' : D.symm.StandardCobordism}

/-- A change of the time which is the identity at early and at late times is onto. -/
private theorem isIncrDiffeo_of_eq {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hd : ∀ s, 0 < deriv γ s)
    (h1 : ∀ s, 1 ≤ |s| → γ s = s) : IsIncrDiffeo γ := by
  refine ⟨hγ, hd, hγ.continuous.surjective (Filter.tendsto_id.congr' ?_)
    (Filter.tendsto_id.congr' ?_)⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with s hs
      using (h1 s (hs.trans (le_abs_self s))).symm
  · filter_upwards [Filter.eventually_le_atBot (-1)] with s hs
      using (h1 s ((le_neg_of_le_neg hs).trans (neg_le_abs s))).symm

/-- Two changes of the time, one after the other. -/
private theorem comp_time {f β : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ s, 0 < deriv f s)
    (hβ : IsIncrDiffeo β) : ContDiff ℝ ∞ (f ∘ β) ∧ (∀ s, 0 < deriv (f ∘ β) s) ∧
      range (f ∘ β) = range f := by
  refine ⟨hf.comp hβ.contDiff, fun s => ?_, hβ.surjective.range_comp f⟩
  rw [deriv_comp s (hf.differentiable (by simp) _) (hβ.contDiff.differentiable (by simp) _)]
  exact mul_pos (hfd _) (hβ.deriv_pos s)

/-- A bijection which keeps the points of a set does not bring others into it. -/
private theorem apply_notMem {α : Type*} {A : Set α} (f : α ≃ α) (hf : ∀ x ∈ A, f x = x) {x : α}
    (hx : x ∉ A) : f x ∉ A :=
  fun h => hx (f.injective (hf _ h) ▸ h)

/-- Changes of the time are local diffeomorphisms. -/
private theorem isLocalDiffeomorph_time {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ s, 0 < deriv f s) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := by
  obtain ⟨e, he, rfl, -, h⟩ := exists_openPartialHomeomorph_of_deriv_pos hf hd
  exact fun s => ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, hf.contMDiff.contMDiffOn,
    h.contMDiffOn⟩, he ▸ mem_univ s, fun _ _ => rfl⟩

/-- The time of an isotopy, read after a change of the time. -/
private theorem IsIsotopy.exists_time {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} (hh : D.IsIsotopy h)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hd : ∀ s, 0 < deriv μ s) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t ≤ μ 0, a t ≤ 0) ∧ (∀ t, μ 1 ≤ t → 1 ≤ a t) ∧
      ∀ s, h (a (μ s)) = h s := by
  obtain ⟨g, hg, hgμ⟩ := IsIncrDiffeo.exists_extension zero_le_one isOpen_univ (subset_univ _)
    hμ.contDiffOn fun t _ => hd t
  have hm := hg.invFun.strictMono.monotone
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.invFun g (μ s) = s := by
    rw [← hgμ hs, hg.invFun_apply]
  have h0 (t : ℝ) (ht : t ≤ μ 0) : Function.invFun g t ≤ 0 :=
    (hm ht).trans_eq (hi (left_mem_Icc.2 zero_le_one))
  have h1 (t : ℝ) (ht : μ 1 ≤ t) : 1 ≤ Function.invFun g t :=
    (hi (right_mem_Icc.2 zero_le_one)).symm.trans_le (hm ht)
  have hμ' := (strictMono_of_deriv_pos hd).monotone
  refine ⟨Function.invFun g, hg.invFun.contDiff, h0, h1, fun s => ?_⟩
  obtain hs | hs := le_total s 0
  · ext p
    rw [hh.apply_of_nonpos s hs, hh.apply_of_nonpos _ (h0 _ (hμ' hs))]
  obtain hs' | hs' := le_total 1 s
  · rw [hh.eq_of_one_le s hs', hh.eq_of_one_le _ (h1 _ (hμ' hs'))]
  · rw [hi ⟨hs, hs'⟩]

/-- The products which are given by the times `a` and `b` are isotopic. -/
private theorem IsIsotopy.exists_product {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} (hh : D.IsIsotopy h)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {r : ℝ}
    (hr : ∀ t, r < |t| → a t ≤ 0 ∧ b t ≤ 0 ∨ 1 ≤ a t ∧ 1 ≤ b t) :
    ∃ G : ℝ → (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y),
      Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) G ∧
        (∀ s q, (∀ t, h t q.2 = q.2) → G s q = q) ∧
          ∀ t y, G 1 (t, h (b t) y) = (t, h (a t) y) := by
  let c (p : ℝ × ℝ) : ℝ := b p.2 + Real.smoothTransition p.1 * (a p.2 - b p.2)
  have hb' : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 := hb.comp contDiff_snd
  have hc : ContDiff ℝ ∞ c := hb'.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((ha.sub hb).comp contDiff_snd))
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => (h q.1).symm q.2 :=
    fun _ => Manifold.contMDiffAt_symm_family hh.contMDiff BoundarylessManifold.isInteriorPoint
  have hs {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × ℝ × X.Y => (p.2.1, h (u (p.1, p.2.1)) ((h (v (p.1, p.2.1))).symm p.2.2)) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ × X.Y => (p.1, p.2.1) :=
      contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
    exact (contMDiff_fst.comp contMDiff_snd).prodMk (hh.contMDiff.comp
      ((hu.contMDiff.comp h1).prodMk (hi.comp
        ((hv.contMDiff.comp h1).prodMk (contMDiff_snd.comp contMDiff_snd)))))
  let G (s : ℝ) : (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y) :=
    { toFun := fun q => (q.1, h (c (s, q.1)) ((h (b q.1)).symm q.2))
      invFun := fun q => (q.1, h (b q.1) ((h (c (s, q.1))).symm q.2))
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := (hs hc hb').comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hs hb' hc).comp (contMDiff_const.prodMk contMDiff_id) }
  have hG (s : ℝ) (q : ℝ × X.Y) (hq : h (c (s, q.1)) = h (b q.1)) : G s q = q :=
    Prod.ext rfl ((DFunLike.congr_fun hq _).trans ((h (b q.1)).apply_symm_apply q.2))
  refine ⟨G, ⟨hs hc hb', Diffeomorph.ext fun q => hG 0 q (by simp [c]), Icc (-r) r ×ˢ univ,
    isCompact_Icc.prod isCompact_univ, fun s q hq => hG s q ?_⟩, fun s q hq => ?_, fun t y => ?_⟩
  · have h2 : r < |q.1| := by
      by_contra! h2
      exact hq ⟨abs_le.1 h2, trivial⟩
    have h3 := Real.smoothTransition.nonneg s
    have h4 := Real.smoothTransition.le_one s
    obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ := hr _ h2
    · have h7 : c (s, q.1) ≤ 0 := by
        simp only [c]
        nlinarith
      ext p
      rw [hh.apply_of_nonpos _ h7, hh.apply_of_nonpos _ h6]
    · have h7 : 1 ≤ c (s, q.1) := by
        simp only [c]
        nlinarith
      rw [hh.eq_of_one_le _ h7, hh.eq_of_one_le _ h6]
  · have h2 : (h (b q.1)).symm q.2 = q.2 := (h _).toEquiv.symm_apply_eq.2 (hq _).symm
    exact Prod.ext rfl ((congrArg _ h2).trans (hq _))
  · show (t, h (c (1, t)) ((h (b t)).symm (h (b t) y))) = (t, h (a t) y)
    rw [Diffeomorph.symm_apply_apply]
    simp [c]

/-- **The first pieces of both standard cobordisms** in the join, off the tori: they are products,
up to an isotopy. -/
theorem exists_isotopy_join {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {h' : ℝ → X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Y}
    (hh : D.IsIsotopy h) (hD : ∀ t, ∀ y ∉ D.tori, h' t (D.cut (h t y)) = D.cut y) {Ψ : X.Y ≃ X'.Y}
    (hΨ : ∀ y ∉ D.tori, Ψ (h 1 y) = D.cut y) {j : ℝ × X.Y → S.W} {j' : ℝ × X'.Y → S'.W}
    (hj : S.IsMoved (fun t => h t) j) (hj' : S'.IsMoved (fun t => h' t) j') {τ τ' : ℝ → ℝ}
    (hτ : IsClock τ) (hτ' : IsClock τ') {Z : Type*} {i : ℝ × X.Y → Z} {e : S.W → Z} {e' : S'.W → Z}
    (he : ∀ q : ℝ × X.Y, q.2 ∉ D.tori → e (j q) = i (τ q.1, q.2))
    (he' : ∀ q : ℝ × X'.Y, q.2 ∉ D.symm.tori → e' (j' q) = i (-τ' (-q.1), Ψ.symm q.2)) :
    ∃ (Θ : ℝ → (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)) (V : Set X.Y)
      (μ μ' : ℝ → ℝ) (ε : ℝ), Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ ∧
        IsOpen V ∧ D.tori ⊆ V ∧ (∀ s q, q.2 ∈ X.link ∪ V → Θ s q = q) ∧
        (0 < ε ∧ ∀ t y, |t| < ε → Θ 1 (t, y) = (t, h 1 y)) ∧
        (ContDiff ℝ ∞ μ ∧ (∀ s, 0 < deriv μ s) ∧ range μ = Iio 0) ∧
        (ContDiff ℝ ∞ μ' ∧ (∀ s, 0 < deriv μ' s) ∧ range μ' = Ioi 0) ∧
        (∀ s, ∀ y ∉ D.tori, e (S.body (s, y)) = i (Θ 1 (μ s, y))) ∧
          ∀ s, ∀ y ∉ D.tori, e' (S'.body (s, D.cut y)) = i (Θ 1 (μ' s, y)) := by
  obtain ⟨ψ, V, γ, hψ, hV, hDV, hψV, hγ, hγd, hγ1, hj⟩ := hj
  obtain ⟨ψ', V', γ', hψ', hV', hDV', hψV', hγ', hγd', hγ1', hj'⟩ := hj'
  obtain ⟨U, hU, hDU, hhU⟩ := hh.exists_isOpen
  have hβ := isIncrDiffeo_of_eq hγ hγd hγ1
  have hβ' := isIncrDiffeo_of_eq hγ' hγd' hγ1'
  obtain ⟨μ, hμ, hμe⟩ : ∃ μ, (ContDiff ℝ ∞ μ ∧ (∀ s, 0 < deriv μ s) ∧ range μ = Iio 0) ∧
      ∀ s, μ s = τ (Function.invFun γ s) :=
    ⟨_, hτ.range_eq ▸ comp_time hτ.contDiff hτ.deriv_pos hβ.invFun, fun _ => rfl⟩
  obtain ⟨μ', hμ', hμe'⟩ : ∃ μ, (ContDiff ℝ ∞ μ ∧ (∀ s, 0 < deriv μ s) ∧ range μ = Ioi 0) ∧
      ∀ s, μ s = -τ' (-Function.invFun γ' s) :=
    ⟨_, hτ'.neg.2.2 ▸ comp_time hτ'.neg.1 hτ'.neg.2.1 hβ'.invFun, fun _ => rfl⟩
  have hμm := strictMono_of_deriv_pos hμ.2.1
  have hμm' := strictMono_of_deriv_pos hμ'.2.1
  have hμ0 (s) : μ s < 0 := hμ.2.2.le ⟨s, rfl⟩
  have hμ0' (s) : 0 < μ' s := hμ'.2.2.le ⟨s, rfl⟩
  obtain ⟨a, ha, ha0, ha1, haμ⟩ := hh.exists_time hμ.1 hμ.2.1
  obtain ⟨b, hb, hb0, hb1, hbμ⟩ := hh.exists_time hμ'.1 hμ'.2.1
  -- the isotopies of both pieces, and the one of products
  let Q (q : ℝ × X.Y) : ℝ × X.Y := (μ q.1, q.2)
  let Q' (q : ℝ × X'.Y) : ℝ × X.Y := (μ' q.1, D.uncut q.2)
  obtain ⟨Φ, hΦ, hΦQ, hΦf⟩ := hψ.exists_carried (q := Q) isOpen_univ
    (fun q _ => (isLocalDiffeomorph_time hμ.1 hμ.2.1 q.1).prodMap
      ((Diffeomorph.refl (𝓡 3) X.Y ∞).isLocalDiffeomorph q.2))
    (fun q _ q' _ h => Prod.ext (hμm.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))
    isClosed_univ subset_rfl fun t z hz => absurd trivial hz
  obtain ⟨Φ', hΦ', hΦQ', hΦf'⟩ := hψ'.exists_carried (q := Q') (W := univ ×ˢ D.symm.toriᶜ)
    (C := univ ×ˢ V'ᶜ) (isOpen_univ.prod (isClosed_tori D.symm).isOpen_compl)
    (fun q hq => (isLocalDiffeomorph_time hμ'.1 hμ'.2.1 q.1).prodMap
      (D.symm.isLocalDiffeomorphAt_cut hq.2))
    (fun q hq q' hq' h => Prod.ext (hμm'.injective (congrArg Prod.fst h)) (by
      rw [← D.cut_uncut _ hq.2, ← D.cut_uncut _ hq'.2]
      exact congrArg (fun p => D.cut p.2) h))
    (isClosed_univ.prod hV'.isClosed_compl) (prod_mono subset_rfl (compl_subset_compl.2 hDV'))
    fun t q hq => hψV' t q (.inr (by_contra fun h => hq ⟨trivial, h⟩))
  obtain ⟨G, hG, hGf, hG1⟩ := hh.exists_product ha hb (r := max (-μ 0) (μ' 1)) fun t ht => by
    obtain ht | ht := lt_abs.1 ht
    · have h1 := (max_lt_iff.1 ht).2.le
      exact .inr ⟨ha1 t (((hμ0 1).trans (hμ0' 1)).le.trans h1), hb1 t h1⟩
    · have h1 := (lt_neg.1 (max_lt_iff.1 ht).1).le
      rw [neg_neg] at h1
      exact .inl ⟨ha0 t h1, hb0 t (h1.trans ((hμ0 0).trans (hμ0' 0)).le)⟩
  obtain ⟨K, hK, hψK⟩ := hψ.2.2
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨K', hK', hψK'⟩ := hψ'.2.2
  obtain ⟨R', hR'⟩ := hK'.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨fun s => ((Φ s).trans (Φ' s)).trans (G s), V ∩ (D.tori ∪ D.cut ⁻¹' V') ∩ U, μ, μ',
    min (-μ (max R 1)) (μ' (-max R' 0)), FurtherNotions.isCompactlySupportedIsotopy_trans
      (FurtherNotions.isCompactlySupportedIsotopy_trans hΦ hΦ') hG,
    (hV.inter (D.symm.isOpen_around hV' hDV')).inter hU, fun y hy => ⟨⟨hDV hy, .inl hy⟩, hDU hy⟩,
    fun s q hq => ?_, ⟨lt_min (neg_pos.2 (hμ0 _)) (hμ0' _), fun t y ht => ?_⟩, hμ, hμ',
    fun s y hy => ?_, fun s y hy => ?_⟩
  · have h1 : Φ s q = q := hΦf s q fun z _ hz => by
      subst hz
      exact hψV s z (hq.imp .inl fun h => h.1.1)
    have h2 : Φ' s q = q := hΦf' s q fun z hz hzq => by
      subst hzq
      refine hψV' s z (hq.imp (fun h => .inl ((cut_mem_link_iff D.symm hz.2).1 h)) fun h => ?_)
      have h3 : D.cut (D.uncut z.2) ∈ V' := h.1.2.resolve_left (D.mapsTo_uncut hz.2)
      rwa [D.cut_uncut _ hz.2] at h3
    have h3 : G s q = q := hGf s q fun t => hhU t q.2 (hq.imp .inl fun h => h.2)
    show G s (Φ' s (Φ s q)) = q
    rw [h1, h2, h3]
  · have ht1 : μ (max R 1) < t := neg_lt_neg_iff.1 ((neg_le_abs t).trans_lt (lt_min_iff.1 ht).1)
    have ht2 : t < μ' (-max R' 0) := (le_abs_self t).trans_lt (lt_min_iff.1 ht).2
    have h1 : Φ 1 (t, y) = (t, y) := hΦf 1 _ fun z _ hz => hψK 1 z fun hzK => by
      have h2 : max R 1 < z.1 := hμm.lt_iff_lt.1 (ht1.trans_eq (congrArg Prod.fst hz).symm)
      exact ((le_abs_self z.1).trans (hR z hzK)).not_gt ((le_max_left _ _).trans_lt h2)
    have h2 : Φ' 1 (t, y) = (t, y) := hΦf' 1 _ fun z _ hz => hψK' 1 z fun hzK => by
      have h2 : z.1 < -max R' 0 := hμm'.lt_iff_lt.1 ((congrArg Prod.fst hz).trans_lt ht2)
      exact ((neg_le_abs z.1).trans (hR' z hzK)).not_gt ((le_max_left _ _).trans_lt (lt_neg.1 h2))
    have h3 : b t ≤ 0 := hb0 t (ht2.le.trans (hμm'.monotone (neg_nonpos.2 (le_max_right _ _))))
    have h4 : 1 ≤ a t := ha1 t ((hμm.monotone (le_max_right _ _)).trans ht1.le)
    have h5 := hG1 t y
    rw [hh.apply_of_nonpos _ h3, hh.eq_of_one_le _ h4] at h5
    show G 1 (Φ' 1 (Φ 1 (t, y))) = _
    rw [h1, h2, h5]
  · obtain ⟨⟨σ, p⟩, hr⟩ : ∃ r, ψ 1 (s, y) = r := ⟨_, rfl⟩
    have h1 : Φ 1 (μ s, y) = (μ σ, p) := (hΦQ 1 (s, y) trivial).trans (congrArg Q hr)
    have h2 : Φ' 1 (μ σ, p) = (μ σ, p) := hΦf' 1 _ fun z _ hz =>
      absurd ((congrArg Prod.fst hz).symm.trans_gt (hμ0' z.1)) (hμ0 σ).not_gt
    have h3 := hG1 (μ σ) p
    rw [hh.apply_of_nonpos _ (hb0 _ ((hμ0 σ).trans (hμ0' 0)).le), haμ] at h3
    have h4 := hj (s, y) hy _ (hβ.apply_invFun _)
    rw [hβ.apply_invFun, hr] at h4
    have h5 : p ∉ D.tori := fun h => hr ▸ apply_notMem (A := {q : ℝ × X.Y | q.2 ∈ D.tori})
      (ψ 1).toEquiv (fun q hq => hψV 1 q (.inr (hDV hq))) (x := (s, y)) hy <| h
    show _ = i (G 1 (Φ' 1 (Φ 1 (μ s, y))))
    rw [h1, h2, h3, hμe, ← h4]
    exact he _ (apply_notMem (h σ).toEquiv (fun q hq => hhU σ q (.inr (hDU hq))) h5)
  · obtain ⟨⟨σ, p⟩, hr⟩ : ∃ r, ψ' 1 (s, D.cut y) = r := ⟨_, rfl⟩
    have hp : p ∉ D.symm.tori := fun h => hr ▸ apply_notMem
      (A := {q : ℝ × X'.Y | q.2 ∈ D.symm.tori}) (ψ' 1).toEquiv
      (fun q hq => hψV' 1 q (.inr (hDV' hq))) (x := (s, D.cut y)) (D.mapsTo_cut hy) <| h
    have h1 : Φ 1 (μ' s, y) = (μ' s, y) := hΦf 1 _ fun z _ hz =>
      absurd ((congrArg Prod.fst hz).trans_gt (hμ0' s)) (hμ0 z.1).not_gt
    have h2 : Φ' 1 (μ' s, y) = (μ' σ, D.uncut p) := by
      have h3 := (hΦQ' 1 (s, D.cut y) ⟨trivial, D.mapsTo_cut hy⟩).trans (congrArg Q' hr)
      rwa [show Q' (s, D.cut y) = (μ' s, y) from Prod.ext rfl (D.uncut_cut y hy)] at h3
    obtain ⟨z, hz : h σ z = D.uncut p⟩ := (h σ).surjective (D.uncut p)
    have hzD : z ∉ D.tori := fun h3 =>
      D.mapsTo_uncut hp (hz ▸ (hhU σ z (.inr (hDU h3))).symm ▸ h3)
    have h3 := hG1 (μ' σ) z
    rw [hbμ, hz, hh.eq_of_one_le _ (ha1 _ ((hμ0 1).trans (hμ0' σ)).le)] at h3
    have h4 := hj' (s, D.cut y) (D.mapsTo_cut hy) _ (hβ'.apply_invFun _)
    rw [hβ'.apply_invFun, hr] at h4
    have h5 : h' σ p = D.cut z := by rw [← hD σ z hzD, hz, D.cut_uncut p hp]
    show _ = i (G 1 (Φ' 1 (Φ 1 (μ' s, y))))
    rw [h1, h2, h3, hμe', ← h4]
    refine (he' _ ?_).trans ?_
    · show h' σ p ∉ D.symm.tori
      exact h5.symm ▸ D.mapsTo_cut hzD
    · show i (_, Ψ.symm (h' σ p)) = _
      rw [h5, ← hΨ z hzD, Ψ.symm_apply_apply]

end FarTopology.Excision.TorusExcision
