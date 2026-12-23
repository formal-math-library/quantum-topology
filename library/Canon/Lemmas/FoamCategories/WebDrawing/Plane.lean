import Canon.Lemmas.Checks.PlaneGraph.Turn
import Canon.Lemmas.FoamCategories.WebDrawing.Basic
import Canon.Lemmas.FoamCategories.WebDrawing.Ends

/-!
# Drawn webs are plane

A web that is drawn in the disc lies in the disc in the combinatorial sense: outside the disc its
free ends are joined to one further point, and the graph in the plane that arises satisfies Euler's
formula.

## Main results

* `FoamCat.MarkedWeb.isPlane_of_curves`, `FoamCat.MarkedWeb.IsDrawing.isPlane`
-/

open Set Filter Topology Jordan Checks.PlaneGraph

namespace FoamCat.MarkedWeb

/-- What tends to a limit along an arc from its start does so on the arc as a set. -/
theorem tendsto_nhdsWithin_image {X : Type*} {η : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hη : ContinuousOn η (Icc 0 a)) (hinj : InjOn η (Icc 0 a)) {f : ℂ → X} {l : Filter X}
    (h : Tendsto (fun t => f (η t)) (𝓝[>] 0) l) :
    Tendsto f (𝓝[η '' Icc 0 a \ {η 0}] (η 0)) l := by
  intro s hs
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h hs)
  have hδ' : 0 < min δ a := lt_min hδ ha
  have hK : IsCompact (η '' Icc (min δ a) a) :=
    isCompact_Icc.image_of_continuousOn (hη.mono (Icc_subset_Icc hδ'.le le_rfl))
  refine mem_nhdsWithin.2 ⟨_, hK.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ht, ht'⟩
    have := hinj ⟨hδ'.le.trans ht.1, ht.2⟩ (left_mem_Icc.2 ha.le) ht'
    linarith [ht.1]
  · rintro _ ⟨hq, ⟨t, ht, rfl⟩, hne⟩
    refine hsub ⟨ht.1.lt_of_ne fun h0 => hne (by rw [← h0]; rfl), ?_⟩
    by_contra hlt
    exact hq ⟨t, ⟨(min_le_left _ _).trans (not_lt.1 hlt), ht.2⟩, rfl⟩

/-- Finitely many points of the unit circle are joined outside the disc to one further point by arcs
that meet only there. -/
theorem exists_outer_arcs {X : Type*} [Finite X] {u : X → ℂ} (hu : ∀ x, ‖u x‖ = 1) :
    ∃ (p : ℂ) (S : X → Set ℂ), 1 < ‖p‖ ∧ (∀ x, IsArc (S x) p (u x)) ∧
      (∀ x, ∀ q ∈ S x, 1 ≤ ‖q‖ ∧ (‖q‖ = 1 → q = u x)) ∧
        ∀ x y, u x ≠ u y → ∀ q ∈ S x, q ∈ S y → q = p := by
  have hpi := Real.pi_pos
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, u x ≠ -c := by
    have h1 : (Ioo (0 : ℝ) 1).Infinite := Ioo_infinite zero_lt_one
    have h2 : InjOn (fun t : ℝ => -Complex.exp (t * Complex.I)) (Ioo 0 1) := by
      intro s hs t ht hst
      have h3 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := s * Complex.I) (y := t * Complex.I)
        (by simpa using by linarith [hs.1]) (by simpa using by linarith [hs.2, Real.pi_gt_three])
        (by simpa using by linarith [ht.1]) (by simpa using by linarith [ht.2, Real.pi_gt_three])
        (neg_injective hst)
      simpa using h3
    obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := (h1.image h2).exists_notMem_finite (finite_range u)
    exact ⟨_, Complex.norm_exp_ofReal_mul_I t, fun x hx => ht ⟨x, hx⟩⟩
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set w : X → ℂ := fun x => Complex.log (u x / c) with hw
  have hux : ∀ x, u x / c ≠ 0 := fun x => div_ne_zero (fun h => by simpa [h] using hu x) hc0
  have hw0 : ∀ x, (w x).re = 0 := fun x => by simp [hw, Complex.log_re, hu, hc]
  have hw1 : ∀ x, -Real.pi < (w x).im ∧ (w x).im < Real.pi := fun x => by
    refine ⟨Complex.neg_pi_lt_log_im _, (Complex.log_im_le_pi _).lt_of_ne fun h => hcu x ?_⟩
    have h1 : w x = Real.pi * Complex.I := Complex.ext (by simp [hw0]) (by simpa using h)
    have h2 := Complex.exp_log (hux x)
    change Complex.exp (w x) = _ at h2
    rw [h1, Complex.exp_pi_mul_I, eq_div_iff hc0] at h2
    rw [← h2]
    ring
  have hexp : ∀ x, c * Complex.exp (w x) = u x := fun x => by
    rw [hw, Complex.exp_log (hux x), mul_div_cancel₀ _ hc0]
  -- the points of a segment from `1` to `w x`
  have hseg : ∀ x, ∀ z ∈ segment ℝ 1 (w x), ∃ t ∈ Icc (0 : ℝ) 1, z.re = 1 - t ∧
      z.im = t * (w x).im := by
    rintro x _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, ⟨hb, by linarith⟩, ?_, by simp⟩
    simp [hw0]
    linarith
  have him : ∀ x, ∀ z ∈ segment ℝ 1 (w x), -Real.pi < z.im ∧ z.im ≤ Real.pi := by
    intro x z hz
    obtain ⟨t, ht, -, h1⟩ := hseg x z hz
    obtain ⟨h2, h3⟩ := hw1 x
    rw [h1]
    constructor <;> nlinarith [ht.1, ht.2]
  have hinj : ∀ x y, ∀ z ∈ segment ℝ 1 (w x), ∀ z' ∈ segment ℝ 1 (w y),
      c * Complex.exp z = c * Complex.exp z' → z = z' := fun x y z hz z' hz' h =>
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (him x z hz).1 (him x z hz).2 (him y z' hz').1
      (him y z' hz').2 (mul_left_cancel₀ hc0 h)
  have hnorm : ∀ z : ℂ, ‖c * Complex.exp z‖ = Real.exp z.re := fun z => by
    rw [norm_mul, hc, one_mul, Complex.norm_exp]
  refine ⟨c * Complex.exp 1, fun x => (fun z => c * Complex.exp z) '' segment ℝ 1 (w x), ?_,
    fun x => ?_, ?_, ?_⟩
  · rw [hnorm]
    simp
  · have h1 : (1 : ℂ) ≠ w x := fun h => by
      have := hw0 x
      rw [← h] at this
      simp at this
    have h2 := (isArc_segment h1).image (f := fun z => c * Complex.exp z) (by fun_prop)
      fun z hz z' hz' h => hinj x x z hz z' hz' h
    rwa [hexp] at h2
  · rintro x _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, h1, h2⟩ := hseg x z hz
    simp only [hnorm]
    refine ⟨by rw [Real.one_le_exp_iff]; linarith [ht.2], fun h => ?_⟩
    rw [Real.exp_eq_one_iff] at h
    have h3 : t = 1 := by linarith
    rw [← hexp, (Complex.ext (by rw [h, hw0]) (by rw [h2, h3, one_mul]) : z = w x)]
  · rintro x y hxy _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have h0 := hinj y x z' hz' z hz h
    subst h0
    obtain ⟨t, ht, h1, h2⟩ := hseg x _ hz
    obtain ⟨t', ht', h1', h2'⟩ := hseg y _ hz'
    have h3 : t = t' := by linarith
    subst h3
    have h4 : t = 0 := by
      by_contra hne
      refine hxy ?_
      rw [← hexp x, ← hexp y, (Complex.ext (by rw [hw0, hw0])
        (mul_left_cancel₀ hne (h2.symm.trans h2')) : w x = w y)]
    have h5 : z' = 1 := Complex.ext (by simp [h1, h4]) (by simp [h2, h4])
    simp only [h5]

variable {B : Type} {col : B → ℕ} {W : MarkedWeb B col} {γ : B ⊕ W.Inner → ℝ → ℂ}

/-- The curve of a segment, from one of its ends, is continuous. -/
theorem continuousOn_fromEnd (h : ∀ s, ContinuousOn (γ s) (Icc 0 1)) (e : W.End) :
    ContinuousOn (W.fromEnd γ e) (Icc 0 1) := by
  obtain ⟨s, _ | _⟩ := e
  · refine (h s).comp (f := fun t => 1 - t) (by fun_prop) fun t ht => ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact h s

/-- Halves of segments meet only at their ends. -/
theorem eq_of_fromEnd_eq (h : ∀ s s', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      γ s t = γ s' t' → s' = s ∧ t' = t) {e e' : W.End} {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2))
    (ht' : t' ∈ Icc (0 : ℝ) (1 / 2)) (heq : W.fromEnd γ e t = W.fromEnd γ e' t') :
    t' = t ∧ (e' = e ∨ e' = W.flipEnd e ∧ t = 1 / 2) := by
  obtain ⟨s, b⟩ := e
  obtain ⟨s', b'⟩ := e'
  obtain ⟨rfl, h1⟩ := h s s' (if b then t else 1 - t)
    (by split_ifs <;> constructor <;> linarith [ht.1, ht.2]) (if b' then t' else 1 - t')
    (by split_ifs <;> constructor <;> linarith [ht'.1, ht'.2]) heq
  cases b <;> cases b' <;> simp [flipEnd_apply] at h1 ⊢
  · exact h1
  · constructor <;> linarith [ht.2, ht'.2]
  · constructor <;> linarith [ht.2, ht'.2]
  · exact h1

/-- **Webs made of curves without crossings are plane.** The segments of the web are curves in the
disc that meet only at the vertices, and their free ends are on the circle. Where more than two ends
meet, they leave the vertex in certain directions, in the order of the web. -/
theorem isPlane_of_curves (hγ : ∀ s, ContinuousOn (γ s) (Icc 0 1))
    (hnorm : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ s t‖ < 1)
    (hcross : ∀ s s', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      γ s t = γ s' t' → s' = s ∧ t' = t)
    (hvertex : ∀ v, ∀ e ∈ W.star v, ‖W.fromEnd γ e 0‖ < 1 ∧
      ∀ e', W.fromEnd γ e' 0 = W.fromEnd γ e 0 ↔ e' ∈ W.star v)
    (hfree : ∀ e, (∀ v, e ∉ W.star v) → ‖W.fromEnd γ e 0‖ = 1 ∧
      ∀ e', W.fromEnd γ e' 0 = W.fromEnd γ e 0 → e' = e)
    (hturn : ∀ v, 2 < (W.star v).length → ∃ θ : W.End → ℝ,
      (∀ e ∈ W.star v, Tendsto
        (fun t => (W.fromEnd γ e t - W.fromEnd γ e 0) / ‖W.fromEnd γ e t - W.fromEnd γ e 0‖)
        (𝓝[>] 0) (𝓝 (Complex.exp (θ e * Complex.I)))) ∧
      (W.star v).Pairwise fun e e' => θ e < θ e' ∧ θ e' < θ e + 2 * Real.pi) : W.IsPlane := by
  classical
  have := Fintype.ofFinite W.End
  set η := W.fromEnd γ with hη
  have hinj : ∀ e, InjOn (η e) (Icc 0 (1 / 2)) := fun e t ht t' ht' heq => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rcases ht'.1.eq_or_lt with rfl | h0'
      · rfl
      · exact (eq_of_fromEnd_eq hcross ⟨h0', ht'.2⟩ ht heq.symm).1
    · exact (eq_of_fromEnd_eq hcross ⟨h0, ht.2⟩ ht' heq).1.symm
  have hcont : ∀ e, ContinuousOn (η e) (Icc 0 (1 / 2)) := fun e =>
    (continuousOn_fromEnd hγ e).mono (Icc_subset_Icc le_rfl (by norm_num))
  have harc : ∀ e, IsArc (η e '' Icc 0 (1 / 2)) (η e 0) (η e (1 / 2)) := fun e =>
    IsArc.of_Icc (by norm_num) (hcont e) (hinj e)
  have hmid : ∀ e, η (W.flipEnd e) (1 / 2) = η e (1 / 2) := by
    rintro ⟨s, _ | _⟩ <;> norm_num [hη, fromEnd, flipEnd_apply]
  have hlt : ∀ e, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ‖η e t‖ < 1 := fun e t ht =>
    hnorm _ _ (by split_ifs <;> constructor <;> linarith [ht.1, ht.2])
  -- the ends that lie at no vertex are joined to one point outside the disc
  let F : Set W.End := {e | ∀ v, e ∉ W.star v}
  have hF : ∀ e ∉ F, ∃ v, e ∈ W.star v := fun e he => by simpa [F] using he
  obtain ⟨p, S, hp, hS, hS1, hS2⟩ :=
    exists_outer_arcs (u := fun e : F => η e 0) fun e => (hfree e e.2).1
  let P : W.End → ℂ := fun e => if e ∈ F then p else η e 0
  let H : W.End → Set ℂ := fun e => {q | ∃ he : e ∈ F, q ∈ S ⟨e, he⟩} ∪ η e '' Icc 0 (1 / 2)
  have hPF : ∀ e ∈ F, P e = p := fun e he => if_pos he
  have hPF' : ∀ e ∉ F, P e = η e 0 := fun e he => if_neg he
  have hHF' : ∀ e ∉ F, H e = η e '' Icc 0 (1 / 2) := fun e he => by simp [H, he]
  -- a point outside the disc on a half is a free end
  have hout : ∀ e, ∀ t ∈ Icc (0 : ℝ) (1 / 2), 1 ≤ ‖η e t‖ → t = 0 ∧ e ∈ F := by
    intro e t ht h1
    have h2 : t = 0 := by
      by_contra h2
      exact (hlt e t ⟨ht.1.lt_of_ne' h2, ht.2⟩).not_ge h1
    refine ⟨h2, fun v hv => ?_⟩
    rw [h2] at h1
    exact (hvertex v e hv).1.not_ge h1
  have hS3 : ∀ d d', d ≠ d' → ∀ (hd : d ∈ F), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      η d' t ∉ S ⟨d, hd⟩ := by
    intro d d' hne hd t ht hq
    obtain ⟨h1, h2⟩ := hS1 ⟨d, hd⟩ _ hq
    obtain ⟨rfl, h3⟩ := hout d' t ht h1
    exact hne ((hfree d hd).2 d' (h2 (hfree d' h3).1)).symm
  have hH : ∀ e, IsArc (H e) (P e) (η e (1 / 2)) := by
    intro e
    by_cases he : e ∈ F
    · have h1 : H e = S ⟨e, he⟩ ∪ η e '' Icc 0 (1 / 2) := by simp [H, he]
      rw [h1, hPF e he]
      refine (hS ⟨e, he⟩).union (harc e) ?_
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(hS _).right_mem, (harc e).left_mem⟩)
      rintro _ ⟨hq, t, ht, rfl⟩
      rw [(hout e t ht (hS1 _ _ hq).1).1]
      rfl
    · rw [hHF' e he, hPF' e he]
      exact harc e
  have hmeet : ∀ d d', d ≠ d' → ∀ x ∈ H d, x ∈ H d' →
      x = P d ∧ x = P d' ∨ d' = W.flipEnd d ∧ x = η d (1 / 2) := by
    rintro d d' hne x (⟨hd, hx⟩ | ⟨t, ht, rfl⟩) (⟨hd', hx'⟩ | ⟨t', ht', hx'⟩)
    · have h1 : η d 0 ≠ η d' 0 := fun h1 => hne ((hfree d hd).2 d' h1.symm).symm
      rw [hPF d hd, hPF d' hd']
      exact Or.inl ((and_self _).mpr (hS2 ⟨d, hd⟩ ⟨d', hd'⟩ h1 x hx hx'))
    · exact absurd (hx' ▸ hx) (hS3 d d' hne hd t' ht')
    · exact absurd hx' (hS3 d' d hne.symm hd' t ht)
    · rcases ht.1.eq_or_lt with rfl | h0
      · rcases ht'.1.eq_or_lt with rfl | h0'
        · left
          have hdF : d ∉ F := fun hd => hne ((hfree d hd).2 d' hx').symm
          have hdF' : d' ∉ F := fun hd => hne ((hfree d' hd).2 d hx'.symm)
          rw [hPF' d hdF, hPF' d' hdF']
          exact ⟨rfl, hx'.symm⟩
        · obtain ⟨h1, -⟩ := eq_of_fromEnd_eq hcross ⟨h0', ht'.2⟩ ht hx'
          exact absurd h1 h0'.ne
      · obtain ⟨h1, rfl | ⟨h2, rfl⟩⟩ := eq_of_fromEnd_eq hcross ⟨h0, ht.2⟩ ht' hx'.symm
        · exact absurd rfl hne
        · exact Or.inr ⟨h2, rfl⟩
  have hstar : ∀ v, ∀ d ∈ W.star v, d ∉ F := fun v d hd hF => hF v hd
  have hfib : ∀ v, ∀ d ∈ W.star v, ∀ e, P e = P d ↔ e ∈ W.star v := fun v d hd e => by
    obtain ⟨h1, h2⟩ := hvertex v d hd
    rw [hPF' d (hstar v d hd)]
    by_cases he : e ∈ F
    · rw [hPF e he]
      refine ⟨fun h3 => absurd hp ?_, fun h3 => absurd he (hstar v e h3)⟩
      rw [h3]
      exact h1.not_gt
    · rw [hPF' e he]
      exact h2 e
  -- the directions at the vertices where more than two ends meet
  choose! φ hφ using hturn
  let θ : W.End → ℝ := fun e => if h : ∃ v, e ∈ W.star v then φ h.choose e else 0
  have hθ : ∀ v, ∀ e ∈ W.star v, θ e = φ v e := fun v e he => by
    have h : ∃ v, e ∈ W.star v := ⟨v, he⟩
    simp only [θ, dif_pos h, W.eq_of_mem_star h.choose_spec he]
  obtain ⟨σ, hPσ, hσ, hpot, hlist⟩ := exists_turn W.flipEnd_flipEnd W.flipEnd_ne hH hmid
    hmeet (θ := θ) (S := {e | ∃ v, e ∈ W.star v ∧ 2 < (W.star v).length}) fun d ⟨v, hv, h2⟩ => by
      rw [hHF' d (hstar v d hv), hPF' d (hstar v d hv), hθ v d hv]
      exact tendsto_nhdsWithin_image (by norm_num) (hcont d) (hinj d) ((hφ v h2).1 d hv)
  refine W.isPlane_iff.2 ⟨σ, fun v => ?_,
    fun x y hx hy => hσ x y ((hPF x hx).trans (hPF y hy).symm), hpot⟩
  by_cases h2 : 2 < (W.star v).length
  · refine hlist _ (fun d hd => ⟨v, hd, h2⟩) (hfib v) ((hφ v h2).2.imp_of_mem fun hd he h => ?_)
    rwa [hθ v _ hd, hθ v _ he]
  · have h3 := List.length_pos_iff.2 (W.outs_ne_nil v)
    have h4 := List.length_pos_iff.2 (W.ins_ne_nil v)
    obtain ⟨d, e, hde⟩ : ∃ d e, W.star v = [d, e] := List.length_eq_two.1 (by
      simp only [star, List.length_append, List.length_map, List.length_reverse] at h2 ⊢
      omega)
    have hne : d ≠ e := by simpa [hde] using W.nodup_star v
    have key : ∀ x ∈ W.star v, ∀ y ∈ W.star v, x ≠ y → (∀ z ∈ W.star v, z = x ∨ z = y) → σ x = y :=
      fun x hx y hy hxy hz => (hz _ ((hfib v x hx _).1 (hPσ x))).resolve_left fun h =>
        hxy ((hσ x y ((hfib v x hx y).2 hy).symm).eq_of_left h)
    rw [hde] at key ⊢
    simp [key d (by simp) e (by simp) hne (by simp),
      key e (by simp) d (by simp) hne.symm (by simp [or_comm])]

/-- **Drawn webs are plane.** -/
theorem IsDrawing.isPlane {θ : W.End → ℝ} (h : W.IsDrawing γ θ) : W.IsPlane :=
  isPlane_of_curves h.continuousOn h.norm_lt h.eq_of_eq h.vertex h.free fun v _ =>
    ⟨θ, h.direction v, h.order v⟩

end FoamCat.MarkedWeb
