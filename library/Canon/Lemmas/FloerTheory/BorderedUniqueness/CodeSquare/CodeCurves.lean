/-
The curves of a code read off a bordered diagram are whole.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.UpperArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.CircleWalk

/-!
# The curves of a code of a bordered diagram

Each end lies on one α-curve, loop or β-circle, and so does the arc from it.  The ends on one curve
with their arcs are a system of arcs on a circle, so going straight on reaches every crossing of
the curve.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_straight_of_isBorderedCodeAt`: the walk.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

namespace FloerTheory.BorderedUniqueness.CodeSquare

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] {S : Set M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- The curve of an end. -/
def endKey (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (d : Fin m × ZMod 4) : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) :=
  if d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2 then Sum.inl (alphaLabel p₀ low d) else Sum.inr (up d.1)

/-- The circles of a diagram by their names. -/
def keyCircle (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) :
    (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) → Circle → M :=
  Sum.elim (Sum.elim a l) b

/-- A point on the radius of an end. -/
def radiusPoint (c : Fin m → OpenPartialHomeomorph S ℂ) (d : Fin m × ZMod 4) (r : ℝ) : M :=
  (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : M)

/-- Opposite ends are on one curve. -/
theorem endKey_add_two (d : Fin m × ZMod 4) :
    endKey p₀ low up (d.1, d.2 + 2) = endKey p₀ low up d := by
  have h := (by decide : ∀ k : ZMod 4, (k + 2 = 0 ∨ k + 2 = 2) ↔ (k = 0 ∨ k = 2)) d.2
  simp only [endKey, alphaLabel, h]

/-- The four directions differ. -/
theorem I_pow_val_injective : Injective fun k : ZMod 4 => Complex.I ^ k.val := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  intro j k e
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_succ, Complex.ext_iff] at e ⊢ <;> norm_num at e

variable (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)

include h in
/-- The chart at a crossing sees two radius points as equal only if they are one. -/
theorem radiusPoint_inj {d e : Fin m × ZMod 4} (hde : d.1 = e.1) {r r' : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (hrad : radiusPoint c d r = radiusPoint c e r') : d = e ∧ r = r' := by
  obtain ⟨p, j⟩ := d
  obtain ⟨p', k⟩ := e
  simp only at hde
  subst hde
  have ht : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ∀ i : ZMod 4,
      (s : ℂ) * Complex.I ^ i.val ∈ (c p).target := fun hs i => by
    rw [(h.2.2.1 p).1]
    exact mul_I_pow_mem_ball hs i
  have e1 : (r : ℂ) * Complex.I ^ j.val = (r' : ℂ) * Complex.I ^ k.val :=
    (c p).symm.injOn (by simpa using ht hr j) (by simpa using ht hr' k) (Subtype.ext hrad)
  have er : r = r' := by
    simpa [abs_of_pos hr.1, abs_of_pos hr'.1] using congrArg norm e1
  subst er
  exact ⟨Prod.ext rfl (I_pow_val_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') e1)), rfl⟩

include h in
/-- A radius runs into its crossing. -/
theorem tendsto_radiusPoint (d : Fin m × ZMod 4) :
    Tendsto (radiusPoint c d) (𝓝[>] (0 : ℝ)) (𝓝 (pt d.1)) := by
  obtain ⟨ht, hc, -⟩ := h.2.2.1 d.1
  have h0 : (0 : ℂ) ∈ (c d.1).target := by rw [ht]; exact Metric.mem_ball_self one_pos
  have hmul : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I ^ d.2.val) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun r : ℝ => (r : ℂ) * Complex.I ^ d.2.val := by fun_prop
    simpa using this.tendsto 0
  rw [← hc]
  exact (continuous_subtype_val.tendsto _).comp (((c d.1).continuousAt_symm h0).tendsto.comp hmul)

include h in
/-- An arc leaving along an end is eventually on a short radius of it. -/
theorem eventually_radius (d : Fin m × ZMod 4) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → M} {L : Filter ℝ}
    (hq : Tendsto q L (𝓝 (pt d.1)))
    (hr : ∀ᶠ t in L, ∃ r ∈ Ioo (0 : ℝ) 1, q t = radiusPoint c d r) :
    ∀ᶠ t in L, q t ∈ radiusPoint c d '' Ioo 0 (min ρ 1) := by
  obtain ⟨ht, hc, -⟩ := h.2.2.1 d.1
  have hball : Metric.ball (0 : ℂ) (min ρ 1) ⊆ (c d.1).target := by
    rw [ht]
    exact Metric.ball_subset_ball (min_le_right _ _)
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1
    ((c d.1).isOpen_image_symm_of_subset_target Metric.isOpen_ball hball)
  have hp : pt d.1 ∈ W := by
    have : (c d.1).symm 0 ∈ (c d.1).symm '' Metric.ball 0 (min ρ 1) :=
      mem_image_of_mem _ (Metric.mem_ball_self (lt_min hρ one_pos))
    rw [← hWe] at this
    rw [← hc]
    exact this
  filter_upwards [hr, hq.eventually (hW.eventually_mem hp)] with t ⟨r, hr, e⟩ htW
  obtain ⟨z, hz, hze⟩ : (c d.1).symm (r * Complex.I ^ d.2.val) ∈
      (c d.1).symm '' Metric.ball 0 (min ρ 1) := by
    rw [← hWe]
    exact show radiusPoint c d r ∈ W by rw [← e]; exact htW
  have hz' : z = r * Complex.I ^ d.2.val := (c d.1).symm.injOn (by simpa using hball hz)
    (by simpa [ht] using mul_I_pow_mem_ball hr d.2) hze
  refine ⟨r, ⟨hr.1, ?_⟩, e.symm⟩
  simpa [hz', abs_of_pos hr.1] using hz

variable {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M} (hd : IsBorderedDiagram S a b l e₀ z₀)

include hd in
/-- The circles are embedded. -/
theorem isEmbedding_keyCircle (o : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1)) :
    IsEmbedding (keyCircle a b l o) := by
  rcases o with (i | s) | j
  exacts [(hd.lower_isEmbedding.1 i).1, (hd.lower_isEmbedding.2 s).1, (hd.upper_isEmbedding j).1]

include hd in
/-- The circles are closed. -/
theorem isClosed_keyCircle [T2Space M] (o : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1)) :
    IsClosed (range (keyCircle a b l o)) :=
  (isCompact_range (isEmbedding_keyCircle hd o).continuous).isClosed

include h hd in
/-- Two circles meet only at crossings. -/
theorem keyCircle_inter {o o' : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1)} (ho : o ≠ o') {y : M}
    (hy : y ∈ range (keyCircle a b l o)) (hy' : y ∈ range (keyCircle a b l o')) : y ∈ range pt := by
  rcases o with k | j <;> rcases o' with k' | j'
  · exact curveSet_inter_subset (b := b) h hd
      (fun e => ho (congrArg Sum.inl (Option.some.inj e))) ⟨hy, hy'⟩
  · exact curveSet_inter_subset h hd (Option.some_ne_none k) ⟨hy, mem_iUnion.2 ⟨j', hy'⟩⟩
  · exact curveSet_inter_subset h hd (Option.some_ne_none k') ⟨hy', mem_iUnion.2 ⟨j, hy⟩⟩
  · exact absurd hy' (disjoint_left.1 (hd.upper.2 fun e => ho (congrArg Sum.inr e)) hy)

variable [T2Space M]

include h hd in
/-- A short radius of an end lies on its circle. -/
theorem exists_radius (d : Fin m × ZMod 4) : ∃ ρ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) (min ρ 1),
    radiusPoint c d r ∈ range (keyCircle a b l (endKey p₀ low up d)) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), radiusPoint c d r ∈ curveSet a b l (endCurve p₀ low d) :=
    eventually_mem_curveSet h hd d (tendsto_radiusPoint h d) <| by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr using ⟨r, hr, rfl⟩
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      radiusPoint c d r ∈ range (keyCircle a b l (endKey p₀ low up d)) := by
    by_cases hα : d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2
    · rw [endKey, if_pos hα]
      rw [endCurve, if_pos hα] at hev
      exact hev
    have hp : pt d.1 ∈ range (b (up d.1)) := (h.2.1 d.1 fun e => hα (Or.inl e)).2
    have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, j ≠ up d.1 → radiusPoint c d r ∉ range (b j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = up d.1
      · exact Eventually.of_forall fun r hj' => absurd hj hj'
      · exact ((tendsto_radiusPoint h d).eventually
          ((isClosed_keyCircle hd (Sum.inr j)).isOpen_compl.eventually_mem
            fun hm => disjoint_left.1 (hd.upper.2 hj) hm hp)).mono fun r hr _ => hr
    filter_upwards [hev, hout] with r hr hr'
    rw [endCurve, if_neg hα] at hr
    rw [endKey, if_neg hα]
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show radiusPoint c d r ∈ ⋃ j, range (b j) from hr)
    by_cases e : j = up d.1
    · exact e ▸ hj
    · exact absurd hj (hr' j e)
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgood
  exact ⟨ρ, hρ, fun r hr => hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

include h hd in
/-- The crossing of an end is on its circle. -/
theorem pt_mem_keyCircle (d : Fin m × ZMod 4) :
    pt d.1 ∈ range (keyCircle a b l (endKey p₀ low up d)) := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_radius h hd d
  refine (isClosed_keyCircle hd _).mem_of_tendsto (tendsto_radiusPoint h d) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ one_pos)] with r hr using hsub r hr

include h hd in
/-- The two ends of an arc are on one circle. -/
theorem endKey_edge (d : Fin m × ZMod 4) : endKey p₀ low up (edge d) = endKey p₀ low up d := by
  have e := endCurve_edge h hd d
  simp only [endCurve] at e
  simp only [endKey]
  split_ifs at e ⊢ with h₁ h₂
  · exact congrArg Sum.inl (Option.some.inj e)
  · exact congrArg Sum.inr (up_edge h hd d (by assumption))

include h hd in
/-- An arc leaves and arrives on short radii and stays on one circle between them. -/
theorem exists_arc {ρ : Fin m × ZMod 4 → ℝ} (hρ : ∀ d, 0 < ρ d)
    (hsub : ∀ d, ∀ r ∈ Ioo (0 : ℝ) (min (ρ d) 1),
      radiusPoint c d r ∈ range (keyCircle a b l (endKey p₀ low up d))) (d : Fin m × ZMod 4) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = pt d.1 ∧ γ 1 = pt (edge d).1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range (keyCircle a b l (endKey p₀ low up d))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ range pt) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ radiusPoint c d '' Ioo 0 (min (ρ d) 1)) ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ radiusPoint c (edge d) '' Ioo 0 (min (ρ (edge d)) 1) := by
  obtain ⟨-, -, H, hH, h0, h1, hon, ⟨ε₀, hε₀, hs⟩, ⟨ε₁, hε₁, he⟩, -⟩ := h.2.2.2.2.2.1 d
  have hq : ContinuousOn (fun t => H t 0) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  have hstart : ∀ᶠ t in 𝓝[>] (0 : ℝ), H t 0 ∈ radiusPoint c d '' Ioo 0 (min (ρ d) 1) := by
    refine eventually_radius h d (hρ d) ?_ ?_
    · have ht := hq 0 (left_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h0] at ht
      exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with t ht using hs t ht
  have hstop : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      H t 0 ∈ radiusPoint c (edge d) '' Ioo 0 (min (ρ (edge d)) 1) := by
    refine eventually_radius h (edge d) (hρ _) ?_ ?_
    · have ht := hq 1 (right_mem_Icc.2 zero_le_one)
      rw [ContinuousWithinAt, h1] at ht
      exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hε₁)] with t ht using he t ht
  refine ⟨fun t => H t 0, hq, h0, h1, ?_, fun t ht => (hon t ht).2, hstart, hstop⟩
  set o := endKey p₀ low up d
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, H t 0 ∈ range (keyCircle a b l o) := by
    have hclosed : IsClosed (⋃ o' ∈ ({o}ᶜ : Set ((Fin g ⊕ Fin 2) ⊕ Fin (g + 1))),
        range (keyCircle a b l o')) :=
      (Set.toFinite _).isClosed_biUnion fun o' _ => isClosed_keyCircle hd o'
    have := (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ (hq.mono Ioo_subset_Icc_self)) _ _ (isClosed_keyCircle hd o)
      hclosed ?_ ?_).resolve_right fun hv => ?_
    · exact fun t ht => this (mem_image_of_mem (fun t => H t 0) ht)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨o', ho'⟩ : ∃ o', H t 0 ∈ range (keyCircle a b l o') := by
        rcases (hon t ht).1 with (h' | h') | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exacts [⟨Sum.inl (Sum.inl i), hi⟩, ⟨Sum.inl (Sum.inr i), hi⟩, ⟨Sum.inr i, hi⟩]
      by_cases e : o' = o
      · exact Or.inl (e ▸ ho')
      · exact Or.inr (mem_biUnion e ho')
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, hx, hx'⟩
      obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 hx'
      exact (hon t ht).2 (keyCircle_inter h hd ho' hx' hx)
    · obtain ⟨t, ⟨r, hr, hrt⟩, ht⟩ :=
        (hstart.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 (hv (mem_image_of_mem (fun t => H t 0) ht))
      exact (hon t ht).2 (keyCircle_inter h hd ho' hx' (hrt ▸ hsub d r hr))
  intro t ht
  have hcl := ContinuousOn.image_closure (s := Ioo (0 : ℝ) 1) (f := fun t => H t 0)
    (by rwa [closure_Ioo zero_ne_one])
  rw [closure_Ioo zero_ne_one] at hcl
  exact closure_minimal (t := range (keyCircle a b l o)) (image_subset_iff.2 hin)
    (isClosed_keyCircle hd o) (hcl (mem_image_of_mem _ ht))

include h hd in
/-- **Going straight on reaches every crossing of a curve.** -/
theorem exists_straight_of_isBorderedCodeAt {d e : Fin m × ZMod 4}
    (hde : endKey p₀ low up e = endKey p₀ low up d) :
    ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1 := by
  classical
  choose ρ hρ hsub using exists_radius h hd
  choose γ hγ hγ0 hγ1 hγon hγoff hγs hγe using exists_arc h hd hρ hsub
  set o := endKey p₀ low up d with ho
  set K := keyCircle a b l o
  have hK : IsEmbedding K := isEmbedding_keyCircle hd o
  have hinv : ∀ y ∈ range K, K (invFun K y) = y := fun y hy => invFun_eq hy
  let D := {e : Fin m × ZMod 4 // endKey p₀ low up e = o}
  let V := {p : Fin m // pt p ∈ range K}
  let other : D → D := fun e => ⟨edge e.1, (endKey_edge h hd e.1).trans e.2⟩
  let opp : D → D := fun e => ⟨(e.1.1, e.1.2 + 2), (endKey_add_two e.1).trans e.2⟩
  have hbase : ∀ e : D, pt e.1.1 ∈ range K := fun e => by
    have := pt_mem_keyCircle h hd e.1
    rwa [e.2] at this
  let base : D → V := fun e => ⟨e.1.1, hbase e⟩
  let R : D → Set M := fun e => radiusPoint c e.1 '' Ioo 0 (min (ρ e.1) 1)
  have hR : ∀ e : D, R e ⊆ range K := fun e => image_subset_iff.2 fun r hr => by
    have := hsub e.1 r hr
    rwa [e.2] at this
  have hon : ∀ (e : D), ∀ t ∈ Icc (0 : ℝ) 1, γ e.1 t ∈ range K := fun e t ht => by
    have := hγon e.1 t ht
    rwa [e.2] at this
  have hI : ∀ {r ρ : ℝ}, r ∈ Ioo (0 : ℝ) (min ρ 1) → r ∈ Ioo (0 : ℝ) 1 := fun hr =>
    ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have h22 : ∀ k : ZMod 4, k + 2 + 2 = k ∧ k + 2 ≠ k := by decide
  have sys : IsArcSystem (fun v : V => invFun K (pt v.1)) base other opp
      (fun e => invFun K ∘ γ e.1) (fun e => K ⁻¹' R e) := by
    refine
      { injective := fun v v' e => ?_
        other_other := fun e => Subtype.ext (h.2.2.2.2.2.1 e.1).1
        other_ne := fun e w => (h.2.2.2.2.2.1 e.1).2.1 (congrArg Subtype.val w)
        opp_opp := fun e => Subtype.ext (Prod.ext rfl (h22 _).1)
        opp_ne := fun e w => (h22 e.1.2).2 (congrArg (fun z : D => z.1.2) w)
        base_opp := fun e => rfl
        continuousOn := fun e => ?_
        start_eq := fun e => congrArg (invFun K) (hγ0 e.1)
        stop_eq := fun e => congrArg (invFun K) (hγ1 e.1)
        notMem := fun e t ht ⟨v, hv⟩ => ?_
        germ := fun e => ⟨?_, ?_⟩
        disjoint := fun e e' hb hne => ?_
        start_mem := fun e => ?_
        stop_mem := fun e => ?_ }
    · have := congrArg K e
      rw [hinv _ v.2, hinv _ v'.2] at this
      exact Subtype.ext (h.1.1 this)
    · rw [hK.isInducing.continuousOn_iff]
      exact (hγ e.1).congr fun t ht => hinv _ (hon e t ht)
    · refine hγoff e.1 t ht ⟨v.1, ?_⟩
      have := congrArg K hv
      simp only [comp_apply] at this
      rwa [hinv _ v.2, hinv _ (hon e t (Ioo_subset_Icc_self ht))] at this
    · rw [← hK.isInducing.isPreconnected_image, image_preimage_eq_of_subset (hR e)]
      refine isPreconnected_Ioo.image _ (continuous_subtype_val.comp_continuousOn
        ((c e.1.1).continuousOn_symm.comp (by fun_prop) fun r hr => ?_))
      rw [(h.2.2.1 e.1.1).1]
      exact mul_I_pow_mem_ball (hI hr) e.1.2
    · intro hm
      obtain ⟨r, hr, hre⟩ : K (invFun K (pt e.1.1)) ∈ R e := hm
      rw [hinv _ (hbase e)] at hre
      have h0 := (h.2.2.1 e.1.1).2.1
      have : (r : ℂ) * Complex.I ^ e.1.2.val = 0 := (c e.1.1).symm.injOn
        (by simpa [(h.2.2.1 e.1.1).1] using mul_I_pow_mem_ball (hI hr) e.1.2)
        (by simp [(h.2.2.1 e.1.1).1]) (Subtype.ext (hre.trans h0.symm))
      simp [hr.1.ne'] at this
    · refine disjoint_left.2 ?_
      rintro u ⟨r, hr, hu⟩ ⟨r', hr', hu'⟩
      exact hne (Subtype.ext (radiusPoint_inj h (congrArg Subtype.val hb) (hI hr) (hI hr')
        (hu.trans hu'.symm)).1)
    · filter_upwards [hγs e.1, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht htI
      show K (invFun K (γ e.1 t)) ∈ R e
      rwa [hinv _ (hon e t (Ioo_subset_Icc_self htI))]
    · filter_upwards [hγe e.1, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht htI
      show K (invFun K (γ e.1 t)) ∈ R (other e)
      rwa [hinv _ (hon e t (Ioo_subset_Icc_self htI))]
  obtain ⟨k, hk⟩ := sys.exists_iterate_base ⟨d, rfl⟩ ⟨e.1, hbase ⟨e, hde⟩⟩
  refine ⟨k, ?_⟩
  have hit : ∀ n, ((opp ∘ other)^[n] ⟨d, rfl⟩).1 =
      (fun x => ((edge x).1, (edge x).2 + 2))^[n] d := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  rw [← hit]
  exact congrArg Subtype.val hk

end FloerTheory.BorderedUniqueness.CodeSquare
