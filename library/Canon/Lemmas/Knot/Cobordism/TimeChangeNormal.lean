/-
Every increasing diffeomorphism of the time that carries a link cobordism to another one gives a
change of time.
-/
import Canon.Lemmas.Knot.Cobordism.TimeChange

/-!
# Changes of time by arbitrary increasing diffeomorphisms

`Knot.LinkCobordism.IsTimeChange` asks for a reparametrization of the time that is the identity
outside `[0, 1]`.  This loses nothing: if a smooth map `θ` of the line with positive derivative,
`θ 0 = 0` and `θ 1 = 1`, carries the surface of a link cobordism `S` in `ℝ³ × [0, 1]` onto the
surface of `S'`, with the orientations, then `S'` is a change of time of `S`
(`Knot.LinkCobordism.isTimeChange_of_timeMap`).  Indeed both surfaces are products near their
ends, so that `θ` may be replaced near the times `0` and `1` by a map that is the identity there.

## Main results

* `Knot.exists_glue_affine_left`: an increasing affine function is joined to a smooth function
  with positive derivative;
* `Knot.IsCollarOn.isPositiveChart_cylinderMap`: the standard parametrizations of a collar;
* `Knot.LinkCobordism.isTimeChange_of_timeMap`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- The increasing affine function `t ↦ m * t + k` is joined to a smooth function `f` with
positive derivative, as soon as `m * a + k < f b`: there is a smooth function with positive
derivative that is `t ↦ m * t + k` up to `a` and `f` from `b` on. -/
theorem exists_glue_affine_left {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    {m : ℝ} (hm : 0 < m) (k : ℝ) {a b : ℝ} (hab : a < b) (hlt : m * a + k < f b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ≤ a, h t = m * t + k) ∧
      ∀ t, b ≤ t → h t = f t := by
  have hfd : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hFc : ContDiff ℝ ∞ fun t => -f (-t) := (hf.comp contDiff_neg).neg
  have hFd : ∀ t, HasDerivAt (fun t => -f (-t)) (deriv f (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => f (-t)) (deriv f (-t) * -1) t :=
      (hfd (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun t => -f (-t)) (-(deriv f (-t) * -1)) t := h1.neg
    rw [mul_neg_one, neg_neg] at h2
    exact h2
  obtain ⟨H, hHc, hH', hHa, hHb⟩ := exists_glue_affine hFc
    (fun t => by rw [(hFd t).deriv]; exact hf' _) hm (-k) (a := -b) (b := -a) (by linarith)
    (by rw [neg_neg]; linarith)
  have hHd : ∀ t, HasDerivAt H (deriv H t) t := fun t =>
    (hHc.differentiable (by simp)).differentiableAt.hasDerivAt
  refine ⟨fun t => -H (-t), (hHc.comp contDiff_neg).neg, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 : HasDerivAt (fun t => H (-t)) (deriv H (-t) * -1) t :=
      (hHd (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun t => -H (-t)) (-(deriv H (-t) * -1)) t := h1.neg
    rw [mul_neg_one, neg_neg] at h2
    rw [h2.deriv]
    exact hH' _
  · show -H (-t) = m * t + k
    rw [hHb (-t) (by linarith)]
    ring
  · show -H (-t) = f t
    rw [hHa (-t) (by linarith), neg_neg, neg_neg]

section Collar

variable {C C' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Over an open set of heights on which `C` is a collar over the link `L`, the maps
`(s, τ) ↦ (L i s, τ)` are positive parametrizations of pieces of `C`. -/
theorem IsCollarOn.isPositiveChart_cylinderMap {I : Set ℝ} (h : IsCollarOn C c I L)
    (hI : IsOpen I) (i : Fin n) (s₀ : ℝ) :
    IsPositiveChart C c (Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I)
      (fun q : ℝ × ℝ => (L i q.1, q.2)) := by
  have hch : IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} c
      (Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (L i q.1, q.2)) := by
    refine Knot.isPositiveChart_cylinderMap L c i hI s₀ le_rfl fun τ hτ s => ?_
    rw [(h τ hτ).2 i s]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  refine hch.of_inter_eq (U₀ := {p | p.2 ∈ I}) (hI.preimage continuous_snd) ?_
    (fun q hq => hq.2) (fun _ _ => rfl)
  ext q
  constructor
  · rintro ⟨hq1, hq2⟩
    exact ⟨((h q.2 hq2).1 q.1).2 hq1, hq2⟩
  · rintro ⟨hq1, hq2⟩
    exact ⟨((h q.2 hq2).1 q.1).1 hq1, hq2⟩

/-- The exterior product of a pair of forms on the pair (horizontal vector, upward vector), both
with their heights scaled by `a`. -/
theorem wedge_timeScale_upward
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    wedge ab (timeScale a (v, (0 : ℝ))) (timeScale a ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))) =
      a * wedge ab (v, 0) (0, 1) := by
  have e1 : timeScale a ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) =
      a • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
    rw [timeScale_apply, Prod.smul_mk, smul_zero, smul_eq_mul]
  have e2 : timeScale a (v, (0 : ℝ)) = (v, (0 : ℝ)) := by
    rw [timeScale_apply, mul_zero]
  rw [e1, e2, wedge_apply, wedge_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- If the map `(s, τ) ↦ (L i s, θ τ)` is a positive parametrization of a piece of `C'` for the
pair of forms `c'`, then `c'` is positive on the pair (velocity of `L`, upward vector). -/
theorem wedge_pos_of_isPositiveChart_cylinderMap (i : Fin n) {θ : ℝ → ℝ} {t' s₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ t') (hθ' : 0 < deriv θ t') {V : Set (ℝ × ℝ)} (hV : (s₀, t') ∈ V)
    (h : IsPositiveChart C' c' V (fun q : ℝ × ℝ => (L i q.1, θ q.2))) :
    0 < wedge (c' (L i s₀, θ t')) (deriv (L i) s₀, 0) (0, 1) := by
  have hw := h.wedge_pos hV
  have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2))
      (timeScale (deriv θ t') :
        (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
      ((fun q : ℝ × ℝ => (L i q.1, q.2)) (s₀, t')) :=
    hasFDerivAt_prodMk_fst_comp_snd hθ.hasDerivAt
  have hfun : (fun q : ℝ × ℝ => (L i q.1, θ q.2)) =
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) ∘
        fun q : ℝ × ℝ => (L i q.1, q.2) := rfl
  rw [hfun, fderiv_comp (s₀, t') hd.differentiableAt
    (L.hasFDerivAt_cylinderMap i (s₀, t')).differentiableAt, hd.fderiv] at hw
  simp only [ContinuousLinearMap.comp_apply] at hw
  rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd, wedge_timeScale_upward] at hw
  exact (mul_pos_iff_of_pos_left hθ').1 hw

end Collar

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Let `θ` be a smooth map of the line with positive derivative, `θ 0 = 0` and `θ 1 = 1`; its
restriction to `[0, 1]` is an increasing diffeomorphism of `[0, 1]`.  If `(x, t) ↦ (x, θ t)` maps
the surface of the link cobordism `S` in `ℝ³ × [0, 1]` onto the surface of `S'`, and the positive
parametrized pieces of `S` strictly between the times `0` and `1` to positive parametrized pieces
of `S'`, then `S'` is a change of time of `S`: near the times `0` and `1`, where the surfaces are
products, `θ` may be replaced by a map that is the identity outside `[0, 1]`. -/
theorem isTimeChange_of_timeMap {S S' : LinkCobordism L₀ L₁} (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0) (h1 : θ 1 = 1)
    (hsurf : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' S.surface = S'.surface)
    (hor : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      (∀ q ∈ V, 0 < (φ q).2 ∧ (φ q).2 < 1) →
        IsPositiveChart S'.carrier S'.coframe V (fun q => ((φ q).1, θ (φ q).2))) :
    S.IsTimeChange S' := by
  have hmono : StrictMono θ := strictMono_of_deriv_pos hpos
  have hθd : ∀ t, DifferentiableAt ℝ θ t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt
  have hθIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have e0 := hmono.monotone ht.1
    have e1 := hmono.monotone ht.2
    rw [h0] at e0
    rw [h1] at e1
    exact ⟨e0, e1⟩
  -- the slices of the two surfaces correspond between the times `0` and `1`
  have hsl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, θ t) ∈ S'.carrier ↔ (x, t) ∈ S.carrier := by
    intro t ht x
    constructor
    · intro hx
      have hx' : (x, θ t) ∈ S'.surface := ⟨hx, hθIcc t ht⟩
      rw [← hsurf] at hx'
      obtain ⟨p, hp, hpe⟩ := hx'
      have e1 : p.1 = x := congrArg Prod.fst hpe
      have e2 : p.2 = t := hmono.injective (congrArg Prod.snd hpe)
      rw [← e1, ← e2]
      exact hp.1
    · intro hx
      have hx' : (x, θ t) ∈ S'.surface := by
        rw [← hsurf]
        exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      exact hx'.1
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  obtain ⟨ε₀', hε₀', hbot'⟩ := S'.exists_isCollarOn_bottom
  obtain ⟨ε₁', hε₁', htop'⟩ := S'.exists_isCollarOn_top
  set b := min (1 / 4) (min ε₀ ε₁ / 2) with hb
  have hbpos : 0 < b := by positivity
  have hb4 : b ≤ 1 / 4 := min_le_left _ _
  have hbm : b ≤ min ε₀ ε₁ / 2 := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := by positivity
  have hb0 : 2 * b ≤ ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hb1 : 2 * b ≤ ε₁ := by linarith [min_le_right ε₀ ε₁]
  have hθb : 0 < θ b := by
    have := hmono hbpos
    rwa [h0] at this
  have hθb1 : θ (1 - b) < 1 := by
    have := hmono (show 1 - b < 1 by linarith)
    rwa [h1] at this
  -- the reparametrization, corrected near the times `0` and `1`
  obtain ⟨g₁, hg₁c, hg₁', hg₁a, hg₁b⟩ := exists_glue_affine_left hθ hpos (m := 1) one_pos 0
    (a := 0) (b := b) hbpos (by linarith)
  obtain ⟨g, hgc, hg', hga, hgb⟩ := exists_glue_affine hg₁c hg₁' (m := 1) one_pos 0
    (a := 1 - b) (b := 1) (by linarith) (by rw [hg₁b (1 - b) (by linarith)]; linarith)
  have hg0 : ∀ t ≤ 0, g t = t := fun t ht => by
    rw [hga t (by linarith), hg₁a t ht]
    ring
  have hg1 : ∀ t, 1 ≤ t → g t = t := fun t ht => by
    rw [hgb t ht]
    ring
  have hgmid : ∀ t ∈ Set.Icc b (1 - b), g t = θ t := fun t ht => by
    rw [hga t ht.2, hg₁b t ht.1]
  have hgmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hgsurj : Function.Surjective g := surjective_of_eq_id_outside hgc.continuous hg0 hg1
  have hgd : ∀ t, DifferentiableAt ℝ g t := fun t =>
    (hgc.differentiable (by simp)).differentiableAt
  -- the corrected time of a time in a collar is the image under `θ` of a time in the collar
  have hlow : ∀ t, 0 < t → t ≤ b → ∃ t', 0 < t' ∧ t' ≤ b ∧ θ t' = g t := by
    intro t ht0 htb
    have hgt0 : 0 < g t := by
      have := hgmono ht0
      rwa [hg0 0 le_rfl] at this
    have hgtb : g t ≤ θ b := by
      have := hgmono.monotone htb
      rwa [hgmid b ⟨le_rfl, by linarith⟩] at this
    have hivt := intermediate_value_Icc hbpos.le hθ.continuous.continuousOn
    rw [h0] at hivt
    obtain ⟨t', ht', hθt'⟩ := hivt ⟨hgt0.le, hgtb⟩
    refine ⟨t', lt_of_le_of_ne ht'.1 fun h => ?_, ht'.2, hθt'⟩
    rw [← h, h0] at hθt'
    exact hgt0.ne hθt'
  have hhigh : ∀ t, 1 - b ≤ t → t < 1 → ∃ t', 1 - b ≤ t' ∧ t' < 1 ∧ θ t' = g t := by
    intro t htb ht1
    have hgt1 : g t < 1 := by
      have := hgmono ht1
      rwa [hg1 1 le_rfl] at this
    have hgtb : θ (1 - b) ≤ g t := by
      have := hgmono.monotone htb
      rwa [hgmid (1 - b) ⟨by linarith, le_rfl⟩] at this
    have hivt := intermediate_value_Icc (show 1 - b ≤ 1 by linarith) hθ.continuous.continuousOn
    rw [h1] at hivt
    obtain ⟨t', ht', hθt'⟩ := hivt ⟨hgtb, hgt1.le⟩
    refine ⟨t', ht'.1, lt_of_le_of_ne ht'.2 fun h => ?_, hθt'⟩
    rw [h, h1] at hθt'
    exact hgt1.ne hθt'.symm
  have hcar : ∀ t x, (x, g t) ∈ S'.carrier ↔ (x, t) ∈ S.carrier := by
    intro t x
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hg0 t ht0]
      exact ((hbot' t (lt_of_le_of_lt ht0 hε₀')).1 x).trans
        ((hbot t (lt_of_le_of_lt ht0 hε₀)).1 x).symm
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [hg1 t ht1]
      exact ((htop' t (show 1 - ε₁' < t by linarith)).1 x).trans
        ((htop t (show 1 - ε₁ < t by linarith)).1 x).symm
    rcases le_or_gt t b with htb | htb
    · obtain ⟨t', ht'0, ht'b, hθt'⟩ := hlow t ht0 htb
      rw [← hθt', hsl t' ⟨ht'0.le, by linarith⟩ x]
      exact ((hbot t' (show t' < ε₀ by linarith)).1 x).trans
        ((hbot t (show t < ε₀ by linarith)).1 x).symm
    rcases lt_or_ge t (1 - b) with htb' | htb'
    · rw [hgmid t ⟨htb.le, htb'.le⟩]
      exact hsl t ⟨ht0.le, ht1.le⟩ x
    · obtain ⟨t', ht'b, ht'1, hθt'⟩ := hhigh t htb' ht1
      rw [← hθt', hsl t' ⟨by linarith, ht'1.le⟩ x]
      exact ((htop t' (show 1 - ε₁ < t' by linarith)).1 x).trans
        ((htop t (show 1 - ε₁ < t by linarith)).1 x).symm
  have himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, g p.2)) '' S.carrier =
      S'.carrier := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hcar _ _).2 hp
    · intro hq
      obtain ⟨t, ht⟩ := hgsurj q.2
      refine ⟨(q.1, t), (hcar t q.1).1 ?_, Prod.ext rfl ht⟩
      rw [ht]
      exact hq
  refine ⟨g, hgc, hg', ?_, himg, fun V φ hφ => isPositiveChart_timeMap hgc hg' hgsurj himg ?_ hφ⟩
  · rintro t (ht | ht)
    · exact hg0 t ht
    · exact hg1 t ht
  rintro ⟨x, t⟩ hp
  have hIlow : IsCollarOn S.carrier S.coframe (Set.Ioo 0 (2 * b)) L₀ :=
    hbot.mono fun t ht => lt_of_lt_of_le ht.2 hb0
  have hIhigh : IsCollarOn S.carrier S.coframe (Set.Ioo (1 - 2 * b) 1) L₁ :=
    htop.mono fun t ht => show 1 - ε₁ < t by linarith [ht.1]
  rcases le_or_gt t 0 with ht0 | ht0
  · -- below the time `0` both surfaces are collars and the time is not changed
    obtain ⟨W, ξ, hξ, r, hr, hξr⟩ := S.exists_chart' _ hp
    refine ⟨W, ξ, r, hξ, hr, hξr, ?_⟩
    have hw := hξ.wedge_pos hr
    rw [hξr] at hw
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hbot t (lt_of_le_of_lt ht0 hε₀)).1 x).1 hp)
    rw [(hbot t (lt_of_le_of_lt ht0 hε₀)).2 i s] at hw
    show 0 < wedge (S'.coframe (L₀ i s, g t)) (timeScale (deriv g t) (fderiv ℝ ξ r (1, 0)))
      (timeScale (deriv g t) (fderiv ℝ ξ r (0, 1)))
    rw [hg0 t ht0, (hbot' t (lt_of_le_of_lt ht0 hε₀')).2 i s,
      deriv_eq_one_of_forall_le (hgd t) fun s' hs' => hg0 s' (hs'.trans ht0), timeScale_one,
      timeScale_one]
    exact hw
  rcases le_or_gt 1 t with ht1 | ht1
  · -- above the time `1` both surfaces are collars and the time is not changed
    obtain ⟨W, ξ, hξ, r, hr, hξr⟩ := S.exists_chart' _ hp
    refine ⟨W, ξ, r, hξ, hr, hξr, ?_⟩
    have hw := hξ.wedge_pos hr
    rw [hξr] at hw
    have htε : 1 - ε₁ < t := by linarith
    have htε' : 1 - ε₁' < t := by linarith
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((htop t htε).1 x).1 hp)
    rw [(htop t htε).2 i s] at hw
    show 0 < wedge (S'.coframe (L₁ i s, g t)) (timeScale (deriv g t) (fderiv ℝ ξ r (1, 0)))
      (timeScale (deriv g t) (fderiv ℝ ξ r (0, 1)))
    rw [hg1 t ht1, (htop' t htε').2 i s,
      deriv_eq_one_of_forall_ge (hgd t) fun s' hs' => hg1 s' (ht1.trans hs'), timeScale_one,
      timeScale_one]
    exact hw
  rcases le_or_gt t b with htb | htb
  · -- the collar over the source
    obtain ⟨i, s₀, rfl⟩ := Set.mem_iUnion.1 (((hbot t (show t < ε₀ by linarith)).1 x).1 hp)
    obtain ⟨t', ht'0, ht'b, hθt'⟩ := hlow t ht0 htb
    have hch := hIlow.isPositiveChart_cylinderMap isOpen_Ioo i s₀
    have hch' := hor _ _ hch fun q hq => ⟨hq.2.1, by linarith [hq.2.2]⟩
    have hs₀ : s₀ ∈ Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    have hW := wedge_pos_of_isPositiveChart_cylinderMap i (hθd t') (hpos t')
      (show (s₀, t') ∈ Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.Ioo 0 (2 * b) from
        ⟨hs₀, ⟨ht'0, by linarith⟩⟩) hch'
    rw [hθt'] at hW
    refine ⟨_, _, (s₀, t), hch, ⟨hs₀, ⟨ht0, by linarith⟩⟩, rfl, ?_⟩
    rw [L₀.fderiv_cylinderMap_fst, L₀.fderiv_cylinderMap_snd]
    show 0 < wedge (S'.coframe (L₀ i s₀, g t))
      (timeScale (deriv g t) (deriv (L₀ i) s₀, (0 : ℝ)))
      (timeScale (deriv g t) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)))
    rw [wedge_timeScale_upward]
    exact mul_pos (hg' t) hW
  rcases lt_or_ge t (1 - b) with htb' | htb'
  · -- the middle times, where the time is changed by `θ`
    obtain ⟨W₀, ξ, hξ₀, r, hr₀, hξr⟩ := S.exists_chart' _ hp
    have hIo : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ p.2 < 1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    set W : Set (ℝ × ℝ) := W₀ ∩ ξ ⁻¹' {p | 0 < p.2 ∧ p.2 < 1} with hW
    have hWo : IsOpen W := hξ₀.contDiffOn.continuousOn.isOpen_inter_preimage hξ₀.isOpen hIo
    have hξ : IsPositiveChart S.carrier S.coframe W ξ := hξ₀.mono Set.inter_subset_left hWo
    have hr : r ∈ W := by
      refine ⟨hr₀, ?_⟩
      show 0 < (ξ r).2 ∧ (ξ r).2 < 1
      rw [hξr]
      exact ⟨ht0, ht1⟩
    refine ⟨W, ξ, r, hξ, hr, hξr, ?_⟩
    have hw := (hor W ξ hξ fun q hq => hq.2).wedge_pos hr
    have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2))
        (timeScale (deriv θ t) :
          (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)) (ξ r) := by
      rw [hξr]
      exact hasFDerivAt_prodMk_fst_comp_snd (hθd t).hasDerivAt
    have hfun : (fun q => ((ξ q).1, θ (ξ q).2)) =
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) ∘ ξ := rfl
    rw [hfun, fderiv_comp r hd.differentiableAt (hξ.differentiableAt hr), hd.fderiv, hξr] at hw
    have hev : g =ᶠ[𝓝 t] θ := by
      filter_upwards [Ioo_mem_nhds htb htb'] with s hs
      exact hgmid s ⟨hs.1.le, hs.2.le⟩
    show 0 < wedge (S'.coframe (x, g t)) (timeScale (deriv g t) (fderiv ℝ ξ r (1, 0)))
      (timeScale (deriv g t) (fderiv ℝ ξ r (0, 1)))
    rw [hgmid t ⟨htb.le, htb'.le⟩, hev.deriv_eq]
    exact hw
  · -- the collar over the target
    obtain ⟨i, s₀, rfl⟩ := Set.mem_iUnion.1
      (((htop t (show 1 - ε₁ < t by linarith)).1 x).1 hp)
    obtain ⟨t', ht'b, ht'1, hθt'⟩ := hhigh t htb' ht1
    have hch := hIhigh.isPositiveChart_cylinderMap isOpen_Ioo i s₀
    have hch' := hor _ _ hch fun q hq => ⟨by linarith [hq.2.1], hq.2.2⟩
    have hs₀ : s₀ ∈ Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    have hW := wedge_pos_of_isPositiveChart_cylinderMap i (hθd t') (hpos t')
      (show (s₀, t') ∈ Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.Ioo (1 - 2 * b) 1 from
        ⟨hs₀, ⟨by linarith, ht'1⟩⟩) hch'
    rw [hθt'] at hW
    refine ⟨_, _, (s₀, t), hch, ⟨hs₀, ⟨by linarith, ht1⟩⟩, rfl, ?_⟩
    rw [L₁.fderiv_cylinderMap_fst, L₁.fderiv_cylinderMap_snd]
    show 0 < wedge (S'.coframe (L₁ i s₀, g t))
      (timeScale (deriv g t) (deriv (L₁ i) s₀, (0 : ℝ)))
      (timeScale (deriv g t) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)))
    rw [wedge_timeScale_upward]
    exact mul_pos (hg' t) hW

end LinkCobordism

end Knot
