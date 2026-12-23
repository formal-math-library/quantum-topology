/-
A cusp of a hyperbolic structure develops by the identity.
-/
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.ModelMap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.CuspTranslations

/-!
# A cusp of a hyperbolic structure develops by the identity

If the developing map of a structure sends a neighbourhood of a cusp bijectively onto a horoball,
the holonomies of the generators are translations of this horoball, and the inverse of the
developing map describes the end.

## Main statement

* `Published2.Links.HyperbolicStructures.IsCuspFrame.exists_isModelEnd_of_isCuspEnd`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- A Möbius transformation that keeps the horoball of height one about infinity is a rotation of
the horizontal planes. -/
theorem normSq_eq_one_of_forall_one_lt_iff {A : SL(2, ℂ)}
    (h : ∀ p : UpperHalfSpace, 1 < (A • p).t ↔ 1 < p.t) :
    A 1 0 = 0 ∧ Complex.normSq (A 0 0) = 1 := by
  have hc := lower_left_eq_zero_of_forall_one_lt_smul_t A fun p hp => (h p).2 hp
  have ht : ∀ t > 0, 1 < Complex.normSq (A 0 0) * t ↔ 1 < t := fun t ht => by
    have h1 := h (UpperHalfSpace.mk 0 t ht)
    rwa [smul_t_of_lower_left_eq_zero A hc] at h1
  have hpos : 0 < Complex.normSq (A 0 0) := by
    have h1 := (ht 2 two_pos).2 one_lt_two
    exact pos_of_mul_pos_left (one_pos.trans h1) two_pos.le
  refine ⟨hc, le_antisymm ?_ ?_⟩
  · by_contra hlt
    exact lt_irrefl _ ((ht 1 one_pos).1 (by rwa [mul_one, ← not_le]))
  · by_contra hlt
    have h1 := (ht _ (inv_pos.2 hpos)).2 ((one_lt_inv₀ hpos).2 (not_le.1 hlt))
    exact h1.ne' (mul_inv_cancel₀ hpos.ne')

/-- An isometry that keeps a horoball keeps the heights, and if it fixes no point of the horoball,
its square is a translation. -/
theorem exists_apply_apply_eq_shift {σ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, 1 < (σ p).t ↔ 1 < p.t) :
    (∀ p, (σ p).t = p.t) ∧ ((∀ p, 1 < p.t → σ p ≠ p) → ∃ w, ∀ p, σ (σ p) = shift w p) := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection σ
  · obtain ⟨hc, hA⟩ := normSq_eq_one_of_forall_one_lt_iff h
    have ht : ∀ p : UpperHalfSpace, (A • p).t = p.t := fun p => by
      rw [smul_t_of_lower_left_eq_zero A hc, hA, one_mul]
    refine ⟨ht, fun hfix => ?_⟩
    have hz := smul_z_of_lower_left_eq_zero A hc
    have h1 : A 0 0 ^ 2 = 1 := by
      by_contra hne
      refine hfix (UpperHalfSpace.mk (A 0 0 * A 0 1 / (1 - A 0 0 ^ 2)) 2 two_pos) one_lt_two
        (UpperHalfSpace.ext ((hz _).trans ?_) (ht _))
      have : 1 - A 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      simp only [mk_z]
      field_simp
      ring
    refine ⟨A 0 0 * A 0 1 + A 0 0 * A 0 1, fun p => UpperHalfSpace.ext ?_ ((ht _).trans (ht _))⟩
    show (A • A • p).z = p.z + _
    rw [hz, hz, h1]
    ring
  · have hA : ∀ p : UpperHalfSpace, 1 < (A • p).t ↔ 1 < p.t := fun p => by
      have h1 := h (reflection p)
      have h2 : reflection (reflection p) = p := congrArg (· p) reflection_mul_reflection
      rwa [IsometryEquiv.mul_apply, h2] at h1
    obtain ⟨hc, hA⟩ := normSq_eq_one_of_forall_one_lt_iff hA
    have ht : ∀ p : UpperHalfSpace, ((moebius A * reflection) p).t = p.t := fun p => by
      show (A • reflection p).t = _
      rw [smul_t_of_lower_left_eq_zero A hc, hA, one_mul]
      rfl
    have hz : ∀ p : UpperHalfSpace, ((moebius A * reflection) p).z =
        A 0 0 ^ 2 * conj p.z + A 0 0 * A 0 1 := fun p => smul_z_of_lower_left_eq_zero A hc _
    refine ⟨ht, fun _ => ⟨A 0 0 ^ 2 * conj (A 0 0 * A 0 1) + A 0 0 * A 0 1, fun p =>
      UpperHalfSpace.ext ?_ ((ht _).trans (ht _))⟩⟩
    rw [hz, hz]
    have h1 : A 0 0 * conj (A 0 0) = 1 := by rw [Complex.mul_conj, hA, Complex.ofReal_one]
    show _ = p.z + _
    simp only [map_add, map_mul, map_pow, Complex.conj_conj]
    linear_combination (p.z * (A 0 0 * conj (A 0 0) + 1)) * h1

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ} {g : SL(2, ℂ)}
  {a b : ℂ}

/-- A set that lies in a horoball and is kept by a translation lies above some height, in the
coordinate of the translation. -/
theorem exists_forall_mem_lt_t {m : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g₁ : SL(2, ℂ)} (ha : a ≠ 0)
    (hm : ∀ p, m (g • p) = g • shift a p) {N : Set UpperHalfSpace} (hne : N.Nonempty)
    (h1 : N ⊆ horoball g₁) (hN : m '' N = N) : ∃ T > 0, ∀ q ∈ N, T < (g⁻¹ • q).t := by
  obtain ⟨x, hx⟩ := hne
  have hy : ∀ n : ℕ, g • shift (n * a) (g⁻¹ • x) ∈ N := fun n => by
    induction n with
    | zero =>
      have e : shift (((0 : ℕ) : ℂ) * a) (g⁻¹ • x) = g⁻¹ • x :=
        UpperHalfSpace.ext (by simp [shift]) rfl
      rwa [e, smul_inv_smul]
    | succ n ih =>
      have e : shift (((n + 1 : ℕ) : ℂ) * a) (g⁻¹ • x) = shift a (shift (n * a) (g⁻¹ • x)) :=
        UpperHalfSpace.ext (by simp [shift]; ring) rfl
      rw [e, ← hm, ← hN]
      exact mem_image_of_mem _ ih
  have hc := lower_left_eq_zero_of_forall_shift_mem_horoball ha fun n => h1 (hy n)
  have hpos : 0 < Complex.normSq ((g₁⁻¹ * g) 0 0) := Complex.normSq_pos.2 fun h0 => by
    have hd := diag_mul_eq_one_of_lower_left_eq_zero _ hc
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  refine ⟨1 / Complex.normSq ((g₁⁻¹ * g) 0 0), one_div_pos.2 hpos, fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h1 hq
  have e : p = (g₁⁻¹ * g) • g⁻¹ • g₁ • p := by rw [mul_smul, smul_inv_smul, inv_smul_smul]
  have hp' : 1 < p.t := hp
  rw [e, smul_t_of_lower_left_eq_zero _ hc] at hp'
  rwa [div_lt_iff₀' hpos]

/-- **A cusp develops by the identity.** If a structure has a cusp at an end, the inverse of its
developing map describes this end. -/
theorem IsCuspFrame.exists_isModelEnd_of_isCuspEnd (hg : IsCuspFrame m l g a b)
    {P : DevelopingPair S.homeomorph} (h : P.IsCuspEnd m l) :
    ∃ (k : SL(2, ℂ)) (c : ℝ) (u v : ℂ) (ψ : UpperHalfSpace → UpperHalfSpace),
      IsModelEnd P m l g k 0 c u v ψ := by
  obtain ⟨g₁, g₂, k, N, h2, h1, hNm, hNl, hinj, himg⟩ := h
  have ha : a ≠ 0 := hg.linearIndependent.ne_zero 0
  have hb : b ≠ 0 := hg.linearIndependent.ne_zero 1
  obtain ⟨T₂, hT₂0, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball ha hg.apply_fst h2 h1 hNm
  obtain ⟨T₁, hT₁0, hT₁⟩ := exists_forall_mem_lt_t ha hg.apply_fst ((horoball_nonempty g₂).mono h2)
    h1 hNm
  have hk : ∀ p, k • p ∈ horoball k ↔ 1 < p.t := fun p => (MulAction.injective k).mem_set_image
  -- the inverse of the developing map
  set ψ : UpperHalfSpace → UpperHalfSpace := fun p => Function.invFunOn P.dev N (k • p) with hψ
  have hex : ∀ p : UpperHalfSpace, 1 < p.t → ∃ q ∈ N, P.dev q = k • p := fun p hp => by
    have h := (hk p).2 hp
    rwa [← himg] at h
  have hψN : ∀ p : UpperHalfSpace, 1 < p.t → ψ p ∈ N := fun p hp => Function.invFunOn_mem (hex p hp)
  have hψd : ∀ p : UpperHalfSpace, 1 < p.t → P.dev (ψ p) = k • p := fun p hp =>
    Function.invFunOn_eq (hex p hp)
  have hψe : ∀ {p q : UpperHalfSpace}, 1 < p.t → q ∈ N → P.dev q = k • p → ψ p = q :=
    fun hp hq h => hinj (hψN _ hp) hq ((hψd _ hp).trans h.symm)
  -- the holonomies in the coordinate of the horoball
  have key : ∀ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N → γ ≠ 1 →
      (∀ q, depth 0 (k⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)) =
        depth 0 (k⁻¹ • P.dev q)) ∧
      (∃ w, ∀ p, P.hol γ (P.hol γ (k • p)) = k • shift w p) ∧
      ∀ p : UpperHalfSpace, 1 < p.t → 1 < (k⁻¹ • P.hol γ (k • p)).t ∧
        ψ (k⁻¹ • P.hol γ (k • p)) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) := by
    intro γ hγ hγ1
    have hdev : ∀ q, P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) = P.hol γ (P.dev q) :=
      P.dev_apply γ
    have hhol : P.hol γ '' horoball k = horoball k := by
      rw [← himg, image_image, ← image_congr fun q _ => hdev q,
        ← image_image P.dev (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), hγ]
    have hσ : ∀ p, 1 < ((moebius k⁻¹ * P.hol γ * moebius k) p).t ↔ 1 < p.t := fun p => by
      rw [← hk, ← hk p]
      show k • k⁻¹ • P.hol γ (k • p) ∈ _ ↔ _
      rw [smul_inv_smul]
      conv_lhs => rw [← hhol]
      exact (P.hol γ).injective.mem_set_image
    have hψγ : ∀ p : UpperHalfSpace, 1 < p.t →
        ψ (k⁻¹ • P.hol γ (k • p)) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) := fun p hp =>
      hψe ((hσ p).2 hp) (hγ ▸ mem_image_of_mem _ (hψN p hp))
        (by rw [hdev, hψd p hp, smul_inv_smul])
    obtain ⟨ht, hsq⟩ := exists_apply_apply_eq_shift hσ
    refine ⟨fun q => ?_, ?_, fun p hp => ⟨(hσ p).2 hp, hψγ p hp⟩⟩
    · have h1 := ht (k⁻¹ • P.dev q)
      have h2 : (moebius k⁻¹ * P.hol γ * moebius k) (k⁻¹ • P.dev q) = k⁻¹ • P.hol γ (P.dev q) :=
        congrArg (fun p => k⁻¹ • P.hol γ p) (smul_inv_smul k _)
      rw [h2] at h1
      simp only [depth, hdev, h1, zero_mul]
    · obtain ⟨w, hw⟩ := hsq fun p hp hfix => hγ1 (Subtype.ext (S.free _ γ.2 (ψ p) (by
        rw [← hψγ p hp]
        exact congrArg ψ hfix)))
      refine ⟨w, fun p => ?_⟩
      rw [← hw p]
      show _ = k • k⁻¹ • P.hol γ (k • k⁻¹ • P.hol γ (k • p))
      rw [smul_inv_smul, smul_inv_smul]
  have hne : ∀ {γ : S.Γ} {x : ℂ}, x ≠ 0 →
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift x p) → γ ≠ 1 := by
    rintro _ x hx h rfl
    have h1 := congrArg UpperHalfSpace.z (smul_left_cancel g (h (UpperHalfSpace.mk 0 1 one_pos)))
    exact hx (by simpa [shift] using h1.symm)
  obtain ⟨hfm, ⟨wm, hwm⟩, hψm⟩ := key m hNm (hne ha hg.apply_fst)
  obtain ⟨hfl, ⟨wl, hwl⟩, hψl⟩ := key l hNl (hne hb hg.apply_snd)
  -- high points are mapped into a horoball inside `N`
  have hd : ∀ q : UpperHalfSpace, depth 0 q = 1 / q.t := fun q => by
    rw [depth, zero_mul, zero_add, norm_one]
  have hK := hg.isCompact_image (continuous_depth_dev P k 0) hfm hfl isClosed_univ (by simp)
    (by simp) hT₁0 T₂
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds (x := 0) (by
    rintro ⟨q, -, hq0⟩
    exact (one_div_pos.2 (UpperHalfSpace.t_pos _)).ne' ((hd _).symm.trans hq0)))
  set c : ℝ := max 1 (1 / δ) with hc
  have hc1 : ∀ p ∈ {p : UpperHalfSpace | c < p.t}, 1 < p.t := fun p hp =>
    (le_max_left _ _).trans_lt hp
  have hhigh : ∀ p ∈ {p : UpperHalfSpace | c < p.t}, T₂ < (g⁻¹ • ψ p).t := fun p hp => by
    by_contra hle
    refine hball (a := 1 / p.t) ?_ ⟨ψ p, ⟨mem_univ _, (hT₁ _ (hψN p (hc1 p hp))).le, not_lt.1 hle⟩,
      (congrArg (fun x => depth 0 (k⁻¹ • x)) (hψd p (hc1 p hp))).trans (by rw [inv_smul_smul, hd])⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (one_div_pos.2 p.t_pos).le]
    exact (one_div_lt hδ p.t_pos).1 ((le_max_right _ _).trans_lt hp)
  have ht : Continuous fun q : UpperHalfSpace => q.t := continuous_snd.comp continuous_coords
  have hB : IsOpen {q : UpperHalfSpace | T₂ < (g⁻¹ • q).t} :=
    isOpen_lt continuous_const (ht.comp (moebius g⁻¹).continuous)
  have hcont : ContinuousOn ψ {p | c < p.t} := fun p hp => by
    refine ContinuousAt.continuousWithinAt fun V hV => ?_
    have h1 := (isLocalHomeomorph_dev P).isOpenMap.image_mem_nhds
      (inter_mem hV (hB.mem_nhds (hhigh p hp)))
    rw [hψd p (hc1 p hp)] at h1
    rw [mem_map]
    filter_upwards [(moebius k).continuous.continuousAt.preimage_mem_nhds h1,
      (isOpen_lt continuous_const ht).mem_nhds (hc1 p hp)] with q ⟨x, hx, hxq⟩ hq
    have hxN : x ∈ N := h2 (by rw [← smul_inv_smul g x]; exact hT₂ _ hx.2)
    show ψ q ∈ V
    rw [hψe hq hxN hxq]
    exact hx.1
  have hmodel : ∀ {x y : S.Γ} {u v : ℂ},
      (∀ p : UpperHalfSpace, 1 < p.t →
        ψ (shift u p) = (x : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) →
      (∀ p : UpperHalfSpace, 1 < p.t →
        ψ (shift v p) = (y : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) →
      IsModelMap P x y k 0 c u v ψ :=
    fun hx hy => ⟨one_pos.trans_le (le_max_left _ _), hcont,
      fun p hp => by rw [hψd p (hc1 p hp), cuspDev_zero], fun p hp => hx p (hc1 p hp),
      fun p hp => hy p (hc1 p hp)⟩
  -- the squares of the holonomies are independent translations
  have hsq : ∀ {γ : S.Γ} {w : ℂ}, (∀ p, P.hol γ (P.hol γ (k • p)) = k • shift w p) →
      (∀ p : UpperHalfSpace, 1 < p.t → 1 < (k⁻¹ • P.hol γ (k • p)).t ∧
        ψ (k⁻¹ • P.hol γ (k • p)) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) →
      ∀ p : UpperHalfSpace, 1 < p.t →
        ψ (shift w p) = ((γ * γ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) :=
    fun {γ w} hw hγ p hp => by
      have h1 := (hγ _ (hγ p hp).1).2
      rw [smul_inv_smul, hw, inv_smul_smul, (hγ p hp).2] at h1
      exact h1
  have hdouble : ∀ {γ : S.Γ} {x : ℂ},
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift x p) →
      ∀ p, ((γ * γ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift (x + x) p :=
    fun {γ x} h p => by
      show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) _) = _
      rw [h, h]
      exact congrArg (g • ·) (UpperHalfSpace.ext (add_assoc _ _ _) rfl)
  have hind : LinearIndependent ℝ ![wm, wl] := by
    refine (hmodel (hsq hwm hψm) (hsq hwl hψl)).linearIndependent (hdouble hg.apply_fst)
      (hdouble hg.apply_snd) (LinearIndependent.pair_iff.2 fun x y hxy => ?_)
    have h1 := LinearIndependent.pair_iff.1 hg.linearIndependent (x + x) (y + y) (by
      rw [← hxy]
      module)
    exact ⟨self_eq_neg.1 (eq_neg_of_add_eq_zero_left h1.1),
      self_eq_neg.1 (eq_neg_of_add_eq_zero_left h1.2)⟩
  have hcomm : m * l = l * m := Subtype.ext (IsometryEquiv.ext fun p => by
    obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
    show (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) _) =
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) _)
    rw [hg.apply_snd, hg.apply_fst, hg.apply_fst, hg.apply_snd]
    exact congrArg (g • ·) (UpperHalfSpace.ext (add_right_comm _ _ _) rfl))
  -- hence the holonomies are translations
  have hshift : ∀ γ : S.Γ, γ * m = m * γ → γ * l = l * γ →
      ∃ x, ∀ p, P.hol γ (k • p) = k • shift x p := fun γ hγm hγl => by
    have hc : ∀ {δ : S.Γ}, γ * δ = δ * γ → Commute (P.hol γ) (P.hol δ * P.hol δ) := fun {δ} h => by
      have h1 : Commute (P.hol γ) (P.hol δ) := by
        show P.hol γ * P.hol δ = P.hol δ * P.hol γ
        rw [← map_mul, h, map_mul]
      exact h1.mul_right h1
    exact FurtherProofs.HaydenSundberg.exists_isShift_of_commute (x := P.hol m * P.hol m)
      (y := P.hol l * P.hol l) hind hwm hwl (hc hγm) (hc hγl)
  obtain ⟨u, hu⟩ := hshift m rfl hcomm
  obtain ⟨v, hv⟩ := hshift l hcomm.symm rfl
  have h := hmodel (x := m) (y := l) (u := u) (v := v)
    (fun p hp => by rw [← (hψm p hp).2, hu, inv_smul_smul])
    (fun p hp => by rw [← (hψl p hp).2, hv, inv_smul_smul])
  have hψinj : InjOn ψ {p | c < p.t} := fun p hp q hq hpq => by
    have h1 := congrArg P.dev hpq
    rw [hψd p (hc1 p hp), hψd q (hc1 q hq)] at h1
    exact smul_left_cancel k h1
  obtain ⟨c', -, hc'⟩ := h.exists_isModelEnd hg hψinj hT₁0 (fun p hp => hT₁ _ (hψN p (hc1 p hp)))
    (fun q _ => (hd _).trans_ne (one_div_pos.2 (UpperHalfSpace.t_pos _)).ne') (T₀ := T₂)
    fun p hp hlt => by
      rw [hd] at hlt
      have hlt' : c < (k⁻¹ • P.dev (g • p)).t :=
        (one_div_lt_one_div (UpperHalfSpace.t_pos _) (one_pos.trans_le (le_max_left _ _))).1 hlt
      exact ⟨_, hlt', hψe (hc1 _ hlt') (h2 (hT₂ p hp)) (smul_inv_smul k _).symm⟩
  exact ⟨k, c', u, v, ψ, hc'⟩

end Published2.Links.HyperbolicStructures

end
