/-
The discs near a building are numbered by the length of the neck.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.NumberedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLength
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularStar
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.UniqueGlued

/-!
# The discs near a building are numbered

For each long neck there is a glued disc, and up to symmetries it is the only one near the building
with this length of the neck.  All discs near the building have a neck of some length, which is
smooth along arcs of discs.  So the length numbers the classes of the discs near the building.

## Main results

* `KnotContact.Gluing.IsStar.exists_forall_hasNeck`: there are discs with all long necks.
* `KnotContact.Gluing.IsStar.eventually_isMoved`: discs with one length of the neck.
* `KnotContact.Gluing.IsStar.exists_isNumberedEnd`: the discs near a building are numbered.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc cylinderMaps)

/-- The symmetries compose. -/
theorem moved_affine (u : HalfMap) (q : ℝ × ℝ × ℝ) (a b c : ℝ) :
    EqOn ((u.affine q).moved a b c)
      (u.moved (q.1 + a) (Real.exp q.1 * b + q.2.1) (q.2.2 + c)) {z | 0 < z.im} := by
  intro z (hz : 0 < z.im)
  have h1 : 0 < (Real.exp a * z + b : ℂ).im := by
    rw [add_comm, Compactness.im_affine]
    exact mul_pos (Real.exp_pos a) hz
  rw [moved_moved, ← u.toComplex_affine q h1]
  rfl

/-- Affine maps with allowed scalings are symmetries. -/
theorem isMoved_affine {S : Subgroup ℝˣ} (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (u : HalfMap)
    {q : ℝ × ℝ × ℝ} (hq : S = ⊥ → q.2.2 = 0) : HalfMap.IsMoved S u (u.affine q) := by
  refine ⟨_, Units.mk0 _ (Real.exp_pos q.2.2).ne', ?_, rfl⟩
  obtain rfl | rfl := hS
  · simp [hq rfl]
  · exact Real.exp_pos _

/-- Maps that agree after affine maps and scalings agree up to a symmetry. -/
theorem isMoved_of_affine_eq {S : Subgroup ℝˣ} (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ)
    {u v : HalfMap} {q q' : ℝ × ℝ × ℝ} (h : u.affine q = v.affine q')
    (hq : S = ⊥ → q.2.2 = q'.2.2) : HalfMap.IsMoved S u v := by
  have h1 : u.affine (q.1, q.2.1, q.2.2 - q'.2.2) = v.affine (q'.1, q'.2.1, 0) := by
    ext z : 1
    have h2 := congr($h z)
    rw [HalfMap.affine_apply, HalfMap.affine_apply, Prod.mk.injEq] at h2 ⊢
    refine ⟨h2.1, ?_⟩
    rw [sub_eq_neg_add, Real.exp_add, mul_smul, h2.2, smul_smul, ← Real.exp_add, neg_add_cancel]
  have h2 := isMoved_affine hS v (q := (q'.1, q'.2.1, 0)) fun _ => rfl
  rw [← h1] at h2
  exact (HalfMap.isMoved_equivalence S).trans (isMoved_affine hS u fun h => sub_eq_zero.2 (hq h))
    ((HalfMap.isMoved_equivalence S).symm h2)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **Discs with one length of the neck** are moved by symmetries. -/
theorem IsStar.eventually_isMoved (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀)
    {S₀ S₁ : Subgroup ℝˣ} (hS₀ : S₀ = ⊥ ∨ S₀ = Units.posSubgroup ℝ)
    (hS₁ : S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ cylinderMaps T₀ L R V c e₀,
      ∀ v' ∈ cylinderMaps T₀ L R V c e₀, ∀ s, HasNeck N ρ D E p S₀ S₁ ε v s →
        HasNeck N ρ D E p S₀ S₁ ε v' s → HalfMap.IsMoved (S₀ ⊓ S₁) v v' := by
  filter_upwards [h.eventually_eq hV hN hδ hδ₀ hr, self_mem_nhdsWithin] with ρ H (hρ : 0 < ρ)
  by_contra hcon
  obtain ⟨ε, hε, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hcon
  choose v hv v' hv' s hn hn' hvv' using hcon
  let w (i : Bool) (m : ℕ) : HalfMap := cond i (v m) (v' m)
  have hw (i : Bool) (m : ℕ) : w i m ∈ cylinderMaps T₀ L R V c e₀ ∧
      HasNeck N ρ D E p S₀ S₁ (ε m) (w i m) (s m) := by
    cases i
    · exact ⟨hv' m, hn' m⟩
    · exact ⟨hv m, hn m⟩
  choose hw a b c₁ a' b' hn using hw
  have hU i m : (w i m).affine (a i m, b i m, c₁ i m) ∈ cylinderMaps (T (s m)) L R V c e₀ :=
    (hT (s m) (c₁ i m) (hn i m).eq_zero (hn i m).add_eq_zero).symm.cylinderMaps_subset
      (hV.affine_mem_cylinderMaps hT₀ (hw i m) (a i m, b i m, c₁ i m))
  choose x u hx hu hux using hU
  have hux' i m : EqOn ((w i m).affine (a i m, b i m, c₁ i m)).toComplex (u i m) {z | 0 < z.im} :=
    fun z hz => (HalfMap.toComplex_coe _ ⟨z, hz⟩).trans (hux i m ⟨z, hz⟩)
  have htop i m : EqOn ((w i m).moved (a i m) (b i m) (c₁ i m)) (u i m) {z | 0 < z.im} :=
    fun z hz => ((w i m).toComplex_affine (a i m, b i m, c₁ i m) hz).symm.trans (hux' i m hz)
  have hlow i m l : EqOn ((w i m).moved (a i m + a' i m l) (Real.exp (a i m) * b' i m l + b i m)
      (c₁ i m + s m)) (fun z => scaleFibre (Real.exp (s m))
        (u i m (b' i m l + Real.exp (a' i m l) * z))) {z | 0 < z.im} := fun z (hz : 0 < z.im) => by
    have h1 : 0 < (b' i m l + Real.exp (a' i m l) * z : ℂ).im := by
      rw [Compactness.im_affine]
      exact mul_pos (Real.exp_pos _) hz
    rw [← moved_affine (w i m) (a i m, b i m, c₁ i m) _ _ _ hz, HalfMap.moved, add_comm (_ * z),
      hux' i m h1]
    rfl
  have hlim i := tendsto_of_hasNeckAt hε (hn i)
  have hs := (hlim true).1
  have hu' i m : IsEndDisc (T (s m)) L R V (fun y => x i m (j.symm y)) c (starEnds p e e')
      (u i m) := by
    have h1 := (hu i m).comp_equiv j.symm
    simpa only [he, j.apply_symm_apply] using h1
  have hstar i := h.exists_tendstoStar hV hs (hu' i) (fun m y z hyz => ?_)
    ((hlim i).2.1.congr (htop i)) (q := b' i) (t := fun m l => Real.exp (a' i m l))
    (fun m l => Real.exp_pos _) (fun l => Real.tendsto_exp_atBot.comp ((hlim i).2.2 l).1)
    (fun l => ((hlim i).2.2 l).2.1) fun l => ((hlim i).2.2 l).2.2.congr fun m => hlow i m l
  · choose q t r hq ht hstar using hstar
    obtain ⟨hε0, hε1⟩ := tendsto_nhdsWithin_iff.1 hε
    obtain ⟨m, hm⟩ := (H s u _ q t r hs hu' hstar fun i => by
      filter_upwards [hε0.eventually_le_const hρ, hε1] with m h1 h2
      refine ⟨((hn i m).isNormal.mono h2 h1).congr h.isSpread.1 hρ (htop i m), fun l => ?_⟩
      rw [hq, ht]
      exact (((hn i m).isNormal_lower l).mono h2 h1).congr (h.isSpread_lower l).1 hρ
        (hlow i m l)).exists
    refine hvv' m (isMoved_of_affine_eq ?_ (q := (a true m, b true m, c₁ true m))
      (q' := (a false m, b false m, c₁ false m)) ?_ fun h0 => ?_)
    · obtain rfl | rfl := hS₀ <;> obtain rfl | rfl := hS₁ <;> simp
    · ext z : 1
      exact (hux true m z).trans ((hm z z.im_pos).trans (hux false m z).symm)
    · change c₁ true m = c₁ false m
      obtain rfl | rfl := hS₀
      · rw [(hn true m).eq_zero rfl, (hn false m).eq_zero rfl]
      obtain rfl | rfl := hS₁
      · linarith [(hn true m).add_eq_zero rfl, (hn false m).add_eq_zero rfl]
      · exact absurd ((inf_idem _).symm.trans h0) posSubgroup_ne_bot
  · refine hx i m ((lt_trichotomy (j.symm y) (j.symm z)).resolve_right ?_)
    rintro (h1 | h1)
    · obtain rfl := j.symm.injective h1
      simp at hyz
    · have h2 := hj _ _ h1
      simp only [j.apply_symm_apply] at h2
      obtain h3 | h3 := hyz <;> obtain h4 | h4 := h2
      · exact h3.asymm h4
      · exact h3.ne' h4.1
      · exact h4.ne' h3.1
      · exact h3.2.asymm h4.2

/-- **There are discs with all long necks.** -/
theorem IsStar.exists_forall_hasNeck (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V) (hN : IsRetraction L N) (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) {S₀ S₁ : Subgroup ℝˣ} (hS : S₀ = ⊥ → S₁ ≠ ⊥)
    {T₀ : Target} (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u : ℝ → HalfMap, ∀ ε > 0, ∀ᶠ s in atTop,
      u s ∈ cylinderMaps T₀ L R V c e₀ ∧ HasNeck N ρ D E p S₀ S₁ ε (u s) s := by
  classical
  obtain ⟨g, a, q, t, hg, hgn, hgs⟩ := h.exists_glued hV hR hN hδ hδ₀ hr
  have hw s : ∃ v : HalfMap, ContinuousOn (g s) {z | 0 < z.im} → ∀ z : ℍ, v z = g s z := by
    by_cases hc : ContinuousOn (g s) {z | 0 < z.im}
    · exact ⟨⟨fun z => g s z, hc.comp_continuous continuous_coe fun z => z.im_pos⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose w hw using hw
  -- the scalings
  obtain ⟨b, hb₀, hb₁⟩ : ∃ b : ℝ → ℝ, (S₀ = ⊥ → ∀ s, b s = 0) ∧ (S₁ = ⊥ → ∀ s, b s + s = 0) := by
    by_cases h1 : S₁ = ⊥
    · exact ⟨fun s => -s, fun h0 => absurd h1 (hS h0), fun _ s => neg_add_cancel s⟩
    · exact ⟨0, fun _ _ => rfl, fun h0 => absurd h0 h1⟩
  refine ⟨fun s => (w s).affine (0, 0, -b s), fun ε hε => ?_⟩
  have hstar : ∀ᶠ s in atTop, StrictMono (fun x => a s (j x)) ∧ ∀ i, 0 < t s (p i) ∧
      Real.log (t s (p i)) < -ε⁻¹ ∧ |q s (p i) - D.point (p i)| < ε := by
    by_contra hcon
    obtain ⟨s, hs, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    obtain ⟨r, hr⟩ := hgs s hs
    have h1 : ∀ᶠ m in atTop, ∀ x y, x < y → a (s m) (j x) < a (s m) (j y) :=
      eventually_all.2 fun x => eventually_all.2 fun y => by
        by_cases hxy : x < y
        · filter_upwards [hr.eventually_lt ((hj x y hxy).imp_left (h.isSpread.2 ·))] with m hm _
            using hm
        · exact .of_forall fun _ h => absurd h hxy
    have h2 : ∀ᶠ m in atTop, ∀ i, Real.log (t (s m) (p i)) < -ε⁻¹ := eventually_all.2 fun i =>
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hr.tendsto_size ⟨i, rfl⟩,
        .of_forall fun m => (hr.pos m _ ⟨i, rfl⟩).1⟩)).eventually_lt_atBot _
    have h3 : ∀ᶠ m in atTop, ∀ i, |q (s m) (p i) - D.point (p i)| < ε := eventually_all.2 fun i =>
      (tendsto_iff_dist_tendsto_zero.1 (hr.top.tendsto_point (p i))).eventually_lt_const hε
    obtain ⟨m, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
    exact hcon m ⟨h1, fun i => ⟨(hr.pos m _ ⟨i, rfl⟩).1, h2 i, h3 i⟩⟩
  filter_upwards [hg, hgn ρ hρ ε hε, hstar, eventually_gt_atTop ε⁻¹] with s h1 h2 h3 h4
  have hws := hw s h1.contDiffOn.1.continuousOn
  have hws' : w s ∈ cylinderMaps (T s) L R V c e₀ := by
    refine ⟨fun x => a s (j x), g s, h3.1, ?_, hws⟩
    have h5 := h1.comp_equiv j
    simpa only [← he] using h5
  have hmov (α β χ : ℝ) : EqOn (fun z => scaleFibre (Real.exp (χ - b s)) (g s (β + Real.exp α * z)))
      (((w s).affine (0, 0, -b s)).moved α β χ) {z | 0 < z.im} := fun z (hz : 0 < z.im) => by
    have h5 : 0 < (β + Real.exp α * z : ℂ).im := by
      rw [Compactness.im_affine]
      exact mul_pos (Real.exp_pos _) hz
    have h6 := ((w s).toComplex_coe ⟨_, h5⟩).trans (hws ⟨_, h5⟩)
    rw [moved_affine _ _ _ _ _ hz, HalfMap.moved, zero_add, Real.exp_zero, one_mul, add_zero,
      neg_add_eq_sub, add_comm (_ * z), h6]
    rfl
  constructor
  · have h5 := (hT s (b s) (hb₀ · s) (hb₁ · s)).scale (Real.exp_ne_zero (-(-b s)))
    rw [Target.scale_scale, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Target.scale_one] at h5
    exact h5.cylinderMaps_subset (hV.affine_mem_cylinderMaps (h.mem s) hws' (0, 0, -b s))
  · refine ⟨0, 0, b s, fun i => Real.log (t s (p i)), fun i => q s (p i), h4, (hb₀ · s), (hb₁ · s),
      h2.1.congr h.isSpread.1 hε fun z hz => ?_, fun i => (h3.2 i).2.1, fun i => (h3.2 i).2.2,
      fun i => (h2.2 i).congr (h.isSpread_lower i).1 hε fun z hz => ?_⟩
    · rw [← hmov _ _ _ hz]
      simp [scaleFibre]
    · rw [← hmov _ _ _ hz]
      simp [Real.exp_log (h3.2 i).1]

/-- **The discs near a building are numbered** by the length of the neck. -/
theorem IsStar.exists_isNumberedEnd (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V) (hN : IsRetraction L N) (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) {S S₀ S₁ : Subgroup ℝˣ} (hD : D.IsSlice N S₀)
    (hE : ∀ i, (E i).IsSlice N S₁) (hS : S = S₀ ⊓ S₁)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ι = 1)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T₀ L R V c e₀)
    (hA' : ∀ v : ℕ → HalfMap, (∀ m, v m ∈ cylinderMaps T₀ L R V c e₀) →
      TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v →
        ∀ᶠ m in atTop, v m ∈ A)
    {Nb : ℝ → Set (MapModuli S A)} (hmono : ∀ ε ε', 0 < ε → ε ≤ ε' → Nb ε ⊆ Nb ε')
    (hNb : ∀ v : ℕ → A, (∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map
        (fun i => (E i).map) fun m => v (φ m))
    (hNb' : ∀ v : ℕ → A, TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map)
      (fun m => v m) → ∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε)
    {κ : HalfMap → (ℍ → Phase) → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hκ : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t s a b b₀ : ℝ) (a' b' : ι → ℝ)
      (r : ℝ), IsSmoothArcAt γ t → (∀ᶠ t' in 𝓝 t, γ t' ∈ A) →
        IsCrossing S (γ t) (arcVelocity γ t) →
          HasNeckAt N ρ D E p S₀ S₁ ε (γ t) s a b b₀ a' b' →
            IsNeckVelocity N ρ D E S₀ S₁ γ t s a b b₀ a' b' r →
              0 < (σ * κ (γ t) (arcVelocity γ t) : ℝ) * r) :
    ∃ G u, IsNumberedEnd S A κ Nb G u σ := by
  subst hS
  have hS₀ : S₀ = ⊥ ∨ S₀ = Units.posSubgroup ℝ := hD.1.imp And.left And.left
  have hS₁ : S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ := hS'.imp And.right And.left
  have hι : S₁ = ⊥ ∨ Nat.card ι = 1 := hS'.imp And.right And.right
  have hne : S₀ = ⊥ → S₁ ≠ ⊥ := fun h0 h1 => hS'.elim
    (fun h => posSubgroup_ne_bot (h.1.symm.trans h0))
    fun h => posSubgroup_ne_bot (h.1.symm.trans h1)
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun m => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  obtain ⟨ρ, ⟨hρ₁, hρ₂, hρ₃⟩, hρ⟩ := (((h.eventually_isMoved hV hN hδ hδ₀ hr hS₀ hS₁ hT₀ hT j he
    hj).and ((h.eventually_velocity hV hN hD hE hι hT₀).and hκ)).and self_mem_nhdsWithin).exists
  obtain ⟨u, hu⟩ := h.exists_forall_hasNeck hV hR hN hδ hδ₀ hr hne hT j he hj hρ
  have huA : ∀ᶠ s in atTop, u s ∈ A := by
    by_contra hcon
    have h1 (m : ℕ) := ((not_eventually.1 hcon).and_eventually
      (hu (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat)).exists
    choose s h1 h2 using h1
    obtain ⟨m, hm⟩ := (hA' _ (fun m => (h2 m).1)
      (tendstoNeck_of_hasNeck hlim fun m => (h2 m).2)).exists
    exact h1 m hm
  refine ⟨HasNeck N ρ D E p S₀ S₁, u, hσ, fun ε hε => ?_, ?_, fun ε hε => ?_, fun ε hε => ?_, ?_⟩
  · filter_upwards [huA, hu ε hε] with s h1 h2 using ⟨h1, h2.2⟩
  · obtain ⟨ε₁, h1, hε₁⟩ := (hρ₁.and self_mem_nhdsWithin).exists
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hu ε₁ hε₁)
    filter_upwards [Ioc_mem_nhdsGT hε₁, tendsto_inv_nhdsGT_zero.eventually_ge_atTop s₀]
      with ε h2 h3 v hv s hs
    obtain ⟨h4, h5⟩ := hs₀ s (h3.trans hs.inv_lt.le)
    exact h1 _ h4 v (hA hv) s h5 (hs.mono h2.1 h2.2)
  · by_contra hcon
    push Not at hcon
    choose v hv hv' using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨φ, -, hφ⟩ := hNb v fun ε' hε' => by
      filter_upwards [(tendsto_nhdsWithin_iff.1 hlim).1.eventually_le_const hε'] with m hm
      exact hmono _ _ Nat.one_div_pos_of_nat hm (hv m)
    obtain ⟨s, hs⟩ := h.exists_hasNeck hV hN hD hE hι hT₀ (fun m => hA (v (φ m)).2) hφ hρ
    obtain ⟨m, hm⟩ := (hs ε hε).exists
    exact hv' _ _ hm.inv_lt hm
  · by_contra hcon
    push Not at hcon
    choose v s hs hv using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨m, hm⟩ := (hNb' v (tendstoNeck_of_hasNeck hlim hs) ε hε).exists
    exact hv m hm
  · filter_upwards [hρ₂, hρ₃] with ε h1 h2 γ t₀ s hγ hγA hcr hs
    obtain ⟨a, b, b₀, a', b', hn⟩ := hs
    obtain ⟨r, r', hr, hr', hrn, hv⟩ := h1 γ t₀ s a b b₀ a' b' hγ (hA hγA.self_of_nhds) hn
    exact ⟨r, r', hr, hr', hrn, h2 γ t₀ s a b b₀ a' b' r' hγ hγA hcr hn hv⟩

end KnotContact.Gluing

end
