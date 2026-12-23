/-
Discs near a building of two levels, and discs that converge to it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckFactors
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Near a building

The neighbourhoods of a building of two levels in the space of discs up to symmetries admit all
Möbius transformations.  If affine maps are enough, discs that are in smaller and smaller
neighbourhoods converge to the building, with a neck the length of which tends to infinity, and
discs that converge to it are in the neighbourhoods.

## Main results

* `KnotContact.Gluing.IsStar.tendsto_length`: necks get long.
* `KnotContact.Gluing.IsStar.exists_tendstoNeck`: the neighbourhoods of a building.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoTarget cylinderMaps)

/-- The maps of a class near a building are near it. -/
theorem isNearBuilding_of_mk_mem {S : Subgroup ℝˣ} {Z Z' : Set ℝˣ} {A : Set HalfMap} {ι : Type*}
    {D : HalfMap} {E : ι → HalfMap} {x y : ι → OnePoint ℝ} {ε : ℝ}
    (hZ : ∀ s ∈ S, ∀ b ∈ Z, b * s ∈ Z) (hZ' : ∀ s ∈ S, ∀ b ∈ Z', b * s ∈ Z') {v : A}
    (hv : MapModuli.mk S v ∈ buildingNhd Z Z' A D E x y ε) : IsNearBuilding Z Z' D E x y ε v := by
  obtain ⟨w, ⟨g, b, hb, h1, h2⟩, hw⟩ := hv
  obtain ⟨k, s, hs, hk⟩ := MapModuli.mk_eq_mk.1 hw.symm
  have h3 (g : SL(2, ℝ)) (b : ℝˣ) : HalfMap.move g b w = HalfMap.move (k * g) (b * s : ℝˣ) v := by
    rw [← hk, HalfMap.move_move, Units.val_mul]
  refine ⟨k * g, b * s, hZ s hs b hb, h3 g b ▸ h1, fun i => ?_⟩
  obtain ⟨h, b', hb', h4, h5, h6⟩ := h2 i
  exact ⟨h, b' * s, hZ' s hs b' hb', h4, h5, mul_assoc k g h ▸ h3 (g * h) b' ▸ h6⟩

/-- Where symmetries are nearly affine, maps near a disc are near it after affine maps. -/
theorem IsNearlyAffine.exists_move {A : Set HalfMap} {T T' : Target} {W : HalfMap}
    (h : IsNearlyAffine A T T' W) {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ A) {g : ℕ → SL(2, ℝ)}
    {s : ℕ → ℝ} (hs : ∀ m, 0 < s m) (hT : TendstoTarget (fun m => T.scale (s m)⁻¹) T')
    (hconv : Tendsto (fun m => (v m).move (g m) (s m)) atTop (𝓝 W)) :
    ∃ k : ℕ → SL(2, ℝ), (∀ m, k m 1 0 = 0) ∧ Tendsto (fun m => (g m)⁻¹ * k m) atTop (𝓝 1) ∧
      Tendsto (fun m => (v m).move (k m) (s m)) atTop (𝓝 W) := by
  obtain ⟨k, hk, h1⟩ := h v g s hv hs hT hconv
  exact ⟨k, hk, h1, by simpa using tendsto_move_mul hconv h1⟩

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} {V : Cylinders ν}
  {N : Phase → Phase} {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- The end of a lower disc, numbered by the punctures that remain. -/
theorem IsStar.isEndDisc_numbered (h : IsStar 𝒯 L R V N δ D E p c e e' T) {i₀ : ι}
    (hi₀ : ∀ i, i = i₀) {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k')
    (he : ∀ x, e₀ x = starEnds p e e' (j x)) :
    IsEndDisc (E i₀).target L R V
      (fun x : {x // source p k' (j x) = p i₀} => starPoint p E (j x)) (e (p i₀))
      (fun x => e₀ x) (E i₀).map := by
  let τ (y : Fin (k' i₀)) : {x // source p k' (j x) = p i₀} :=
    ⟨j.symm (.inr ⟨i₀, y⟩), by rw [j.apply_symm_apply]; rfl⟩
  have hτ (y) : j (τ y) = .inr ⟨i₀, y⟩ := j.apply_symm_apply _
  have hτ' : Function.Bijective τ := by
    refine ⟨fun y y' h1 => ?_, ?_⟩
    · have h2 := (hτ y).symm.trans ((congrArg (fun x => j x.1) h1).trans (hτ y'))
      simpa using h2
    · rintro ⟨x, hx⟩
      rcases hjx : j x with l | ⟨i, y⟩
      · rw [hjx] at hx
        exact absurd ⟨i₀, hx.symm⟩ l.2
      · obtain rfl := hi₀ i
        exact ⟨y, Subtype.ext (j.symm_apply_eq.2 hjx.symm)⟩
  have h1 := (h.isEndDisc_lower i₀).2.comp_equiv (Equiv.ofBijective τ hτ').symm
  convert h1 using 1
  all_goals
    funext x
    obtain ⟨y, rfl⟩ := hτ'.2 x
    rw [← Equiv.ofBijective_apply τ hτ', Equiv.symm_apply_apply, Equiv.ofBijective_apply]
  · rw [hτ]
    rfl
  · rw [he, hτ]
    rfl

/-- **Necks get long** where the scalings keep the target. -/
theorem IsStar.tendsto_length (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {i₀ : ι} (hi₀ : ∀ i, i = i₀) {K : ℕ} {e₀ : Fin K → ν}
    (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ cylinderMaps T₀ L R V c e₀) {a b s a' b' r : ℕ → ℝ}
    (hT : TendstoTarget (fun m => T₀.scale (Real.exp (s m))⁻¹) D.target)
    (hT' : TendstoTarget (fun m => T₀.scale (Real.exp (s m + r m))⁻¹) (E i₀).target)
    (hD : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (s m)) D.map atTop
      {z | 0 < z.im})
    (ha' : Tendsto a' atTop atBot) (hb' : Tendsto b' atTop (𝓝 (D.point (p i₀))))
    (hE : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m + a' m) (Real.exp (a m) * b' m + b m)
      (s m + r m)) (E i₀).map atTop {z | 0 < z.im}) : Tendsto r atTop atTop := by
  have hp (i) : p i = p i₀ := congrArg p (hi₀ i)
  have hw' := h.isEndDisc_numbered hi₀ j he
  have hfree : ∀ i ∉ ({p i₀} : Set (Fin k)), ∃! x, source p k' (j x) = i := by
    intro i hi
    have hi' : i ∉ range p := fun ⟨i', h1⟩ => hi (h1 ▸ hp i')
    refine ⟨j.symm (.inl ⟨i, hi'⟩), by simp [source], fun x (hx : source p k' (j x) = i) =>
      (j.symm_apply_eq.2 ?_).symm⟩
    rcases hjx : j x with l | ⟨i', y⟩ <;> rw [hjx] at hx
    · exact congrArg Sum.inl (Subtype.ext hx.symm)
    · exact absurd ⟨i', hx⟩ hi'
  have hend : ∀ x, source p k' (j x) ∉ ({p i₀} : Set (Fin k)) → e₀ x = e (source p k' (j x)) := by
    intro x hx
    rw [he]
    rcases hjx : j x with l | ⟨i', y⟩
    · rfl
    · rw [hjx] at hx
      exact absurd (hp i') hx
  have hord : ∀ x y, (D.point (source p k' (j x)) < D.point (source p k' (j y)) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y)) →
        x < y := by
    intro x y hxy
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with rfl | h2
    · exact hxy.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
    · rcases hj y x h2 with h3 | h3
      · have h4 := h.isSpread.2 h3
        exact hxy.elim (lt_asymm h4) fun h => h4.ne (congrArg D.point h.1).symm
      · exact hxy.elim (fun h => h.ne (congrArg D.point h3.1).symm) fun h => lt_asymm h.2 h3.2
  exact (tendsto_factor_of_moved hV hT₀ h.isEndDisc ⟨(h.isEndDisc_lower i₀).1, hw'⟩ hfree hend hord
    hv hT hT' hD ha' hb' hE).1 (h.action_pos.2 i₀)

/-- Scalings are positive. -/
theorem scaling_pos {S : Subgroup ℝˣ} (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) {b : ℝˣ} (hb : b ∈ S) :
    0 < (b : ℝ) := by
  rcases hS with rfl | rfl
  · simp [Subgroup.mem_bot.1 hb]
  · exact hb

/-- The trivial group has the trivial scaling only. -/
theorem log_scaling {S : Subgroup ℝˣ} {b : ℝˣ} (hb : b ∈ S) (hS : S = ⊥) : Real.log b = 0 := by
  subst hS
  simp [Subgroup.mem_bot.1 hb]

/-- **Discs that are nearer and nearer to a building converge to it.** -/
theorem IsStar.tendstoNeck (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    {S₀ S₁ : Subgroup ℝˣ} (hS : S₀ = ⊥ ∨ S₀ = Units.posSubgroup ℝ)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ι = 1)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T₀ L R V c e₀) {u₀ : HalfMap} {u₁ : ι → HalfMap}
    (hu₀ : ∀ z : ℍ, u₀ z = D.map z) (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = (E i).map z)
    (ha₀ : IsNearlyAffine A T₀ D.target u₀) (ha₁ : ∀ i, IsNearlyAffine A T₀ (E i).target (u₁ i))
    {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ A) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hε0 : ∀ m, 0 < ε m)
    (hnear : ∀ m, IsNearBuilding {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε m)}
      {b | b ∈ S₁ ∧ (S₀ = ⊥ → (ε m)⁻¹ < (b : ℝ))} u₀ u₁
        (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) (ε m) (v m)) :
    TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v := by
  have hS₁ : S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ := hS'.imp And.right And.left
  choose g s hs hg hlow using hnear
  choose g' s' hs' hx _ hg' using hlow
  have hs0 (m) : Real.exp (Real.log (s m)) = s m := Real.exp_log (scaling_pos hS (hs m).1)
  have hs0' (m i) : Real.exp (Real.log (s' m i)) = s' m i :=
    Real.exp_log (scaling_pos hS₁ (hs' m i).1)
  have hlim (hb : S₁ = ⊥) : Tendsto (fun m => -Real.log (s m)) atTop atTop := by
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => scaling_pos hS (hs m).1⟩
    exact squeeze_zero (fun m => (scaling_pos hS (hs m).1).le) (fun m => ((hs m).2 hb).le)
      hε
  have hlim' (hb : S₀ = ⊥) (i) : Tendsto (fun m => Real.log (s' m i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun m => ((hs' m i).2 hb).le)
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨hε, .of_forall hε0⟩)))
  -- the targets
  have hTD : TendstoTarget (fun m => T₀.scale (Real.exp (Real.log (s m)))⁻¹) D.target := by
    obtain ⟨ℓ, hℓ, hℓ'⟩ : ∃ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop ∧
        ∀ m, S₁ = ⊥ → Real.log (s m) + ℓ m = 0 := by
      by_cases hb : S₁ = ⊥
      · exact ⟨_, hlim hb, fun m _ => add_neg_cancel _⟩
      · exact ⟨_, tendsto_natCast_atTop_atTop, fun m h => absurd h hb⟩
    obtain ⟨b, -, -, hb⟩ := h.isAbove
    refine tendstoTarget_congr (hb.tendstoTarget hℓ) fun m => ?_
    rw [← Real.exp_neg]
    exact hT _ _ (log_scaling (hs m).1) (hℓ' m)
  have hTE (i) :
      TendstoTarget (fun m => T₀.scale (Real.exp (Real.log (s' m i)))⁻¹) (E i).target := by
    obtain ⟨ℓ, hℓ, hℓ'⟩ : ∃ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop ∧
        ∀ m, S₀ = ⊥ → Real.log (s' m i) - ℓ m = 0 := by
      by_cases hb : S₀ = ⊥
      · exact ⟨_, hlim' hb i, fun m _ => sub_self _⟩
      · exact ⟨_, tendsto_natCast_atTop_atTop, fun m h => absurd h hb⟩
    obtain ⟨b, -, -, hb⟩ := h.isBelow i
    refine tendstoTarget_congr (hb.tendstoTarget hℓ) fun m => ?_
    have h1 := (hT (ℓ m) (Real.log (s' m i) - ℓ m) (hℓ' m) fun h => by
      rw [sub_add_cancel, log_scaling (hs' m i).1 h]).scale (Real.exp_pos (-ℓ m)).ne'
    rw [Target.scale_scale, ← Real.exp_add, neg_sub, sub_add_eq_add_sub, add_neg_cancel,
      zero_sub] at h1
    rwa [← Real.exp_neg]
  -- affine maps
  have hnear {U : ℕ → HalfMap} {W : HalfMap} (hU : ∀ m, IsNearMap (ε m) (U m) W) :
      Tendsto U atTop (𝓝 W) := tendsto_iff_isNearMap.2 fun η hη =>
    (hε.eventually_le_const hη).mono fun m hm => (hU m).mono (hε0 m) hm
  obtain ⟨k, hk, hgk, hkD⟩ := ha₀.exists_move hv (g := g) (fun m => Real.exp_pos (Real.log (s m)))
    hTD (by simpa only [hs0] using hnear hg)
  have hlow (i) := (ha₁ i).exists_move hv (g := fun m => g m * g' m i)
    (fun m => Real.exp_pos (Real.log (s' m i))) (hTE i)
    (by simpa only [hs0'] using hnear fun m => hg' m i)
  choose k' hk' hgk' hkE using hlow
  have hw (i) : Tendsto (fun m => ((((k m)⁻¹ * k' i m) • I : ℍ) : ℂ)) atTop
      (𝓝 (D.point (p i) : ℝ)) := by
    have h1 : Tendsto (fun m => ((g' m i • I : ℍ) : ℂ)) atTop (𝓝 (D.point (p i) : ℝ)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun m => le_of_lt (hx m i)) hε)
    have h2 := tendsto_smul_boundary h1 (by simpa using hgk.inv) (hgk' i)
    refine h2.congr fun m => ?_
    congr 2
    group
  have hexp (z : ℍ) : Real.exp (Real.log z.im) = z.im := Real.exp_log z.im_pos
  have hkz (m) (z : ℍ) : ((k m • z : ℍ) : ℂ) = (k m • I : ℍ).re +
      Real.exp (Real.log (k m • I : ℍ).im) * z := by
    rw [hexp, add_comm]
    exact coe_smul_of_apply_eq_zero (hk m) z
  have hkz' (i m) (z : ℍ) : ((k' i m • z : ℍ) : ℂ) =
      (Real.exp (Real.log (k m • I : ℍ).im) * (((k m)⁻¹ * k' i m) • I : ℍ).re +
        (k m • I : ℍ).re : ℝ) + Real.exp (Real.log (k m • I : ℍ).im +
          Real.log (((k m)⁻¹ * k' i m) • I : ℍ).im) * z := by
    have h1 := hkz m (((k m)⁻¹ * k' i m) • I)
    rw [← mul_smul, mul_inv_cancel_left] at h1
    have h2 := coe_smul_of_apply_eq_zero (hk' i m) z
    rw [h1] at h2
    rw [Real.exp_add]
    simp only [hexp] at h2 ⊢
    rw [h2, Compactness.im_affine]
    simp
    ring
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ → ℝ, (∀ m i, Real.log (s m) + r m = Real.log (s' m i)) ∧
      (S₁ = ⊥ → ∀ m, Real.log (s m) + r m = 0) := by
    rcases hS' with ⟨-, hb⟩ | ⟨hb, hι⟩
    · exact ⟨fun m => -Real.log (s m), fun m i => by
        rw [log_scaling (hs' m i).1 hb, add_neg_cancel], fun _ _ => add_neg_cancel _⟩
    · obtain ⟨i₀, hi₀⟩ := Nat.card_eq_one_iff_exists.1 hι
      refine ⟨fun m => Real.log (s' m i₀) - Real.log (s m), fun m i => ?_, fun hb' m => ?_⟩
      · rw [hi₀ i, add_sub_cancel]
      · rw [add_sub_cancel, log_scaling (hs' m i₀).1 hb']
  -- convergence
  have hD := (tendstoLocallyUniformlyOn_iff_tendsto
    (fun m z => (move_eq_moved (hkz m) (v m) (Real.log (s m)) z).symm) hu₀).2 hkD
  have ha (i) : Tendsto (fun m => Real.log (((k m)⁻¹ * k' i m) • I : ℍ).im) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_im.tendsto _).comp (hw i), .of_forall fun m => UpperHalfPlane.im_pos _⟩)
  have hb (i) : Tendsto (fun m => (((k m)⁻¹ * k' i m) • I : ℍ).re) atTop (𝓝 (D.point (p i))) :=
    (Complex.continuous_re.tendsto _).comp (hw i)
  have hE (i) := (tendstoLocallyUniformlyOn_iff_tendsto
    (fun m z => (move_eq_moved (hkz' i m) (v m) (Real.log (s' m i)) z).symm) (hu₁ i)).2 (hkE i)
  simp only [← hr] at hE hTE
  refine ⟨r, _, _, _, _, _, ?_, fun hb m => log_scaling (hs m).1 hb, hr', hD, fun i =>
    ⟨ha i, hb i, hE i⟩⟩
  rcases hS' with ⟨-, hb'⟩ | ⟨-, hι⟩
  · exact (hlim hb').congr fun m => by linarith [hr' hb' m]
  obtain ⟨i₀, hi₀⟩ := Nat.card_eq_one_iff_exists.1 hι
  rcases hS with hb' | -
  · exact (hlim' hb' i₀).congr fun m => by linarith [hr m i₀, log_scaling (hs m).1 hb']
  · exact h.tendsto_length hV hT₀ hi₀ j he hj (fun m => hA (hv m)) hTD (hTE i₀) hD (ha i₀) (hb i₀)
      (hE i₀)

/-- **Discs that converge to a building are near it.** -/
theorem TendstoNeck.eventually_isNearBuilding [Finite ι] {S₀ S₁ : Subgroup ℝˣ}
    (hS : S₀ = ⊥ ∨ S₀ = Units.posSubgroup ℝ) (hS' : S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ)
    {x : ι → ℝ} {w : ℂ → Phase} {w' : ι → ℂ → Phase} {u₀ : HalfMap} {u₁ : ι → HalfMap}
    (hu₀ : ∀ z : ℍ, u₀ z = w z) (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = w' i z) {v : ℕ → HalfMap}
    (hv : TendstoNeck S₀ S₁ x w w' v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, IsNearBuilding {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε)}
      {b | b ∈ S₁ ∧ (S₀ = ⊥ → ε⁻¹ < (b : ℝ))} u₀ u₁ (fun i => ((x i : ℝ) : OnePoint ℝ)) (fun _ => ∞)
        ε (v m) := by
  obtain ⟨r, a, b, s, a', b', hr, hs, hs', hw, hw'⟩ := hv
  have hmem {S : Subgroup ℝˣ} (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) {t : ℝ} (ht : S = ⊥ → t = 0) :
      Units.mk0 (Real.exp t) (Real.exp_pos t).ne' ∈ S := by
    rcases hS with hb | rfl
    · have h1 : Units.mk0 (Real.exp t) (Real.exp_pos t).ne' = 1 := Units.ext (by simp [ht hb])
      exact h1 ▸ S.one_mem
    · exact Real.exp_pos t
  choose g _ hg using fun m => Compactness.exists_smul_eq_add_mul (b m) (Real.exp_pos (a m))
  choose g' hg0 hg' using fun m i => Compactness.exists_smul_eq_add_mul (b' m i)
    (Real.exp_pos (a' m i))
  have hgg' (i m) (z : ℍ) : (((g m * g' m i) • z : ℍ) : ℂ) =
      (Real.exp (a m) * b' m i + b m : ℝ) + Real.exp (a m + a' m i) * z := by
    rw [mul_smul, hg, hg', Real.exp_add]
    push_cast
    ring
  have h1 := (tendstoLocallyUniformlyOn_iff_tendsto
    (fun m z => (move_eq_moved (hg m) (v m) (s m) z).symm) hu₀).1 hw
  have h2 (i) := (tendstoLocallyUniformlyOn_iff_tendsto
    (fun m z => (move_eq_moved (hgg' i m) (v m) (s m + r m) z).symm) (hu₁ i)).1 (hw' i).2.2
  have h3 (i) : Tendsto (fun m => ((g' m i • I : ℍ) : ℂ)) atTop (𝓝 (x i)) := by
    have h4 := (Complex.continuous_ofReal.tendsto _).comp (hw' i).2.1
    have h5 := (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.comp (hw' i).1)
    simpa [hg'] using h4.add (h5.mul_const Complex.I)
  filter_upwards [tendsto_iff_isNearMap.1 h1 ε hε, hr.eventually_gt_atTop (-Real.log ε),
    eventually_all.2 fun i => tendsto_iff_isNearMap.1 (h2 i) ε hε,
    eventually_all.2 fun i => (tendsto_iff_norm_sub_tendsto_zero.1 (h3 i)).eventually_lt_const hε]
    with m h4 h5 h6 h7
  refine ⟨g m, .mk0 (Real.exp (s m)) (Real.exp_pos _).ne', ⟨hmem hS (hs · m), fun hb => ?_⟩, h4,
    fun i => ⟨g' m i, .mk0 (Real.exp (s m + r m)) (Real.exp_pos _).ne', ⟨hmem hS' (hs' · m),
      fun hb => ?_⟩, h7 i, IsNearBoundary.inv (hg0 m i) (h7 i), h6 i⟩⟩
  · exact (Real.lt_log_iff_exp_lt hε).1 (by linarith [hs' hb m])
  · refine (Real.log_lt_iff_lt_exp (inv_pos.2 hε)).1 ?_
    rw [Real.log_inv, hs hb m, zero_add]
    exact h5

/-- **Discs are near a building if they converge to it.** -/
theorem IsStar.exists_tendstoNeck [Finite ι] (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) {S S₀ S₁ : Subgroup ℝˣ} (hSS : S = S₀ ⊓ S₁)
    (hS : S₀ = ⊥ ∨ S₀ = Units.posSubgroup ℝ)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ι = 1)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T₀ L R V c e₀) {u₀ : HalfMap} {u₁ : ι → HalfMap}
    (hu₀ : ∀ z : ℍ, u₀ z = D.map z) (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = (E i).map z)
    (ha₀ : IsNearlyAffine A T₀ D.target u₀) (ha₁ : ∀ i, IsNearlyAffine A T₀ (E i).target (u₁ i))
    {Z Z' : ℝ → Set ℝˣ}
    (hZ : ∀ ε, Z ε = {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε)})
    (hZ' : ∀ ε, Z' ε = {b | b ∈ S₁ ∧ (S₀ = ⊥ → ε⁻¹ < (b : ℝ))}) :
    (∀ v : ℕ → A, (∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ buildingNhd (Z ε) (Z' ε) A u₀ u₁
        (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map
        (fun i => (E i).map) fun m => v (φ m)) ∧
    ∀ v : ℕ → A, TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map)
      (fun m => v m) → ∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ buildingNhd (Z ε) (Z' ε) A
        u₀ u₁ (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε := by
  subst hSS
  obtain rfl := funext hZ
  obtain rfl := funext hZ'
  refine ⟨fun v hv => ?_, fun v hv ε hε => ?_⟩
  · have hε (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_eventually fun n : ℕ => hv _ (hε n)
    refine ⟨φ, hφ, h.tendstoNeck hV hS hS' hT₀ hT j he hj hA hu₀ hu₁ ha₀ ha₁ (fun m => (v (φ m)).2)
      tendsto_one_div_add_atTop_nhds_zero_nat hε
      fun m => isNearBuilding_of_mk_mem ?_ ?_ (h1 m)⟩
    · refine fun s hs b hb => ⟨S₀.mul_mem hb.1 hs.1, fun h => ?_⟩
      obtain rfl : s = 1 := Subgroup.mem_bot.1 (h ▸ hs.2)
      simpa using hb.2 h
    · refine fun s hs b hb => ⟨S₁.mul_mem hb.1 hs.2, fun h => ?_⟩
      obtain rfl : s = 1 := Subgroup.mem_bot.1 (h ▸ hs.1)
      simpa using hb.2 h
  · exact (hv.eventually_isNearBuilding hS (hS'.imp And.right And.left) hu₀ hu₁ hε).mono
      fun m hm => ⟨v m, hm, rfl⟩

end KnotContact.Gluing
