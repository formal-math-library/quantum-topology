/-
Discs near a building of three discs in a row, and discs that converge to it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Branch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearBuilding
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckFactors
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.TurnedSymmetries

/-!
# Near a branch

Discs with two positive punctures are near a building in which a disc hangs at a positive puncture
of the one before it if they converge to it.  The neighbourhoods of such a building are given with
its upper discs as they are, and the building has one of them turned about.

## Main results

* `KnotContact.Gluing.IsBranch.exists_tendstoBranch_top`: buildings with a disc on top.
* `KnotContact.Gluing.IsBranch.exists_tendstoBranch_middle`: buildings with two discs on top.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoTarget cylinderMaps punctured)

/-- **Symmetries near a building.**  If the classes of maps are in the end in all neighbourhoods of
a building, then a subsequence of the maps converges to its discs after symmetries. -/
theorem exists_subseq_isNearBuilding {S : Subgroup ℝˣ} {A : Set HalfMap} {κ : Type*}
    {Z Z' : ℝ → Set ℝˣ} {D : HalfMap} {E : κ → HalfMap} {x y : κ → OnePoint ℝ}
    (hZ : ∀ ε, ∀ s ∈ S, ∀ b ∈ Z ε, b * s ∈ Z ε) (hZ' : ∀ ε, ∀ s ∈ S, ∀ b ∈ Z' ε, b * s ∈ Z' ε)
    {v : ℕ → A} (hv : ∀ ε > 0, ∀ᶠ m in atTop,
      MapModuli.mk S (v m) ∈ buildingNhd (Z ε) (Z' ε) A D E x y ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℕ → SL(2, ℝ)) (s : ℕ → ℝˣ) (h : κ → ℕ → SL(2, ℝ))
      (s' : κ → ℕ → ℝˣ), (∀ m : ℕ, s m ∈ Z (1 / (m + 1))) ∧
      Tendsto (fun m => HalfMap.move (g m) (s m) (v (φ m))) atTop (𝓝 D) ∧
      ∀ i, (∀ m : ℕ, s' i m ∈ Z' (1 / (m + 1))) ∧
        (∀ ε > 0, ∀ᶠ m in atTop, IsNearBoundary ε (h i m • I) (x i)) ∧
        (∀ ε > 0, ∀ᶠ m in atTop, IsNearBoundary ε ((h i m)⁻¹ • I) (y i)) ∧
        Tendsto (fun m => HalfMap.move (g m * h i m) (s' i m) (v (φ m))) atTop (𝓝 (E i)) := by
  have hε (m : ℕ) : (0 : ℝ) < 1 / (m + 1) := by positivity
  have hlim {ε : ℝ} (h : 0 < ε) : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const h
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_eventually fun m : ℕ => hv _ (hε m)
  choose g s hs hD h2 using fun m => isNearBuilding_of_mk_mem (hZ _) (hZ' _) (h1 m)
  choose h s' hs' hx hy hE using h2
  refine ⟨φ, hφ, g, s, fun i m => h m i, fun i m => s' m i, hs, ?_, fun i => ⟨fun m => hs' m i,
    fun ε hε' => ?_, fun ε hε' => ?_, ?_⟩⟩
  · exact tendsto_iff_isNearMap.2 fun ε hε' => (hlim hε').mono fun m hm => (hD m).mono (hε m) hm
  · exact (hlim hε').mono fun m hm => (hx m i).mono (hε m) hm
  · exact (hlim hε').mono fun m hm => (hy m i).mono (hε m) hm
  · exact tendsto_iff_isNearMap.2 fun ε hε' => (hlim hε').mono fun m hm => (hE m i).mono (hε m) hm

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target} {K : ℕ}
  {e : Fin K → ν}

/-- Where the scalings keep the target, it is that of the middle disc. -/
theorem IsBranch.isSame_middle (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hT : ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) : T.IsSame D₁.target := by
  obtain ⟨b, -, -, hb⟩ := h.isBelow
  have key : ∀ x ∈ punctured, T.acs x = D₁.target.acs x ∧ T.weight x = D₁.target.weight x := by
    intro x hx
    have h1 := hb (b * ‖x.2‖) x hx ((lt_add_one _).le.trans (Real.add_one_le_exp _))
    have h2 := hT _ (Real.exp_pos (-(b * ‖x.2‖)))
    exact ⟨(h2.1 hx).symm.trans h1.1, (h2.2 hx).symm.trans h1.2⟩
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

/-- **Necks get long** where the scalings keep the target. -/
theorem IsBranch.tendsto_length [IsEmpty ι] (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) (hT : ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (j : Fin K ≃ BranchIndex p₀ p k') (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x))
    (hj : ∀ x y, x < y → branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
      branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
        branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y))
    {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ cylinderMaps T L R V c e) {a b s a' b' s' : ℕ → ℝ}
    (hD : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (s m)) D₀.map atTop
      {z | 0 < z.im})
    (hD' : TendstoLocallyUniformlyOn (fun m => (v m).moved (a' m) (b' m) (s' m)) D₁.map atTop
      {z | 0 < z.im})
    (ha : Tendsto (fun m => a' m - a m) atTop atBot)
    (hb : Tendsto (fun m => Real.exp (-a m) * (b' m - b m)) atTop (𝓝 (D₀.point p₀))) :
    Tendsto (fun m => σ * (s' m - s m)) atTop atTop := by
  let f (x : Fin K) : Fin k₀ := Sum.elim Subtype.val (fun _ => p₀) (j x)
  have hf {x y} (hxy : j x = .inr y) : f x = p₀ := by simp [f, hxy]
  have hf' {x y} (hxy : j x = .inl y) : f x = y := by simp [f, hxy]
  let τ (y : Fin k₁) : {x // f x = p₀} :=
    ⟨j.symm (.inr (.inl ⟨y, by simp⟩)), hf (j.apply_symm_apply _)⟩
  have hτ (y) : j (τ y) = .inr (.inl ⟨y, by simp⟩) := j.apply_symm_apply _
  have hτ' : Function.Bijective τ := by
    refine ⟨fun y y' h1 => ?_, ?_⟩
    · have h2 := (hτ y).symm.trans ((congrArg (fun x => j x.1) h1).trans (hτ y'))
      simpa using h2
    · rintro ⟨x, hx⟩
      rcases hjx : j x with l | y | ⟨i, -⟩
      · exact absurd ((hf' hjx).symm.trans hx) l.2
      · exact ⟨y, Subtype.ext (j.symm_apply_eq.2 hjx.symm)⟩
      · exact isEmptyElim i
  have hw' : IsEndDisc D₁.target L R V (fun x : {x // f x = p₀} => branchPoint D₀ D₁ E p₀ p (j x))
      (e₀ p₀) (fun x => e x) D₁.map := by
    have h1 := h.isEndDisc_middle.comp_equiv (Equiv.ofBijective τ hτ').symm
    convert h1 using 1
    all_goals
      funext x
      obtain ⟨y, rfl⟩ := hτ'.2 x
      rw [← Equiv.ofBijective_apply τ hτ', Equiv.symm_apply_apply, Equiv.ofBijective_apply]
    · rw [hτ]
      rfl
    · rw [he, hτ]
      rfl
  have hfree : ∀ i ≠ p₀, ∃! x, f x = i := by
    intro i hi
    refine ⟨j.symm (.inl ⟨i, hi⟩), hf' (j.apply_symm_apply _), fun x (hx : f x = i) =>
      (j.symm_apply_eq.2 ?_).symm⟩
    rcases hjx : j x with l | y
    · exact congrArg Sum.inl (Subtype.ext (hx.symm.trans (hf' hjx)))
    · exact absurd (hx.symm.trans (hf hjx)) hi
  have hend : ∀ x, f x ≠ p₀ → e x = e₀ (f x) := by
    intro x hx
    rcases hjx : j x with l | y
    · rw [he, hf' hjx, hjx]
      rfl
    · exact absurd (hf hjx) hx
  have hord : ∀ x y, (D₀.point (f x) < D₀.point (f y) ∨ f x = f y ∧
      branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y)) → x < y := by
    intro x y hxy
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with rfl | h2
    · exact hxy.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
    have h3 := hj y x h2
    rcases hjx : j x with l | l
    · rcases hjy : j y with l' | l'
      · rw [hjx, hjy] at h3 hxy
        rw [hf' hjx, hf' hjy] at hxy
        have h4 : D₀.point l < D₀.point l' := hxy.elim id And.right
        exact h3.elim (lt_irrefl _) fun h5 => lt_asymm h4 h5.2
      · rw [hjx, hjy] at h3
        rcases l' with l' | ⟨i, -⟩
        · simp [branchLevel] at h3
        · exact isEmptyElim i
    · rw [hf hjx] at hxy
      rcases hjy : j y with l' | l'
      · rw [hf' hjy] at hxy
        exact hxy.elim (h.strictMono.1.monotone (h.last.1 l')).not_gt fun h4 => l'.2 h4.1.symm
      · rw [hf hjy, hjx, hjy] at hxy
        rw [hjx, hjy] at h3
        rcases l with l | ⟨i, -⟩
        · rcases l' with l' | ⟨i, -⟩
          · exact lt_asymm (hxy.resolve_left (lt_irrefl _)).2 (h3.resolve_left (lt_irrefl _)).2
          · exact isEmptyElim i
        · exact isEmptyElim i
  have hsame (t : ℝ) : (T.scale (Real.exp t)⁻¹).IsSame T := hT _ (inv_pos.2 (Real.exp_pos t))
  obtain ⟨h1, h2⟩ := tendsto_factor_of_moved (r := fun m => s' m - s m) hV h.mem.1
    ⟨h.mem.2.1, h.isEndDisc⟩ ⟨h.mem.2.2.1, hw'⟩ hfree hend hord hv
    (Target.tendstoTarget_of_isSame fun m => (hsame _).trans h.isSame.1)
    (Target.tendstoTarget_of_isSame fun m => (hsame _).trans (h.isSame_middle hT)) hD ha hb <| by
      simpa only [add_sub_cancel, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos _).ne',
        sub_add_cancel] using hD'
  rcases h.sign with rfl | rfl
  · simpa using h1 (by simpa using h.action_pos.2.1)
  · exact (tendsto_neg_atBot_atTop.comp (h2 (by simpa using h.action_pos.2.1))).congr fun m =>
      (neg_one_mul _).symm


/-- **Discs are near a building with a disc on top, at the last puncture, if they converge to it.**
The disc `D₁` is the upper disc turned about. -/
theorem IsBranch.exists_tendstoBranch_top [IsEmpty ι]
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hV : IsSetting 𝒯 L R V)
    (hT : ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) (j : Fin K ≃ BranchIndex p₀ p k')
    (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x))
    (hj : ∀ x y, x < y → branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
      branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
        branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T L R V c e) {u₀ W : HalfMap} {x : ℝ}
    (hu₀ : ∀ z : ℍ, u₀ z = D₀.map z)
    (hW : ∀ z : ℂ, 0 < z.im → D₁.map z = W.toComplex (x - z⁻¹))
    (ha₀ : IsNearlyAffine A T D₀.target u₀) {S : Subgroup ℝˣ} (hS : S = Units.posSubgroup ℝ)
    {Nb : ℝ → Set (MapModuli S A)} (hNb : ∀ ε, Nb ε = buildingNhd S S A u₀ (fun _ : Unit => W)
      (fun _ => ((D₀.point p₀ : ℝ) : OnePoint ℝ)) (fun _ => (x : OnePoint ℝ)) ε) :
    (∀ v : ℕ → A, (∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoBranch D₀ D₁ E p₀ p S σ fun m => v (φ m)) ∧
    ∀ v : ℕ → A, TendstoBranch D₀ D₁ E p₀ p S σ (fun m => v m) →
      ∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε := by
  obtain rfl := funext hNb
  have hpos {b : ℝˣ} (hb : b ∈ S) : 0 < (b : ℝ) := scaling_pos (.inr hS) hb
  refine ⟨fun v hv => ?_, fun v hv ε hε => ?_⟩
  · obtain ⟨φ, hφ, g, s, g', s', hs, hD, h1⟩ := exists_subseq_isNearBuilding
      (Z := fun _ => (S : Set ℝˣ)) (Z' := fun _ => (S : Set ℝˣ))
      (fun _ s hs b hb => S.mul_mem hb hs) (fun _ s hs b hb => S.mul_mem hb hs) hv
    obtain ⟨hs', hy, hx, hE⟩ := h1 ()
    have hT₀ : TendstoTarget (fun m => T.scale (s m : ℝ)⁻¹) D₀.target :=
      Target.tendstoTarget_of_isSame fun m => (hT _ (inv_pos.2 (hpos (hs m)))).trans h.isSame.1
    obtain ⟨k, hk, hgk, hkD⟩ := ha₀.exists_move (fun m => (v (φ m)).2) (fun m => hpos (hs m)) hT₀ hD
    obtain ⟨q, hq, hqy, hkE⟩ := exists_move_turned hgk (tendsto_iff_isNearBoundary.2 hx)
      (tendsto_iff_isNearBoundary.2 hy) hE rfl
    have hD₀ := tendsto_moved hk (fun m => hpos (hs m)) hu₀ hkD
    have hD₁ := tendsto_moved (mul_apply_one_zero hk hq) (fun m => hpos (hs' m)) (move_turn_eq hW)
      hkE
    obtain ⟨ha, hb⟩ := tendsto_coordinates hk hqy
    have hlen := h.tendsto_length hV hT j he hj (fun m => hA (v (φ m)).2) hD₀ hD₁ ha hb
    refine ⟨φ, hφ, _, _, _, _, _, _, fun _ i => isEmptyElim i, fun _ i => isEmptyElim i, hlen,
      fun hS m => log_scaling (hs m) hS, hD₀, ?_, fun i => isEmptyElim i, ha, hb,
        fun i => isEmptyElim i⟩
    refine hD₁.congr fun m z _ => ?_
    have h2 : σ * σ = 1 := by rcases h.sign with rfl | rfl <;> norm_num
    rw [← mul_assoc, h2, one_mul, add_sub_cancel]
  · obtain ⟨r, t, a₀, b₀, a₁, b₁, -, -, -, -, hD, hD', -, ha, hb, -⟩ := hv
    choose g _ hg using fun m => Compactness.exists_smul_eq_add_mul (b₀ m) (Real.exp_pos (a₀ m))
    have h1 := (tendstoLocallyUniformlyOn_iff_tendsto
      (fun m z => (move_eq_moved (hg m) (v m) (t m) z).symm) hu₀).1 hD
    obtain ⟨q, hy, hx, hE⟩ := exists_smul_turned hg ha hb (move_turn_eq hW) hD'
    have hmem (y : ℝ) : Units.mk0 (Real.exp y) (Real.exp_pos y).ne' ∈ S := hS ▸ Real.exp_pos y
    filter_upwards [tendsto_iff_isNearMap.1 h1 ε hε, tendsto_iff_isNearBoundary.1 hy ε hε,
      tendsto_iff_isNearBoundary.1 hx ε hε, tendsto_iff_isNearMap.1 hE ε hε] with m h1 hy hx hE
    exact ⟨v m, ⟨g m, _, hmem (t m), h1, fun _ => ⟨q m, _, hmem _, hy, hx, hE⟩⟩, rfl⟩

/-- **Discs are near a building with two discs on top if they converge to it.**  The discs on top
are `D₀` and the disc `E i`, which is turned about. -/
theorem IsBranch.exists_tendstoBranch_middle (i : ι)
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hσ : σ = 1)
    {A : Set HalfMap} {u₀ u₁ W : HalfMap} {x : ℝ}
    (hu₀ : ∀ z : ℍ, u₀ z = D₀.map z) (hu₁ : ∀ z : ℍ, u₁ z = D₁.map z)
    (hW : ∀ z : ℂ, 0 < z.im → (E i).map z = W.toComplex (x - z⁻¹))
    (ha₀ : IsNearlyAffine A T D₀.target u₀) (ha₁ : IsNearlyAffine A T D₁.target u₁)
    {S : Subgroup ℝˣ} (hS : S = ⊥)
    {Nb : ℝ → Set (MapModuli S A)} (hNb : ∀ ε, Nb ε =
      buildingNhd {b | b ∈ Units.posSubgroup ℝ ∧ ε⁻¹ < (b : ℝ)} S A u₁ ![u₀, W]
        ![∞, ((D₁.point (p i) : ℝ) : OnePoint ℝ)]
        ![((D₀.point p₀ : ℝ) : OnePoint ℝ), (x : OnePoint ℝ)] ε) :
    (∀ v : ℕ → A, (∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoBranch D₀ D₁ E p₀ p S σ fun m => v (φ m)) ∧
    ∀ v : ℕ → A, TendstoBranch D₀ D₁ E p₀ p S σ (fun m => v m) →
      ∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε := by
  subst hS hσ
  obtain rfl := funext hNb
  have hi (i') : i' = i := h.injective ((h.last.2 i _).antisymm (h.last.2 i' _))
  refine ⟨fun v hv => ?_, fun v hv ε hε => ?_⟩
  · obtain ⟨φ, hφ, g, s, g', s', hs, hD, h1⟩ := exists_subseq_isNearBuilding
      (Z := fun ε => {b | b ∈ Units.posSubgroup ℝ ∧ ε⁻¹ < (b : ℝ)})
      (Z' := fun _ => ((⊥ : Subgroup ℝˣ) : Set ℝˣ))
      (fun _ s hs b hb => by rwa [Subgroup.mem_bot.1 hs, mul_one])
      (fun _ s hs b hb => by rwa [Subgroup.mem_bot.1 hs, mul_one]) hv
    obtain ⟨⟨hs₀, hx₀, hy₀, hD₀⟩, hs₁, hy, hx, hE⟩ := Fin.forall_fin_two.1 h1
    have hpos (m) : 0 < (s m : ℝ) := (hs m).1
    have hlog : Tendsto (fun m => Real.log (s m)) atTop atTop := by
      refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun m => ((hs m).2).le) ?_)
      simpa using tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    have hT₁ : TendstoTarget (fun m => T.scale (s m : ℝ)⁻¹) D₁.target := by
      obtain ⟨b, -, -, hb⟩ := h.isBelow
      simpa only [Real.exp_neg, Real.exp_log (hpos _)] using hb.tendstoTarget hlog
    obtain ⟨k, hk, hgk, hkD⟩ := ha₁.exists_move (fun m => (v (φ m)).2) hpos hT₁ hD
    have h1 {i m} (hs : s' i m ∈ ((⊥ : Subgroup ℝˣ) : Set ℝˣ)) : (s' i m : ℝ) = 1 := by
      rw [Subgroup.mem_bot.1 hs, Units.val_one]
    simp only [h1 (hs₀ _)] at hD₀
    simp only [h1 (hs₁ _)] at hE
    have hT₀ : TendstoTarget (fun _ : ℕ => T.scale (1 : ℝ)⁻¹) D₀.target :=
      Target.tendstoTarget_of_isSame fun m => by
        simpa [Target.scale_one] using h.isSame.1
    obtain ⟨k₀, hk₀, hgk₀, hkD₀⟩ := ha₀.exists_move (fun m => (v (φ m)).2) (fun _ => one_pos) hT₀
      hD₀
    have hq : Tendsto (fun m => ((((k₀ m)⁻¹ * k m) • I : ℍ) : ℂ)) atTop (𝓝 (D₀.point p₀)) := by
      refine (tendsto_smul_boundary (tendsto_iff_isNearBoundary.2 hy₀)
        (by simpa using hgk₀.inv) hgk).congr fun m => ?_
      congr 2
      group
    obtain ⟨ha, hb⟩ := tendsto_coordinates hk₀ hq
    obtain ⟨q, hq, hqy, hkE⟩ := exists_move_turned hgk (tendsto_iff_isNearBoundary.2 hx)
      (tendsto_iff_isNearBoundary.2 hy) hE rfl
    have hD₀ := tendsto_moved hk₀ (fun _ => one_pos) hu₀ hkD₀
    have hD₁ := tendsto_moved hk hpos hu₁ hkD
    have hE := tendsto_moved (mul_apply_one_zero hk hq) (fun _ => one_pos) (move_turn_eq hW) hkE
    obtain ⟨ha', hb'⟩ := tendsto_coordinates hk hqy
    simp only [mul_inv_cancel_left, Real.log_one] at ha hb hD₀ hE
    refine ⟨φ, hφ, _, fun _ => 0, _, _, _, _, fun m _ => Real.log ((k m * q m) • I : ℍ).im,
      fun m _ => ((k m * q m) • I : ℍ).re, hlog, fun _ _ => rfl, hD₀,
        by simpa only [zero_add, one_mul] using hD₁, fun i' => ?_, ha, hb, fun i' => ?_⟩ <;>
    obtain rfl := hi i'
    exacts [hE, ⟨ha', hb'⟩]
  · obtain ⟨r, t, a₀, b₀, a₁, b₁, a', b', hr, ht, hD₀, hD₁, hE, ha, hb, hab⟩ := hv
    choose g₀ _ hg₀ using fun m => Compactness.exists_smul_eq_add_mul (b₀ m) (Real.exp_pos (a₀ m))
    choose g _ hg using fun m => Compactness.exists_smul_eq_add_mul (b₁ m) (Real.exp_pos (a₁ m))
    have h0 := (tendstoLocallyUniformlyOn_iff_tendsto
      (fun m z => (move_eq_moved (hg₀ m) (v m) (t m) z).symm) hu₀).1 hD₀
    have h1 := (tendstoLocallyUniformlyOn_iff_tendsto
      (fun m z => (move_eq_moved (hg m) (v m) (t m + 1 * r m) z).symm) hu₁).1 hD₁
    obtain ⟨hy₀, hx₀⟩ := tendsto_inv_mul_smul hg₀ hg ha hb
    obtain ⟨q, hy, hx, hE⟩ := exists_smul_turned hg (hab i).1 (hab i).2 (move_turn_eq hW) (hE i)
    simp only [ht rfl, Real.exp_zero, zero_add, one_mul] at h0 h1 hE
    filter_upwards [tendsto_iff_isNearMap.1 h0 ε hε, tendsto_iff_isNearMap.1 h1 ε hε,
      (Real.tendsto_exp_atTop.comp hr).eventually_gt_atTop ε⁻¹, hx₀.eventually_gt_atTop ε⁻¹,
      tendsto_iff_isNearBoundary.1 hy₀ ε hε, tendsto_iff_isNearBoundary.1 hy ε hε,
      tendsto_iff_isNearBoundary.1 hx ε hε, tendsto_iff_isNearMap.1 hE ε hε]
      with m h0 h1 hr hx₀ hy₀ hy hx hE
    refine ⟨v m, ⟨g m, .mk0 (Real.exp (r m)) (Real.exp_pos _).ne', ⟨Real.exp_pos _, hr⟩, h1,
      Fin.forall_fin_two.2 ⟨⟨(g m)⁻¹ * g₀ m, 1, rfl, hx₀, ?_, ?_⟩, ⟨q m, 1, rfl, hy, hx, hE⟩⟩⟩, rfl⟩
    · rwa [mul_inv_rev, inv_inv]
    · rwa [mul_inv_cancel_left]

end KnotContact.Gluing
