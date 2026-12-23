/-
Buildings with one disc hanging are apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.BuildingScalings
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Maps

/-!
# Buildings with one disc hanging are apart

Two different buildings of counted discs with one disc hanging and the same joint word have disjoint
neighbourhoods.  This holds for the discs of a link and for those of a cobordism.

## Main results

* `KnotContact.DiscKind.IsRealised.smul_puncture`: the symmetries of a disc keep its punctures.
* `KnotContact.DiscKind.Count.exists_disjoint_of_isBuildingOf`: buildings with one disc hanging are
  apart.
* `KnotContact.DiscKind.Count.Hanging.isBuildingOf`,
  `KnotContact.DiscKind.Count.exists_disjoint_hangingNhd`: discs of a setting.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness

/-- Symmetries that fix infinity are affine at the real points. -/
theorem smul_coe_of_eq_zero {g : SL(2, ℝ)} (hg : g 1 0 = 0) (x : ℝ) :
    (g : GL (Fin 2) ℝ) • (((x - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ) : OnePoint ℝ) = x := by
  have h1 : g 0 0 * g 1 1 = 1 := by
    have h1 := g.det_coe
    rwa [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h1
  have h2 := left_ne_zero_of_mul_eq_one h1
  have h3 := right_ne_zero_of_mul_eq_one h1
  rw [OnePoint.smul_some_eq_ite]
  change (if g 1 0 * _ + g 1 1 = 0 then ∞ else
    (((g 0 0 * _ + g 0 1) / (g 1 0 * _ + g 1 1) : ℝ) : OnePoint ℝ)) = _
  rw [hg, zero_mul, zero_add, if_neg h3, OnePoint.coe_eq_coe, div_eq_iff h3]
  field_simp
  linear_combination (-x) * h1

/-- Limits of quotients of scalings that keep a target. -/
theorem Compactness.Target.HasScalings.mk0_mem {T : Target} {G : Subgroup ℝˣ} (hT : T.HasScalings G)
    {c c' : ℕ → ℝˣ} (hc : ∀ n, c n ∈ G ∧ c' n ∈ G) {s : ℝ} (hs : 0 < s)
    (h : Tendsto (fun n => (c' n / c n : ℝ)) atTop (𝓝 s)) : Units.mk0 s hs.ne' ∈ G := by
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hT
  · simpa
  · refine Subgroup.mem_bot.2 (Units.ext (tendsto_nhds_unique (h.congr fun n => ?_)
      tendsto_const_nhds))
    simp [Subgroup.mem_bot.1 (hc n).1, Subgroup.mem_bot.1 (hc n).2]

/-- Two discs, of which the second one is seen at all scalings or where covectors are short. -/
theorem Compactness.isBuildingOf_hanging {ι : Type*} {𝒯 : Set Target} {T T₀ : Target}
    {L : Set Phase} {R : ℝ} {V : Cylinders ι} {G G₀ : Subgroup ℝˣ} (hG : T.HasScalings G)
    (hG₀ : T₀.HasScalings G₀) (hS₀ : G₀ = Units.posSubgroup ℝ)
    (hlow : G = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ G = ⊥ ∧ ∃ r > 0, ∀ z ∈ punctured,
      ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z) {D E : HalfMap}
    {d d₀ d₁ : ℝ ×ₗ ℤ} (hD : IsSizedDisc 𝒯 T L R V D d₀) (hE : IsSizedDisc 𝒯 T₀ L R V E d₁)
    (q : OnePoint ℝ) (hd : d₀ + d₁ = d) :
    IsBuildingOf 𝒯 T L R V G d (fun _ => G) (fun ε => {c | c ∈ G₀ ∧ (G = ⊥ → ε⁻¹ < (c : ℝ))}) T T₀
      D (fun _ : Unit => E) fun _ => q where
  injective := Function.injective_of_subsingleton _
  leadsTo := by
    refine ⟨hG.leadsTo, ?_⟩
    obtain h1 | ⟨h1, r, hr, h2⟩ := hlow
    · intro ε c _ _ hc
      have h2 (n) := hG₀.isSame_scale (hc n).1
      exact ⟨fun n => (h2 n).1, Target.tendstoTarget_of_isSame fun n =>
        (h1.2.scale (inv_ne_zero (h2 n).1.ne')).trans (h2 n).2⟩
    · refine Target.leadsTo_of_le (fun c hc => ?_) hr h2 fun ε _ c hc => hc.2 h1
      simpa using (hG₀.isSame_scale (s := Units.mk0 c⁻¹ (inv_pos.2 hc).ne') (by simpa [hS₀])).2
  mul_mem ε r hr := by
    refine ⟨fun c hc => mul_mem hr hc, fun c hc => ⟨mul_mem ?_ hc.1, fun h1 => ?_⟩⟩
    · exact hS₀ ▸ (hG.isSame_scale hr).1
    · obtain rfl := Subgroup.mem_bot.1 (h1 ▸ hr)
      simpa using hc.2 h1
  exists_size := ⟨d₀, fun _ => d₁, hD, fun _ => hE, by simpa using hd⟩

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T₀ : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {𝒟₀ : DiscKind Y Y} {x : X → ι} {y : Y → ι} {a : X}
  {w : ChordWord Y} {m : ℤ} {C : 𝒟.Count} {C₀ : 𝒟₀.Count}

/-- The symmetries of a disc keep its punctures. -/
theorem IsRealised.smul_puncture {back : HalfMap → HalfMap}
    (h𝒟 : 𝒟.IsRealised back T L R V F κ x y) (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {D : 𝒟.Disc}
    {g : SL(2, ℝ)} {s : ℝˣ} (hs : s ∈ 𝒟.scalings)
    (hD : back (𝒟.map D) = (back (𝒟.map D)).move g s) (j : Fin (𝒟.arity D)) :
    (g : GL (Fin 2) ℝ) • ((𝒟.puncture D j : ℝ) : OnePoint ℝ) = 𝒟.puncture D j := by
  obtain ⟨hb, u, hu, hdisc, -⟩ := h𝒟.exists_isEndDisc D
  obtain ⟨hs0, hsT⟩ := h𝒟.isSame_scale hs
  have hpos := And.intro (h𝒟.action_pos.1 (𝒟.top D)) fun j => h𝒟.action_pos.2 (𝒟.chord D j)
  obtain ⟨h1, -, h2⟩ := h.eq_of_move hT hb hb hpos hpos hs0 hdisc (hsT.symm.isEndDisc hdisc)
    (g := g) fun z => by
      rw [← hu, hD, scaleFibre, ← hu]
      rfl
  have h3 : 𝒟.puncture D j = (𝒟.puncture D j - g 0 0 * g 0 1) / g 0 0 ^ 2 :=
    congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h2).2)) j
  exact (congrArg _ (congrArg _ h3)).trans (smul_coe_of_eq_zero h1 _)

namespace Count

/-- Buildings with one disc hanging are apart if symmetries of a central disc keep its punctures,
and those from a hanging disc to a central one that is seen at the same scalings fix infinity. -/
theorem exists_disjoint_of_isBuildingOf {d : ℝ ×ₗ ℤ} (hA : HasSize 𝒯 T L R V (𝒟.maps a w m) d)
    (hG : T.HasScalings 𝒟.scalings) (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hb : ∀ t : C.Hanging C₀ a w m, IsBuildingOf 𝒯 T L R V 𝒟.scalings d (fun _ => 𝒟.scalings)
      (fun ε => {c | c ∈ 𝒟₀.scalings ∧ (𝒟.scalings = ⊥ → ε⁻¹ < (c : ℝ))}) T T₀
      (𝒟.map (C.disc t.1.1)) (fun _ : Unit => 𝒟₀.map (C₀.disc t.1.2.2))
      fun _ => ((𝒟.puncture (C.disc t.1.1) t.1.2.1 : ℝ) : OnePoint ℝ))
    (hcen : ∀ D E (g : SL(2, ℝ)) (s : ℝ), 𝒟.scalings ≠ ⊥ → 0 < s →
      𝒟.map D = (𝒟₀.map E).move g s → g 1 0 = 0)
    (hinj : ∀ D, Function.Injective (𝒟.puncture D))
    (hpt : ∀ D (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟.scalings → 𝒟.map D = (𝒟.map D).move g s → ∀ j,
      (g : GL (Fin 2) ℝ) • ((𝒟.puncture D j : ℝ) : OnePoint ℝ) = 𝒟.puncture D j)
    {t t' : C.Hanging C₀ a w m} (htt' : t ≠ t') :
    ∃ ε > 0, Disjoint (hangingNhd t ε) (hangingNhd t' ε) := by
  by_contra! hcon
  refine htt' ?_
  obtain ⟨σ, g, s, hσ, hall⟩ := exists_eq_of_nonempty hA.exists_bound (hb t) (hb t')
    (y := fun _ => ∞) (y' := fun _ => ∞)
    fun ε hε => not_disjoint_iff_nonempty_inter.1 (hcon ε hε)
  obtain ⟨⟨i, j, l⟩, ht⟩ := t
  obtain ⟨⟨i', j', l'⟩, ht'⟩ := t'
  obtain ⟨hs0, hD, ⟨ε, c, c', hε, hε', hc, hcs⟩, hpl⟩ := hall none
  obtain ⟨hs1, hE, -, -⟩ := hall (some ())
  have h0 : σ none = none := by
    by_contra h0
    obtain ⟨u, h0⟩ := Option.ne_none_iff_exists'.1 h0
    have h1 : σ (some ()) = none := by
      by_contra h1
      obtain ⟨u', h1⟩ := Option.ne_none_iff_exists'.1 h1
      exact Option.some_ne_none () (hσ (h1.trans h0.symm))
    have h2 := hpl (some ()) (Option.some_ne_none ()) (.inl rfl) (.inr h1)
    rw [h0] at hD h2 hc
    dsimp only [Option.elim_none, Option.elim_some] at hD h2 hc
    by_cases hG : 𝒟.scalings = ⊥
    · refine hs0.not_ge (le_of_tendsto_of_tendsto' hcs hε' fun n => ?_)
      obtain h3 := Subgroup.mem_bot.1 (hG ▸ (hc n).2)
      rw [h3, Units.val_one, one_div]
      exact (inv_lt_of_inv_lt₀ (hε n) ((hc n).1.2 hG)).le
    · refine OnePoint.coe_ne_infty _ (MulAction.injective (g none : GL (Fin 2) ℝ) (h2.trans ?_))
      exact (OnePoint.smul_infty_eq_self_iff.2 (hcen _ _ _ _ hG hs0 hD)).symm
  have h1 : σ (some ()) = some () := by
    cases h1 : σ (some ())
    exacts [absurd (hσ (h1.trans h0.symm)) (Option.some_ne_none ()), rfl]
  have h2 := hpl (some ()) (Option.some_ne_none ()) (.inl rfl) (.inl h0)
  rw [h0] at hD h2 hc
  rw [h1] at hE h2
  dsimp only [Option.elim_none, Option.elim_some] at hD hE h2 hc
  have hmem := hG.mk0_mem hc hs0 hcs
  obtain rfl := C.injective i i' ⟨g none, _, hmem, hD.symm⟩
  obtain rfl := hinj _ (OnePoint.coe_injective (h2.symm.trans (hpt _ _ _ hmem hD j')))
  obtain rfl := C₀.injective l l' ⟨g (some ()), Units.mk0 _ hs1.ne', by simpa [hS₀], hE.symm⟩
  rfl

variable (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
  (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (hT₀ : T₀ ∈ 𝒯) (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ y y)
  (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
  (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
    ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
  (hne : ∀ D, 𝒟.IsRigid D → 𝒟.arity D = 1 → ∀ i, y (𝒟.chord D i) ≠ x (𝒟.top D))
  (hne₀ : ∀ D, 𝒟₀.IsRigid D → 𝒟₀.arity D = 1 → ∀ i, y (𝒟₀.chord D i) ≠ y (𝒟₀.top D))
include h hT h𝒟 hT₀ h𝒟₀ hS₀ hlow hne hne₀

/-- A building of counted discs with one disc hanging. -/
theorem Hanging.isBuildingOf (t : C.Hanging C₀ a w m) :
    IsBuildingOf 𝒯 T L R V 𝒟.scalings
      (V.size (x a) - toAdd (wordDegree (fun b => V.size (y b)) w)) (fun _ => 𝒟.scalings)
      (fun ε => {c | c ∈ 𝒟₀.scalings ∧ (𝒟.scalings = ⊥ → ε⁻¹ < (c : ℝ))}) T T₀
      (𝒟.map (C.disc t.1.1)) (fun _ : Unit => 𝒟₀.map (C₀.disc t.1.2.2))
      fun _ => ((𝒟.puncture (C.disc t.1.1) t.1.2.1 : ℝ) : OnePoint ℝ) := by
  refine isBuildingOf_hanging h𝒟.hasScalings h𝒟₀.hasScalings hS₀ hlow
    (h𝒟.isSizedDisc h.toIsSetting hT _ (hne _ (C.isRigid _)))
    (h𝒟₀.isSizedDisc h.toIsSetting hT₀ _ (hne₀ _ (C₀.isRigid _))) _ ?_
  rw [C.top_eq]
  linear_combination t.toAdd_wordDegree (deg := fun b => V.size (y b))

/-- **Buildings with one disc hanging are apart.** -/
theorem exists_disjoint_hangingNhd (hA : HasSize 𝒯 T L R V (𝒟.maps a w m)
      (V.size (x a) - toAdd (wordDegree (fun b => V.size (y b)) w)))
    {t t' : C.Hanging C₀ a w m} (htt' : t ≠ t') :
    ∃ ε > 0, Disjoint (hangingNhd t ε) (hangingNhd t' ε) := by
  refine exists_disjoint_of_isBuildingOf hA h𝒟.hasScalings hS₀
    (fun t => t.isBuildingOf h hT h𝒟 hT₀ h𝒟₀ hS₀ hlow hne hne₀) (fun D l g s hG hs hD => ?_)
    (fun D => (h𝒟.exists_isEndDisc D).1.injective)
    (fun D g s hs hD => h𝒟.smul_puncture h.toIsSetting hT hs hD) htt'
  obtain ⟨-, hTT₀⟩ := hlow.resolve_right fun h1 => hG h1.1
  obtain ⟨hb, u, hu, hdisc, -⟩ := h𝒟₀.exists_isEndDisc l
  obtain ⟨hb', u', hu', hdisc', -⟩ := h𝒟.exists_isEndDisc D
  have hsT := (h𝒟₀.isSame_scale (s := Units.mk0 s hs.ne') (by simpa [hS₀])).2
  exact (h.toIsSetting.eq_of_move hT₀ hb hb' ⟨h𝒟₀.action_pos.1 _, fun _ => h𝒟₀.action_pos.2 _⟩
    ⟨h𝒟.action_pos.1 _, fun _ => h𝒟.action_pos.2 _⟩ hs hdisc
      ((hTT₀.trans hsT.symm).isEndDisc hdisc') (g := g) fun z => by
        rw [← hu', id, hD, scaleFibre, ← hu]
        rfl).1

end Count

end DiscKind

end KnotContact

end
