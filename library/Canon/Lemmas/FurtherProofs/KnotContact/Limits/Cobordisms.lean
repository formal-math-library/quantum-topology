/-
Limits of the discs of a generic cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Covered
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.CoveredApart
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Links

/-!
# Limits of the discs of a cobordism

The discs of a cobordism with one word and one parameter have limits, or they run to buildings of
two levels.  These limits are unique up to symmetries, and the buildings are apart from each other
and from the discs.

## Main results

* `KnotContact.Cobordism.IsGeneric.t2Space`: limits are unique.
* `KnotContact.Cobordism.IsGeneric.exists_notMem`: no disc is near a building.
* `KnotContact.Cobordism.IsGeneric.exists_disjoint`: buildings are apart.
* `KnotContact.Cobordism.IsGeneric.tendsto_or`: compactness.
-/

open Set Filter Topology
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.Cobordism

open Compactness DiscKind.Count

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} {C₁ : (M₁.kind J₁).Count}
  {F : (C.countKind M₁ M₀ τ).Count} {C₀ : (M₀.kind J₀).Count} {a : X} {w : ChordWord Y} {m : ℤ}
  {f : Phase → ℝ} {κ R : ℝ}

/-- The degrees of the joint words of buildings. -/
theorem degree_eq (t : F.Hanging C₀ a w m ⊕ C₁.Covered F a w m) :
    (M₁.degree a : ℤ) = toAdd (wordDegree (fun b => (M₀.degree b : ℤ)) w) + 1 := by
  have h (D) : (C.countKind M₁ M₀ τ).IsRigid D → (M₁.degree ((C.countKind M₁ M₀ τ).top D) : ℤ) =
      ∑ i, (M₀.degree ((C.countKind M₁ M₀ τ).chord D i) : ℤ) + 0 := fun hD => by
    rw [add_zero]
    exact_mod_cast hD
  rcases t with t | t
  · have := t.degree_eq (degX := fun a => (M₁.degree a : ℤ)) (deg := fun b => (M₀.degree b : ℤ))
      (r₀ := 1) h fun D hD => by exact_mod_cast hD
    linarith
  · have := t.degree_eq (degX' := fun a => (M₁.degree a : ℤ)) (degX := fun a => (M₁.degree a : ℤ))
      (deg := fun b => (M₀.degree b : ℤ)) (r₁ := 1) h fun D hD => by exact_mod_cast hD
    simpa using this

/-- The map that carries discs of the upper end over is injective. -/
theorem injective_back (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) : Function.Injective C.back :=
  fun _ _ h => ContinuousMap.ext fun z => Function.LeftInverse.injective
    (cotangentLift_apply_symm (φ := C.map)) (DFunLike.congr_fun h z)

/-- The target of a cobordism is one of its setting. -/
theorem mem_cobordismTargets (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (f : Phase → ℝ) (κ : ℝ) :
    (⟨C.acs, f⟩ : Target) ∈ cobordismTargets C f κ :=
  .inr (.inr ⟨1, one_pos, Target.scale_one _ ▸ .refl _⟩)

/-- Discs of a cobordism with at most one parameter have a limit of two levels. -/
theorem IsCountSetting.nonempty_starLimit (hs : C.IsCountSetting M₁ M₀ τ f κ R) {deg}
    (hd : C.IsCountDegree M₁ M₀ f κ R deg) {k : ℕ} {b : ℕ → Fin k → ℝ} {e : Fin k → Y}
    {u : ℕ → ℂ → Phase} (hb : ∀ n, StrictMono (b n))
    (hu : ∀ n, IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ)
      (b n) (.inr (M₁.cylinder a)) (fun i => .inl (M₀.cylinder (e i))) (u n))
    (h : deg (.inr (M₁.cylinder a)) ≤ ∑ i, deg (.inl (M₀.cylinder (e i))) + 1) :
    Nonempty (StarLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (fun _ => ⟨C.acs, f⟩) b u (.inr (M₁.cylinder a))
        fun i => .inl (M₀.cylinder (e i))) :=
  hs.isFramedSetting.toIsSetting.nonempty_starLimit_of_levels (A := range Sum.inr)
    (fun T hT m b c e w hw hc he hne =>
      (hd.levels T hT m b c e w hw hc he hne).imp And.left And.left) hb
    (fun n => ⟨mem_cobordismTargets C f κ, hu n⟩) (fun i => hs.isRealised.action_pos.2 (e i))
    (hs.isRealised.action_pos.1 a) ⟨_, rfl⟩ (by simp) h

/-- Where covectors are short the target of a cobordism is that of its lower end, and where they are
long that of its upper end. -/
theorem IsCountSetting.exists_eq (hs : C.IsCountSetting M₁ M₀ τ f κ R) :
    (∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r → C.acs z = J₀ z ∧ f z = ‖z.2‖⁻¹) ∧
      ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ →
        C.acs z = (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ).acs z ∧
          f z = (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ).weight z := by
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  obtain ⟨r, r', hr, hrr⟩ := hf.exists_size
  exact ⟨⟨r, hr, fun z hz hz' => ⟨hf.lower.1 ((hrr z hz).1 hz'), hf.lower.2 ((hrr z hz).1 hz')⟩⟩,
    r', fun z hz hz' => ⟨hf.upper.1 ((hrr z hz).2 hz'), hf.upper.2 ((hrr z hz).2 hz')⟩⟩

namespace IsGeneric

/-- The sizes of the discs of a cobordism with the word of a building. -/
theorem exists_hasSize (h : C.IsGeneric M₁ M₀ τ) (t : F.Hanging C₀ a w m ⊕ C₁.Covered F a w m) :
    ∃ (f : Phase → ℝ) (κ R : ℝ), C.IsCountSetting M₁ M₀ τ f κ R ∧
      HasSize (cobordismTargets C f κ) ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
        (cobordismCylinders C κ) ((C.countKind M₁ M₀ τ).maps a w m)
        ((cobordismCylinders C κ).size (.inr (M₁.cylinder a)) - toAdd
          (wordDegree (fun b => (cobordismCylinders C κ).size (.inl (M₀.cylinder b))) w)) := by
  obtain ⟨f, κ, R, hs⟩ := h.exists_isCountSetting
  replace hs := hs R le_rfl
  obtain ⟨deg, hd⟩ := h.exists_isCountDegree hs
  have hT := mem_cobordismTargets C f κ
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  have h1 := degree_eq t
  rw [toAdd_wordDegree_alternatingWord] at h1
  refine ⟨f, κ, R, hs, ?_⟩
  rw [toAdd_wordDegree_alternatingWord]
  exact (hasSize_cylinderMaps hs.isFramedSetting.toIsSetting hT fun b u hb hu =>
    hs.nonempty_starLimit hd hb hu (by simp [hd.upper, hd.lower, h1])).mono
      (hs.isRealised.isOpenPart hs.isFramedSetting hT β e).subset

/-- Limits of discs of a cobordism with one word are unique up to symmetries. -/
theorem t2Space (h : C.IsGeneric M₁ M₀ τ)
    (hne : Nonempty (F.Hanging C₀ a w m ⊕ C₁.Covered F a w m)) :
    T2Space ((C.countKind M₁ M₀ τ).Moduli a w m) := by
  obtain ⟨t⟩ := hne
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize t
  exact hA.t2Space hs.isRealised.hasScalings

/-- No disc is near a building. -/
theorem exists_notMem (h : C.IsGeneric M₁ M₀ τ) (t : F.Hanging C₀ a w m ⊕ C₁.Covered F a w m)
    (q : (C.countKind M₁ M₀ τ).Moduli a w m) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q,
      q' ∉ Sum.elim (fun t => hangingNhd t) (fun t => coveredNhd C.back t) t ε := by
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize t
  have hT := mem_cobordismTargets C f κ
  have hG := hs.isRealised.hasScalings
  have hM₀ := hs.isRealised_lower.injective.1.of_comp
  have hM₁ := hs.isRealised_upper.injective.1.of_comp
  rcases t with t | t
  · exact hA.exists_notMem hG (t.isBuildingOf hs.isFramedSetting hT hs.isRealised (.inl (.refl _))
      hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩) (fun _ _ _ _ => Sum.inl_ne_inr)
        fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i)) q
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨ε, hε, hd⟩ := hA.exists_disjoint_of_lt ((hA.isSizedDisc u u.2).isBuildingOf hG)
      (t.isBuildingOf hs.isFramedSetting hT hs.isRealised rfl (.inr (.inl (.refl _)))
        hs.isRealised_upper rfl hs.exists_eq.2 (fun _ _ _ _ => Sum.inl_ne_inr)
          fun _ hD hk i => Sum.inr_injective.ne (CountData.cylinder_ne hM₁ hD hk i))
      (y := Empty.elim) (y' := fun _ => OnePoint.infty)
      (fun ε _ c hc => (congrArg Units.val (Subgroup.mem_bot.1 (or_self_iff.1 hc))).ge)
      fun ε _ c hc => hc.2
    exact ⟨ε, hε, mem_of_superset (buildingNhd_mem_nhds u (κ := Empty) _ _ _ _ hε) fun q hq =>
      disjoint_left.1 hd hq⟩

/-- **Buildings are apart.** -/
theorem exists_disjoint (h : C.IsGeneric M₁ M₀ τ) {t t' : F.Hanging C₀ a w m ⊕ C₁.Covered F a w m}
    (ht : t ≠ t') : ∃ ε > 0, Disjoint (α := Set ((C.countKind M₁ M₀ τ).Moduli a w m))
      (Sum.elim (fun t => hangingNhd t) (fun t => coveredNhd C.back t) t ε)
      (Sum.elim (fun t => hangingNhd t) (fun t => coveredNhd C.back t) t' ε) := by
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize t
  have hT := mem_cobordismTargets C f κ
  have hM₀ := hs.isRealised_lower.injective.1.of_comp
  have hM₁ := hs.isRealised_upper.injective.1.of_comp
  have H (t : F.Hanging C₀ a w m) (t' : C₁.Covered F a w m) : ∃ ε > 0, Disjoint
      (α := Set ((C.countKind M₁ M₀ τ).Moduli a w m)) (hangingNhd t ε) (coveredNhd C.back t' ε) :=
    hA.exists_disjoint_of_lt (t.isBuildingOf hs.isFramedSetting hT hs.isRealised (.inl (.refl _))
      hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩) (fun _ _ _ _ => Sum.inl_ne_inr)
        fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i))
      (t'.isBuildingOf hs.isFramedSetting hT hs.isRealised rfl (.inr (.inl (.refl _)))
        hs.isRealised_upper rfl hs.exists_eq.2 (fun _ _ _ _ => Sum.inl_ne_inr)
          fun _ hD hk i => Sum.inr_injective.ne (CountData.cylinder_ne hM₁ hD hk i))
      (fun ε hε c hc => hc.elim (fun hc => (congrArg Units.val (Subgroup.mem_bot.1 hc)).ge)
        fun hc => (one_le_inv₀ hε.1).2 hε.2 |>.trans (hc.2 rfl).le) fun ε _ c hc => hc.2
  rcases t with t | t <;> rcases t' with t' | t'
  · exact exists_disjoint_hangingNhd hs.isFramedSetting hT hs.isRealised (.inl (.refl _))
      hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩) (fun _ _ _ _ => Sum.inl_ne_inr)
        (fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i)) hA
          fun h => ht (congrArg _ h)
  · exact H t t'
  · exact (H t' t).imp fun ε h => ⟨h.1, h.2.symm⟩
  · exact exists_disjoint_coveredNhd hs.isFramedSetting hT hs.isRealised rfl (.inr (.inl (.refl _)))
      hs.isRealised_upper rfl hs.exists_eq.2 (fun _ _ _ _ => Sum.inl_ne_inr)
        (fun _ hD hk i => Sum.inr_injective.ne (CountData.cylinder_ne hM₁ hD hk i))
          C.injective_back hA fun h => ht (congrArg _ h)

/-- **Compactness.**  Discs of a cobordism with one word and one parameter have a limit, or run to a
building with a lower disc hanging at one puncture, or with discs of the cobordism at all punctures
of an upper disc, after passing to a subsequence. -/
theorem tendsto_or (h : C.IsGeneric M₁ M₀ τ)
    (hne : Nonempty (F.Hanging C₀ a w m ⊕ C₁.Covered F a w m))
    (v : ℕ → (C.countKind M₁ M₀ τ).Moduli a w m) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (v ∘ k) atTop (𝓝 q)) ∨
      ∃ t : F.Hanging C₀ a w m ⊕ C₁.Covered F a w m, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop,
          v (k n) ∈ Sum.elim (fun t => hangingNhd t) (fun t => coveredNhd C.back t) t ε := by
  obtain ⟨t⟩ := hne
  obtain ⟨f, κ, R, hs⟩ := h.exists_isCountSetting
  replace hs := hs R le_rfl
  obtain ⟨deg, hd⟩ := h.exists_isCountDegree hs
  have hκ := (one_pos.trans C.one_lt_ratio).trans hs.ratio_lt
  have hF := hs.isFramedSetting
  have hS := hF.toIsSetting
  have h𝒟 := hs.isRealised
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  have hT := mem_cobordismTargets C f κ
  obtain ⟨k, b, e, u, hv⟩ := h𝒟.exists_hasDiscs v
  have hc := h𝒟.action_pos.1 a
  have he i := h𝒟.action_pos.2 (e i)
  -- the degrees
  obtain ⟨B, hB⟩ := hv.exists_hasClasses hF h𝒟
  have h1 := degree_eq t
  rw [(hB 0).2.1, toAdd_wordDegree_alternatingWord] at h1
  have h2 : deg (.inr (M₁.cylinder a)) ≤ ∑ i, deg (.inl (M₀.cylinder (e i))) + 1 := by
    simp [hd.upper, hd.lower, h1]
  obtain ⟨s⟩ := hs.nonempty_starLimit hd hv.strictMono hv.isEndDisc h2
  -- the letters
  have hlet (i : Fin s.arity) : s.chord i ∈ range (Sum.map M₀.cylinder M₁.cylinder) := by
    by_cases hi : i ∈ s.broken
    · exact h.mem_range_of_isEndDisc hF hκ (s.isEndDisc_lower i hi).2 (s.action_pos hS he i)
        fun j => ⟨.inl (e j), rfl⟩
    · obtain ⟨j, rfl, -⟩ := s.tendstoStar.existsUnique i hi
      exact ⟨.inl (e j), (s.chord_source j hi).symm⟩
  obtain ⟨htop, hch, hbr⟩ | ⟨htop, hch, h3, hbr⟩ :=
    hd.broken_eq_empty_or hS s he ⟨_, rfl⟩ (by simp) hc h2
  · obtain hbr | ⟨i, hi, h3, h4⟩ := hbr
    · obtain ⟨q, hq⟩ := hv.exists_tendsto hF hT h𝒟 s hbr htop
      exact .inl ⟨q, s.index, s.strictMono_index, hq⟩
    have hlet' (i : Fin s.arity) : ∃ y, s.chord i = .inl (M₀.cylinder y) := by
      obtain ⟨y | x, hy⟩ := hlet i
      · exact ⟨y, hy.symm⟩
      · exact absurd ⟨_, hy⟩ (hch i)
    choose e₁ he₁ using hlet'
    obtain ⟨hlow, hw⟩ := s.isEndDisc_lower i (by simp [hi])
    have hlow : ∃ r : ℝ, 0 < r ∧
        (s.lowerTarget i).IsSame (Target.scale ⟨J₀, fun x => ‖x.2‖⁻¹⟩ r) := by
      refine ⟨1, one_pos, ?_⟩
      rw [Target.scale_one]
      obtain ⟨h5, -⟩ | ⟨-, ⟨c, h5⟩, -⟩ | ⟨-, ⟨c, h5⟩, -⟩ :=
        hw.level hS hs.ratio_lt hf hlow (s.action_pos hS he i) fun j => he j
      · exact h5
      all_goals cases (he₁ i).symm.trans h5
    obtain ⟨t, ht⟩ := hv.exists_hanging hF hT h𝒟 (.inl (.refl _)) hs.isRealised_lower rfl
      (degX := fun a => (M₁.degree a : ℤ)) (deg := fun b => (M₀.degree b : ℤ)) (r := 0) (r₀ := 1)
      (fun D => by rw [add_zero]; exact_mod_cast Iff.rfl) (fun D => by exact_mod_cast Iff.rfl)
      s hi htop hlow he₁ (by simpa [he₁, hd.upper, hd.lower] using h3)
      (by simpa [he₁, hd.upper, hd.lower] using h4) F C₀
    exact .inr ⟨.inl t, s.index, s.strictMono_index, ht⟩
  · have hlet' (i : Fin s.arity) : ∃ y, s.chord i = .inr (M₁.cylinder y) := by
      obtain ⟨y | x, hy⟩ := hlet i
      · obtain ⟨c, hc⟩ := hch i
        cases hy.trans hc.symm
      · exact ⟨x, hy.symm⟩
    choose e₁ he₁ using hlet'
    obtain ⟨t, ht⟩ := hv.exists_covered hF hT h𝒟 (.inr (.inl (.refl _))) hs.isRealised_upper rfl
      (fun c T' hc => hs.tendsto_atTop h hc) (degX := fun a => (M₁.degree a : ℤ))
      (deg := fun b => (M₀.degree b : ℤ)) (r := 0) (r₁ := 1)
      (fun D => by rw [add_zero]; exact_mod_cast Iff.rfl) (fun D => by exact_mod_cast Iff.rfl) s
      (eq_univ_of_forall fun i => (hbr i).1) ⟨1, one_pos, by rwa [Target.scale_one]⟩
      (fun i => (hbr i).2.1) he₁ (by simpa [he₁, hd.upper, hd.lower] using h3)
      (fun i => by simpa [he₁, hd.upper, hd.lower] using (hbr i).2.2) C₁ F
    exact .inr ⟨.inr t, s.index, s.strictMono_index, ht⟩

end IsGeneric

end KnotContact.Cobordism

end
