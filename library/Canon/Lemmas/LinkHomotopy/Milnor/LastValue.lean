/-
The value of the last strand from words congruent to longitudes.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.LastStrand
import Canon.Lemmas.LinkHomotopy.Milnor.GermValue
import Canon.Lemmas.LinkHomotopy.Milnor.Level
import Canon.Lemmas.LinkHomotopy.Monoid

/-!
# The value of the last strand and longitudes

Let `Y` have straight strands other than the last and be link homotopic to the stack of `c` and
the reflection of `c'`.  If, in the complements of the other strands and modulo a deep term of the
lower central series, the longitudes of the last strands of `c` and of `c'` are loops `σ` and `σ'`
of the bottom face, then the value of the last strand of `Y` is the quotient of the plane values of
`σ` and `σ'`, conjugated by the value of the arc: colourings near the stack see both halves at
once.

## Main definitions and results

* `LinkHomotopy.Config.longitudeLoop`: the strand closed along an arc and the wall.
* `LinkHomotopy.pathValue_last_eq`.
-/

open Set Filter Metric DiscStringLink
open scoped Topology unitInterval

noncomputable section

namespace LinkHomotopy

/-- The loop along the arc at the bottom, up the `k`-th strand, back along the arc at the top and
down the segment over its first point. -/
def Config.longitudeLoop {n : ℕ} {p : Fin n → ℂ} {b : ℂ} (c : Config p) (k : Fin n)
    (γ : Path b (p k)) : Path ((b, 0) : ℂ × ℝ) (b, 0) :=
  ((levelPath 0 γ).trans (c.path k)).trans
    ((levelPath 1 γ.symm).trans (Path.segment ((b, 1) : ℂ × ℝ) (b, 0)))

/-- The map of the cylinder onto its upper half that turns it upside down. -/
def upperFlip : C(ℂ × ℝ, ℂ × ℝ) :=
  Config.upper.comp Config.flip

@[simp]
theorem upperFlip_apply (w : ℂ × ℝ) : upperFlip w = (w.1, 1 / 2 + (1 - w.2) / 2) :=
  rfl

/-- The height vanishes only at the bottom end and is one only at the top end. -/
theorem Config.eq_zero_or_one_of_height {n : ℕ} {p : Fin n → ℂ} (c : Config p) (i : Fin n)
    {t : I} (h : (c.path i t).2 ∉ Ioo (0 : ℝ) 1) : t = 0 ∨ t = 1 := by
  by_contra h'
  rw [not_or] at h'
  exact h (c.height_mem i t h'.1 h'.2)

variable {m : ℕ} {p : Fin (m + 1) → ℂ}

/-- The lower half sends the complement of the other strands off those of a stack. -/
theorem lower_notMem_stack (c c' : Config p) {w : ℂ × ℝ}
    (hw : w ∈ cylinder \ c.others (Fin.last m)) (i : Fin m) (t : I) :
    Config.lower w ≠ (c.stack c'.reflect).path i.castSucc t := by
  intro e
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · let s : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
    rw [Config.stack_path_of_le _ _ _ h (s := s) rfl] at e
    refine hw.2 (Config.mem_others.2 ⟨_, (Fin.castSucc_lt_last i).ne, s, ?_⟩)
    simp only [Config.lower, ContinuousMap.coe_mk, Prod.ext_iff] at e
    exact (Prod.ext e.1 (by linarith [e.2])).symm
  · let s : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
    rw [Config.stack_path_of_lt _ _ _ h (s := s) rfl] at e
    simp only [Config.lower, Config.upper, ContinuousMap.coe_mk, Prod.ext_iff] at e
    have hs := (c'.reflect.mem i.castSucc s).2.1
    have h1 := hw.1.2.2
    rcases c'.reflect.eq_zero_or_one_of_height i.castSucc (t := s) (fun hh => by
      linarith [e.2, hh.1]) with hs0 | hs1
    · have : (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val hs0
      linarith
    · rw [hs1, Path.target] at e
      norm_num at e
      linarith [e.2]

/-- The upper half, turned upside down, sends the complement of the other strands off those of a
stack with the reflection. -/
theorem upperFlip_notMem_stack (c c' : Config p) {w : ℂ × ℝ}
    (hw : w ∈ cylinder \ c'.others (Fin.last m)) (i : Fin m) (t : I) :
    upperFlip w ≠ (c.stack c'.reflect).path i.castSucc t := by
  intro e
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · let s : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
    rw [Config.stack_path_of_le _ _ _ h (s := s) rfl] at e
    simp only [upperFlip_apply, Config.lower, ContinuousMap.coe_mk, Prod.ext_iff] at e
    have hs := (c.mem i.castSucc s).2.2
    have h1 := hw.1.2.2
    rcases c.eq_zero_or_one_of_height i.castSucc (t := s) (fun hh => by
      linarith [e.2, hh.2]) with hs0 | hs1
    · rw [hs0, Path.source] at e
      norm_num at e
      linarith [e.2]
    · rw [hs1, Path.target] at e
      refine hw.2 (Config.mem_others.2 ⟨_, (Fin.castSucc_lt_last i).ne, 1, ?_⟩)
      rw [Path.target]
      norm_num at e
      exact (Prod.ext e.1 (by linarith [e.2])).symm
  · let s : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
    rw [Config.stack_path_of_lt _ _ _ h (s := s) rfl] at e
    refine hw.2 (Config.mem_others.2 ⟨_, (Fin.castSucc_lt_last i).ne, σ s, ?_⟩)
    change upperFlip w = upperFlip (c'.path i.castSucc (σ s)) at e
    simp only [upperFlip_apply, Prod.ext_iff] at e
    exact (Prod.ext e.1 (by linarith [e.2])).symm

/-- **The value of the last strand.**  Let `Y`, with straight strands other than the last, be link
homotopic to the stack of `c` and the reflection of `c'`, and let longitudes of `c` and `c'` be
congruent to bottom loops `σ` and `σ'` modulo a term of the lower central series that is trivial
in the group of values.  Then the value of the last strand of `Y` is the quotient of the plane
values of `σ` and `σ'`, conjugated by that of the arc. -/
theorem pathValue_last_eq {G : Type*} [Group G] {A : Fin m → Subgroup G} [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b) {N : ℕ}
    (hN : (⊤ : Subgroup G).lowerCentralSeries N = ⊥)
    (hp : ∀ i : Fin m, p i.castSucc ∈ ball (0 : ℂ) 1)
    (C₀ : Colouring A (verticalLines fun i : Fin m => p i.castSucc)) {P : ℂ → ℂ → G}
    (hP : IsFlatOn (range fun i : Fin m => p i.castSucc)ᶜ P)
    (hC₀ : ∀ x y, C₀.value x y = P x.1 y.1) {c c' Y : Config p}
    (hc : ∀ (i : Fin m) t, ‖(c.path i.castSucc t).1‖ < 1)
    (hc' : ∀ (i : Fin m) t, ‖(c'.path i.castSucc t).1‖ < 1)
    (hY : ∀ i : Fin m, range (Y.path i.castSucc) =
      segment ℝ ((p i.castSucc, 0) : ℂ × ℝ) (p i.castSucc, 1))
    (h : Y.Homotopic (c.stack c'.reflect)) {b : ℂ} (hb : ‖b‖ = 1)
    (γ : Path b (p (Fin.last m))) (hγ : ∀ t (j : Fin m), γ t ≠ p j.castSucc)
    {T T' : Set (ℂ × ℝ)} (hT : T ⊆ cylinder \ c.others (Fin.last m))
    (hT' : T' ⊆ cylinder \ c'.others (Fin.last m)) {x : T} {x' : T'}
    {l ω : Path x x} {l' ω' : Path x' x'} {σ₀ σ₁ : Path b b}
    (hl : ∀ t, (l t : ℂ × ℝ) = c.longitudeLoop (Fin.last m) γ t)
    (hl' : ∀ t, (l' t : ℂ × ℝ) = c'.longitudeLoop (Fin.last m) γ t)
    (hω : ∀ t, (ω t : ℂ × ℝ) = levelPath 0 σ₀ t) (hω' : ∀ t, (ω' t : ℂ × ℝ) = levelPath 0 σ₁ t)
    (hmem : (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      (⊤ : Subgroup (FundamentalGroup T x)ᵐᵒᵖ).lowerCentralSeries N)
    (hmem' : (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω')))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')) ∈
      (⊤ : Subgroup (FundamentalGroup T' x')ᵐᵒᵖ).lowerCentralSeries N) :
    pathValue C₀.value _ _ (Y.path (Fin.last m)) =
      (pathValue P _ _ γ)⁻¹ * pathValue P _ _ σ₀ * (pathValue P _ _ σ₁)⁻¹ * pathValue P _ _ γ := by
  let q : Fin m → ℂ := fun i => p i.castSucc
  let z := p (Fin.last m)
  set X := c.stack c'.reflect
  obtain ⟨H, hH, hH0, hH1⟩ := h.exists_family
  have hnear : ∀ k : ℕ, ∃ d : Config q,
      (∀ i, range (d.path i) ⊆ thickening (1 / (k + 1)) (range (X.path i.castSucc))) ∧
      HasValue A q C₀.value d.extended (X.path (Fin.last m))
        (pathValue C₀.value _ _ (Y.path (Fin.last m))) := fun k => by
    obtain ⟨d, hd, hv⟩ := (exists_near_hasValue hA hp C₀ H hH (hH0 ▸ hY)
      (ε := 1 / (k + 1)) (by positivity)).1
    rw [hH1] at hd hv
    rw [hH0] at hv
    exact ⟨d, hd, hv⟩
  choose d hd hv using hnear
  choose C hC hCX using fun k => (hv k).2.2.2
  set U : ℕ → Set (ℂ × ℝ) := fun k => (⋃ j, (d k).extended j)ᶜ with hUdef
  have hU : ∀ k, IsOpen (U k) := fun k => isOpen_compl_components (hv k).1
  have hflat : ∀ k, IsFlatOn (U k) (C k).value := fun k => (C k).isFlatOn_value
  have hagree : ∀ k x y, segment ℝ x y ⊆ outside q z → (C k).value x y = P x.1 y.1 :=
    fun k x y hxy => (hC k x y hxy).trans (hC₀ x y)
  -- compact sets off the other strands of the stack are finally off the polygons
  have hoff : ∀ K : Set (ℂ × ℝ), IsCompact K → K ⊆ cylinder →
      (∀ w ∈ K, ∀ (i : Fin m) (t : I), w ≠ X.path i.castSucc t) →
      ∀ᶠ k in atTop, K ⊆ U k := fun K hK hKc hdisj => by
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open
      (isClosed_iUnion_of_finite (s := fun i : Fin m => range (X.path i.castSucc))
        fun i => (isCompact_range (X.path _).continuous).isClosed).isOpen_compl
      fun w hw hmem => by
        obtain ⟨i, t, e⟩ := mem_iUnion.1 hmem
        exact hdisj w hw i t e.symm
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).mono
      fun k hk w hw hwd => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hwd
    have hr : w ∈ range ((d k).path i) := by
      rcases hi with hi | hi
      · exact hi
      · rcases rays_inter_cylinder (q i) ⟨hi, hKc hw⟩ with rfl | rfl
        · exact ⟨0, Path.source _⟩
        · exact ⟨1, Path.target _⟩
    obtain ⟨o, ho, hwo⟩ := mem_thickening_iff.1 (hd k i hr)
    exact hsub (mem_thickening_iff.2 ⟨w, hw, by rw [dist_comm]; linarith⟩)
      (mem_iUnion.2 ⟨i, ho⟩)
  have hlow : ∀ K ⊆ T, IsCompact K → ∀ᶠ k in atTop, Config.lower '' K ⊆ U k := fun K hKT hK => by
    refine hoff _ (hK.image Config.lower.continuous) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hT (hKT hw)
      exact ⟨h1, show 0 ≤ w.2 / 2 by linarith, show w.2 / 2 ≤ 1 by linarith⟩
    · rintro _ ⟨w, hw, rfl⟩ i t
      exact lower_notMem_stack c c' (hT (hKT hw)) i t
  have hup : ∀ K ⊆ T', IsCompact K → ∀ᶠ k in atTop, upperFlip '' K ⊆ U k := fun K hKT hK => by
    refine hoff _ (hK.image upperFlip.continuous) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hT' (hKT hw)
      rw [upperFlip_apply]
      exact ⟨h1, show 0 ≤ 1 / 2 + (1 - w.2) / 2 by linarith,
        show 1 / 2 + (1 - w.2) / 2 ≤ 1 by linarith⟩
    · rintro _ ⟨w, hw, rfl⟩ i t
      exact upperFlip_notMem_stack c c' (hT' (hKT hw)) i t
  -- the wall is finally off the polygons
  have hin : ∀ (i : Fin m) t, ‖(X.path i.castSucc t).1‖ < 1 := fun i t => by
    show ‖(Config.stackPath c c'.reflect i.castSucc t).1‖ < 1
    rw [Config.stackPath_apply]
    split_ifs
    · exact hc i _
    · exact hc' i _
  have hwall : ∀ᶠ k in atTop, ∀ w : ℂ × ℝ, 1 ≤ ‖w.1‖ → w ∈ U k := by
    have hsub : ∀ i : Fin m, ∀ᶠ k : ℕ in atTop,
        thickening (1 / (k + 1 : ℝ)) (range (X.path i.castSucc)) ⊆ {w | ‖w.1‖ < 1} := fun i => by
      obtain ⟨δ, hδ, hsub⟩ := (isCompact_range (X.path i.castSucc).continuous)
        |>.exists_thickening_subset_open (t := {w : ℂ × ℝ | ‖w.1‖ < 1})
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
          (range_subset_iff.2 fun t => hin i t)
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).mono
        fun k hk => (thickening_mono hk.le _).trans hsub
    refine (eventually_all.2 hsub).mono fun k hk w hw hwd => ?_
    obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hwd
    · exact absurd (hk i (hd k i hi)) (not_lt.2 hw)
    · exact absurd (mem_ball_zero_iff.1 (hp i)) (not_lt.2 (hi.1 ▸ hw :))
  obtain ⟨k, ⟨hV, hV'⟩, hwk, hlk, hlk'⟩ := (((eventually_pathValue_eq hU hflat Config.lower hlow hN
    ω l hmem).and (eventually_pathValue_eq hU hflat upperFlip hup hN ω' l' hmem')).and
    (hwall.and ((hlow _ (range_subset_iff.2 fun t => (l t).2)
      (isCompact_range (continuous_subtype_val.comp l.continuous))).and
      (hup _ (range_subset_iff.2 fun t => (l' t).2)
      (isCompact_range (continuous_subtype_val.comp l'.continuous)))))).exists
  have hUk := hU k
  have hfl := hflat k
  have ho : outside q z ⊆ U k := (hv k).2.2.1
  have hcoc := hfl.isCocycleOn_pathValue hUk
  set V := pathValue (C k).value
  -- points over the complement of the punctures, outside or on the two faces
  have hface : ∀ (w : ℂ) (s : ℝ), w ∉ range q → s ∉ Ioo (0 : ℝ) 1 → (w, s) ∈ U k := by
    intro w s hw hs hmem
    obtain ⟨i, ⟨t, ht⟩ | hi⟩ := mem_iUnion.1 hmem
    · rcases (d k).eq_zero_or_one_of_height i (t := t) (by rwa [ht]) with rfl | rfl
      · exact hw ⟨i, congrArg Prod.fst ((Path.source _).symm.trans ht)⟩
      · exact hw ⟨i, congrArg Prod.fst ((Path.target _).symm.trans ht)⟩
    · exact hw ⟨i, hi.1.symm⟩
  have hγq : ∀ t, γ t ∉ range q := fun t ⟨j, e⟩ => hγ t j e.symm
  have hσ : ∀ {T₀ : Set (ℂ × ℝ)} {c₀ : Config p} {x₀ : T₀} (o : Path x₀ x₀) (τ : Path b b),
      T₀ ⊆ cylinder \ c₀.others (Fin.last m) → (∀ t, (o t : ℂ × ℝ) = levelPath 0 τ t) →
      ∀ t, τ t ∉ range q := fun {T₀ c₀ x₀} o τ hsub ho' t ⟨j, e⟩ =>
    (hsub (o t).2).2 (Config.mem_others.2 ⟨_, (Fin.castSucc_lt_last j).ne, 0, by
      rw [Path.source, ho', levelPath_apply, ← e]⟩)
  have hbq : b ∉ range q := γ.source ▸ hγq 0
  have hzq : ∀ j, z ≠ q j := fun j e => hγ 1 j (γ.target.trans e)
  -- the values on the faces
  have seg0 : ∀ s ∈ segment ℝ (0 : ℝ) (-1), s ∉ Ioo (0 : ℝ) 1 := fun s hs h' => by
    rw [segment_symm, segment_eq_Icc (by norm_num)] at hs
    linarith [hs.2, h'.1]
  have seg1 : ∀ s ∈ segment ℝ (1 : ℝ) 2, s ∉ Ioo (0 : ℝ) 1 := fun s hs h' => by
    rw [segment_eq_Icc (by norm_num)] at hs
    linarith [hs.1, h'.2]
  have hz0 : (C k).value (z, 0) (z, -1) = 1 := by
    refine apply_vertical_eq_one (hagree k) hP hzq fun s hs hcyl => Or.inl (le_antisymm ?_ hcyl.1)
    rw [segment_symm, segment_eq_Icc (by norm_num)] at hs
    exact hs.2
  have hz1 : (C k).value (z, 1) (z, 2) = 1 := by
    refine apply_vertical_eq_one (hagree k) hP hzq fun s hs hcyl => Or.inr (le_antisymm hcyl.2 ?_)
    rw [segment_eq_Icc (by norm_num)] at hs
    exact hs.1
  have level0 : ∀ {y : ℂ} (δ : Path b y), (∀ t, δ t ∉ range q) → V _ _ (levelPath 0 δ) =
      (C k).value (b, 0) (b, -1) * pathValue P _ _ δ * ((C k).value (y, 0) (y, -1))⁻¹ :=
    fun δ hδ => pathValue_levelPath hUk hfl ho (hagree k) hP (by norm_num) δ hδ
      fun t s hs => hface _ _ (hδ t) (seg0 s hs)
  have level1 : ∀ {y : ℂ} (δ : Path b y), (∀ t, δ t ∉ range q) → V _ _ (levelPath 1 δ) =
      (C k).value (b, 1) (b, 2) * pathValue P _ _ δ * ((C k).value (y, 1) (y, 2))⁻¹ :=
    fun δ hδ => pathValue_levelPath hUk hfl ho (hagree k) hP (by norm_num) δ hδ
      fun t s hs => hface _ _ (hδ t) (seg1 s hs)
  -- the two halves
  set a₀ := (levelPath 0 γ).map Config.lower.continuous
  set a₁ := (levelPath 0 γ).map upperFlip.continuous
  set r₀ := (c.path (Fin.last m)).map Config.lower.continuous
  set r₁ := (c'.path (Fin.last m)).map upperFlip.continuous
  set D₀ := (Path.segment ((b, 1) : ℂ × ℝ) (b, 0)).map Config.lower.continuous
  set D₁ := (Path.segment ((b, 1) : ℂ × ℝ) (b, 0)).map upperFlip.continuous
  set M₀ := (levelPath 1 γ.symm).map Config.lower.continuous
  set M₁ := (levelPath 1 γ.symm).map upperFlip.continuous
  have half : ∀ {T₀ : Set (ℂ × ℝ)} {c₀ : Config p} {x₀ : T₀} (o : Path x₀ x₀) (f : C(ℂ × ℝ, ℂ × ℝ)),
      (∀ t, (o t : ℂ × ℝ) = c₀.longitudeLoop (Fin.last m) γ t) →
      f '' range (fun t => (o t : ℂ × ℝ)) ⊆ U k →
      V _ _ ((o.map continuous_subtype_val).map f.continuous) =
        V _ _ ((levelPath 0 γ).map f.continuous) * V _ _ ((c₀.path (Fin.last m)).map f.continuous) *
          (V _ _ ((levelPath 1 γ.symm).map f.continuous) *
            V _ _ ((Path.segment ((b, 1) : ℂ × ℝ) (b, 0)).map f.continuous)) := by
    intro T₀ c₀ x₀ o f ho' hsub
    have hm : ∀ t, f (c₀.longitudeLoop (Fin.last m) γ t) ∈ U k := fun t =>
      hsub ⟨_, ⟨t, rfl⟩, congrArg f (ho' t)⟩
    have hmem4 : (∀ t, f (levelPath 0 γ t) ∈ U k) ∧ (∀ t, f (c₀.path (Fin.last m) t) ∈ U k) ∧
        (∀ t, f (levelPath 1 γ.symm t) ∈ U k) ∧
        ∀ t, f (Path.segment ((b, 1) : ℂ × ℝ) (b, 0) t) ∈ U k := by
      have hr : range (c₀.longitudeLoop (Fin.last m) γ) ⊆ f ⁻¹' U k := range_subset_iff.2 hm
      simp only [Config.longitudeLoop, Path.trans_range, union_subset_iff, range_subset_iff] at hr
      exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩
    obtain ⟨m1, m2, m3, m4⟩ := hmem4
    rw [VanKampen.congr_of_forall_eq V _
      ((((levelPath 0 γ).map f.continuous).trans ((c₀.path (Fin.last m)).map f.continuous)).trans
        (((levelPath 1 γ.symm).map f.continuous).trans
          ((Path.segment ((b, 1) : ℂ × ℝ) (b, 0)).map f.continuous))) fun t => ?_,
      hcoc.1 _ _ (Path.trans_mem m1 m2) (Path.trans_mem m3 m4), hcoc.1 _ _ m1 m2,
      hcoc.1 _ _ m3 m4]
    simp only [Path.map_coe, Function.comp_apply, ho', Config.longitudeLoop, ← Path.map_trans]
  have e₀ := half l Config.lower hl (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact hlk ⟨_, ⟨t, rfl⟩, rfl⟩)
  have e₁ := half l' upperFlip hl'
    (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact hlk' ⟨_, ⟨t, rfl⟩, rfl⟩)
  -- the bottom loops
  have w₀ : V _ _ ((ω.map continuous_subtype_val).map Config.lower.continuous) =
      (C k).value (b, 0) (b, -1) * pathValue P _ _ σ₀ * ((C k).value (b, 0) (b, -1))⁻¹ := by
    rw [← level0 σ₀ (hσ ω σ₀ hT hω)]
    exact VanKampen.congr_of_forall_eq V _ _ fun t =>
      (congrArg Config.lower (hω t)).trans (by simp [Config.lower])
  have w₁ : V _ _ ((ω'.map continuous_subtype_val).map upperFlip.continuous) =
      (C k).value (b, 1) (b, 2) * pathValue P _ _ σ₁ * ((C k).value (b, 1) (b, 2))⁻¹ := by
    rw [← level1 σ₁ (hσ ω' σ₁ hT' hω')]
    exact VanKampen.congr_of_forall_eq V _ _ fun t =>
      (congrArg upperFlip (hω' t)).trans (by simp; norm_num)
  have hA₀ : V _ _ a₀ = (C k).value (b, 0) (b, -1) * pathValue P _ _ γ := by
    rw [VanKampen.congr_of_forall_eq V a₀ (levelPath 0 γ) fun t =>
      show Config.lower (levelPath 0 γ t) = _ by simp [Config.lower],
      level0 γ hγq, hz0, inv_one, mul_one]
  have hA₁ : V _ _ a₁ = (C k).value (b, 1) (b, 2) * pathValue P _ _ γ := by
    rw [VanKampen.congr_of_forall_eq V a₁ (levelPath 1 γ) fun t =>
      show upperFlip (levelPath 0 γ t) = _ by simp; norm_num,
      level1 γ hγq, hz1, inv_one, mul_one]
  have hM : V _ _ M₁ = V _ _ M₀ :=
    VanKampen.congr_of_forall_eq V _ _ fun t =>
      show upperFlip (levelPath 1 γ.symm t) = Config.lower (levelPath 1 γ.symm t) by
        simp [Config.lower]
  -- the wall
  have hK : Convex ℝ ({b} ×ˢ Icc (-1 : ℝ) 2 : Set (ℂ × ℝ)) :=
    (convex_singleton b).prod (convex_Icc _ _)
  have hKU : ({b} ×ˢ Icc (-1 : ℝ) 2 : Set (ℂ × ℝ)) ⊆ U k := fun w hw => hwk w (by
    rw [show w.1 = b from hw.1, hb])
  have mK : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 2 → ((b, s) : ℂ × ℝ) ∈ ({b} ×ˢ Icc (-1 : ℝ) 2 : Set _) :=
    fun hs => ⟨rfl, hs⟩
  have hD : ∀ (f : C(ℂ × ℝ, ℂ × ℝ)) {s₀ s₁ : ℝ}, f (b, 1) = (b, s₁) → f (b, 0) = (b, s₀) →
      (∀ s ∈ Icc (0 : ℝ) 1, f (b, s) ∈ ({b} ×ˢ Icc (-1 : ℝ) 2 : Set (ℂ × ℝ))) →
      V _ _ ((Path.segment ((b, 1) : ℂ × ℝ) (b, 0)).map f.continuous) =
        (C k).value (b, s₁) (b, s₀) := by
    intro f s₀ s₁ h1 h0 hmem'
    refine (hfl.pathValue_eq_of_convex hUk hK hKU _ fun t => ?_).trans (by rw [h1, h0])
    show f (Path.segment ((b, 1) : ℂ × ℝ) (b, 0) t) ∈ _
    rw [show Path.segment ((b, 1) : ℂ × ℝ) (b, 0) t = (b, 1 - (t : ℝ)) from Prod.ext
      (by simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
          exact Convex.combo_self (by ring) _)
      (by simp [Path.segment_apply, AffineMap.lineMap_apply_module])]
    exact hmem' _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hD₀ : V _ _ D₀ = (C k).value (b, 1 / 2) (b, 0) :=
    hD Config.lower (by simp [Config.lower]) (by simp [Config.lower])
      fun s hs => ⟨rfl, show -1 ≤ s / 2 by linarith [hs.1], show s / 2 ≤ 2 by linarith [hs.2]⟩
  have hD₁ : V _ _ D₁ = (C k).value (b, 1 / 2) (b, 1) :=
    hD upperFlip (by simp) (by simp; norm_num) fun s hs => by
      rw [upperFlip_apply]
      exact ⟨rfl, show -1 ≤ 1 / 2 + (1 - s) / 2 by linarith [hs.2],
        show 1 / 2 + (1 - s) / 2 ≤ 2 by linarith [hs.1]⟩
  have hwall1 : ((C k).value (b, 0) (b, -1))⁻¹ * ((C k).value (b, 1 / 2) (b, 0))⁻¹ *
      (C k).value (b, 1 / 2) (b, 1) * (C k).value (b, 1) (b, 2) = 1 := by
    have seg : ∀ {u v : ℝ}, u ∈ Icc (-1 : ℝ) 2 → v ∈ Icc (-1 : ℝ) 2 →
        segment ℝ ((b, u) : ℂ × ℝ) (b, v) ⊆ U k := fun hu hv =>
      (hK.segment_subset (mK hu) (mK hv)).trans hKU
    rw [← hfl.apply_symm (seg (by norm_num) (by norm_num)),
      ← hfl.apply_symm (seg (by norm_num) (by norm_num)),
      hfl.mul_eq hK hKU (mK (by norm_num)) (mK (by norm_num)) (mK (by norm_num)),
      hfl.mul_eq hK hKU (mK (by norm_num)) (mK (by norm_num)) (mK (by norm_num)),
      hfl.mul_eq hK hKU (mK (by norm_num)) (mK (by norm_num)) (mK (by norm_num))]
    exact apply_wall_eq_one hfl (hagree k) hP (fun j => mem_ball_zero_iff.1 (hp j)) hb
      fun w hw _ => hwk w (by
        obtain ⟨r, s, hr, hs, hrs, e⟩ := hw
        rw [← e, two_nsmul, smul_add, ← add_assoc, ← add_smul, ← add_smul, norm_smul, hb,
          Real.norm_of_nonneg (by linarith)]
        linarith)
  -- the strand
  have hr₁ : ∀ t, r₁ t ∈ U k := fun t => by
    have hr : range (c'.longitudeLoop (Fin.last m) γ) ⊆ upperFlip ⁻¹' U k :=
      range_subset_iff.2 fun t => hlk' ⟨_, ⟨t, rfl⟩, congrArg upperFlip (hl' t)⟩
    simp only [Config.longitudeLoop, Path.trans_range, union_subset_iff, range_subset_iff] at hr
    exact hr.1.2 t
  have hr₀ : ∀ t, r₀ t ∈ U k := fun t => by
    have hr : range (c.longitudeLoop (Fin.last m) γ) ⊆ Config.lower ⁻¹' U k :=
      range_subset_iff.2 fun t => hlk ⟨_, ⟨t, rfl⟩, congrArg Config.lower (hl t)⟩
    simp only [Config.longitudeLoop, Path.trans_range, union_subset_iff, range_subset_iff] at hr
    exact hr.1.2 t
  have hmid : Config.lower ((p (Fin.last m), 1) : ℂ × ℝ) = upperFlip (p (Fin.last m), 1) := by
    simp [Config.lower]
  have hX : V _ _ (X.path (Fin.last m)) = V _ _ r₀ * (V _ _ r₁)⁻¹ := by
    rw [← pathValue_symm hfl hUk r₁ hr₁,
      VanKampen.congr_of_forall_eq V (X.path (Fin.last m)) (r₀.trans (r₁.symm.cast hmid rfl))
        fun t => ?_,
      hcoc.1 r₀ (r₁.symm.cast hmid rfl) hr₀ fun t => hr₁ _]
    · exact congrArg _ (VanKampen.congr_of_forall_eq V _ _ fun t => rfl)
    · show Config.stackPath c c'.reflect (Fin.last m) t = _
      rw [Config.stackPath_apply, Path.trans_apply]
      split_ifs <;> rfl
  rw [← hCX k]
  show V _ _ (X.path (Fin.last m)) = _
  rw [hX]
  have h₀ : (C k).value (b, 0) (b, -1) * pathValue P _ _ γ * V _ _ r₀ *
      (V _ _ M₀ * (C k).value (b, 1 / 2) (b, 0)) =
      (C k).value (b, 0) (b, -1) * pathValue P _ _ σ₀ * ((C k).value (b, 0) (b, -1))⁻¹ := by
    rw [← hA₀, ← hD₀, ← w₀, hV]; exact e₀.symm
  have h₁ : (C k).value (b, 1) (b, 2) * pathValue P _ _ γ * V _ _ r₁ *
      (V _ _ M₀ * (C k).value (b, 1 / 2) (b, 1)) =
      (C k).value (b, 1) (b, 2) * pathValue P _ _ σ₁ * ((C k).value (b, 1) (b, 2))⁻¹ := by
    rw [← hA₁, ← hD₁, ← hM, ← w₁, hV']; exact e₁.symm
  generalize (C k).value (b, 0) (b, -1) = g₀, (C k).value (b, 1) (b, 2) = g₁,
    (C k).value (b, 1 / 2) (b, 0) = d₀, (C k).value (b, 1 / 2) (b, 1) = d₁ at h₀ h₁ hwall1
  generalize V _ _ r₀ = R₀, V _ _ r₁ = R₁, V _ _ M₀ = M at h₀ h₁ ⊢
  have eR₀ : R₀ = (pathValue P _ _ γ)⁻¹ * pathValue P _ _ σ₀ * (g₀⁻¹ * d₀⁻¹) * M⁻¹ :=
    calc R₀ = (g₀ * pathValue P _ _ γ)⁻¹ *
        (g₀ * pathValue P _ _ γ * R₀ * (M * d₀)) * (M * d₀)⁻¹ := by group
      _ = _ := by rw [h₀]; group
  have eR₁ : R₁ = (pathValue P _ _ γ)⁻¹ * pathValue P _ _ σ₁ * (g₁⁻¹ * d₁⁻¹) * M⁻¹ :=
    calc R₁ = (g₁ * pathValue P _ _ γ)⁻¹ *
        (g₁ * pathValue P _ _ γ * R₁ * (M * d₁)) * (M * d₁)⁻¹ := by group
      _ = _ := by rw [h₁]; group
  have ed : g₀⁻¹ * d₀⁻¹ = g₁⁻¹ * d₁⁻¹ :=
    calc g₀⁻¹ * d₀⁻¹ = g₀⁻¹ * d₀⁻¹ * d₁ * g₁ * (g₁⁻¹ * d₁⁻¹) := by group
      _ = g₁⁻¹ * d₁⁻¹ := by rw [hwall1, one_mul]
  rw [eR₀, eR₁, ed]
  group

end LinkHomotopy

end
