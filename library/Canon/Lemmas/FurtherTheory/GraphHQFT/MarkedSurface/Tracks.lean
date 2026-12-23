/-
Tracks of the marked points of a surface as classes of paths to pushed points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sectors
import Canon.Lemmas.Manifold.FiniteComplementJoined

/-!
# Tracks as classes of paths to a pushed point

A marked point is pushed a little in its tangent direction.  The tracks of the marked point are the
homotopy classes of paths to the pushed point: such a path is continued straight to the marked
point.

## Main results

* `MarkedSurface.Arrival.Homotopic.exists_bridge`: homotopic paths differ by a path close to the
  marked point when they are left close to it.
* `MarkedSurface.Track.ofPath_bijective`: tracks are classes of paths to the pushed point.
* `MarkedSurface.Track.ofPath_trans`: this is compatible with loops at the base point.
* `MarkedSurface.nonempty_arrival`: a marked point has a track from the base point of its component.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] {S : Set Y} {K : Set V} {f : V → Y}

theorem trans_mem {x y z : V} {e : Path x y} {e' : Path y z} (h : ∀ s, e s ∈ K)
    (h' : ∀ s, e' s ∈ K) (s : unitInterval) : (e.trans e') s ∈ K := by
  rw [Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

theorem trans_eq {b b' b'' : S} {δ : Path b b'} {δ' : Path b' b''} {x y z : V} {e : Path x y}
    {e' : Path y z} (h : ∀ s, (δ s : Y) = f (e s)) (h' : ∀ s, (δ' s : Y) = f (e' s))
    (s : unitInterval) : ((δ.trans δ') s : Y) = f ((e.trans e') s) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

end

section Mix

/-- The time at `q` on the way from `t` to `u`. -/
def mix (t u q : unitInterval) : unitInterval :=
  ⟨(1 - q) * t + q * u, (convex_Icc (0 : ℝ) 1) t.2 u.2 (sub_nonneg.2 q.2.2) q.2.1
    (sub_add_cancel _ _)⟩

variable {t u v q : unitInterval}

theorem mix_self : mix t t q = t :=
  Subtype.ext (by simp only [mix]; ring)

theorem mix_zero : mix 0 u q = u * q :=
  Subtype.ext (by simp [mix, mul_comm])

theorem le_mix (h : v ≤ t) (h' : v ≤ u) : v ≤ mix t u q :=
  (convex_Ici (v : ℝ)) h h' (sub_nonneg.2 q.2.2) q.2.1 (sub_add_cancel _ _)

theorem mix_lt (h : t < v) (h' : u < v) : mix t u q < v :=
  (convex_Iio (v : ℝ)) h h' (sub_nonneg.2 q.2.2) q.2.1 (sub_add_cancel _ _)

/-- The straight path in the plane between two points of the unit square. -/
def seg (s t s' t' : unitInterval) : Path ((s : ℝ), (t : ℝ)) ((s' : ℝ), (t' : ℝ)) where
  toFun q := (mix s s' q, mix t t' q)
  continuous_toFun := by
    unfold mix
    fun_prop
  source' := by simp [mix]
  target' := by simp [mix]

end Mix

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks}

/-- The path `γ` up to the time `t`. -/
def Arrival.cut (γ : M.Arrival p a) (t : unitInterval) (ht : t < 1) :
    Path p.1 (⟨γ.1 t, γ.2.1 t ht⟩ : ↥M.marksᶜ) where
  toFun s := ⟨γ.1 (t * s), γ.2.1 _ ((unitInterval.mul_le_left).trans_lt ht)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Homotopic paths are finally close to `a` at the same time. -/
theorem eventually_forall {γ γ' : M.Arrival p a} {H : γ.1.Homotopy γ'.1}
    (h : ∀ s, Tendsto H (𝓝 s ×ˢ 𝓝[<] 1) (approach (a : M.M) (M.direction a))) {U : Set M.M}
    (hU : U ∈ approach (a : M.M) (M.direction a)) : ∀ᶠ t in 𝓝[<] 1, ∀ s, H (s, t) ∈ U := by
  have h' : Tendsto H (⊤ ×ˢ 𝓝[<] 1) (approach (a : M.M) (M.direction a)) := by
    rw [← nhdsSet_univ, isCompact_univ.nhdsSet_prod_eq_biSup]
    exact tendsto_iSup.2 fun s => tendsto_iSup.2 fun _ => h s
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.1 (h' hU)
  filter_upwards [hW] with t ht s
  exact hVW ⟨mem_top.1 hV ▸ mem_univ s, ht⟩

variable {κ r : ℝ}

/-- Two homotopic paths, each left when it is finally in a set `U` of points close to `a`, differ by
a path in `U`. -/
theorem Arrival.Homotopic.exists_bridge {U : Set M.M}
    (hU : U ∈ approach (a : M.M) (M.direction a)) {γ γ' : M.Arrival p a} (hγ : γ.Homotopic γ')
    {t t' : unitInterval} (ht : t < 1) (ht' : t' < 1) (h : ∀ s ≥ t, s < 1 → γ.1 s ∈ U)
    (h' : ∀ s ≥ t', s < 1 → γ'.1 s ∈ U) :
    ∃ ρ : Path (⟨γ.1 t, γ.2.1 t ht⟩ : ↥M.marksᶜ) ⟨γ'.1 t', γ'.2.1 t' ht'⟩,
      (∀ s, (ρ s : M.M) ∈ U) ∧ ((γ.cut t ht).trans ρ).Homotopic (γ'.cut t' ht') := by
  obtain ⟨H, hH, hH'⟩ := hγ
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  have hI : ∀ {t : unitInterval}, t < 1 → ∀ᶠ u in 𝓝[<] (1 : unitInterval), u ∈ Ioo t 1 :=
    fun ht => Ioo_mem_nhdsLT ht
  obtain ⟨u, hu, ⟨hut, hu₁⟩, hut', -⟩ :=
    ((eventually_forall hH' hU).and ((hI ht).and (hI ht'))).exists
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ico 0 1
  have hK : Convex ℝ K := (convex_Icc 0 1).prod (convex_Ico 0 1)
  let f : ℝ × ℝ → M.M := fun z => H (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)
  have hf : Continuous f := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hfe : ∀ s t : unitInterval, f (s, t) = H (s, t) := fun s t => by simp [f]
  have hfK : MapsTo f K M.marksᶜ := fun z hz => hH _ _ (Subtype.coe_lt_coe.1 (by
    rw [projIcc_of_mem _ ⟨hz.2.1, hz.2.2.le⟩]
    exact hz.2.2))
  have hs : ∀ {s t s' t' : unitInterval}, t < 1 → t' < 1 → ∀ q, seg s t s' t' q ∈ K :=
    fun h h' q => ⟨Subtype.prop _, unitInterval.nonneg _, mix_lt h h'⟩
  let e := ((seg 0 t 0 u).trans (seg 0 u 1 u)).trans (seg 1 u 1 t')
  have heK : ∀ q, e q ∈ K := trans_mem (trans_mem (hs ht hu₁) (hs hu₁ hu₁)) (hs hu₁ ht')
  have hes : ∀ q, f (e q) ∈ U := by
    refine trans_mem (K := f ⁻¹' U) (trans_mem (fun q => ?_) fun q => ?_) fun q => ?_
    · refine (congrArg (· ∈ U) (hfe _ _)).mpr ?_
      rw [mix_self, H.apply_zero]
      exact h _ (le_mix le_rfl hut.le) (mix_lt ht hu₁)
    · refine (congrArg (· ∈ U) (hfe _ _)).mpr ?_
      rw [mix_self]
      exact hu _
    · refine (congrArg (· ∈ U) (hfe _ _)).mpr ?_
      rw [mix_self, H.apply_one]
      exact h' _ (le_mix hut'.le le_rfl) (mix_lt hu₁ ht')
  let ρ : Path (⟨γ.1 t, γ.2.1 t ht⟩ : ↥M.marksᶜ) ⟨γ'.1 t', γ'.2.1 t' ht'⟩ :=
    { toFun := fun q => ⟨f (e q), hfK (heK q)⟩
      continuous_toFun := (hf.comp e.continuous).subtype_mk _
      source' := Subtype.ext ((congrArg f e.source).trans ((hfe 0 t).trans (H.apply_zero t)))
      target' := Subtype.ext ((congrArg f e.target).trans ((hfe 1 t').trans (H.apply_one t'))) }
  refine ⟨ρ, hes, Path.Homotopic.trans ?_ ⟨Path.Homotopy.reflTrans _⟩⟩
  refine homotopic_of_convex hK hf.continuousOn hfK ((seg 0 0 0 t).trans e).continuous
    ((seg 0 0 1 0).trans (seg 1 0 1 t')).continuous (trans_mem (hs zero_lt_one ht) heK)
    (trans_mem (hs zero_lt_one zero_lt_one) (hs zero_lt_one ht')) (by simp) (by simp)
    (trans_eq (fun q => ?_) fun _ => rfl) (trans_eq (fun q => ?_) fun q => ?_)
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, mix_zero, H.apply_zero]
    rfl
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, H.source]
    rfl
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, mix_zero, H.apply_one]
    rfl

/-- Two homotopic paths, each left when it is finally in a sector and led to a point `b` in this
sector, give homotopic paths to `b`. -/
theorem Arrival.Homotopic.cut (hr : IsSmall a r) (hκ : 0 < κ ∧ κ < 1) {γ γ' : M.Arrival p a}
    (hγ : γ.Homotopic γ') {t t' : unitInterval} (ht : t < 1) (ht' : t' < 1)
    (h : ∀ s ≥ t, s < 1 → γ.1 s ∈ sector (M.direction a) κ r)
    (h' : ∀ s ≥ t', s < 1 → γ'.1 s ∈ sector (M.direction a) κ r) {b : ↥M.marksᶜ}
    {σ : Path ⟨γ.1 t, γ.2.1 t ht⟩ b} {σ' : Path ⟨γ'.1 t', γ'.2.1 t' ht'⟩ b}
    (hσ : ∀ s, (σ s : M.M) ∈ sector (M.direction a) κ r)
    (hσ' : ∀ s, (σ' s : M.M) ∈ sector (M.direction a) κ r) :
    ((γ.cut t ht).trans σ).Homotopic ((γ'.cut t' ht').trans σ') := by
  obtain ⟨ρ, hρ, hρ'⟩ := hγ.exists_bridge (hasBasis_approach.mem_of_mem (i := (κ, r)) ⟨hκ, hr.1⟩)
    ht ht' h h'
  have h₂ : (ρ.trans σ').Homotopic σ := MarkedSurface.homotopic_of_mem_sector hr hκ.1.le
    (trans_mem (K := Subtype.val ⁻¹' sector (M.direction a) κ r) hρ hσ') hσ
  exact ((Path.Homotopic.refl _).hcomp h₂.symm).trans
    (Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ (hρ'.hcomp (.refl σ')))

section Shift

/-- The marked point `a`, pushed by `ε` in its tangent direction. -/
def shift (a : M.marks) (ε : ℝ) : M.M :=
  (extChartAt (𝓡 2) (a : M.M)).symm
    (extChartAt (𝓡 2) (a : M.M) a + ε • axis (M.direction a))

theorem shift_zero : shift a 0 = a := by
  simp [shift]

theorem shift_mem (hr : IsSmall a r) (hκ : κ < 1) {ε s : ℝ} (hs : s ≤ r) (hε : ε ∈ Ioo 0 s) :
    shift a ε ∈ sector (M.direction a) κ s := by
  have h := smul_mem_cone (u := axis (M.direction a)) norm_axis hκ hε
  have ht := (hr.2 (extChartAt (𝓡 2) (a : M.M) a + ε • axis (M.direction a)) (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact h.1.trans_le hs)).1
  refine ⟨(extChartAt (𝓡 2) (a : M.M)).map_target ht, ?_⟩
  rw [shift, (extChartAt (𝓡 2) (a : M.M)).right_inv ht, add_sub_cancel_left]
  exact h

theorem shift_notMem (hr : IsSmall a r) {ε : ℝ} (hε : ε ∈ Ioo 0 r) : shift a ε ∉ M.marks :=
  sector_subset hr (shift_mem hr (κ := 1 / 2) (by norm_num) le_rfl hε)

theorem tendsto_shift (hr : IsSmall a r) :
    Tendsto (shift a) (𝓝[>] 0) (approach (a : M.M) (M.direction a)) := by
  refine hasBasis_approach.tendsto_right_iff.2 fun i hi => ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hi.2 hr.1)] with ε hε
  have h := shift_mem hr hi.1.2 (min_le_right i.2 r) hε
  exact ⟨h.1, h.2.1.trans_le (min_le_left _ _), h.2.2⟩

/-- The straight path from the pushed point to `a`. -/
def tail (hr : IsSmall a r) {ε : ℝ} (hε : ε ∈ Ioo 0 r) : Path (shift a ε) a where
  toFun s := shift a ((1 - s) * ε)
  continuous_toFun := by
    refine (continuousOn_extChartAt_symm (a : M.M)).comp_continuous (by fun_prop) fun s => ?_
    refine (hr.2 _ ?_).1
    have h : ‖(1 - (s : ℝ)) * ε‖ < r := by
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) hε.1.le)]
      nlinarith [s.2.1, hε.1, hε.2]
    rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_axis, mul_one]
  source' := by simp
  target' := by simp [shift_zero]

variable (hr : IsSmall a r) {ε : ℝ} (hε : ε ∈ Ioo 0 r)

theorem tail_mem (hκ : κ < 1) {s : unitInterval} (hs : s < 1) :
    tail hr hε s ∈ sector (M.direction a) κ r := by
  have h : (s : ℝ) < 1 := hs
  refine shift_mem hr hκ le_rfl ⟨mul_pos (sub_pos.2 h) hε.1, ?_⟩
  nlinarith [s.2.1, hε.1, hε.2]

theorem tendsto_tail : Tendsto (tail hr hε) (𝓝[<] 1) (approach (a : M.M) (M.direction a)) := by
  refine (tendsto_shift hr).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun s : unitInterval => (1 - (s : ℝ)) * ε := by fun_prop
    exact (h.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : (s : ℝ) < 1 := hs
    exact mul_pos (sub_pos.2 h) hε.1

/-- The pushed point. -/
def pushed : ↥M.marksᶜ :=
  ⟨shift a ε, shift_notMem hr hε⟩

/-- A path to the pushed point, continued to `a`. -/
def Arrival.ofPath (δ : Path p.1 (pushed hr hε)) : M.Arrival p a :=
  ⟨(δ.map continuous_subtype_val).trans (tail hr hε), trans_notMem δ fun t ht =>
    sector_subset hr (tail_mem hr hε (κ := 1 / 2) (by norm_num) ht),
    tendsto_trans _ (tendsto_tail hr hε)⟩

theorem Arrival.homotopic_ofPath {δ δ' : Path p.1 (pushed hr hε)} (h : δ.Homotopic δ') :
    (Arrival.ofPath hr hε δ).Homotopic (Arrival.ofPath hr hε δ') :=
  ⟨_, hcomp_arrives h.some (H := .refl (tail hr hε)) ⟨fun _ => fun t ht =>
    sector_subset hr (tail_mem hr hε (κ := 1 / 2) (by norm_num) ht), fun _ =>
      (tendsto_tail hr hε).comp tendsto_snd⟩⟩

/-- The track given by a class of paths to the pushed point. -/
def Track.ofPath (δ : Path.Homotopic.Quotient p.1 (pushed hr hε)) : M.Track p a :=
  Quotient.lift (fun δ => (Arrival.ofPath hr hε δ).track)
    (fun _ _ h => Quot.sound (Arrival.homotopic_ofPath hr hε h)) δ

theorem Track.ofPath_trans (β : M.Loop p) (δ : Path.Homotopic.Quotient p.1 (pushed hr hε)) :
    Track.ofPath hr hε (β.trans δ) = (Track.ofPath hr hε δ).comp β := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  obtain ⟨H, h, h'⟩ := exists_homotopy_assoc (β.map continuous_subtype_val)
    (δ.map continuous_subtype_val) (tail hr hε)
  have e := (Path.map_trans β δ continuous_subtype_val).symm
  refine (Quot.sound ⟨H.cast rfl (congrArg (Path.trans · (tail hr hε)) e), fun s t ht => ?_,
    fun s => (h' s).mono_right ((Arrival.ofPath hr hε δ).comp β).2.2⟩).symm
  obtain ⟨u, hu, e⟩ := h s t ht
  exact e ▸ ((Arrival.ofPath hr hε δ).comp β).2.1 u hu

theorem exists_path_sector (hr : IsSmall a r) (hκ : 0 ≤ κ) {b b' : ↥M.marksᶜ}
    (h : (b : M.M) ∈ sector (M.direction a) κ r) (h' : (b' : M.M) ∈ sector (M.direction a) κ r) :
    ∃ σ : Path b b', ∀ s, (σ s : M.M) ∈ sector (M.direction a) κ r := by
  let c := extChartAt (𝓡 2) (a : M.M)
  have hy : ∀ s : unitInterval, ((1 - (s : ℝ)) • c b + (s : ℝ) • c b') - c a ∈
      cone (axis (M.direction a)) κ r := fun s => by
    have := convex_cone hκ h.2 h'.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    rwa [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul] at this
  have ht : ∀ s : unitInterval, (1 - (s : ℝ)) • c b + (s : ℝ) • c b' ∈ c.target := fun s =>
    (hr.2 _ (mem_ball_iff_norm.2 (hy s).1)).1
  have hs : ∀ s : unitInterval, c.symm ((1 - (s : ℝ)) • c b + (s : ℝ) • c b') ∈
      sector (M.direction a) κ r := fun s =>
    ⟨c.map_target (ht s), (congrArg (· - c a ∈ cone _ κ r) (c.right_inv (ht s))).mpr (hy s)⟩
  exact ⟨⟨⟨fun s => ⟨_, sector_subset hr (hs s)⟩,
    ((continuousOn_extChartAt_symm (a : M.M)).comp_continuous (by fun_prop) ht).subtype_mk _⟩,
    Subtype.ext (by simpa using c.left_inv h.1), Subtype.ext (by simpa using c.left_inv h'.1)⟩, hs⟩

theorem Arrival.exists_cut (γ : M.Arrival p a) : ∃ (t : unitInterval) (ht : t < 1),
    (∀ s ≥ t, s < 1 → γ.1 s ∈ sector (M.direction a) (1 / 2) r) ∧
    ∃ σ : Path (⟨γ.1 t, γ.2.1 t ht⟩ : ↥M.marksᶜ) (pushed hr hε),
      ∀ s, (σ s : M.M) ∈ sector (M.direction a) (1 / 2) r := by
  have h := γ.2.2 (hasBasis_approach.mem_of_mem (i := (1 / 2, r))
    ⟨⟨by norm_num, by norm_num⟩, hr.1⟩)
  obtain ⟨u, hu, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := unitInterval))).1 h
  obtain ⟨t, ht, ht'⟩ := exists_between (mem_Iio.1 hu)
  have hs : ∀ s ≥ t, s < 1 → γ.1 s ∈ sector (M.direction a) (1 / 2) r := fun s hs hs' =>
    h ⟨ht.trans_le hs, hs'⟩
  exact ⟨t, ht', hs, exists_path_sector hr (by norm_num) (hs t le_rfl ht')
    (shift_mem hr (by norm_num) le_rfl hε)⟩

theorem homotopic_of_eq {Y : Type*} [TopologicalSpace Y] {y b b' : Y} {δ : Path y b} (e : b' = b)
    {c : Path y b'} {σ : Path b' b} (hc : ∀ s, c s = δ s) (hσ : ∀ s, σ s = b) :
    (c.trans σ).Homotopic δ := by
  subst e
  obtain rfl : c = δ := Path.ext (funext hc)
  obtain rfl : σ = Path.refl b' := Path.ext (funext hσ)
  exact ⟨Path.Homotopy.transRefl c⟩

/-- The tracks of a marked point are the homotopy classes of paths to the pushed point. -/
theorem Track.ofPath_bijective :
    Function.Bijective (Track.ofPath hr hε : Path.Homotopic.Quotient p.1 _ → M.Track p a) := by
  have half : (1 / 2 : ℝ) ∈ unitInterval := by norm_num
  constructor
  · choose t ht h σ hσ using fun γ : M.Arrival p a => γ.exists_cut hr hε
    let F : M.Track p a → Path.Homotopic.Quotient p.1 (pushed hr hε) :=
      Quot.lift (fun γ => .mk ((γ.cut (t γ) (ht γ)).trans (σ γ))) fun γ γ' hγ =>
        Quotient.sound (hγ.cut hr (κ := 1 / 2) (by norm_num) _ _ (h γ) (h γ') (hσ γ) (hσ γ'))
    refine Function.LeftInverse.injective (g := F) fun δ => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
    let γ := Arrival.ofPath hr hε δ
    have hγ : ∀ s : unitInterval, γ.1 (⟨1 / 2, half⟩ * s) = δ s := fun s => by
      refine (Path.trans_apply _ _ _).trans ((dif_pos ?_).trans (congrArg (fun s => (δ s : M.M))
        (Subtype.ext ?_)))
      · change 1 / 2 * (s : ℝ) ≤ 1 / 2
        linarith [s.2.2]
      · change 2 * (1 / 2 * (s : ℝ)) = s
        ring
    have h₁ : (⟨1 / 2, half⟩ : unitInterval) < 1 := Subtype.mk_lt_mk.2 (by norm_num)
    have e : (⟨γ.1 ⟨1 / 2, half⟩, γ.2.1 _ h₁⟩ : ↥M.marksᶜ) = pushed hr hε :=
      Subtype.ext (by simpa using hγ 1)
    refine Quotient.sound ((Arrival.Homotopic.cut hr (κ := 1 / 2) (by norm_num) (.refl γ) (ht γ) h₁
      (h γ) ?_ (σ' := (Path.refl _).cast e rfl) (hσ γ) ?_).trans (homotopic_of_eq e ?_ ?_))
    · intro s hs hs'
      have h₂ : 1 / 2 ≤ (s : ℝ) := hs
      have h₃ : (s : ℝ) < 1 := hs'
      refine (congrArg (· ∈ sector _ _ _) (Path.trans_apply _ _ _)).mpr ?_
      split_ifs with h₄
      · obtain h₅ : (s : ℝ) = 1 / 2 := le_antisymm h₄ h₂
        refine (congrArg (fun s => (δ s : M.M) ∈ sector _ _ _) (Subtype.ext ?_ :
          (⟨2 * (s : ℝ), _⟩ : unitInterval) = 1)).mpr ?_
        · change 2 * (s : ℝ) = 1
          rw [h₅]
          norm_num
        · rw [δ.target]
          exact shift_mem hr (by norm_num) le_rfl hε
      · exact tail_mem hr hε (by norm_num)
          (Subtype.coe_lt_coe.1 (by change 2 * (s : ℝ) - 1 < 1; linarith))
    · exact fun _ => shift_mem hr (by norm_num) le_rfl hε
    · exact fun s => Subtype.ext (hγ s)
    · exact fun _ => rfl
  · refine fun γ => ?_
    induction γ using Quot.ind with | mk γ =>
    obtain ⟨t, ht, h, σ, hσ⟩ := γ.exists_cut hr hε
    refine ⟨.mk ((γ.cut t ht).trans σ), (?_ : Quot.mk _ _ = _)⟩
    have hθ : ∀ s : unitInterval, min 1 (4 * (s : ℝ)) ∈ unitInterval ∧
        max 0 ((4 * (s : ℝ) - 1) / 3) ∈ unitInterval := fun s =>
      ⟨⟨le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩, le_max_left _ _,
        max_le zero_le_one (by linarith [s.2.2])⟩
    let θ : C(unitInterval, unitInterval) := ⟨fun s => mix ⟨_, (hθ s).2⟩ ⟨_, (hθ s).1⟩ t, by
      unfold mix
      fun_prop⟩
    refine Eq.trans (Quot.sound ?_) (Quot.sound (γ.homotopic_reparam θ ?_ ?_)).symm
    refine Arrival.homotopic_of_mem_sector hr (κ := 1 / 2) (by norm_num)
      (u := ⟨1 / 4, by norm_num, by norm_num⟩) (fun s hs => ?_) (fun s hs hs' => ?_)
      fun s hs hs' => ?_
    · have h₁ : (s : ℝ) ≤ 1 / 4 := hs
      have h₂ : (s : ℝ) ≤ 1 / 2 := by linarith
      have h₃ : 2 * (s : ℝ) ≤ 1 / 2 := by linarith
      refine (Path.trans_apply _ _ _).trans ((dif_pos h₂).trans ?_)
      refine (congrArg Subtype.val ((Path.trans_apply _ _ _).trans (dif_pos h₃))).trans ?_
      refine congrArg γ.1 (Subtype.ext ?_)
      change (t : ℝ) * (2 * (2 * s)) = (1 - (t : ℝ)) * max 0 ((4 * (s : ℝ) - 1) / 3) +
        t * min 1 (4 * (s : ℝ))
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    · have h₁ : 1 / 4 ≤ (s : ℝ) := hs
      refine (congrArg (· ∈ sector _ _ _) (Path.trans_apply _ _ _)).mpr ?_
      split_ifs with h₂
      · refine (congrArg (· ∈ sector _ _ _)
          (congrArg Subtype.val (Path.trans_apply (γ.cut t ht) σ _))).mpr ?_
        split_ifs with h₃
        · refine h _ (Subtype.coe_le_coe.1 ?_) ((unitInterval.mul_le_left).trans_lt ht)
          change (t : ℝ) ≤ t * (2 * (2 * s))
          obtain h₄ : (s : ℝ) = 1 / 4 := by linarith
          rw [h₄]
          linarith
        · exact hσ _
      · have h₃ : (s : ℝ) < 1 := hs'
        exact tail_mem hr hε (by norm_num)
          (Subtype.coe_lt_coe.1 (by change 2 * (s : ℝ) - 1 < 1; linarith))
    · have h₁ : 1 / 4 ≤ (s : ℝ) := hs
      have h₂ : (s : ℝ) < 1 := hs'
      have h₃ : (t : ℝ) < 1 := ht
      have h₄ : (θ s : ℝ) = (1 - t) * ((4 * (s : ℝ) - 1) / 3) + t := by
        change (1 - (t : ℝ)) * max 0 ((4 * (s : ℝ) - 1) / 3) + t * min 1 (4 * (s : ℝ)) = _
        rw [max_eq_right (by linarith), min_eq_left (by linarith), mul_one]
      refine h _ (Subtype.coe_le_coe.1 ?_) (Subtype.coe_lt_coe.1 ?_) <;> rw [h₄]
      · nlinarith
      · change _ < (1 : ℝ)
        nlinarith
    · refine Subtype.ext ?_
      change (1 - (t : ℝ)) * max 0 ((4 * ((0 : unitInterval) : ℝ) - 1) / 3) +
        t * min 1 (4 * ((0 : unitInterval) : ℝ)) = 0
      norm_num
    · intro s
      have h₃ : (t : ℝ) < 1 := ht
      rw [Subtype.ext_iff, Subtype.ext_iff]
      change (1 - (t : ℝ)) * max 0 ((4 * (s : ℝ) - 1) / 3) + t * min 1 (4 * (s : ℝ)) = 1 ↔
        (s : ℝ) = 1
      constructor <;> intro hs
      · by_contra hs₁
        have h₄ := max_lt one_pos (show (4 * (s : ℝ) - 1) / 3 < 1 by
          linarith [lt_of_le_of_ne s.2.2 hs₁])
        have h₅ := mul_le_mul_of_nonneg_left (min_le_left 1 (4 * (s : ℝ))) t.2.1
        nlinarith
      · rw [hs]
        norm_num

end Shift

/-- A marked point has a track from the base point of its component. -/
theorem nonempty_arrival (h : (a : M.M) ∈ connectedComponent (p.1 : M.M)) :
    Nonempty (M.Arrival p a) := by
  obtain ⟨r, hr⟩ := exists_isSmall a
  have hε : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  have hc : (pushed hr hε : M.M) ∈ connectedComponent (p.1 : M.M) := by
    rw [connectedComponent_eq h]
    exact (isPreconnected_range (tail hr hε).continuous).subset_connectedComponent
      ⟨1, (tail hr hε).target⟩ ⟨0, (tail hr hε).source⟩
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    norm_num
  obtain ⟨δ, hδ⟩ := Manifold.joinedIn_compl_finite hE M.finite_marks p.1.2 (pushed hr hε).2 hc
  exact ⟨Arrival.ofPath hr hε ⟨⟨fun s => ⟨δ s, hδ s⟩, δ.continuous.subtype_mk _⟩,
    Subtype.ext δ.source, Subtype.ext δ.target⟩⟩

end MarkedSurface

end FurtherTheory.GraphHQFT
