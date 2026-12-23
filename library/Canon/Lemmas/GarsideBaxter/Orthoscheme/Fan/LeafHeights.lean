import Canon.Lemmas.GarsideBaxter.CATZero.Ball
import Canon.Lemmas.GarsideBaxter.CATZero.LocalGeodesic
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Local
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Height

/-!
# The heights of a leaf pair along geodesics of a fan

Let `x` be a vector and `φ` a functional with `φ x ≠ 0` such that the set `P` is closed under
adding the line of `x` and under meeting the kernel of `φ`. Along a geodesic of the fan of `P` that
has balls with the midpoint inequality about its inner points the height of `x` is concave and the
coheight of the kernel is convex. Their difference is nonnegative and vanishes exactly on the
flags all whose levels are compatible with the pair, so geodesics between compatible points stay
compatible, and are unique if the fan of the compatible members of `P` is CAT(0).

* `GarsideBaxter.Orthoscheme.Fan.coheight_le_chord`, `chord_le_height`: convexity.
* `GarsideBaxter.Orthoscheme.Fan.compatible_of_isGeodesic`: geodesics stay compatible.
* `GarsideBaxter.Orthoscheme.Fan.geodesic_unique_of_compatible`: they are unique.
-/

open Module Set EMetric
open GarsideBaxter.CATZero

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A curve that is locally `C`-Lipschitz has ends at most `C` apart for each unit of time. -/
private theorem dist_le_of_forall_exists_dist_le {X : Type*} [PseudoMetricSpace X] {c : ℝ → X}
    {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ∃ δ > 0, ∀ s ∈ Set.Icc a b, |s - t| < δ →
      dist (c s) (c t) ≤ C * |s - t|) :
    dist (c a) (c b) ≤ C * (b - a) := by
  set S := {t ∈ Set.Icc a b | dist (c a) (c t) ≤ C * (t - a)}
  have ha : a ∈ S := ⟨Set.left_mem_Icc.2 hab, by simp⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set m := sSup S
  have hm : m ∈ Set.Icc a b := ⟨le_csSup hbdd ha, csSup_le ⟨a, ha⟩ fun t ht => ht.1.2⟩
  obtain ⟨δ, hδ, hδ'⟩ := h m hm
  obtain ⟨t, ht, htm⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (sub_lt_self m hδ)
  have htm' : t ≤ m := le_csSup hbdd ht
  have hmS : dist (c a) (c m) ≤ C * (m - a) := by
    have := hδ' t ht.1 (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_nonpos (by linarith)] at this
    linarith [dist_triangle (c a) (c t) (c m), ht.2]
  rcases hm.2.eq_or_lt with hmb | hmb
  · rwa [hmb] at hmS
  · exfalso
    have hu : min (m + δ / 2) b ∈ S := by
      have h₁ : m ≤ min (m + δ / 2) b := le_min (by linarith) hm.2
      refine ⟨⟨hm.1.trans h₁, min_le_right _ _⟩, ?_⟩
      have h₂ := min_le_left (m + δ / 2) b
      have := hδ' _ ⟨hm.1.trans h₁, min_le_right _ _⟩
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [abs_of_nonneg (by linarith), dist_comm] at this
      linarith [dist_triangle (c a) (c m) (c (min (m + δ / 2) b))]
    have := le_csSup hbdd hu
    rcases min_cases (m + δ / 2) b with hh | hh <;> linarith

namespace WeightedFlag

variable {v w : WeightedFlag K V} {x : V} {φ : V →ₗ[K] K}

/-- The height is the value of a nonzero vector. -/
theorem coe_height (v : WeightedFlag K V) (hx : x ≠ 0) : (v.height x : WithTop ℝ) = v x := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (v.map_ne_top' x hx)
  rw [height, ← hr, WithTop.untopD_coe]

/-- A vector lies in a level exactly up to its height. -/
theorem mem_level_iff_le_height (hx : x ≠ 0) {s : ℝ} : x ∈ v.level s ↔ s ≤ v.height x := by
  rw [mem_level, ← v.coe_height hx, WithTop.coe_le_coe]

variable [Finite V]

/-- Flags at distance at most `d` have levels nested up to `d`. -/
theorem level_le_level_sub_dist (v w : WeightedFlag K V) (s : ℝ) :
    v.level s ≤ w.level (s - dist v w) := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rw [hv.level_eq, hw.level_eq]
  refine Submodule.span_mono (Set.image_mono fun i (hi : s ≤ a i) => ?_)
  change s - dist v w ≤ c i
  linarith [(abs_le.1 (hv.abs_sub_le_dist hw i)).2]

/-- The height is `1`-Lipschitz. -/
theorem abs_height_sub_le (v w : WeightedFlag K V) (hx : x ≠ 0) :
    |v.height x - w.height x| ≤ dist v w := by
  have key : ∀ v w : WeightedFlag K V, v.height x - dist v w ≤ w.height x := fun v w =>
    (mem_level_iff_le_height hx).1
      (level_le_level_sub_dist v w _ ((mem_level_iff_le_height hx).2 le_rfl))
  have h₁ := key v w
  have h₂ := key w v
  rw [dist_comm w v] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The levels are contained in a hyperplane from some height on. -/
theorem bddAbove_not_level_le (v : WeightedFlag K V) (φ : V →ₗ[K] K) :
    BddAbove {s | ¬ v.level s ≤ φ.ker} := by
  obtain ⟨r, hr⟩ := v.exists_level_eq_bot
  exact ⟨r, fun s hs => le_of_not_gt fun h => hs ((v.level_antitone h.le).trans (hr ▸ bot_le))⟩

/-- The low levels are not contained in a hyperplane. -/
theorem nonempty_not_level_le (v : WeightedFlag K V) (hφ : φ ≠ 0) :
    {s | ¬ v.level s ≤ φ.ker}.Nonempty := by
  obtain ⟨r, hr⟩ := v.exists_level_eq_top
  refine ⟨r, fun h => hφ ?_⟩
  rw [hr, top_le_iff] at h
  exact LinearMap.ker_eq_top.1 h

/-- The coheight is `1`-Lipschitz. -/
theorem abs_coheight_sub_le (v w : WeightedFlag K V) (hφ : φ ≠ 0) :
    |v.coheight φ.ker - w.coheight φ.ker| ≤ dist v w := by
  have key : ∀ v w : WeightedFlag K V, v.coheight φ.ker ≤ w.coheight φ.ker + dist v w := fun v w =>
    csSup_le (v.nonempty_not_level_le hφ) fun s hs => by
      have hs' : ¬ w.level (s - dist v w) ≤ φ.ker := fun h =>
        hs ((level_le_level_sub_dist v w s).trans h)
      have : s - dist v w ≤ w.coheight φ.ker := le_csSup (w.bddAbove_not_level_le φ) hs'
      linarith
  have h₁ := key v w
  have h₂ := key w v
  rw [dist_comm w v] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The coheight is at most the height exactly if all levels are compatible with the pair. -/
theorem coheight_le_height_iff (v : WeightedFlag K V) (hφx : φ x ≠ 0) :
    v.coheight φ.ker ≤ v.height x ↔ ∀ s, x ∈ v.level s ∨ v.level s ≤ φ.ker := by
  have hx : x ≠ 0 := fun h => hφx (by rw [h, map_zero])
  have hφ : φ ≠ 0 := fun h => hφx (by rw [h, LinearMap.zero_apply])
  refine ⟨fun h s => or_iff_not_imp_right.2 fun hs => (mem_level_iff_le_height hx).2
    ((le_csSup (v.bddAbove_not_level_le φ) hs).trans h), fun h => ?_⟩
  exact csSup_le (v.nonempty_not_level_le hφ) fun s hs =>
    (mem_level_iff_le_height hx).1 ((h s).resolve_right hs)

end WeightedFlag

namespace Fan

variable [Finite V] {P : Set (Submodule K V)} {x : V} {φ : V →ₗ[K] K}
  {γ : ℝ → Fan P} {L : ℝ} {p q : Fan P}

/-- A function with a 1-Lipschitz dependence on the flag is continuous along a geodesic. -/
private theorem continuousOn_comp_flag (h : IsGeodesic γ L p q) {f : WeightedFlag K V → ℝ}
    (hf : ∀ v w, |f v - f w| ≤ dist v w) : ContinuousOn (fun u => f (γ u).flag) (Icc 0 L) := by
  refine Metric.continuousOn_iff.2 fun u hu ε hε => ⟨ε, hε, fun r hr hru => ?_⟩
  rw [Real.dist_eq] at hru ⊢
  refine lt_of_le_of_lt ((hf _ _).trans (dist_flag_le _ _)) ?_
  rwa [dist_geodesic h hr hu]

/-- The midpoint inequality at a point of a geodesic moved to `M` gives an inequality between
any function that the squared distances to `M` are affine in. -/
private theorem le_avg_of_move (hγ : IsGeodesic γ L p q) {c ρ : ℝ} (hball : IsCNBall (γ c) ρ)
    {h σ : ℝ} (h0 : 0 ≤ h) (hc : h ≤ c) (hcL : c + h ≤ L) (hhρ : h < ρ) (hσ : 0 < σ) (hσρ : σ < ρ)
    {M : Fan P} (hMc : dist M (γ c) = σ) {f : ℝ → ℝ}
    (hM : ∀ u ∈ Icc 0 L, |u - c| = h →
      dist M (γ u) ^ 2 ≤ h ^ 2 + 2 * σ * (f u - f c) + σ ^ 2) :
    f c ≤ (f (c - h) + f (c + h)) / 2 := by
  have hu : c - h ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hv : c + h ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hI : c ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hgeo := isGeodesic_shift hγ hu.1 (by linarith : c - h ≤ c + h) hv.2
  have hball' : ∀ u ∈ Icc 0 L, |u - c| = h → γ u ∈ Metric.ball (γ c) ρ := fun u hu he => by
    rw [Metric.mem_ball, dist_geodesic hγ hu hI, he]
    exact hhρ
  have e1 : |c - h - c| = h := by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg h0]
  have e2 : |c + h - c| = h := by rw [add_sub_cancel_left, abs_of_nonneg h0]
  have key := hball.sq_dist_geodesic_mid_le M (by rwa [Metric.mem_ball, hMc]) _
    (hball' _ hu e1) _ (hball' _ hv e2) _ _ hgeo
  rw [show c - h + (c + h - (c - h)) / 2 = c by ring, hMc] at key
  have k1 := hM _ hu e1
  have k2 := hM _ hv e2
  have : 0 ≤ σ * (f (c - h) + f (c + h) - 2 * f c) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right this hσ]

variable (hγ : IsGeodesic γ L p q) (hloc : ∀ u ∈ Ioo 0 L, ∃ ρ > 0, IsCNBall (γ u) ρ)
include hγ hloc

/-- **The height is concave along a geodesic** with balls with the midpoint inequality, if the
set is closed under adding the line. -/
theorem chord_le_height (hx : x ≠ 0) (hsup : ∀ W ∈ P, W ⊔ Submodule.span K {x} ∈ P) {s : ℝ}
    (hs : s ∈ Icc 0 L) :
    (1 - s / L) * p.flag.height x + s / L * q.flag.height x ≤ (γ s).flag.height x := by
  have key := le_chord_of_local_midpoint
    (f := fun u => -(γ u).flag.height x) ((continuousOn_comp_flag hγ fun v w =>
      WeightedFlag.abs_height_sub_le v w hx).neg) (fun c hc => ?_) hs
  · simp only [hγ.2.1, hγ.2.2.1] at key
    linarith
  obtain ⟨ρ, hρ, hball⟩ := hloc c hc
  obtain ⟨ε, hε, hgap⟩ := (γ c).flag.exists_gap
  refine ⟨min (ρ / 2) (ε / 2), by positivity, fun h hh hhc hhL => ?_⟩
  have hhρ : h < ρ := by linarith [hh.2, min_le_left (ρ / 2) (ε / 2)]
  have hhε : h < ε := by linarith [hh.2, min_le_right (ρ / 2) (ε / 2)]
  obtain ⟨M, hlev, hM⟩ := (γ c).flag.exists_raise hx (half_pos hρ).le
  let M' : Fan P := ⟨M, fun r => by
    rw [hlev]
    split_ifs
    exacts [hsup _ ((γ c).level_mem r), (γ c).level_mem r]⟩
  have hMmem : ∀ z : Fan P, (γ c).flag.Comonotone z.flag →
      dist z M' ^ 2 = dist z.flag (γ c).flag ^ 2 +
        2 * (ρ / 2) * ((γ c).flag.height x - z.flag.height x) + (ρ / 2) ^ 2 := fun z hz => by
    obtain ⟨hd, hseg⟩ := hM z.flag fun a b hab => hz hab
    rw [← hd, dist_eq_dist_flag fun t ht r => ?_]
    have hmem : (z.flag.segment (γ c).flag t).level r ∈ P := hz.symm.level_segment_mem
      (fun r => z.level_mem r) (fun r => (γ c).level_mem r) ht.1 ht.2 r
    rcases hseg t ht r with e | e <;> rw [e]
    exacts [hmem, hsup _ hmem]
  have hMc : dist M' (γ c) = ρ / 2 := by
    have := hMmem (γ c) (WeightedFlag.comonotone_self _)
    rw [dist_self, sub_self, mul_zero, zero_pow two_ne_zero, zero_add, zero_add] at this
    rw [dist_comm]
    exact (pow_left_inj₀ dist_nonneg (half_pos hρ).le two_ne_zero).1 this
  refine le_avg_of_move hγ hball hh.1.le hhc hhL hhρ (half_pos hρ) (by linarith) hMc
    (f := fun u => -(γ u).flag.height x) fun u hu he => le_of_eq ?_
  have hI : c ∈ Icc 0 L := ⟨hc.1.le, hc.2.le⟩
  have hcu : dist (γ c) (γ u) = h := by rw [dist_geodesic hγ hI hu, abs_sub_comm, he]
  have hcom : (γ c).flag.Comonotone (γ u).flag :=
    (hgap _ (lt_of_le_of_lt ((dist_flag_le _ _).trans hcu.le) hhε)).1
  rw [dist_comm, hMmem _ hcom, ← dist_eq_of_comonotone hcom.symm, dist_comm (γ u), hcu]
  ring

/-- **The coheight is convex along a geodesic** with balls with the midpoint inequality, if the
set is closed under meeting the hyperplane. -/
theorem coheight_le_chord (hφ : φ ≠ 0) (hinf : ∀ W ∈ P, W ⊓ φ.ker ∈ P) {s : ℝ}
    (hs : s ∈ Icc 0 L) :
    (γ s).flag.coheight φ.ker ≤
      (1 - s / L) * p.flag.coheight φ.ker + s / L * q.flag.coheight φ.ker := by
  have key := le_chord_of_local_midpoint
    (f := fun u => (γ u).flag.coheight φ.ker) (continuousOn_comp_flag hγ fun v w =>
      WeightedFlag.abs_coheight_sub_le v w hφ) (fun c hc => ?_) hs
  · simpa only [hγ.2.1, hγ.2.2.1] using key
  obtain ⟨ρ, hρ, hball⟩ := hloc c hc
  obtain ⟨ε, hε, hgap⟩ := (γ c).flag.exists_gap
  refine ⟨min (ρ / 2) (ε / 2), by positivity, fun h hh hhc hhL => ?_⟩
  have hhρ : h < ρ := by linarith [hh.2, min_le_left (ρ / 2) (ε / 2)]
  have hhε : h < ε := by linarith [hh.2, min_le_right (ρ / 2) (ε / 2)]
  obtain ⟨M, hlev, hM⟩ := (γ c).flag.exists_lower hφ (half_pos hρ).le
  let M' : Fan P := ⟨M, fun r => by
    rw [hlev]
    split_ifs
    exacts [hinf _ ((γ c).level_mem r), (γ c).level_mem r]⟩
  have hMmem : ∀ z : Fan P, (γ c).flag.Comonotone z.flag →
      dist z M' ^ 2 = dist z.flag (γ c).flag ^ 2 +
        2 * (ρ / 2) * (z.flag.coheight φ.ker - (γ c).flag.coheight φ.ker) + (ρ / 2) ^ 2 :=
    fun z hz => by
    obtain ⟨hd, hseg⟩ := hM z.flag fun a b hab => hz hab
    rw [← hd, dist_eq_dist_flag fun t ht r => ?_]
    have hmem : (z.flag.segment (γ c).flag t).level r ∈ P := hz.symm.level_segment_mem
      (fun r => z.level_mem r) (fun r => (γ c).level_mem r) ht.1 ht.2 r
    rcases hseg t ht r with e | e <;> rw [e]
    exacts [hmem, hinf _ hmem]
  have hMc : dist M' (γ c) = ρ / 2 := by
    have := hMmem (γ c) (WeightedFlag.comonotone_self _)
    rw [dist_self, sub_self, mul_zero, zero_pow two_ne_zero, zero_add, zero_add] at this
    rw [dist_comm]
    exact (pow_left_inj₀ dist_nonneg (half_pos hρ).le two_ne_zero).1 this
  refine le_avg_of_move hγ hball hh.1.le hhc hhL hhρ (half_pos hρ) (by linarith) hMc
    (f := fun u => (γ u).flag.coheight φ.ker) fun u hu he => le_of_eq ?_
  have hI : c ∈ Icc 0 L := ⟨hc.1.le, hc.2.le⟩
  have hcu : dist (γ c) (γ u) = h := by rw [dist_geodesic hγ hI hu, abs_sub_comm, he]
  have hcom : (γ c).flag.Comonotone (γ u).flag :=
    (hgap _ (lt_of_le_of_lt ((dist_flag_le _ _).trans hcu.le) hhε)).1
  rw [dist_comm, hMmem _ hcom, ← dist_eq_of_comonotone hcom.symm, dist_comm (γ u), hcu]

/-- **Geodesics between compatible points stay compatible.** -/
theorem compatible_of_isGeodesic (hφx : φ x ≠ 0)
    (hsup : ∀ W ∈ P, W ⊔ Submodule.span K {x} ∈ P) (hinf : ∀ W ∈ P, W ⊓ φ.ker ∈ P)
    (hp : ∀ r, x ∈ p.flag.level r ∨ p.flag.level r ≤ φ.ker)
    (hq : ∀ r, x ∈ q.flag.level r ∨ q.flag.level r ≤ φ.ker) {s : ℝ} (hs : s ∈ Icc 0 L) (r : ℝ) :
    x ∈ (γ s).flag.level r ∨ (γ s).flag.level r ≤ φ.ker := by
  refine ((γ s).flag.coheight_le_height_iff hφx).1 ?_ r
  have hx : x ≠ 0 := fun h => hφx (by rw [h, map_zero])
  have hφ : φ ≠ 0 := fun h => hφx (by rw [h, LinearMap.zero_apply])
  have ht : 0 ≤ s / L ∧ s / L ≤ 1 := ⟨div_nonneg hs.1 hγ.1, div_le_one_of_le₀ hs.2 hγ.1⟩
  have h₁ := mul_le_mul_of_nonneg_left ((p.flag.coheight_le_height_iff hφx).2 hp)
    (sub_nonneg.2 ht.2)
  have h₂ := mul_le_mul_of_nonneg_left ((q.flag.coheight_le_height_iff hφx).2 hq) ht.1
  linarith [coheight_le_chord hγ hloc hφ hinf hs, chord_le_height hγ hloc hx hsup hs]

omit hloc in
/-- A geodesic in the fan all whose points have their levels in a subset is a geodesic of the fan
of the subset. -/
theorem exists_isGeodesic_subset {Q : Set (Submodule K V)} (hQ : Q ⊆ P)
    (hmem : ∀ u ∈ Icc 0 L, ∀ r, (γ u).flag.level r ∈ Q) :
    ∃ η : ℝ → Fan Q, IsGeodesic η L (η 0) (η L) ∧ ∀ u ∈ Icc 0 L, (η u).flag = (γ u).flag := by
  classical
  let η : ℝ → Fan Q := fun u => if hu : u ∈ Icc 0 L then ⟨(γ u).flag, hmem u hu⟩
    else ⟨(γ 0).flag, hmem 0 (left_mem_Icc.2 hγ.1)⟩
  have hη : ∀ u ∈ Icc 0 L, (η u).flag = (γ u).flag := fun u hu => by simp [η, hu.1, hu.2]
  refine ⟨η, ⟨hγ.1, rfl, rfl, fun s hs t ht => ?_⟩, hη⟩
  rw [edist_dist]
  congr 1
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, this t ht s hs (le_of_not_ge hst), abs_sub_comm]
  refine le_antisymm ?_ ?_
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs.1 ht.2
    refine (dist_le_of_forall_exists_dist_le hst fun u hu => ?_).trans_eq (one_mul _)
    obtain ⟨ε, hε, hgap⟩ := (γ u).flag.exists_gap
    refine ⟨ε, hε, fun r hr hru => ?_⟩
    have hd := dist_geodesic hγ (hsub hu) (hsub hr)
    have hcom : (γ u).flag.Comonotone (γ r).flag :=
      (hgap _ (lt_of_le_of_lt ((dist_flag_le _ _).trans hd.le) (by rwa [abs_sub_comm]))).1
    rw [dist_comm, dist_eq_of_comonotone (by rwa [hη _ (hsub hu), hη _ (hsub hr)]),
      hη _ (hsub hu), hη _ (hsub hr), one_mul, abs_sub_comm]
    exact (dist_flag_le _ _).trans hd.le
  · let ι : Fan Q → Fan P := fun z => ⟨z.flag, fun r => hQ (z.level_mem r)⟩
    have hι : ∀ u ∈ Icc 0 L, ι (η u) = γ u := fun u hu => Fan.ext (hη u hu)
    have := dist_map_le (f := ι) zero_le_one (fun a b hab => by
      rw [one_mul]; exact (dist_eq_of_comonotone (P := P) (p := ι a) (q := ι b) hab).le) (η s) (η t)
    rwa [hι s hs, hι t ht, dist_geodesic hγ hs ht, one_mul] at this

/-- **Geodesics between two points compatible with a pair are unique**, if the fan of the
compatible members is CAT(0). -/
theorem geodesic_unique_of_compatible (hφx : φ x ≠ 0)
    (hsup : ∀ W ∈ P, W ⊔ Submodule.span K {x} ∈ P) (hinf : ∀ W ∈ P, W ⊓ φ.ker ∈ P)
    (hcn : IsMidpointCN (Fan {W ∈ P | x ∈ W ∨ W ≤ φ.ker}))
    (hgeo : ∀ a b : Fan {W ∈ P | x ∈ W ∨ W ≤ φ.ker},
      ∃ (η : ℝ → Fan {W ∈ P | x ∈ W ∨ W ≤ φ.ker}) (ℓ : ℝ), IsGeodesic η ℓ a b)
    (hp : ∀ r, x ∈ p.flag.level r ∨ p.flag.level r ≤ φ.ker)
    (hq : ∀ r, x ∈ q.flag.level r ∨ q.flag.level r ≤ φ.ker) {γ' : ℝ → Fan P} {L' : ℝ}
    (hγ' : IsGeodesic γ' L' p q) (hloc' : ∀ u ∈ Ioo 0 L', ∃ ρ > 0, IsCNBall (γ' u) ρ)
    {s : ℝ} (hs : s ∈ Icc 0 L) : γ s = γ' s := by
  obtain rfl : L = L' := (length_eq_dist hγ).trans (length_eq_dist hγ').symm
  obtain ⟨η, hη, e⟩ := exists_isGeodesic_subset hγ
    (Q := {W ∈ P | x ∈ W ∨ W ≤ φ.ker}) (fun W hW => hW.1) fun u hu r =>
    ⟨(γ u).level_mem r, compatible_of_isGeodesic hγ hloc hφx hsup hinf hp hq hu r⟩
  obtain ⟨η', hη', e'⟩ := exists_isGeodesic_subset hγ'
    (Q := {W ∈ P | x ∈ W ∨ W ≤ φ.ker}) (fun W hW => hW.1) fun u hu r =>
    ⟨(γ' u).level_mem r, compatible_of_isGeodesic hγ' hloc' hφx hsup hinf hp hq hu r⟩
  have hends : ∀ u ∈ Icc 0 L, γ u = γ' u → η u = η' u := fun u hu h =>
    Fan.ext (by rw [e u hu, e' u hu, h])
  rw [← hends 0 (left_mem_Icc.2 hγ.1) (by rw [hγ.2.1, hγ'.2.1]),
    ← hends L (right_mem_Icc.2 hγ.1) (by rw [hγ.2.2.1, hγ'.2.2.1])] at hη'
  exact Fan.ext (by rw [← e s hs, hcn.geodesic_unique hgeo hη hη' hs, e' s hs])

end Fan

end GarsideBaxter.Orthoscheme
