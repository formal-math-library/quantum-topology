/-
A criterion for a twisted curve to be simple.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.SimpleCriterion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BranchModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.SheetRegularity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedAvoids

/-!
# Double points of twisted curves are finite

Where two sheets of a twisted curve agree, so do their moving maps, which solve one equation.  So if
two sheets agree near one value they agree up to the edge over the α-curves, where monotonicity
separates them; and the double points of a curve whose structure is split at the puncture cannot
accumulate.  So a cover of the disc with a continuous map to the surface is a simple twisted curve
as soon as it has the boundary behaviour, misses the middle of the ray of the basepoint and the
moving maps of its sheets solve the equation off finitely many values.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.finite_doublePoints`: finitely many double points.
* `BorderedFloer.Isotopy.isSimpleCurve_of_discMap`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BorderedFloer.Isotopy

open HeegaardFloer CauchyTransform DiscBranchedCover BorderedRiemannSurface Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {V : Set H.Surface}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- Over one point the moving maps agree exactly where the surface projections do. -/
theorem moving_eq_moving_iff {p q : X} (hp : p ∉ Pm ∪ Pp) (hq : q ∉ Pm ∪ Pp) (hv : v p = v q) :
    H.moving Pm Pp u v p = H.moving Pm Pp u v q ↔ u p = u q := by
  rw [TwistedDiagram.moving_of_notMem hp, TwistedDiagram.moving_of_notMem hq, hv]
  exact (Function.LeftInverse.injective (H.twist.inv_toFun (v q))).eq_iff

namespace IsCurveData

variable (h : IsCurveData H J x y ρs Pm Pp E u v)
include h

/-- Two points over one point of a line that are no punctures and have one surface value are
equal. -/
theorem eq_of_mem_boundary {a b : X} (ha : a ∈ (𝓡∂ 2).boundary X) (haN : a ∉ Pm ∪ Pp ∪ E)
    (hbN : b ∉ Pm ∪ Pp ∪ E) (hv : v b = v a) (hu : u b = u a) : a = b := by
  have haP : a ∉ Pm ∪ Pp := fun e => haN (.inl e)
  have hbP : b ∉ Pm ∪ Pp := fun e => hbN (.inl e)
  rcases h.boundary a ⟨ha, haN⟩ with ⟨hre, hα⟩ | ⟨hre, hβ⟩
  · have hva : v a = 1 + (v a).im * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨c, hc⟩ := (alphaPiece_spec H.1).2.1 _ hα
      fun e => haN (.inr ((h.eq_puncture_iff a).1 e))
    rcases c with i | i
    · exact ((h.monotone (v a).im).2.1 i).unique ⟨haP, hva, hc⟩
        ⟨hbP, hv.trans hva, hu.symm ▸ hc⟩
    · exact (h.monotone (v a).im).2.2 i ⟨haN, hva, hc⟩ ⟨hbN, hv.trans hva, hu.symm ▸ hc⟩
  · have hva : v a = (v a).im * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact ((h.monotone (v a).im).1 j).unique ⟨haP, hva, hj⟩ ⟨hbP, hv.trans hva, hu.symm ▸ hj⟩

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

/-- **Sheets do not coincide**: off finitely many values, different points over one value have,
nearby and over nearby other values, different surface values. -/
theorem exists_finite_separated :
    ∃ B : Set ℂ, B.Finite ∧ ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ B → ∀ a b : X, a ∉ Pm ∪ Pp →
      b ∉ Pm ∪ Pp → a ≠ b → v a = c → v b = c →
      ∀ᶠ p : X × X in 𝓝 (a, b), v p.1 = v p.2 → v p.1 ≠ c → u p.1 ≠ u p.2 := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨B, hBfin, -, hsheets, hregular⟩ := h.exists_regular_sheets hJ
  refine ⟨B, hBfin, fun c hc hcB a b haP hbP hab hva hvb => ?_⟩
  -- a height at the edge to which a straight path misses the exceptional values
  obtain ⟨T, hT⟩ := ((h.punctures.1.subset subset_union_right).image (fun q => (v q).im) |>.union
    (hBfin.image fun z => c.im + (z.im - c.im) * ((1 - c.re) / (z.re - c.re)))).infinite_compl
    |>.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hT
  set e : ℂ := 1 + T * Complex.I
  have here : e.re = 1 := by simp [e]
  have hseg : ∀ z ∈ segment ℝ c e, ∃ s ∈ Icc (0 : ℝ) 1, z.re = (1 - s) * c.re + s ∧
      z.im = (1 - s) * c.im + s * T := fun z hz => by
    obtain ⟨s₁, s, hs₁, hs, hsum, rfl⟩ := hz
    obtain rfl : s₁ = 1 - s := by linarith
    exact ⟨s, ⟨hs, by linarith⟩, by simp [e], by simp [e]⟩
  have hdisj : Disjoint (segment ℝ c e) B := disjoint_left.2 fun z hz hzB => by
    obtain ⟨s, hs, h1, h2⟩ := hseg z hz
    rcases eq_or_ne s 0 with rfl | hs0
    · refine hcB (?_ : c ∈ B)
      rwa [show c = z from Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)]
    · refine hT.2 ⟨z, hzB, ?_⟩
      have h3 : z.re - c.re = s * (1 - c.re) := by linarith
      have h4 : (1 : ℝ) - c.re ≠ 0 := (sub_pos.2 hc.2).ne'
      dsimp only
      rw [h3, h2]
      field_simp
      ring
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings
    (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)) hBfin.isClosed
  set K := thickening δ (segment ℝ c e)
  have hKB : ∀ z ∈ K, z ∉ B := fun z hz hzB =>
    disjoint_left.1 hδd hz (self_subset_thickening hδ _ hzB)
  have hKc : Convex ℝ K := (convex_segment c e).thickening δ
  set D : Set ℂ := K ∩ planeStrip
  set O : Set ℂ := D ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}
  have hDB : D ⊆ planeStrip \ B := fun z hz => ⟨hz.2, hKB z hz.1⟩
  have hO : IsOpen O := by
    have : O = K ∩ {z | z.re ∈ Ioo (0 : ℝ) 1} := Set.ext fun z =>
      ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, Ioo_subset_Icc_self hz.2⟩, hz.2⟩⟩
    rw [this]
    exact isOpen_thickening.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hDc : Convex ℝ D := hKc.inter convex_planeStrip
  have hOc : Convex ℝ O := hDc.inter ((convex_Ioo 0 1).linear_preimage Complex.reLm)
  have hOD : O ⊆ D := inter_subset_left
  have hcO : c ∈ O := ⟨⟨self_subset_thickening hδ _ (left_mem_segment ℝ c e),
    Ioo_subset_Icc_self hc⟩, hc⟩
  have heD : e ∈ D := ⟨self_subset_thickening hδ _ (right_mem_segment ℝ c e),
    show e.re ∈ Icc (0 : ℝ) 1 by simp [here]⟩
  obtain ⟨S, hS⟩ := hsheets D hDB hDc ⟨e, heD⟩
  set U := H.moving Pm Pp u v
  have hval : ∀ i, ∀ z ∈ D, U (S i z) = H.twist z (u (S i z)) := fun i z hz => by
    simp only [U, TwistedDiagram.moving_of_notMem (hS.notMem i z hz), hS.section_eq i z hz]
  have hcurve : ∀ i, IsSurfaceCurveOn J (U ∘ S i) id O := fun i =>
    (hregular D hDB (fun z hz => inter_mem (nhdsWithin_le_nhds (isOpen_thickening.mem_nhds hz.1))
      self_mem_nhdsWithin) S hS i).1
  obtain ⟨i, hi⟩ := hS.fibre c (hOD hcO) a haP hva
  obtain ⟨j, hj⟩ := hS.fibre c (hOD hcO) b hbP hvb
  have hij : i ≠ j := fun e' => hab (hi.symm.trans (e' ▸ hj))
  have hne : ∀ᶠ z in 𝓝[≠] c, U (S i z) ≠ U (S j z) := by
    by_contra hfr
    have heq := (hcurve i).eqOn_of_frequently_eq (hcurve j) hOc.isPreconnected hcO
      ((not_eventually.1 hfr).mono fun z hz => not_not.1 hz)
    have hcl : e ∈ closure O := by
      refine mem_closure_of_tendsto (f := fun s : ℝ => (1 - s) • c + s • e) (b := 𝓝[<] 1) ?_ ?_
      · have : Continuous fun s : ℝ => (1 - s) • c + s • e := by fun_prop
        simpa using (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
        have hre : ((1 - s) • c + s • e).re ∈ Ioo (0 : ℝ) 1 := by
          constructor <;> simp [here] <;> nlinarith [hs.1, hs.2, hc.1, hc.2]
        exact ⟨⟨self_subset_thickening hδ _
          ⟨1 - s, s, by linarith [hs.2], hs.1.le, by ring, rfl⟩, Ioo_subset_Icc_self hre⟩, hre⟩
    have hsub : insert e O ⊆ D := insert_subset heD hOD
    have hu : u (S i e) = u (S j e) := by
      have h1 := heq.of_subset_closure
        ((h.continuous_moving.comp_continuousOn (hS.continuousOn i)).mono hsub)
        ((h.continuous_moving.comp_continuousOn (hS.continuousOn j)).mono hsub) (subset_insert e O)
        (insert_subset hcl subset_closure) (mem_insert e O)
      have h2 : ∀ l, U (S l e) = u (S l e) := fun l =>
        (hval l e heD).trans (H.twist.toFun_right e (by norm_num [here]) _)
      exact (h2 i).symm.trans (h1.trans (h2 j))
    have hN : ∀ l, S l e ∉ Pm ∪ Pp ∪ E := fun l h' => h'.elim (hS.notMem l e heD) fun hE =>
      hT.1 ⟨_, hE, by simp [hS.section_eq l e heD, e]⟩
    have hb : S i e ∈ (𝓡∂ 2).boundary X :=
      h.mem_boundary (by rw [hS.section_eq i e heD, here]; simp)
    exact hij (hS.injective e heD (h.eq_of_mem_boundary hb (hN i) (hN j)
      ((hS.section_eq j e heD).trans (hS.section_eq i e heD).symm) hu.symm))
  obtain ⟨W, hW, hWd⟩ := (finite_range fun l => S l c).t2_separation
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ O ∧ ∀ l, S l z ∈ W (S l c) :=
    (hO.eventually_mem hcO).and <| eventually_all.2 fun l =>
      (((hS.continuousOn l).mono hOD).continuousAt (hO.mem_nhds hcO)).eventually_mem
        ((hW _).2.mem_nhds (hW _).1)
  obtain ⟨N, hN, hNo, hcN⟩ := _root_.eventually_nhds_iff.1
    (hnear.and (eventually_nhdsWithin_iff.1 hne))
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hev : ∀ {q}, q ∉ Pm ∪ Pp → v q = c →
      ∀ᶠ p in 𝓝 q, p ∉ Pm ∪ Pp ∧ v p ∈ N ∧ p ∈ W q := fun {q} hq hqv =>
    (hPo.eventually_mem hq).and (((h.continuous.2.continuousAt (hPo.mem_nhds hq)).eventually_mem
      (hNo.mem_nhds (hqv ▸ hcN))).and ((hW q).2.eventually_mem (hW q).1))
  rw [nhds_prod_eq]
  filter_upwards [(hev haP hva).prod_mk (hev hbP hvb)]
  rintro p ⟨⟨hp₁, hpN, hpa⟩, hp₂, -, hpb⟩ hv hvc hup
  obtain ⟨⟨hzO, hzW⟩, hzne⟩ := hN _ hpN
  have hid : ∀ {q l₀}, q ∉ Pm ∪ Pp → v q = v p.1 → q ∈ W (S l₀ c) → S l₀ (v p.1) = q := by
    intro q l₀ hq hqv hqW
    obtain ⟨l, hl⟩ := hS.fibre _ (hOD hzO) q hq hqv
    obtain rfl : l = l₀ := by
      by_contra hll
      exact disjoint_left.1 (hWd (mem_range_self l) (mem_range_self l₀) fun e' =>
        hll (hS.injective c (hOD hcO) e')) (hzW l) (hl ▸ hqW)
    exact hl
  refine hzne hvc ?_
  rw [hval i _ (hOD hzO), hval j _ (hOD hzO), hid (l₀ := i) hp₁ rfl (by rwa [hi]),
    hid (l₀ := j) hp₂ hv.symm (by rwa [hj]), hup]

/-- Inside, double points do not accumulate. -/
theorem eventually_ne_of_interior {a b : X} (ha : a ∉ (𝓡∂ 2).boundary X)
    (hb : b ∉ (𝓡∂ 2).boundary X) (hv : v b = v a) :
    ∀ᶠ p : X × X in 𝓝[≠] (a, b), p.1 ≠ p.2 → v p.1 = v p.2 → u p.1 ≠ u p.2 := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set w₀ := v a
  obtain ⟨B, hB, hsep⟩ := h.exists_finite_separated hJ
  obtain ⟨n₁, Φ₁, hn₁, hsrc₁, hΦ₁, -, hval₁, hhol₁, -⟩ := h.isStripMap.exists_disc ha univ_mem
  obtain ⟨n₂, Φ₂, hn₂, hsrc₂, hΦ₂, -, hval₂, hhol₂, -⟩ := h.isStripMap.exists_disc hb univ_mem
  rw [hv] at hval₂
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (Φ₁.open_target.mem_nhds (hΦ₁ ▸ Φ₁.map_source hsrc₁))
    (Φ₂.open_target.mem_nhds (hΦ₂ ▸ Φ₂.map_source hsrc₂)))
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hpow : ∀ {t : ℂ} {n : ℕ}, 0 < n → t ∈ ball (0 : ℂ) ρ → t ^ n ∈ ball (0 : ℂ) r := by
    intro t n hn ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_pow]
    exact ((pow_le_of_le_one (norm_nonneg t) (ht.le.trans (min_le_right _ _)) hn.ne').trans_lt
      ht).trans_le (min_le_left _ _)
  have hc₁ := (h.isInsideCurve hJ).isSurfaceCurveOn_disc hr
    (hrs.trans inter_subset_left) hval₁ hhol₁
  have hc₂ := (h.isInsideCurve hJ).isSurfaceCurveOn_disc hr
    (hrs.trans inter_subset_right) hval₂ hhol₂
  have hP : ∀ {q}, q ∉ (𝓡∂ 2).boundary X → q ∉ Pm ∪ Pp := fun hq h' =>
    hq (h.punctures.2.1 (.inl h'))
  have hkey : ∀ ξ : ℂ, ξ ^ n₁ = 1 → ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      Φ₁.symm (ξ * t ^ n₂) ≠ Φ₂.symm (t ^ n₁) → u (Φ₁.symm (ξ * t ^ n₂)) ≠
        u (Φ₂.symm (t ^ n₁)) := by
    intro ξ hξ
    set W : ℂ → ℂ := fun t => w₀ + t ^ (n₁ * n₂)
    have hξn := Complex.norm_eq_one_of_pow_eq_one hξ hn₁.ne'
    have hm₁ : MapsTo (fun t : ℂ => ξ * t ^ n₂) (ball 0 ρ) (ball 0 r) := fun t ht => by
      rw [mem_ball_zero_iff, norm_mul, hξn, one_mul, ← mem_ball_zero_iff]
      exact hpow hn₂ ht
    have hm₂ : MapsTo (fun t : ℂ => t ^ n₁) (ball 0 ρ) (ball 0 r) := fun t ht => hpow hn₁ ht
    have hA := hc₁.comp_holomorphic isOpen_ball (t := ball 0 ρ) (by fun_prop) hm₁
    have hA' := hc₂.comp_holomorphic isOpen_ball (t := ball 0 ρ) (by fun_prop) hm₂
    rw [show ((fun z => w₀ + z ^ n₁) ∘ fun t : ℂ => ξ * t ^ n₂) = W from funext fun t => by
      simp [W, mul_pow, hξ, ← pow_mul, mul_comm n₁]] at hA
    rw [show ((fun z => w₀ + z ^ n₂) ∘ fun t : ℂ => t ^ n₁) = W from funext fun t => by
      simp [W, ← pow_mul]] at hA'
    have hN : n₁ * n₂ ≠ 0 := (Nat.mul_pos hn₁ hn₂).ne'
    have hb₁ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → Φ₁.symm (ξ * t ^ n₂) ∉ Pm ∪ Pp := fun ht =>
      hP (hval₁ _ (Φ₁.map_target (hrs (hm₁ ht)).1)).1
    have hb₂ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → Φ₂.symm (t ^ n₁) ∉ Pm ∪ Pp := fun ht =>
      hP (hval₂ _ (Φ₂.map_target (hrs (hm₂ ht)).2)).1
    have hv₁ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → v (Φ₁.symm (ξ * t ^ n₂)) = W t := fun {t} ht => by
      rw [(hval₁ _ (Φ₁.map_target (hrs (hm₁ ht)).1)).2, Φ₁.right_inv (hrs (hm₁ ht)).1]
      simp [W, w₀, mul_pow, hξ, ← pow_mul, mul_comm n₁]
    have hv₂ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → v (Φ₂.symm (t ^ n₁)) = W t := fun {t} ht => by
      rw [(hval₂ _ (Φ₂.map_target (hrs (hm₂ ht)).2)).2, Φ₂.right_inv (hrs (hm₂ ht)).2]
      simp [W, ← pow_mul]
    refine (hA.eventuallyEq_or_eventually_ne hA' (mem_ball_self hρ)).elim (fun heq => ?_)
      fun hne => ?_
    swap
    · filter_upwards [hne, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ)] with t ht htρ _ hu
      exact ht ((moving_eq_moving_iff (hb₁ htρ) (hb₂ htρ)
        ((hv₁ htρ).trans (hv₂ htρ).symm)).2 hu)
    have hW0 : W 0 = w₀ := by simp [W, hN]
    have hgood : ∀ᶠ t in 𝓝[≠] (0 : ℂ), W t ∉ B := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), W t ∈ (B \ {w₀})ᶜ :=
        (show Continuous W by fun_prop).continuousAt.eventually_mem
          ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
            (by rw [hW0]; exact fun h' => h'.2 rfl))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht h0 hb'
      exact ht ⟨hb', fun e' => h0 (pow_eq_zero_iff hN |>.1 (by
        simpa [W] using mem_singleton_iff.1 e'))⟩
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 heq), hgood,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
      with t hteq hWt htρ ht0 hne
    have hev := hsep (W t) (hA.strip t htρ) hWt _ _ (hb₁ htρ) (hb₂ htρ) hne (hv₁ htρ) (hv₂ htρ)
    have hcont : ContinuousAt (fun s : ℂ => (Φ₁.symm (ξ * s ^ n₂), Φ₂.symm (s ^ n₁))) t :=
      ((Φ₁.continuousAt_symm (hrs (hm₁ htρ)).1).comp
        (f := fun s : ℂ => ξ * s ^ n₂) (by fun_prop)).prodMk
        ((Φ₂.continuousAt_symm (hrs (hm₂ htρ)).2).comp (f := fun s : ℂ => s ^ n₁) (by fun_prop))
    have hWne : ∀ᶠ s in 𝓝[≠] t, W s ≠ W t :=
      ((hasDerivAt_pow (n₁ * n₂) t).const_add w₀).eventually_ne
        (mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ ht0))
    obtain ⟨s, ⟨⟨hs1, hs2⟩, hsW⟩, hsρ⟩ := ((((hcont.eventually hev).and hteq).filter_mono
      (nhdsWithin_le_nhds (s := {t}ᶜ))).and hWne).and
        ((isOpen_ball.eventually_mem htρ).filter_mono nhdsWithin_le_nhds) |>.exists
    have hvs := (hv₁ hsρ).trans (hv₂ hsρ).symm
    exact (hs1 hvs (by rwa [hv₁ hsρ]) ((moving_eq_moving_iff (hb₁ hsρ) (hb₂ hsρ) hvs).1 hs2)).elim
  have hroots : ({ξ : ℂ | ξ ^ n₁ = 1}).Finite :=
    (Polynomial.nthRoots n₁ (1 : ℂ)).toFinset.finite_toSet.subset fun ξ hξ => by
      simpa [Polynomial.mem_nthRoots hn₁] using hξ
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (hroots.eventually_all.2 fun ξ hξ => eventually_nhdsWithin_iff.1 (hkey ξ hξ))
  have hsm : ∀ᶠ p : X × X in 𝓝 (a, b),
      p.1 ∈ Φ₁.source ∧ p.2 ∈ Φ₂.source ∧ ‖Φ₂ p.2‖ < ε ^ n₁ := by
    rw [nhds_prod_eq]
    have h2 : ∀ᶠ q in 𝓝 b, q ∈ Φ₂.source ∧ ‖Φ₂ q‖ < ε ^ n₁ :=
      (Φ₂.open_source.eventually_mem hsrc₂).and ((Φ₂.continuousAt hsrc₂).norm.eventually_lt
        continuousAt_const (by rw [hΦ₂, norm_zero]; positivity))
    exact ((Φ₁.open_source.eventually_mem hsrc₁).prod_mk h2).mono fun p hp => ⟨hp.1, hp.2⟩
  filter_upwards [nhdsWithin_le_nhds hsm, self_mem_nhdsWithin] with p ⟨hp₁, hp₂, hpε⟩ hpc hne hveq
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (Φ₂ p.2) hn₁
  have hz : Φ₁ p.1 ^ n₁ = (t ^ n₂) ^ n₁ := by
    rw [← pow_mul, mul_comm, pow_mul, ht]
    exact add_left_cancel ((hval₁ _ hp₁).2.symm.trans (hveq.trans (hval₂ _ hp₂).2))
  have ht0 : t ≠ 0 := fun e' => by
    rw [e', zero_pow hn₁.ne'] at ht
    rw [e', zero_pow hn₂.ne', zero_pow hn₁.ne', pow_eq_zero_iff hn₁.ne', ← hΦ₁] at hz
    exact hpc (Prod.ext (Φ₁.injOn hp₁ hsrc₁ hz) (Φ₂.injOn hp₂ hsrc₂ (ht.symm.trans hΦ₂.symm)))
  set ξ := Φ₁ p.1 / t ^ n₂
  have hξ : ξ ^ n₁ = 1 := by
    rw [div_pow, hz, div_self (pow_ne_zero _ (pow_ne_zero _ ht0))]
  have h1 : Φ₁.symm (ξ * t ^ n₂) = p.1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ht0), Φ₁.left_inv hp₁]
  have h2 : Φ₂.symm (t ^ n₁) = p.2 := by rw [ht, Φ₂.left_inv hp₂]
  have htε : t ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ n₁ hε.le (by rwa [← norm_pow, ht])
  have := hεs t htε ξ hξ ht0
  rw [h1, h2] at this
  exact this hne

/-- **The double points are finite in number.** -/
theorem finite_doublePoints (hV : V ∈ 𝓝 H.puncture) :
    {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
      u q.1 = u q.2 ∧ v q.1 = v q.2}.Finite := by
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨hf, hnc, -, -⟩ := h.exists_fibre_count
  set f := StripCover.completion v Pm Pp
  set S := {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
    u q.1 = u q.2 ∧ v q.1 = v q.2}
  have hfS : ∀ q ∈ S, f q.1 = f q.2 := fun q hq => by
    simp only [f]
    rw [StripCover.IsStripMap.completion_of_notMem fun e => hq.2.1 (.inl e),
      StripCover.IsStripMap.completion_of_notMem fun e => hq.2.2.1 (.inl e), hq.2.2.2.2]
  by_contra hinf
  obtain ⟨⟨a, b⟩, hab⟩ := Set.Infinite.exists_accPt_principal (show S.Infinite from hinf)
  rw [accPt_iff_frequently] at hab
  replace hab : ∃ᶠ q in 𝓝[≠] (a, b), q ∈ S := frequently_nhdsWithin_iff.2
    (hab.mono fun q hq => ⟨hq.2, hq.1⟩)
  have hcl : (a, b) ∈ {q : X × X | f q.1 = f q.2} ∩ {q | u q.1 = u q.2} :=
    ((isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).inter
      (isClosed_eq (h.continuous.1.comp continuous_fst) (h.continuous.1.comp continuous_snd))
      ).mem_of_frequently_of_tendsto
        (hab.mono fun q hq => ⟨hfS q hq, hq.2.2.2.1⟩) nhdsWithin_le_nhds
  obtain ⟨hfab : f a = f b, huab : u a = u b⟩ := hcl
  refine hab ?_
  by_cases hb₁ : a ∈ (𝓡∂ 2).boundary X
  · by_cases heq : a = b
    · subst heq
      obtain ⟨U, hU, hinj⟩ := hf.isSimplePoint_of_mem_boundary hnc hb₁
      filter_upwards [nhdsWithin_le_nhds (show U ×ˢ U ∈ 𝓝 ((a, a) : X × X) from
        prod_mem_nhds hU hU)] with q hq hqS
      exact hqS.1 (hinj hq.1 hq.2 (hfS q hqS))
    have hPm : a ∉ Pm := fun ha => heq (h.asymptotic.1.1 ha
      (h.isStripMap.completion_eq_one_iff.1
        (hfab.symm.trans (h.isStripMap.completion_eq_one_iff.2 ha))) huab)
    have hPp : a ∉ Pp := fun ha => heq (h.asymptotic.2.1 ha
      (h.isStripMap.completion_eq_neg_one_iff.1
        (hfab.symm.trans (h.isStripMap.completion_eq_neg_one_iff.2 ha))) huab)
    have haP : a ∉ Pm ∪ Pp := fun e => e.elim hPm hPp
    have hbP : b ∉ Pm ∪ Pp := fun e => e.elim
      (fun hb => hPm (h.isStripMap.completion_eq_one_iff.1
        (hfab.trans (h.isStripMap.completion_eq_one_iff.2 hb))))
      fun hb => hPp (h.isStripMap.completion_eq_neg_one_iff.1
        (hfab.trans (h.isStripMap.completion_eq_neg_one_iff.2 hb)))
    have hfab' := hfab
    simp only [f, StripCover.IsStripMap.completion_of_notMem haP,
      StripCover.IsStripMap.completion_of_notMem hbP] at hfab'
    have hvab := StripCover.toDisc_inj (h.strip a haP) (h.strip b hbP) hfab'
    by_cases haE : a ∈ E
    · have hbE : b ∈ E := (h.eq_puncture_iff b).1 (huab ▸ (h.eq_puncture_iff a).2 haE)
      obtain ⟨c, hc, hev⟩ := exists_apart h hV (fun s hs p hp w => (hJ.2 s hs).2 p hp w)
        haE hbE heq hvab
      filter_upwards [nhdsWithin_le_nhds hev] with q hq hqS
      have := hq (fun e => hqS.2.1 (.inr e)) (fun e => hqS.2.2.1 (.inr e)) hqS.2.2.2.2 0
        (by simpa using hc)
      rw [Complex.exp_zero, mul_one] at this
      exact this (congrArg H.endChart hqS.2.2.2.1.symm)
    · exact absurd (h.eq_of_mem_boundary hb₁ (fun e => e.elim haP haE) (fun e => e.elim hbP
        fun hb => haE ((h.eq_puncture_iff a).1 (huab.trans ((h.eq_puncture_iff b).2 hb))))
        hvab.symm huab.symm) heq
  · have hb₂ : b ∉ (𝓡∂ 2).boundary X := fun hb => hb₁ (hf.mem_boundary_of_norm_eq_one hnc
      (by rw [hfab]; exact hf.norm_boundary b hb))
    have hP : ∀ {q}, q ∉ (𝓡∂ 2).boundary X → q ∉ Pm ∪ Pp := fun hq e =>
      hq (h.punctures.2.1 (.inl e))
    have hfab' := hfab
    simp only [f, StripCover.IsStripMap.completion_of_notMem (hP hb₁),
      StripCover.IsStripMap.completion_of_notMem (hP hb₂)] at hfab'
    have hvab := StripCover.toDisc_inj (h.strip a (hP hb₁)) (h.strip b (hP hb₂)) hfab'
    filter_upwards [h.eventually_ne_of_interior hJ hb₁ hb₂ hvab.symm] with q hq hqS
    exact hq hqS.1 hqS.2.2.2.2 hqS.2.2.2.1

end IsCurveData

section DiscMap

variable [CompactSpace X] [BorderedRiemannSurface X] {f : X → ℂ}

/-- **A criterion for simple twisted curves.**  A cover `f` of the disc by a compact surface, read
over the strip, and a continuous map to the surface with the boundary behaviour of a twisted curve
that misses the middle of the ray of the basepoint, and of which the twist makes a solution of the
equation on the sheets off finitely many values, form a simple curve. -/
theorem isSimpleCurve_of_discMap (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
    (hv : ∀ q, v q = stripInv (-Complex.I * f q)) (hPm : ∀ q, q ∈ Pm ↔ f q = 1)
    (hPp : ∀ q, q ∈ Pp ↔ f q = -1) (hu : Continuous u)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hV : V ∈ 𝓝 H.puncture)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hpunct : ∀ q, u q = H.puncture ↔ q ∈ E)
    (hasymp : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1)
    (hfix : (∀ q ∈ Pm, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.bot z a = a) ∧
      ∀ q ∈ Pp, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.top z a = a)
    (hmono : ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
        u q ∈ range (H.arc i)}.Subsingleton)
    (hchords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hmiss : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) {B : Set ℂ} (hB : B.Finite)
    (hsec : ∀ D : Set ℂ, IsOpen D → (∀ z ∈ D, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ s : ℂ → X,
      ContinuousOn s D → (∀ z ∈ D, s z ∉ Pm ∪ Pp ∧ v (s z) = z) →
        IsSurfaceCurveOn J (fun z => H.twist z (u (s z))) id D) :
    IsSimpleCurve H J x y ρs Pm Pp E u v := by
  have hS := hf.isStripMap_stripInv hnc hv hPm hPp
  have hbeta : ∀ q ∈ Pm ∪ Pp, u q ∈ H.betaSet := by
    rintro q (hq | hq)
    · exact (x.2.1 (hasymp.1.2 ▸ mem_image_of_mem u hq)).2
    · exact (y.2.1 (hasymp.2.2 ▸ mem_image_of_mem u hq)).2
  have hPE : Disjoint (Pm ∪ Pp) E := disjoint_left.2 fun q hq hE => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hbeta q hq)
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj ((hpunct q).2 hE ▸ H.endChart_spec.1)
  obtain ⟨t, lab, ht, hlab, hch⟩ := hchords
  have hEfin : E.Finite := by
    have : Finite E := Finite.of_injective lab fun a b e =>
      hlab.injOn (mem_univ _) (mem_univ _) e
    exact toFinite E
  have hEbd : E ⊆ (𝓡∂ 2).boundary X := fun q hq => by
    by_contra hb
    have := (hS.re_mem_Ioo hb).2
    rw [(hch ⟨q, hq⟩).1] at this
    simp at this
  have hcurve : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, IsSurfaceCurveOn J (H.over v u ∘ param e)
      (v ∘ param e) {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} := fun e he => by
    have h := isSurfaceCurveOn_param_of_sections (H := H.1) hS
      (TwistedDiagram.continuous_moving hS hu hfix) hJ hB
      (fun D hD hDB s hs hsv => TwistedDiagram.isSurfaceCurveOn_moving (hsec D hD hDB s hs hsv) hsv)
      he
    have heq : EqOn (H.over v u ∘ param e) (H.moving Pm Pp u v ∘ param e)
        {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} := fun z hz =>
      (TwistedDiagram.moving_of_notMem fun hP => hz.1.ne' (by
        rw [← coord_param e (⟨hz.1.le, hz.2⟩ : z ∈ half e)]
        exact (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.1.le, hz.2⟩)).2
          (hS.subset_boundary hP))).symm
    refine ⟨h.path, h.positive, h.isOpen, h.smooth.congr heq, h.holomorphic, h.strip,
      fun z hz => ?_⟩
    rw [(heq.eventuallyEq_of_mem (h.isOpen.mem_nhds hz)).mfderiv_eq, heq hz]
    exact h.equation z hz
  obtain ⟨d, hd, -, -, -, B₀, hB₀, hdeg⟩ := hS.exists_degree
  have hg : d = H.genus := by
    rw [← hd, ← hasymp.1.1.ncard_image, hasymp.1.2, CurveProjection.ncard_generator]
  have hcurves : ∀ q ∈ (𝓡∂ 2).boundary X, u q ∈ H.alphaSet ∪ H.betaSet := fun q hq => by
    by_cases hP : q ∈ Pm ∪ Pp
    · exact .inr (hbeta q hP)
    by_cases hE : q ∈ E
    · exact .inl (.inl (.inl ((hpunct q).2 hE)))
    rcases hbd q ⟨hq, fun h' => h'.elim hP hE⟩ with h' | h'
    exacts [.inl h'.2, .inr h'.2]
  have hdata : IsCurveData H J x y ρs Pm Pp E u v :=
    { source := ⟨inferInstance, inferInstance⟩
      punctures := ⟨hS.finite.union hEfin, union_subset hS.subset_boundary hEbd, hS.disjoint, hPE⟩
      continuous := ⟨hu, hS.continuousOn⟩
      holomorphic := fun e he => ⟨(hcurve e he).smooth, hS.holomorphic e he, (hcurve e he).equation⟩
      strip := hS.strip
      boundary := hbd
      eq_puncture_iff := hpunct
      tendsto := ⟨hS.tendsto_bot, hS.tendsto_top⟩
      asymptotic := hasymp
      fixed := hfix
      branchedCover := ⟨hS.meets, B₀, hB₀, fun w hw hwB =>
        (hdeg w (Ioo_subset_Icc_self hw) hwB).trans hg⟩
      monotone := hmono
      avoids := notMem_baseRay_of_open hu (fun p hp => range_mem_nhds_of_notMem hu
        hcurve hcurves (fun q => (hS.meets q).imp fun r hr =>
          ⟨hr.1, hS.subset_boundary (.inl hr.2)⟩) hp) hmiss
      chords := ⟨t, lab, ht, hlab, hch⟩ }
  exact { toIsCurveData := hdata, simple := hdata.finite_doublePoints hJ hV }

end DiscMap

end BorderedFloer.Isotopy
