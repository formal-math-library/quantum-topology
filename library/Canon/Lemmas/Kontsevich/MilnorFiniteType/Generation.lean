/-
Meridians generate: a cocycle trivial at the top ends of the strands is trivial on every loop.
-/
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops
import Canon.Lemmas.FundamentalGroup.TubeLoops
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Graph
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Topology.CurveChart

/-!
# Spreading triviality along the strands

Near a point of a strand that is neither an end nor a double point the graph of a singular string
link is an axis in a tube, in which every loop is a power of the circle around the axis. So a
cocycle that is trivial near one point of the tube is trivial near all. A cocycle that is trivial
near some points arbitrarily close to the top ends, and that passes every double point, is trivial
near every point of the strands, hence on every loop of the space around the graph.

## Main results

* `TangleB.SingularStringLink.exists_forall_isTrivialNear_of`: the lemma of the tube.
* `TangleB.SingularStringLink.isTrivialNear_of_seeds`: spreading from the top ends.
* `TangleB.SingularStringLink.eq_one_of_seeds`: triviality on every loop of the space.
* `TangleB.IsStringLink.range_sup_commutator_eq_top_of_seeds`: meridians generate the group of a
  string link modulo commutators, once they give seeds at the top ends.
-/

open Set Filter unitInterval
open scoped Topology commutatorElement

noncomputable section

namespace TangleB

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} {K : SingularStringLink p k} {H : Type*} [Group H]
  {Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H}

/-- **The tube.** Around a point of a strand that is neither an end nor a double point,
triviality near a nearby point of the strand spreads to the point. -/
theorem exists_forall_isTrivialNear_of (hΦ : VanKampen.IsCocycleOn K.space Φ) {i : Fin n}
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hb : ∀ j b, (i, t) ≠ K.branch j b) :
    ∀ᶠ s in 𝓝 t, K.IsTrivialNear Φ i s → K.IsTrivialNear Φ i t := by
  have hv := K.strand_deriv_ne_zero i t (Ioo_subset_Icc_self ht)
  obtain ⟨e, he⟩ := exists_frame hv
  have hc1 : ContDiff ℝ 1 (K.strand i) := (K.strand_contDiff i).of_le (by simp)
  have hpos : 0 < (e.symm (deriv (K.strand i) t)).1 := by
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact one_pos
  obtain ⟨δ₀, hδ₀, hm₀⟩ := exists_strictMonoOn_fst e hc1 hpos
  set δ := min δ₀ (min (t / 2) ((1 - t) / 2)) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hJ : Icc (t - δ) (t + δ) ⊆ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hm : StrictMonoOn (fun s => (e.symm (K.strand i s)).1) (Icc (t - δ) (t + δ)) :=
    hm₀.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨g, hg1, hg2⟩ := exists_curveChart e (a := K.strand i) (t₀ := t - δ) (t₁ := t + δ)
    (by linarith) (K.strand_contDiff i).continuous.continuousOn hm
  set h := shearChart e g with hh
  set f : ℝ → ℝ := fun s => (e.symm (K.strand i s)).1 with hf
  -- the rest of the graph is away from the point
  set rest : Set (ℝ × ℝ × ℝ) :=
    (⋃ l ∈ {l : Fin n | l ≠ i}, K.strand l '' Icc (0 : ℝ) 1) ∪
      K.strand i '' (Icc (0 : ℝ) 1 \ Ioo (t - δ) (t + δ)) with hrest
  have hrc : IsClosed rest := by
    refine IsClosed.union ((Set.toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_Icc.image (K.strand_contDiff l).continuous).isClosed) ?_
    exact ((isCompact_Icc.diff isOpen_Ioo).image (K.strand_contDiff i).continuous).isClosed
  have htJ : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hxr : K.strand i t ∉ rest := by
    intro hx
    obtain ⟨l, u, hu, hlu, hne⟩ : ∃ (l : Fin n) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧
        K.strand l u = K.strand i t ∧ (i, t) ≠ (l, u) := by
      rcases hx with hx | ⟨u, hu, hux⟩
      · obtain ⟨l, hl, u, hu, hux⟩ := mem_iUnion₂.1 hx
        exact ⟨l, u, hu, hux, fun e => hl (congrArg Prod.fst e).symm⟩
      · refine ⟨i, u, hu.1, hux, fun e => hu.2 ?_⟩
        obtain rfl : t = u := congrArg Prod.snd e
        exact ⟨by linarith, by linarith⟩
    rcases (K.strand_eq_iff (i, t) (l, u) (Ioo_subset_Icc_self ht) hu).1 hlu.symm with e | e
    · exact hne e
    · obtain ⟨j, b, e1, -⟩ := e
      exact hb j b e1
  have hh0 : h (f t, 0) = K.strand i t := by
    rw [← hg1 t htJ]
    exact h.apply_symm_apply _
  have hnhd : h ⁻¹' (openBox 1 K.height ∩ restᶜ) ∈ 𝓝 ((f t, 0) : ℝ × ℂ) := by
    refine h.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hh0]
    exact (K.isOpen_openBox.inter hrc.isOpen_compl).mem_nhds
      ⟨K.strand_mem_openBox i t ht, hxr⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hnhd
  have hft0 : f (t - δ) < f t := hm ⟨le_rfl, by linarith⟩ htJ (by linarith)
  have hft1 : f t < f (t + δ) := hm htJ ⟨by linarith, le_rfl⟩ (by linarith)
  set r := min ρ₀ (min (f t - f (t - δ)) (f (t + δ) - f t)) with hr
  have hr0 : 0 < r := lt_min hρ₀ (lt_min (by linarith) (by linarith))
  set B : Set (ℝ × ℂ) := Ioo (f t - r) (f t + r) ×ˢ Metric.ball (0 : ℂ) r with hB
  have hrρ : r ≤ ρ₀ := min_le_left _ _
  have hBball : B ⊆ Metric.ball ((f t, 0) : ℝ × ℂ) ρ₀ := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (Metric.mem_ball.1 hz).trans_le (min_le_left _ _)⟩
  have hBo : IsOpen B := isOpen_Ioo.prod Metric.isOpen_ball
  set U : Set (ℝ × ℝ × ℝ) := h '' B with hU
  have hUo : IsOpen U := h.isOpenMap B hBo
  have htU : K.strand i t ∈ U :=
    ⟨(f t, 0), ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr0⟩, hh0⟩
  -- in the tube the graph is the axis
  have hgraph : ∀ q ∈ B, h q ∈ K.graph ↔ q.2 = 0 := by
    intro q hq
    have hqr := (hball (hBball hq)).2
    constructor
    · intro hqg
      obtain ⟨l, u, hu, hlu⟩ := mem_iUnion.1 hqg
      have hl : l = i := by
        by_contra hl
        exact hqr (Or.inl (mem_iUnion₂.2 ⟨l, hl, u, hu, hlu⟩))
      subst hl
      have hu' : u ∈ Ioo (t - δ) (t + δ) := by
        by_contra hu'
        exact hqr (Or.inr ⟨u, ⟨hu, hu'⟩, hlu⟩)
      have e := hg1 u (Ioo_subset_Icc_self hu')
      rw [hlu, h.symm_apply_apply] at e
      exact congrArg Prod.snd e
    · intro hz
      have hle : r ≤ min (f t - f (t - δ)) (f (t + δ) - f t) := min_le_right _ _
      obtain ⟨u, hu, -, hu'⟩ := hg2 q.1 ⟨by
        linarith [hq.1.1, hle.trans (min_le_left _ _)], by
        linarith [hq.1.2, hle.trans (min_le_right _ _)]⟩
      have e : h q = h (q.1, 0) := congrArg h (Prod.ext rfl hz)
      rw [e]
      exact (show K.strand i u = h (q.1, 0) from hu'.symm) ▸
        K.strand_mem_graph i (Ioo_subset_Icc_self (hJ hu))
  set S := Ioo (f t - r) (f t + r) with hS
  have hmem : ∀ q ∈ FundamentalGroup.puncturedTube S r,
      h q ∈ (openBox 1 K.height ∩ U) \ K.graph := by
    rintro q ⟨hqs, hq0, hqn⟩
    have hqB : q ∈ B := ⟨hqs, by simpa using hqn⟩
    exact ⟨⟨(hball (hBball hqB)).1, mem_image_of_mem h hqB⟩,
      fun hg => hq0 ((hgraph q hqB).1 hg)⟩
  have hΨ : VanKampen.IsCocycleOn (h ⁻¹' K.space)
      fun _ _ γ => Φ _ _ (γ.map h.continuous) := hΦ.comap h.continuous
  have hsub : FundamentalGroup.puncturedTube S r ⊆ h ⁻¹' K.space := fun q hq =>
    ⟨openBox_subset_closedBox _ _ (hmem q hq).1.1, (hmem q hq).2⟩
  have hev : ∀ᶠ s in 𝓝 t, K.strand i s ∈ U ∧ s ∈ Ioo (t - δ) (t + δ) :=
    Filter.Eventually.and ((K.strand_contDiff i).continuous.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds htU)) (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev] with s hs hnear
  obtain ⟨hsU, hsJ⟩ := hs
  obtain ⟨W, hWo, hsW, hW⟩ := hnear
  have hsB : ((f s, 0) : ℝ × ℂ) ∈ B := by
    obtain ⟨q, hq, hqe⟩ := hsU
    rw [← hg1 s (Ioo_subset_Icc_self hsJ), ← hqe, h.symm_apply_apply]
    exact hq
  have hs0 : h (f s, 0) = K.strand i s := by
    rw [← hg1 s (Ioo_subset_Icc_self hsJ)]
    exact h.apply_symm_apply _
  have hWn : h ⁻¹' W ∈ 𝓝 ((f s, 0) : ℝ × ℂ) :=
    h.continuous.continuousAt.preimage_mem_nhds (by rw [hs0]; exact hWo.mem_nhds hsW)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.mem_nhds_iff.1 hWn
  set η := min η₀ r / 2 with hηdef
  have hη0 : 0 < η := by
    rw [hηdef]
    exact half_pos (lt_min hη₀ hr0)
  have hη1 : η < η₀ := by linarith [min_le_left η₀ r, hηdef]
  have hη2 : η < r := by linarith [min_le_right η₀ r, hηdef]
  set q₁ : ℝ × ℂ := (f s, (η : ℂ)) with hq₁
  have hnη : ‖(η : ℂ)‖ = η := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0]
  have hq₁m : q₁ ∈ FundamentalGroup.puncturedTube S r :=
    ⟨hsB.1, by simpa [hq₁] using hη0.ne', by rw [hq₁, hnη]; exact hη2⟩
  have hcirc : Φ _ _ ((FundamentalGroup.tubeCircle q₁).map h.continuous) = 1 := by
    refine hW _ _ fun u => ?_
    have h1 := hmem _ (FundamentalGroup.tubeCircle_mem hq₁m u)
    refine ⟨⟨h1.1.1, hη ?_⟩, h1.2⟩
    rw [FundamentalGroup.tubeCircle_apply, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [hq₁] using hη₀, ?_⟩
    rw [dist_zero_right, norm_mul, Complex.norm_exp]
    simpa [hq₁, hnη, abs_of_pos hη0] using hη1
  refine ⟨U, hUo, htU, fun a γ hγ => ?_⟩
  have hconv : Convex ℝ S := convex_Ioo _ _
  have hγ' : ∀ u, h.symm (γ u) ∈ FundamentalGroup.puncturedTube S r := by
    intro u
    obtain ⟨q, hq, hqe⟩ := (hγ u).1.2
    rw [← hqe, h.symm_apply_apply]
    exact ⟨hq.1, fun hz => (hγ u).2 (hqe ▸ (hgraph q hq).2 hz), by simpa using hq.2⟩
  have ha : h.symm a ∈ FundamentalGroup.puncturedTube S r := by simpa using hγ' 0
  set γ' : Path (h.symm a) (h.symm a) := γ.map h.symm.continuous with hγ'def
  have hpow := hΨ.loop_mem_zpowers_tubeCircle hconv hsub γ' hγ'
  obtain ⟨x, hx, hxe⟩ := VanKampen.exists_tubeLog ha
  obtain ⟨y, hy, hye⟩ := VanKampen.exists_tubeLog hq₁m
  set P : Path (h.symm a) q₁ := (VanKampen.tubeSeg x y).cast hxe.symm hye.symm with hP
  have hPm : ∀ u, P u ∈ FundamentalGroup.puncturedTube S r := fun u => by
    rw [hP, Path.cast_coe, VanKampen.tubeSeg_apply]
    exact VanKampen.tubeExp_mem hr0 ((VanKampen.convex_tubeLog hconv).lineMap_mem hx hy u.2)
  have hconj := hΨ.tubeCircle_eq_conj hconv hsub P hPm
  simp only [hcirc, mul_one, mul_inv_cancel] at hconj
  simp only [hconj, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hpow
  rw [← hpow]
  exact VanKampen.congr_of_forall_eq Φ _ _ fun u => (h.apply_symm_apply (γ u)).symm

/-- Triviality near a point of a strand spreads along an interval without double points. -/
theorem isTrivialNear_of_mem_interval (hΦ : VanKampen.IsCocycleOn K.space Φ) {i : Fin n}
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hb : ∀ s ∈ Icc u v, ∀ j b, (i, s) ≠ K.branch j b)
    {s t : ℝ} (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) (h : K.IsTrivialNear Φ i s) :
    K.IsTrivialNear Φ i t := by
  have hev : ∀ x ∈ Icc u v, ∀ᶠ y in 𝓝[Icc u v] x,
      (K.IsTrivialNear Φ i x → K.IsTrivialNear Φ i y) ∧
        (K.IsTrivialNear Φ i y → K.IsTrivialNear Φ i x) := by
    intro x hx
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Filter.Eventually.and ?_ (exists_forall_isTrivialNear_of hΦ
      ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩ (hb x hx))
    by_cases hx' : K.IsTrivialNear Φ i x
    · exact hx'.eventually.mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y hy => absurd hy hx'
  exact (isPreconnected_Icc.induction₂' (fun x y => K.IsTrivialNear Φ i x → K.IsTrivialNear Φ i y)
    (fun x hx => hev x hx) (fun x y z _ _ _ h1 h2 h3 => h2 (h1 h3)) hs ht) h

/-- **Spreading from the top ends.** A cocycle that is trivial near points arbitrarily close to
the top end of a strand and that passes every double point downwards is trivial near every point
of the strand that is neither an end nor a double point. -/
theorem isTrivialNear_of_seeds (hΦ : VanKampen.IsCocycleOn K.space Φ) {i : Fin n}
    (hseed : ∀ τ₀ > (0 : ℝ), ∃ τ ∈ Ioo 0 τ₀, K.IsTrivialNear Φ i τ)
    (hpass : ∀ j b, (K.branch j b).1 = i →
      (∀ᶠ s in 𝓝[<] (K.branch j b).2, K.IsTrivialNear Φ i s) →
        ∀ᶠ s in 𝓝[>] (K.branch j b).2, K.IsTrivialNear Φ i s)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hb : ∀ j b, (i, t) ≠ K.branch j b) :
    K.IsTrivialNear Φ i t := by
  classical
  set P : Finset ℝ := ((Finset.univ : Finset (Fin k × Bool)).filter
    fun x => (K.branch x.1 x.2).1 = i).image fun x => (K.branch x.1 x.2).2 with hP
  have hPiff : ∀ s, s ∈ P ↔ ∃ j b, K.branch j b = (i, s) := by
    intro s
    simp only [hP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨j, b, hi, hs⟩
      exact ⟨j, b, Prod.ext hi hs⟩
    · rintro ⟨j, b, e⟩
      exact ⟨j, b, by rw [e], by rw [e]⟩
  induction hN : (P.filter (· < t)).card using Nat.strong_induction_on generalizing t with
  | _ N ih =>
    rcases (P.filter (· < t)).eq_empty_or_nonempty with he | hne
    · obtain ⟨τ, hτ, hnear⟩ := hseed t ht.1
      refine isTrivialNear_of_mem_interval hΦ hτ.1 ht.2 (fun s hs j b e => ?_)
        ⟨le_rfl, hτ.2.le⟩ ⟨hτ.2.le, le_rfl⟩ hnear
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hb j b e
      · exact Finset.notMem_empty s
          (he ▸ Finset.mem_filter.2 ⟨(hPiff s).2 ⟨j, b, e.symm⟩, hlt⟩)
    · set c := (P.filter (· < t)).max' hne with hc
      have hcm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      obtain ⟨j₀, b₀, e₀⟩ := (hPiff c).1 hcm.1
      have hcI : c ∈ Ioo (0 : ℝ) 1 := by simpa [e₀] using K.branch_mem j₀ b₀
      have hleft : ∀ᶠ s in 𝓝[<] (K.branch j₀ b₀).2, K.IsTrivialNear Φ i s := by
        rw [e₀]
        have h1 : ∀ᶠ s in 𝓝[<] c, s ∈ Ioo (0 : ℝ) 1 :=
          nhdsWithin_le_nhds (Ioo_mem_nhds hcI.1 hcI.2)
        have h2 : ∀ᶠ s in 𝓝[<] c, s ∉ P.erase c :=
          nhdsWithin_le_nhds ((P.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (Finset.notMem_erase c P))
        filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 (hs3 : s < c)
        have hsP : s ∉ P := fun h => hs2 (Finset.mem_erase.2 ⟨hs3.ne, h⟩)
        refine ih (P.filter (· < s)).card ?_ hs1
          (fun j b e => hsP ((hPiff s).2 ⟨j, b, e.symm⟩)) rfl
        rw [← hN]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans (hs3.trans hcm.2)⟩
        · exact lt_irrefl c ((Finset.mem_filter.1 (hsub (Finset.mem_filter.2 hcm))).2.trans hs3)
      have hright := hpass j₀ b₀ (by rw [e₀]) hleft
      rw [e₀] at hright
      obtain ⟨s, hs, hs'⟩ := (hright.and (Ioo_mem_nhdsGT hcm.2)).exists
      refine isTrivialNear_of_mem_interval hΦ (hcI.1.trans hs'.1) ht.2 (fun x hx j b e => ?_)
        ⟨le_rfl, hs'.2.le⟩ ⟨hs'.2.le, le_rfl⟩ hs
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact hb j b e
      · have := Finset.le_max' (P.filter (· < t)) x
          (Finset.mem_filter.2 ⟨(hPiff x).2 ⟨j, b, e.symm⟩, hlt⟩)
        linarith [hs'.1, hx.1]

/-- A loop of the space around the graph has the value of a conjugate of a loop in the open
box. -/
theorem exists_loop_openBox (hΦ : VanKampen.IsCocycleOn K.space Φ) {a : ℝ × ℝ × ℝ} (q : Path a a)
    (hq : ∀ s, q s ∈ K.space) :
    ∃ (x : H) (a' : ℝ × ℝ × ℝ) (q' : Path a' a'),
      (∀ s, q' s ∈ openBox 1 K.height \ K.graph) ∧ Φ _ _ q = x * Φ _ _ q' * x⁻¹ := by
  obtain ⟨c, hc⟩ := K.isPathConnected_openBox_diff.nonempty
  let F : C(ℝ × I, ℝ × ℝ × ℝ) :=
    ⟨fun y => (1 - y.1) • q y.2 + y.1 • c, by fun_prop⟩
  have hcomp : IsCompact (univ : Set I) := isCompact_univ
  have hN : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set I), F (u, s) ∈ K.graphᶜ :=
    hcomp.eventually_forall_of_forall_eventually fun s _ =>
      F.continuous.continuousAt.preimage_mem_nhds
        (K.isClosed_graph.isOpen_compl.mem_nhds (by simpa [F] using (hq s).2))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hN
  set ε := min (ε₀ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hFg : ∀ u ∈ Icc (0 : ℝ) ε, ∀ s, F (u, s) ∉ K.graph := fun u hu s =>
    hball (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_left (ε₀ / 2) (1 : ℝ)]) s (mem_univ s)
  have hFo : ∀ u ∈ Ioc (0 : ℝ) ε, ∀ s, F (u, s) ∈ openBox 1 K.height := fun u hu s =>
    combo_mem_openBox (hq s).1 hc.1 ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  let G : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun y => F ((y.1 : ℝ) * ε, y.2), by fun_prop⟩
  have hGm : ∀ y, G y ∈ K.space := by
    rintro ⟨u, s⟩
    have hu : (u : ℝ) * ε ∈ Icc (0 : ℝ) ε :=
      ⟨mul_nonneg u.2.1 hε0.le, mul_le_of_le_one_left hε0.le u.2.2⟩
    refine ⟨?_, hFg _ hu s⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · change (1 - (u : ℝ) * ε) • q s + ((u : ℝ) * ε) • c ∈ _
      rw [← h0, sub_zero, one_smul, zero_smul, add_zero]
      exact (hq s).1
    · exact openBox_subset_closedBox _ _ (hFo _ ⟨h0, hu.2⟩ s)
  have := unitInterval.simplyConnectedSpace_prod
  let ed : ∀ u v : I × I, Path u v := fun u v =>
    (unitInterval.straightPath u.1 v.1).prod (unitInterval.straightPath u.2 v.2)
  have e1 : Φ _ _ ((ed (0, 0) (0, 1)).map G.continuous) = Φ _ _ q :=
    VanKampen.congr_of_forall_eq Φ _ _ fun s => by simp [G, F, ed, straightPath_apply]
  have ha' : G (1, 1) = G (1, 0) := by simp [G, F]
  refine ⟨Φ _ _ ((ed (0, 0) (1, 0)).map G.continuous), G (1, 0),
    ((ed (1, 0) (1, 1)).map G.continuous).cast rfl ha'.symm, fun s => ?_, ?_⟩
  · have e2 : ∀ s, ((ed (1, 0) (1, 1)).map G.continuous).cast rfl ha'.symm s = F (ε, s) :=
      fun s => by simp [G, ed, straightPath_apply]
    rw [e2 s]
    exact ⟨hFo ε ⟨hε0, le_rfl⟩ s, hFg ε ⟨hε0.le, le_rfl⟩ s⟩
  · have h1 := hΦ.map_eq G hGm ((ed (0, 0) (1, 0)).trans (ed (1, 0) (1, 1)))
      ((ed (0, 0) (0, 1)).trans (ed (0, 1) (1, 1)))
    rw [hΦ.map_trans G hGm, hΦ.map_trans G hGm, e1] at h1
    have e3 : Φ _ _ ((ed (0, 1) (1, 1)).map G.continuous) =
        Φ _ _ ((ed (0, 0) (1, 0)).map G.continuous) :=
      VanKampen.congr_of_forall_eq Φ _ _ fun s => by simp [G, F, ed, straightPath_apply]
    have e4 : Φ _ _ (((ed (1, 0) (1, 1)).map G.continuous).cast rfl ha'.symm) =
        Φ _ _ ((ed (1, 0) (1, 1)).map G.continuous) :=
      VanKampen.congr_of_forall_eq Φ _ _ fun s => rfl
    rw [e4, h1, e3, mul_inv_cancel_right]

/-- **Triviality on every loop.** A cocycle on the space around the graph of a singular string
link that is trivial near points arbitrarily close to the top ends of the strands and that passes
every double point downwards is trivial on every loop of the space. -/
theorem eq_one_of_seeds (hΦ : VanKampen.IsCocycleOn K.space Φ)
    (hseed : ∀ i, ∀ τ₀ > (0 : ℝ), ∃ τ ∈ Ioo 0 τ₀, K.IsTrivialNear Φ i τ)
    (hpass : ∀ j b, (∀ᶠ s in 𝓝[<] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s) →
      ∀ᶠ s in 𝓝[>] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s)
    {a : ℝ × ℝ × ℝ} (q : Path a a) (hq : ∀ s, q s ∈ K.space) : Φ _ _ q = 1 := by
  obtain ⟨x, a', q', hq', h⟩ := exists_loop_openBox hΦ q hq
  rw [h, eq_one_of_isTrivialNear
    (hΦ.mono (sdiff_subset_sdiff_left (openBox_subset_closedBox _ _)))
    (fun i t ht hb => isTrivialNear_of_seeds hΦ (hseed i)
      (fun j b hi => by subst hi; exact hpass j b) ht hb) q' hq',
    mul_one, mul_inv_cancel]

end SingularStringLink

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- A homomorphism on the group of a string link gives a cocycle on its complement that takes,
on each loop at the base point, the value of the class of the loop. -/
theorem exists_isCocycleOn_of_hom (hL : L.IsStringLink p) {H : Type*} [Group H]
    (φ : (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* H) :
    ∃ Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H, VanKampen.IsCocycleOn L.complement Φ ∧
      ∀ (q : Path (L.basePoint : ℝ × ℝ × ℝ) L.basePoint) (γ : Path L.basePoint L.basePoint),
        (∀ t, (γ t : ℝ × ℝ × ℝ) = q t) →
        Φ _ _ q = φ (MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk γ))) := by
  classical
  obtain ⟨K, -, -, hKX⟩ := hL.exists_space_eq_complement
  have hj : ∀ x ∈ L.complement, JoinedIn L.complement (L.basePoint : ℝ × ℝ × ℝ) x := by
    intro x hx
    have h := K.joinedIn_space (x := (L.basePoint : ℝ × ℝ × ℝ)) (hKX.symm.subset L.basePoint.2)
      (hKX.symm.subset hx)
    rwa [hKX] at h
  let F : Path (L.basePoint : ℝ × ℝ × ℝ) L.basePoint → H := fun q =>
    if h : ∀ t, q t ∈ L.complement then φ (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (q.subtypeMk h)))) else 1
  obtain ⟨Φ, hΦ, hΦF⟩ := VanKampen.exists_isCocycleOn_of_loops L.basePoint.2 hj F
    (fun q r hq hr => by
      simp only [F, dif_pos hq, dif_pos hr, dif_pos (Path.trans_mem hq hr), ← map_mul,
        ← MulOpposite.op_mul]
      refine congrArg (fun z => φ (MulOpposite.op z)) ?_
      rw [show (q.trans r).subtypeMk (Path.trans_mem hq hr) =
        (q.subtypeMk hq).trans (r.subtypeMk hr) from Path.ext (funext fun t => Subtype.ext (by
          simp [Path.trans_apply]; split_ifs <;> rfl))]
      rfl)
    (fun q r hq hr h => by
      simp only [F, dif_pos hq, dif_pos hr]
      rw [(Path.Homotopic.Quotient.eq).2 h])
  refine ⟨Φ, hΦ, fun q γ hγ => ?_⟩
  have hq : ∀ t, q t ∈ L.complement := fun t => hγ t ▸ (γ t).2
  rw [hΦF q hq]
  simp only [F, dif_pos hq]
  rw [show q.subtypeMk hq = γ from Path.ext (funext fun t => Subtype.ext (hγ t).symm)]

/-- **Generation.** If a cocycle that is trivial on the meridian loops of a string link is
trivial near points arbitrarily close to the top ends, then the meridians generate the group of
the string link modulo commutators. -/
theorem range_sup_commutator_eq_top_of_seeds (hL : L.IsStringLink p)
    (hseed : ∀ (H : Type) (_ : Group H) (K : SingularStringLink p 0)
      (Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H), K.height = L.height → K.space = L.complement →
      VanKampen.IsCocycleOn K.space Φ →
      (∀ i, Φ _ _ ((hL.meridianLoop i).map continuous_subtype_val) = 1) →
      ∀ i, ∀ τ₀ > (0 : ℝ), ∃ τ ∈ Ioo 0 τ₀, K.IsTrivialNear Φ i τ) :
    hL.meridianHom.range ⊔ commutator (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ = ⊤ := by
  classical
  obtain ⟨K, hKh, -, hKX⟩ := hL.exists_space_eq_complement
  set N := hL.meridianHom.range ⊔ commutator (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ
    with hN
  have : N.Normal := ⟨fun x hx g => by
    have h : g * x * g⁻¹ = ⁅g, x⁆ * x := by simp [commutatorElement_def]
    rw [h]
    refine N.mul_mem (Subgroup.mem_sup_right ?_) hx
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)⟩
  obtain ⟨Φ, hΦ, hΦv⟩ := hL.exists_isCocycleOn_of_hom (QuotientGroup.mk' N)
  have hmer : ∀ i, Φ _ _ ((hL.meridianLoop i).map continuous_subtype_val) = 1 := by
    intro i
    rw [hΦv _ (hL.meridianLoop i) fun t => rfl, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_sup_left ⟨FreeGroup.of i, hL.meridianHom_of i⟩
  have hΦK : VanKampen.IsCocycleOn K.space Φ := hKX.symm ▸ hΦ
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.unop)
  have hq : ∀ t, γ.map continuous_subtype_val t ∈ L.complement := fun t => (γ t).2
  have h1 : Φ _ _ (γ.map continuous_subtype_val) = 1 :=
    K.eq_one_of_seeds hΦK (hseed _ inferInstance K Φ hKh hKX hΦK hmer) (fun j => j.elim0) _
      (fun t => hKX.symm.subset (hq t))
  rw [hΦv _ γ fun t => rfl, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have e : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g :=
    (congrArg (fun z => MulOpposite.op (FundamentalGroup.fromPath z)) hγ).trans rfl
  exact e ▸ h1

end IsStringLink

end TangleB

end
