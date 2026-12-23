/-
Where the sutures of thin cuts cross a surface.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The sutures of thin cuts on a surface

A surface that crosses the sutures of a piece transversally crosses those of each thin cut once
nearby. So it does near a point of the rim of the sheet in which it ends, if it lies on the side of
the sheet on which the new sutures run. If this is all, then each component of the surface has as
many crossings as it has such points.

## Main definitions

* `FurtherTheorems.ZeroSurgery.cutCrossings`, `FurtherTheorems.ZeroSurgery.HasOneCrossing`

## Main results

* `FurtherTheorems.ZeroSurgery.surjective_mfderiv_pair_iff`,
  `FurtherTheorems.ZeroSurgery.surjective_mfderiv_triple_iff`,
  `FurtherTheorems.ZeroSurgery.mvfderiv_congr`
* `FurtherTheorems.ZeroSurgery.HasOneCrossing.of_mem_sutures`
* `FurtherTheorems.ZeroSurgery.HasOneCrossing.of_mem_rim`
* `FurtherTheorems.ZeroSurgery.eventually_encard_cutCrossings`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- Sets with one point near each point of `T`, which tends to it, and with none near the other
points of a compact set are in the end as large as `T`. -/
private theorem finite_and_eventually_bijOn {ι X : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter ι} [l.NeBot] {Z T : Set X} {K : ι → Set X} {A : X → Set X} (hZ : IsCompact Z)
    (hT : T ⊆ Z) (hK : ∀ i, K i ⊆ Z)
    (h1 : ∀ q ∈ T, ∃ O ∈ 𝓝 q, ∀ V ∈ 𝓝 q, ∀ᶠ i in l, ∃ y ∈ V ∩ A q, O ∩ K i = {y})
    (h0 : ∀ x ∈ Z \ T, ∃ O ∈ 𝓝 x, ∀ᶠ i in l, O ∩ K i = ∅) :
    T.Finite ∧ ∀ᶠ i in l, ∃ τ : X → X, BijOn τ T (K i) ∧ ∀ q ∈ T, τ q ∈ A q := by
  classical
  choose! O hO hOK using h1
  choose! O' hO' hOK' using h0
  -- no two points of `T` are near
  have hsep : ∀ x ∈ Z, ∀ q ∈ T, q ∈ interior (if x ∈ T then O x else O' x) → q = x := by
    intro x hx q hq hqx
    split_ifs at hqx with hxT
    · by_contra hne
      obtain ⟨V, V', hV, hV', hxV, hqV, hd⟩ := t2_separation (Ne.symm hne)
      obtain ⟨i, ⟨y, hy, hyK⟩, z, hz, hzK⟩ := ((hOK x hxT V (hV.mem_nhds hxV)).and (hOK q hq
        (V' ∩ interior (O x)) ((hV'.inter isOpen_interior).mem_nhds ⟨hqV, hqx⟩))).exists
      have hzy : z ∈ O x ∩ K i := ⟨interior_subset hz.1.2, (hzK.ge rfl).2⟩
      rw [hyK] at hzy
      exact hd.le_bot ⟨hy.1, mem_singleton_iff.1 hzy ▸ hz.1.1⟩
    · obtain ⟨i, h, z, hz, hzK⟩ := ((hOK' x ⟨hx, hxT⟩).and
        (hOK q hq _ (isOpen_interior.mem_nhds hqx))).exists
      exact (h.le ⟨interior_subset hz.1, (hzK.ge rfl).2⟩).elim
  obtain ⟨t, ht, hcov⟩ := hZ.elim_nhds_subcover
    (fun x => interior (if x ∈ T then O x else O' x)) fun x hx => interior_mem_nhds.2 <| by
      split_ifs with h
      exacts [hO x h, hO' x ⟨hx, h⟩]
  have hTt : T ⊆ t := fun q hq => by
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcov (hT hq))
    exact hsep x (ht x hx) q hq hqx ▸ hx
  have hTf : T.Finite := t.finite_toSet.subset hTt
  obtain ⟨V, hV, hVd⟩ := hTf.t2_separation
  refine ⟨hTf, ?_⟩
  filter_upwards [(eventually_all_finite hTf).2 fun q hq => hOK q hq (V q)
      ((hV q).2.mem_nhds (hV q).1), (eventually_all_finset t).2 fun x hx =>
      eventually_imp_distrib_left.2 fun hxT : x ∉ T => hOK' x ⟨ht x hx, hxT⟩] with i hi hi'
  choose! τ hτ hτK using hi
  refine ⟨τ, ⟨fun q hq => ((hτK q hq).ge rfl).2, fun q hq q' hq' h => by_contra fun hne =>
    (hVd hq hq' hne).le_bot ⟨(hτ q hq).1, h ▸ (hτ q' hq').1⟩, fun y hy => ?_⟩,
    fun q hq => (hτ q hq).2⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov (hK i hy))
  have hyx' := interior_subset hyx
  split_ifs at hyx' with hxT
  · exact ⟨x, hxT, (mem_singleton_iff.1 ((hτK x hxT).le ⟨hyx', hy⟩)).symm⟩
  · exact ((hi' x hx hxT).le ⟨hyx', hy⟩).elim

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {Z T : Set N} {F : N → ℝ} {q : N}

/-- The differential of two functions at once. -/
theorem surjective_mfderiv_pair_iff {a b : N → ℝ} {x : N}
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a x) (hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) b x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (a y, b y)) x) ↔
      ∀ α β : ℝ, ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) a x v = α ∧
        mvfderiv (𝓡 3) b x v = β := by
  refine ⟨fun h α β => ?_, fun h ⟨α, β⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := h (α, β)
    have := (mfderiv_pair_apply ha hb v).symm.trans hv
    exact ⟨v, congrArg Prod.fst this, congrArg Prod.snd this⟩
  · obtain ⟨v, h1, h2⟩ := h α β
    exact ⟨v, (mfderiv_pair_apply ha hb v).trans (Prod.ext h1 h2)⟩

/-- The differential of three functions at once. -/
theorem surjective_mfderiv_triple_iff {a b c : N → ℝ} {x : N}
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a x) (hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) b x)
    (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (a y, b y, c y)) x) ↔
      ∀ α β γ : ℝ, ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) a x v = α ∧
        mvfderiv (𝓡 3) b x v = β ∧ mvfderiv (𝓡 3) c x v = γ := by
  have key (v : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (a y, b y, c y)) x v =
        (mvfderiv (𝓡 3) a x v, mvfderiv (𝓡 3) b x v, mvfderiv (𝓡 3) c x v) :=
    (mfderiv_pair_apply ha (hb.prodMk_space hc) v).trans
      (Prod.ext rfl (mfderiv_pair_apply hb hc v))
  refine ⟨fun h α β γ => ?_, fun h ⟨α, β, γ⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := h (α, β, γ)
    rw [key] at hv
    exact ⟨v, congrArg Prod.fst hv, congrArg (fun p => p.2.1) hv, congrArg (fun p => p.2.2) hv⟩
  · obtain ⟨v, h1, h2, h3⟩ := h α β γ
    exact ⟨v, (key v).trans (by rw [h1, h2, h3])⟩

/-- Functions that are equal near a point have the same differential there. -/
theorem mvfderiv_congr {f f' : N → ℝ} {x : N} (h : f =ᶠ[𝓝 x] f')
    (X : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) f x X = mvfderiv (𝓡 3) f' x X :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L X) h.mfderiv_eq

/-- Three differentials on a space of dimension three. -/
private theorem bijective_of_surjective {G : N → ℝ × ℝ × ℝ} {x : N}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G x)) :
    Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G x) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G x).toLinearMap
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).2 h, h⟩

/-- The points of a set on the sutures of the cut of width `δ`. -/
def cutCrossings (P : Piece N) (φ : N → ℂ) (Z : Set N) (δ : ℝ) : Set N :=
  {y ∈ Z | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}

/-- Near the point `q` of the surface `Z`, on which `F` vanishes, the sutures of each thin cut meet
the surface once, in the component of `q` and transversally. -/
structure HasOneCrossing (P : Piece N) (φ : N → ℂ) (Z : Set N) (F : N → ℝ) (q : N) : Prop where
  transverse : ∀ᶠ y in 𝓝 q, ∀ δ > 0, y ∈ cutCrossings P φ Z δ →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, F z)) y)
  exists_one : ∃ O ∈ 𝓝 q, ∀ V ∈ 𝓝 q, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ y ∈ V ∩ connectedComponentIn Z q, O ∩ cutCrossings P φ Z δ = {y}

variable [IsManifold (𝓡 3) ∞ N]

/-- In coordinates in which the first half-axis lies in `Z` and the set `K δ` is the point `r δ` of
it, there is one point of `K δ` near the origin, in its component of `Z`. -/
private theorem exists_inter_eq_singleton {G : N → ℝ × ℝ × ℝ} {U : Set N} {K : ℝ → Set N}
    {r : ℝ → ℝ} (hU : IsOpen U) (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ G U) (hq : q ∈ U)
    (hG0 : G q = 0) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G q))
    (hr : Tendsto r (𝓝[>] 0) (𝓝[>] 0))
    (hK : ∀ᶠ y in 𝓝 q, ∀ δ > 0, y ∈ K δ ↔ G y = (r δ, 0))
    (hZ : ∀ᶠ y in 𝓝 q, 0 ≤ (G y).1 → (G y).2 = 0 → y ∈ Z) :
    ∃ O ∈ 𝓝 q, ∀ V ∈ 𝓝 q, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ y ∈ V ∩ connectedComponentIn Z q, O ∩ K δ = {y} := by
  obtain ⟨Φ, hqe, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hG hq
    (bijective_of_surjective hs)
  set e := Φ.toOpenPartialHomeomorph
  have he : ∀ y ∈ e.source, G y = e y := fun y hy => hΦ hy
  have he0 : e q = 0 := (he q hqe).symm.trans hG0
  refine ⟨_, inter_mem (e.open_source.mem_nhds hqe) (hK.and hZ), fun V hV => ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (he0 ▸ e.open_target.mem_nhds (e.map_source hqe))
    ((he0 ▸ e.tendsto_symm hqe).eventually (inter_mem hV (hK.and hZ))))
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT hρ), self_mem_nhdsWithin] with δ hδ hδ0
  have hseg : ∀ t ∈ Icc 0 (r δ), ((t, 0) : ℝ × ℝ × ℝ) ∈ Metric.ball 0 ρ := fun t ht => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_of_nonneg ht.1]
    exact max_lt (ht.2.trans_lt hδ.2) hρ
  have hsymm : ∀ t ∈ Icc 0 (r δ), G (e.symm (t, 0)) = (t, 0) := fun t ht => by
    rw [he _ (e.map_target (hball (hseg t ht)).1), e.right_inv (hball (hseg t ht)).1]
  have hend := right_mem_Icc.2 hδ.1.le
  have hin := hball (hseg _ hend)
  refine ⟨e.symm (r δ, 0), ⟨hin.2.1, ?_⟩, ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · refine (isPreconnected_Icc.image (fun t => e.symm (t, 0)) ?_).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 hδ.1.le, ?_⟩ ?_ ⟨r δ, hend, rfl⟩
    · exact e.continuousOn_symm.comp (by fun_prop) fun t ht => (hball (hseg t ht)).1
    · show e.symm 0 = q
      rw [← he0, e.left_inv hqe]
    · rintro _ ⟨t, ht, rfl⟩
      have h := hsymm t ht
      exact (hball (hseg t ht)).2.2.2 (by rw [h]; exact ht.1) (by rw [h])
  · exact e.injOn hz.1.1 (e.map_target hin.1) (by
      rw [← he _ hz.1.1, (hz.1.2.1 δ hδ0).1 hz.2, e.right_inv hin.1])
  · rw [mem_singleton_iff.1 hz]
    exact ⟨⟨e.map_target hin.1, hin.2.2⟩, (hin.2.2.1 δ hδ0).2 (hsymm _ hend)⟩

/-- A surface that crosses the sutures crosses those of each thin cut once nearby. -/
theorem HasOneCrossing.of_mem_sutures (hφ : P.IsSheet φ) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hq : q ∈ P.sutures) (hq1 : φ q ≠ 1) (hFq : F q = 0)
    (hZ : ∀ᶠ y in 𝓝 q, y ∈ Z ↔ 0 ≤ P.height y ∧ F y = 0)
    (htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, F y)) q)) :
    HasOneCrossing P φ Z F q := by
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q := hf.mdifferentiableAt (by simp)
  have hh := P.isCompactSide.contMDiff
  have hs := P.contMDiff_sign
  have hv := hφ.contMDiff_im
  have hg := Piece.contMDiff_cutGauge hφ.contMDiff
  have hS := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  have hG := (hg.mul hh).prodMk_space (hS.prodMk_space hF)
  have hg0 : 0 < Piece.cutGauge φ q := Complex.normSq_pos.2 (sub_ne_zero.2 hq1)
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, F z)) q) := by
    refine (surjective_mfderiv_triple_iff (hd (hg.mul hh)) (hd hS) (hd hF)).2 fun α β γ => ?_
    obtain ⟨X, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (hd hh) (hd hs) (hd hF)).1 htr
      (α / Piece.cutGauge φ q) ((β + (φ q).im * (α / Piece.cutGauge φ q)) / Piece.cutGauge φ q) γ
    refine ⟨X, ?_, ?_, h3⟩
    · rw [mvfderiv_mul (hd hg) (hd hh)]
      simp [h1, show P.height q = 0 from hq.1, mul_div_cancel₀ _ hg0.ne']
    · rw [show P.cutSign φ = Piece.cutGauge φ * P.sign - P.height * fun y => (φ y).im from rfl,
        mvfderiv_sub (hd (hg.mul hs)) (hd (hh.mul hv)), mvfderiv_mul (hd hg) (hd hs),
        mvfderiv_mul (hd hh) (hd hv)]
      simp [h1, h2, show P.height q = 0 from hq.1, show P.sign q = 0 from hq.2,
        mul_div_cancel₀ _ hg0.ne']
  have hpos := hg.continuous.continuousAt.eventually_const_lt hg0
  refine ⟨(eventually_surjective_mfderiv_of_contMDiffOn isOpen_univ hG.contMDiffOn (mem_univ q)
    hsurj).mono fun y hy _ _ _ => hy,
    exists_inter_eq_singleton (r := id) isOpen_univ hG.contMDiffOn (mem_univ q) ?_ hsurj
      tendsto_id ?_ ?_⟩
  · simp [Piece.cutSign, show P.height q = 0 from hq.1, show P.sign q = 0 from hq.2, hFq]
  · filter_upwards [hZ, hpos] with y hy hgy δ hδ
    simp only [cutCrossings, mem_ofPred_eq, hy, Piece.cutHeight, sub_eq_zero, Prod.mk.injEq, id,
      Prod.mk_eq_zero]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1.2⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨⟨(pos_of_mul_pos_right (hδ.trans_eq h1.symm) hgy.le).le, h3⟩, h1, h2⟩⟩
  · filter_upwards [hZ, hpos] with y hy hgy h1 h2
    exact hy.2 ⟨nonneg_of_mul_nonneg_right h1 hgy, congrArg Prod.snd h2⟩

/-- The cube root. -/
private def cbrt (t : ℝ) : ℝ := t ^ ((3 : ℕ) : ℝ)⁻¹

private theorem cbrt_pow {t : ℝ} (ht : 0 ≤ t) : cbrt t ^ 3 = t :=
  Real.rpow_inv_natCast_pow ht (by norm_num)

private theorem cbrt_pos {t : ℝ} (ht : 0 < t) : 0 < cbrt t := Real.rpow_pos_of_pos ht _

private theorem eq_cbrt {t a : ℝ} (ha : 0 ≤ a) (h : a ^ 3 = t) : a = cbrt t := by
  rw [← h]
  exact (Real.pow_rpow_inv_natCast ha (by norm_num)).symm

private theorem tendsto_cbrt : Tendsto cbrt (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t => cbrt_pos⟩
  have : Continuous cbrt := continuous_id.rpow_const fun _ => .inr (by positivity)
  exact (this.tendsto' 0 0 (Real.zero_rpow (by norm_num))).mono_left nhdsWithin_le_nhds

/-- The gauge on the circle. -/
private theorem cutGauge_eq {z : ℂ} (hz : ‖z‖ = 1) (h : 0 < 1 + z.re) :
    Complex.normSq (z - 1) = 2 * z.im ^ 2 / (1 + z.re) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [eq_div_iff h.ne', Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination (z.re - 1) * h1

/-- A surface that ends in the sheet on the side `0 ≤ c * (φ y).im` crosses the sutures of each thin
cut once near a point of the rim at which the suture function has the sign of `c`. -/
theorem HasOneCrossing.of_mem_rim {c : ℝ} (hc : c ^ 2 = 1) (hφ : P.IsSheet φ)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hq : q ∈ P.rim φ) (hcq : 0 < c * P.sign q) (hFq : F q = 0)
    (hZ : ∀ᶠ y in 𝓝 q, y ∈ Z ↔ 0 ≤ P.height y ∧ 0 ≤ c * (φ y).im ∧ F y = 0)
    (htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, F y)) q)) :
    HasOneCrossing P φ Z F q := by
  set s := P.sign
  set h := P.height
  set v : N → ℝ := fun y => (φ y).im
  set g := Piece.cutGauge φ
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := P.isCompactSide.contMDiff
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := P.contMDiff_sign
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v := hφ.contMDiff_im
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := Piece.contMDiff_cutGauge hφ.contMDiff
  have hS := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  -- coordinates
  let V : Set (ℝ × ℂ) := {z | 0 < 1 + z.2.re ∧ 0 < c * z.1}
  let U : Set N := (fun y => (s y, φ y)) ⁻¹' V
  let R : N → ℝ := fun y => c * cbrt (4 * (c * s y) / (1 + (φ y).re) ^ 2)
  let B : N → ℝ := fun y => 2 * s y / (1 + (φ y).re)
  have hJ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ fun y => (s y, φ y) := hs.prodMk_space hφ.contMDiff
  have hV : IsOpen V :=
    (isOpen_lt (f := fun _ : ℝ × ℂ => (0 : ℝ)) (g := fun z => 1 + z.2.re) continuous_const
      (by fun_prop)).inter
    (isOpen_lt (f := fun _ : ℝ × ℂ => (0 : ℝ)) (g := fun z => c * z.1) continuous_const
      (by fun_prop))
  have hU : IsOpen U := hV.preimage hJ.continuous
  have hB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ B U := by
    have : ContDiffOn ℝ ∞ (fun z : ℝ × ℂ => 2 * z.1 / (1 + z.2.re)) V :=
      (contDiffOn_const.mul contDiffOn_fst).div
        (contDiffOn_const.add (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_snd))
        fun z hz => hz.1.ne'
    exact this.contMDiffOn.comp hJ.contMDiffOn fun y hy => hy
  have hR : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ R U := by
    have : ContDiffOn ℝ ∞ (fun z : ℝ × ℂ => c * cbrt (4 * (c * z.1) / (1 + z.2.re) ^ 2)) V :=
      contDiffOn_const.mul (((contDiffOn_const.mul (contDiffOn_const.mul contDiffOn_fst)).div
        ((contDiffOn_const.add (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_snd)).pow 2)
        fun z hz => (pow_pos hz.1 2).ne').rpow_const_of_ne fun z hz =>
          (div_pos (mul_pos four_pos hz.2) (pow_pos hz.1 2)).ne')
    exact this.contMDiffOn.comp hJ.contMDiffOn fun y hy => hy
  let a : N → ℝ := v * R
  let b : N → ℝ := h - v * B
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y => (a y, b y, F y)) U :=
    (hv.contMDiffOn.mul hR).prodMk_space ((hh.contMDiffOn.sub (hv.contMDiffOn.mul hB)).prodMk_space
      hF.contMDiffOn)
  have hqU : q ∈ U := ⟨by simp [hq.2], hcq⟩
  have hvq : v q = 0 := by simp [v, hq.2]
  have hR0 {y : N} (hy : y ∈ U) : 0 < c * R y := by
    show 0 < c * (c * cbrt _)
    rw [← mul_assoc, ← pow_two, hc, one_mul]
    exact cbrt_pos (div_pos (mul_pos four_pos hy.2) (pow_pos hy.1 2))
  have hR3 {y : N} (hy : y ∈ U) : R y ^ 3 = 2 / (1 + (φ y).re) * B y := by
    have h1 : 1 + (φ y).re ≠ 0 := hy.1.ne'
    rw [mul_pow, cbrt_pow (div_pos (mul_pos four_pos hy.2) (pow_pos hy.1 2)).le]
    simp only [B]
    field_simp
    linear_combination (4 * s y * (c ^ 2 + 1)) * hc
  -- the cut in these coordinates
  have hgv {y : N} (hy : y ∈ U) (h0 : 0 ≤ h y) : g y = 2 * v y ^ 2 / (1 + (φ y).re) :=
    cutGauge_eq (hφ.norm_eq_one y h0) hy.1
  have hSv {y : N} (hy : y ∈ U) (h0 : 0 ≤ h y) : P.cutSign φ y = (-v * b) y := by
    show g y * s y - h y * v y = -v y * (h y - v y * B y)
    rw [hgv hy h0]
    have h1 : 1 + (φ y).re ≠ 0 := hy.1.ne'
    simp only [B]
    field_simp
    ring
  have hfv {y : N} (hy : y ∈ U) (h0 : 0 ≤ h y) : (g * h) y = (a * (a * a) + g * b) y := by
    show g y * h y = v y * R y * (v y * R y * (v y * R y)) + g y * (h y - v y * B y)
    rw [hgv hy h0]
    linear_combination (-v y ^ 3) * hR3 hy
  have hd {f : N → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) {y : N} (hy : y ∈ U) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y :=
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have ha : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ a U := hv.contMDiffOn.mul hR
  have hb : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ b U := hh.contMDiffOn.sub (hv.contMDiffOn.mul hB)
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (a y, b y, F y)) q) := by
    refine (surjective_mfderiv_triple_iff (hd ha hqU) (hd hb hqU) (hd hF.contMDiffOn hqU)).2
      fun α β γ => ?_
    obtain ⟨X, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (hd hh.contMDiffOn hqU)
      (hd hv.contMDiffOn hqU) (hd hF.contMDiffOn hqU)).1 htr (β + B q * (α / R q)) (α / R q) γ
    have hRq : R q ≠ 0 := right_ne_zero_of_mul (hR0 hqU).ne'
    refine ⟨X, ?_, ?_, h3⟩
    · rw [mvfderiv_mul (hd hv.contMDiffOn hqU) (hd hR hqU)]
      simp [hvq, h2, mul_div_cancel₀ _ hRq]
    · rw [mvfderiv_sub (hd hh.contMDiffOn hqU) (hd (hv.contMDiffOn.mul hB) hqU),
        mvfderiv_mul (hd hv.contMDiffOn hqU) (hd hB hqU)]
      simp [hvq, h1, h2]
  -- what a crossing is in these coordinates
  have hcross {y : N} (hy : y ∈ U) (h0 : 0 ≤ h y) {δ : ℝ} (hδ : 0 < δ)
      (h1 : P.cutHeight φ δ y = 0) (h2 : P.cutSign φ y = 0) :
      0 < h y ∧ v y ≠ 0 ∧ b y = 0 ∧ a y ^ 3 = δ := by
    have h3 : g y * h y = δ := sub_eq_zero.1 h1
    have hg0 : 0 ≤ g y := Complex.normSq_nonneg _
    have hvy : v y ≠ 0 := fun h4 => by
      rw [hgv hy h0, h4] at h3
      simp at h3
      exact hδ.ne h3
    have hby : b y = 0 :=
      (mul_eq_zero.1 ((hSv hy h0).symm.trans h2)).resolve_left (neg_ne_zero.2 hvy)
    refine ⟨pos_of_mul_pos_right (h3 ▸ hδ) hg0, hvy, hby, ?_⟩
    rw [← h3]
    have := hfv hy h0
    simp only [Pi.mul_apply, Pi.add_apply, hby, mul_zero, add_zero] at this
    rw [this]
    ring
  have hacv (y : N) : c * v y * (c * R y) = a y := by
    show _ = v y * R y
    linear_combination (v y * R y) * hc
  have hside {y : N} (hy : y ∈ U) (h1 : 0 ≤ a y) (h2 : b y = 0) : 0 ≤ h y ∧ 0 ≤ c * v y := by
    have hcv : 0 ≤ c * v y := nonneg_of_mul_nonneg_left (hacv y ▸ h1) (hR0 hy)
    refine ⟨?_, hcv⟩
    rw [show h y = v y * B y from sub_eq_zero.1 h2, show v y * B y =
      c * v y * (2 * (c * s y) / (1 + (φ y).re)) by
        simp only [B]
        linear_combination (-(v y * (2 * s y / (1 + (φ y).re)))) * hc]
    exact mul_nonneg hcv (div_nonneg (mul_nonneg two_pos.le hy.2.le) hy.1.le)
  refine ⟨?_, exists_inter_eq_singleton hU hG hqU ?_ hsurj tendsto_cbrt ?_ ?_⟩
  · filter_upwards [hZ, hU.mem_nhds hqU, eventually_surjective_mfderiv_of_contMDiffOn hU hG hqU
      hsurj] with y hyZ hy hys δ hδ ⟨hy1, hy2, hy3⟩
    obtain ⟨hpos, hvy, hby, hay⟩ := hcross hy (hyZ.1 hy1).1 hδ hy2 hy3
    have hay0 : a y ≠ 0 := fun h => by simp [h] at hay; exact hδ.ne hay
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ U ∧ 0 ≤ h z := by
      filter_upwards [hU.mem_nhds hy, hh.continuous.continuousAt.eventually_const_lt hpos]
        with z hz hz0 using ⟨hz, hz0.le⟩
    refine (surjective_mfderiv_triple_iff (hd (hg.mul hh).contMDiffOn hy) (hd hS.contMDiffOn hy)
      (hd hF.contMDiffOn hy)).2 fun α β γ => ?_
    obtain ⟨X, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (hd ha hy) (hd hb hy)
      (hd hF.contMDiffOn hy)).1 hys ((α + g y * (β / v y)) / (3 * a y ^ 2)) (-(β / v y)) γ
    refine ⟨X, ?_, ?_, h3⟩
    · rw [mvfderiv_congr (f' := a * (a * a) + g * b) (hnear.mono fun z hz => hfv hz.1 hz.2),
        mvfderiv_add (hd (ha.mul (ha.mul ha)) hy) (hd (hg.contMDiffOn.mul hb) hy),
        mvfderiv_mul (hd ha hy) (hd (ha.mul ha) hy), mvfderiv_mul (hd ha hy) (hd ha hy),
        mvfderiv_mul (hd hg.contMDiffOn hy) (hd hb hy)]
      simp [h1, h2, hby]
      field_simp
      ring
    · rw [mvfderiv_congr (f' := -v * b) (hnear.mono fun z hz => hSv hz.1 hz.2),
        mvfderiv_mul (hd (f := -v) hv.neg.contMDiffOn hy) (hd hb hy)]
      simp [h2, hby, mul_div_cancel₀ _ hvy]
  · simp [a, b, hvq, hFq, show h q = 0 from hq.1]
  · filter_upwards [hZ, hU.mem_nhds hqU] with y hyZ hy δ hδ
    constructor
    · rintro ⟨hy1, hy2, hy3⟩
      obtain ⟨h0, hcv, hF0⟩ := hyZ.1 hy1
      obtain ⟨hpos, hvy, hby, hay⟩ := hcross hy h0 hδ hy2 hy3
      exact Prod.ext (eq_cbrt (by rw [← hacv]; exact mul_nonneg hcv (hR0 hy).le) hay)
        (Prod.ext hby hF0)
    · intro hGy
      obtain ⟨hay, hby⟩ : a y = cbrt δ ∧ b y = 0 ∧ F y = 0 :=
        ⟨congrArg Prod.fst hGy, congrArg (fun p => p.2.1) hGy, congrArg (fun p => p.2.2) hGy⟩
      have hyZ' := hside hy (hay ▸ (cbrt_pos hδ).le) hby.1
      refine ⟨hyZ.2 ⟨hyZ'.1, hyZ'.2, hby.2⟩, sub_eq_zero.2 ?_, ?_⟩
      · refine (hfv hy hyZ'.1).trans ?_
        simp only [Pi.mul_apply, Pi.add_apply, hby.1, mul_zero, add_zero, hay]
        linear_combination cbrt_pow hδ.le
      · rw [hSv hy hyZ'.1]
        simp [hby.1]
  · filter_upwards [hZ, hU.mem_nhds hqU] with y hyZ hy h1 h2
    have hyZ' := hside hy h1 (congrArg Prod.fst h2)
    exact hyZ.2 ⟨hyZ'.1, hyZ'.2, congrArg Prod.snd h2⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- **The crossings of thin cuts.** If a compact surface has one crossing near each point of `T` and
none near its other points of weight zero, then each of its components has as many crossings with
the sutures of a thin cut as it has points of `T`, and these are transversal. -/
theorem eventually_encard_cutCrossings [T2Space N] (hφ : Continuous φ) (hZ : IsCompact Z)
    (hZP : Z ⊆ P.side) (hT : T ⊆ Z) (h1 : ∀ q ∈ T, HasOneCrossing P φ Z F q)
    (h0 : ∀ x ∈ Z \ T, Piece.cutGauge φ x * P.height x = 0 →
      ∀ᶠ y in 𝓝 x, y ∈ Z → 0 < Piece.cutGauge φ y * P.height y → P.cutSign φ y ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ y ∈ cutCrossings P φ Z δ, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, F z)) y)) ∧
      ∀ x, (connectedComponentIn Z x ∩ cutCrossings P φ Z δ).encard =
        (connectedComponentIn Z x ∩ T).encard := by
  set f : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hf : Continuous f := (Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul
    P.continuous_height
  -- near the other points there are no crossings at small width
  have hclear : ∀ x ∈ Z \ T, ∀ᶠ p in 𝓝 ((0 : ℝ), x), 0 < p.1 → p.2 ∉ cutCrossings P φ Z p.1 := by
    intro x hx
    rcases (mul_nonneg (Complex.normSq_nonneg _) (hZP hx.1) : 0 ≤ f x).eq_or_lt with hfx | hfx
    · filter_upwards [continuous_snd.continuousAt.eventually (h0 x hx hfx.symm)]
        with p hp hp0 ⟨h2, h3, h4⟩
      exact hp h2 (hp0.trans_eq (sub_eq_zero.1 h3).symm) h4
    · filter_upwards [continuous_fst.continuousAt.eventually_lt
        (hf.comp continuous_snd).continuousAt (show (0 : ℝ) < f x from hfx)] with p hp _ ⟨_, h3, _⟩
      exact hp.ne (sub_eq_zero.1 h3).symm
  have htrans := hZ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun δ y => 0 < δ → y ∈ cutCrossings P φ Z δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, F z)) y)) fun x hx => by
    by_cases hxT : x ∈ T
    · filter_upwards [continuous_snd.continuousAt.eventually (h1 x hxT).transverse] with p hp hp0
        using hp p.1 hp0
    · exact (hclear x ⟨hx, hxT⟩).mono fun p hp hp0 h => absurd h (hp hp0)
  obtain ⟨hTf, hτ⟩ := finite_and_eventually_bijOn (l := 𝓝[>] (0 : ℝ)) (K := cutCrossings P φ Z)
    (A := connectedComponentIn Z) hZ hT (fun _ => sep_subset _ _) (fun q hq => (h1 q hq).exists_one)
    fun x hx => by
      have h := hclear x hx
      rw [nhds_prod_eq] at h
      obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
      refine ⟨_, hb, ?_⟩
      filter_upwards [nhdsWithin_le_nhds ha, self_mem_nhdsWithin] with δ hδ hδ0
      exact eq_empty_of_forall_notMem fun y hy => hab hδ hy.1 hδ0 hy.2
  filter_upwards [hτ, nhdsWithin_le_nhds htrans, self_mem_nhdsWithin] with δ ⟨τ, hbij, hτA⟩ hδ hδ0
  refine ⟨fun y hy => hδ y hy.1 hδ0 hy, fun x => ?_⟩
  rw [← (hbij.injOn.mono inter_subset_right).encard_image]
  congr 1
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := hbij.surjOn hy.2
    refine ⟨q, ⟨?_, hq⟩, rfl⟩
    rw [connectedComponentIn_eq hy.1, ← connectedComponentIn_eq (hτA q hq)]
    exact mem_connectedComponentIn (hT hq)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨connectedComponentIn_eq hq.1 ▸ hτA q hq.2, hbij.mapsTo hq.2⟩

end FurtherTheorems.ZeroSurgery

end
