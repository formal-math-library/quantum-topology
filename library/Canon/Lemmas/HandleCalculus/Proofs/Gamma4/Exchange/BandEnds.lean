/-
From a band ball with both saddles at the middle to the two ends of an exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Exchange
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.BandPath
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Join

/-!
# A band ball splits both ways

A slab ball with both saddles at the middle lies on a path of slab balls moving them apart. This
path splits the pair, and at its two ends, straightened at levels outside the slab, the exchange
of the saddles carries values to values. Hence small times of opposite signs correspond.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.exists_slab_path`
* `HandleCalculus.Gamma4.exists_straight_band`
* `HandleCalculus.Gamma4.IsSplitting.exists_band_splitting`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Where two sets agree on an open set they have the same boundary. -/
theorem mem_frontier_congr {S T O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (h : ∀ p ∈ O, p ∈ S ↔ p ∈ T) {q : ℂ × ℝ} (hq : q ∈ O) :
    q ∈ frontier S ↔ q ∈ frontier T := by
  have e : S ∩ O = T ∩ O := ext fun p => ⟨fun hp => ⟨(h p hp.2).1 hp.1, hp.2⟩,
    fun hp => ⟨(h p hp.2).2 hp.1, hp.2⟩⟩
  have hS := Set.ext_iff.1 (frontier_inter_open_inter (s := S) hO) q
  have hT := Set.ext_iff.1 (frontier_inter_open_inter (s := T) hO) q
  simp only [mem_inter_iff, hq, and_true, e] at hS hT
  exact hS.symm.trans hT

/-- **Straightening away from a band**: a height-preserving isotopy resting in the band makes the
ball straight at regular levels farther than twice its width. -/
theorem exists_straight_band {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {G : Finset ℝ}
    (hreg : ∀ a ∈ G, IsRegularLevel (φ '' unitBall) a) {c δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ a ∈ G, 2 * δ ≤ |a - c|) :
    ∃ Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧
      (∀ s p, (Θ s p).2 = p.2) ∧ (∀ s p, |p.2 - c| ≤ δ → Θ s p = p) ∧
      IsStraight G (φ.trans (Θ 1) '' unitBall) := by
  obtain ⟨L, hL, hLi, hL0, hLz, -, ⟨r, hr, hst⟩, -⟩ :=
    exists_straight_family (IsDiffeoPath.const φ) fun _ _ => hreg
  set β : ℝ → ℝ := fun z => Real.smoothTransition (((z - c) ^ 2 - δ ^ 2) / (5 / 4 * δ ^ 2))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)
  have hβ0 : ∀ z, |z - c| ≤ δ → β z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    rw [← sq_abs (z - c)]
    nlinarith [abs_nonneg (z - c)]
  have hβ1 : ∀ z, 3 / 2 * δ ≤ |z - c| → β z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div (by positivity), ← sq_abs (z - c)]
    nlinarith
  have hsz : ∀ t p, ((L 0 t).symm p).2 = p.2 := fun t => symm_snd_of_height (hLz 0 t)
  let Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv :=
        { toFun := fun p => L 0 (s * β p.2) p
          invFun := fun p => (L 0 (s * β p.2)).symm p
          left_inv := fun p => by simp [hLz]
          right_inv := fun p => by simp [hsz] }
      contMDiff_toFun := (hL.comp (contDiff_const.prodMk
        ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_id))).contMDiff
      contMDiff_invFun := (hLi.comp (contDiff_const.prodMk
        ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_id))).contMDiff }
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 * β q.2.2 :=
    contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  refine ⟨Θ, ⟨hL.comp (contDiff_const.prodMk (hs.prodMk contDiff_snd)),
    hLi.comp (contDiff_const.prodMk (hs.prodMk contDiff_snd))⟩,
    fun p => by show L 0 (0 * β p.2) p = p; rw [zero_mul, hL0],
    fun s p => hLz 0 _ p,
    fun s p hp => by show L 0 (s * β p.2) p = p; rw [hβ0 _ hp, mul_zero, hL0],
    min r (δ / 2), lt_min hr (half_pos hδ), fun a ha x z hz => ?_⟩
  have key : ∀ z', |z' - a| ≤ δ / 2 → ((x, z') ∈ frontier (φ.trans (Θ 1) '' unitBall) ↔
      (x, z') ∈ frontier (L 0 1 '' (φ '' unitBall))) := fun z' hz' => by
    rw [image_trans, show frontier (Θ 1 '' (φ '' unitBall)) = Θ 1 '' frontier (φ '' unitBall) from
      ((Θ 1).toHomeomorph.image_frontier _).symm,
      show frontier (L 0 1 '' (φ '' unitBall)) = L 0 1 '' frontier (φ '' unitBall) from
      ((L 0 1).toHomeomorph.image_frontier _).symm]
    set q := (L 0 1).symm (x, z')
    have hq2 : q.2 = z' := hsz 1 _
    have h1 : L 0 1 q = (x, z') := (L 0 1).apply_symm_apply _
    have hb : β q.2 = 1 := hβ1 _ (by
      rw [hq2]
      have := abs_sub_le a z' c
      rw [abs_sub_comm a z'] at this
      linarith [hfar a ha])
    have h2 : Θ 1 q = (x, z') := by show L 0 (1 * β q.2) q = _; rw [one_mul, hb, h1]
    conv_lhs => rw [← h2]
    conv_rhs => rw [← h1]
    rw [(EquivLike.injective (Θ 1)).mem_set_image, (EquivLike.injective (L 0 1)).mem_set_image]
  rw [key z (hz.trans (min_le_right _ _)), key a (by simpa using (half_pos hδ).le)]
  exact hst 0 (left_mem_Icc.2 zero_le_one) a ha x z (hz.trans (min_le_left _ _))

namespace SaddlePair

variable {X : SaddlePair}

/-- Two units or more from the middle the model does not see where the saddles are. -/
theorem slabFun_eq_of_far (X : SaddlePair) {a a' b b' : ℝ} (ha : |a| ≤ 3 / 2) (ha' : |a'| ≤ 3 / 2)
    (hb : |b| ≤ 3 / 2) (hb' : |b'| ≤ 3 / 2) {p : ℂ × ℝ} (hp : 2 ≤ |X.relHeight p|) :
    X.slabFun a a' p = X.slabFun b b' p := by
  have key : ∀ {u v : ℝ}, |u| ≤ 3 / 2 → |v| ≤ 3 / 2 →
      saddleWeight (X.relHeight p - u) = saddleWeight (X.relHeight p - v) := fun {u v} hu hv => by
    rw [abs_le] at hu hv
    rcases le_abs.1 hp with h | h
    · rw [saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
    · rw [saddleWeight_of_le (by linarith), saddleWeight_of_le (by linarith)]
  simp only [slabFun, key ha hb, key ha' hb']

/-- The slab functions of saddles moving linearly are smooth together. -/
theorem contDiff_slabFun_linear (X : SaddlePair) (a a' b b' : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) =>
      X.slabFun (a + q.1 * (b - a)) (a' + q.1 * (b' - a')) q.2 := by
  have hw : ∀ e f : ℝ, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) =>
      saddleWeight (X.relHeight q.2 - (e + q.1 * (f - e))) := fun e f =>
    contDiff_saddleWeight.comp ((X.contDiff_relHeight.comp contDiff_snd).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const)))
  have hv : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have h0 := contDiff_const (c := X.factor 0).mul ((X.contDiff_chartBump 0).comp hv)
  have h1 := contDiff_const (c := X.factor 1).mul ((X.contDiff_chartBump 1).comp hv)
  exact contDiff_const.mul (((X.contDiff_planeFun.comp hv).add ((hw a b).mul h0)).add
    ((hw a' b').neg.mul h1))

/-- **Moving the saddles of a slab ball.** -/
theorem IsSlabBall.exists_slab_path {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hpos : IsPositive φ)
    (hu : 0 < X.unit) {a a' b b' : ℝ} (ha : |a| ≤ 3 / 2) (ha' : |a'| ≤ 3 / 2) (hb : |b| ≤ 3 / 2)
    (hb' : |b'| ≤ 3 / 2) (hB : X.IsSlabBall 5 a a' (φ '' unitBall)) :
    ∃ Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Q ∧ Q 0 = φ ∧ (∀ t, IsPositive (Q t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, X.IsSlabBall 5 (a + s * (b - a)) (a' + s * (b' - a')) (Q s '' unitBall) ∧
        (∀ p, 2 ≤ |X.relHeight p| → (p ∈ Q s '' unitBall ↔ p ∈ φ '' unitBall)) ∧
        ∀ z τ, IsTangency (Q s '' unitBall) z τ → 5 ≤ |X.relHeight z| →
          IsTangency (φ '' unitBall) z τ := by
  have hbd : ∀ {e f : ℝ}, |e| ≤ 3 / 2 → |f| ≤ 3 / 2 → ∀ s ∈ Icc (0 : ℝ) 1,
      |e + s * (f - e)| ≤ 3 / 2 := fun he hf s hs => by
    rw [abs_le] at he hf ⊢
    constructor <;> nlinarith [hs.1, hs.2]
  have hcov : ∀ {p : ℂ × ℝ}, |p.2 - X.level| ≤ 4 * X.unit ↔ |X.relHeight p| ≤ 4 := fun {p} => by
    rw [X.abs_sub_level, abs_of_pos hu, mul_le_mul_iff_left₀ hu]
  have hsign : ∀ p : ℂ × ℝ, |X.relHeight p| ≤ 4 →
      (X.slabFun a a' p = 0 ↔ ballFun φ p = 0) ∧ (X.slabFun a a' p < 0 ↔ ballFun φ p < 0) := by
    intro p hp
    have h0 : X.slabFun a a' p = 0 ↔ ballFun φ p = 0 := by
      rw [← hB.mem_frontier_iff (by linarith : |X.relHeight p| < 5), frontier_image_unitBall]
      rfl
    have h1 : X.slabFun a a' p ≤ 0 ↔ ballFun φ p ≤ 0 := by
      rw [← hB.2 p (by linarith), image_unitBall_eq]
      rfl
    exact ⟨h0, by rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h1, ne_eq, ne_eq, h0]⟩
  set K : Set (ℂ × ℝ) := ({v | X.planeFun v = 0} ∪
    (X.chart 0 '' closedBall 0 1 ∪ X.chart 1 '' closedBall 0 1)) ×ˢ
    Icc (X.level - 4 * X.unit) (X.level + 4 * X.unit)
  have hKc : IsCompact K := (X.isCompact_planeZeros.union
    (((isCompact_closedBall _ _).image (X.chart 0).continuous).union
      ((isCompact_closedBall _ _).image (X.chart 1).continuous))).prod isCompact_Icc
  have hzero : ∀ e f : ℝ, ∀ p : ℂ × ℝ, |p.2 - X.level| ≤ 4 * X.unit → X.slabFun e f p = 0 →
      p ∈ K := fun e f p hp h0 => by
    have hI := abs_le.1 hp
    refine ⟨?_, by constructor <;> linarith⟩
    by_contra hmem
    simp only [mem_union, not_or] at hmem
    rw [slabFun, X.sectionFun_of_notMem hmem.2.1 hmem.2.2] at h0
    exact hmem.1 ((mul_eq_zero.1 h0).resolve_left X.side_ne_zero)
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, |p.2 - X.level| ≤ 4 * X.unit →
      4 * X.unit / 2 ≤ |p.2 - X.level| →
      (X.slabFun (a + s * (b - a)) (a' + s * (b' - a')) p = 0 ↔ ballFun φ p = 0) ∧
        (X.slabFun (a + s * (b - a)) (a' + s * (b' - a')) p < 0 ↔ ballFun φ p < 0) :=
    fun s hs p hp hp' => by
      rw [X.slabFun_eq_of_far (hbd ha hb s hs) (hbd ha' hb' s hs) ha ha' (by
        rw [X.abs_sub_level, abs_of_pos hu] at hp'
        nlinarith)]
      exact hsign p (hcov.1 hp)
  have hstart : ∀ p : ℂ × ℝ, |p.2 - X.level| ≤ 4 * X.unit →
      (X.slabFun (a + 0 * (b - a)) (a' + 0 * (b' - a')) p = 0 ↔ ballFun φ p = 0) ∧
        (X.slabFun (a + 0 * (b - a)) (a' + 0 * (b' - a')) p < 0 ↔ ballFun φ p < 0) := fun p hp => by
    rw [zero_mul, zero_mul, add_zero, add_zero]
    exact hsign p (hcov.1 hp)
  have hreg : ∀ e f : ℝ, ∀ p : ℂ × ℝ, X.slabFun e f p = 0 →
      fderiv ℝ (fun y => X.slabFun e f y) p ≠ 0 := fun e f p h0 =>
    X.fderiv_slabFun_ne_zero (r := e) (r' := f) h0
  obtain ⟨Q, hQ, hQ0, hQpos, hQs⟩ := exists_band_path (φ := φ) (c := X.level) (ε := 4 * X.unit)
    (H := fun q => X.slabFun (a + q.1 * (b - a)) (a' + q.1 * (b' - a')) q.2) (K := K) hpos
    (by positivity) (X.contDiff_slabFun_linear a a' b b') hKc (fun s _ p => hzero _ _ p)
    hedge hstart (fun s _ p _ => hreg (a + s * (b - a)) (a' + s * (b' - a')) p)
  refine ⟨Q, hQ, hQ0, hQpos, fun s hs => ?_⟩
  obtain ⟨hin, hout, htan⟩ := hQs s hs
  have hfar : ∀ p, 2 ≤ |X.relHeight p| → (p ∈ Q s '' unitBall ↔ p ∈ φ '' unitBall) :=
    fun p hp => hout p (by rw [X.abs_sub_level, abs_of_pos hu]; nlinarith)
  refine ⟨⟨⟨Q s, hQpos s, rfl⟩, fun p hp => ?_⟩, hfar, fun z τ hz hz5 => (htan z τ hz).2 (by
    rw [X.abs_sub_level, abs_of_pos hu]; nlinarith)⟩
  rcases le_or_gt |X.relHeight p| 4 with h | h
  · exact hin p (hcov.2 h)
  · rw [hfar p (by linarith), hB.2 p hp,
      X.slabFun_eq_of_far ha ha' (hbd ha hb s hs) (hbd ha' hb' s hs) (by linarith)]

end SaddlePair

namespace IsSplitting

variable {X : SaddlePair} {Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {G : Finset ℝ} {η : ℝ}

/-- **The splitting through a band ball.** -/
theorem exists_band_splitting
    (h : IsSplitting Ω G η X.level (X.chart 0 0, X.level) (X.chart 1 0, X.level))
    (hxt : ∃ τ > 0, IsTangency (Ω 0 '' unitBall) (X.chart 0 0, X.level) τ)
    (hyt : ∃ τ < 0, IsTangency (Ω 0 '' unitBall) (X.chart 1 0, X.level) τ)
    (hside : 0 < X.side) (hu : 0 < X.unit) (hunit : 10 * X.unit ≤ η)
    (hconn : X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0))
    {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hpos : Gamma4.IsPositive φ)
    (hB : X.IsSlabBall 5 0 0 (φ '' unitBall))
    (hsub : ∀ z τ, IsTangency (φ '' unitBall) z τ →
      ∃ τ', IsTangency (Ω 0 '' unitBall) z τ' ∧ 0 < τ' * τ) :
    ∃ Q, IsSplitting Q G η X.level (X.chart 0 0, X.level) (X.chart 1 0, X.level) ∧
      MarkingEquiv φ (Q 0) ∧ ∃ w > 0, ∀ u ∈ Ioo 0 w, SameValue (Q u) (Q (-u)) := by
  classical
  obtain ⟨E, hE, hE0, hEpos, hEs⟩ := hB.exists_slab_path hpos hu (b := 3 / 2) (b' := -(3 / 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hE1, hE1out, hE1tan⟩ := hEs 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨R, hR, hR0, hRpos, hRs⟩ := SaddlePair.IsSlabBall.exists_slab_path (hEpos 1) hu
    (b := -(3 / 2)) (b' := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (show X.IsSlabBall 5 (3 / 2) (-(3 / 2)) (E 1 '' unitBall) by simpa using hE1)
  have hRball : ∀ s ∈ Icc (0 : ℝ) 1,
      X.IsSlabBall 5 (3 / 2 - 3 * s) (-(3 / 2) + 3 * s) (R s '' unitBall) := fun s hs => by
    convert (hRs s hs).1 using 2 <;> ring
  have hRout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 2 ≤ |X.relHeight p| →
      (p ∈ R s '' unitBall ↔ p ∈ φ '' unitBall) := fun s hs p hp =>
    ((hRs s hs).2.1 p hp).trans (hE1out p hp)
  -- the tangencies along the path
  have hcls : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z τ, IsTangency (R s '' unitBall) z τ →
      (z = (X.chart 0 0, X.level + X.unit * (3 / 2 - 3 * s)) ∧ 0 < τ) ∨
      (z = (X.chart 1 0, X.level - X.unit * (3 / 2 - 3 * s)) ∧ τ < 0) ∨
      ∃ τ', IsTangency (Ω 0 '' unitBall) z τ' ∧ 0 < τ' * τ ∧ 2 * η ≤ |z.2 - X.level| := by
    intro s hs z τ hz
    rcases lt_or_ge |X.relHeight z| 5 with hz5 | hz5
    · have e : z.2 = X.level + X.unit * X.relHeight z := by
        rw [SaddlePair.relHeight, mul_div_cancel₀ _ X.unit_ne_zero]
        ring
      rcases (hRball s hs).isTangency_cases hz5 hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨Prod.ext h1 (by rw [e, h2]),
          (mul_pos_iff_of_pos_left (_root_.mul_pos hside hu)).1 h3⟩
      · refine .inr (.inl ⟨Prod.ext h1 (by rw [e, h2]; ring), ?_⟩)
        exact neg_of_mul_neg_right h3 (_root_.mul_pos hside hu).le
    · obtain ⟨τ', hz', hτ⟩ := hsub z τ (hE1tan z τ ((hRs s hs).2.2 z τ hz hz5) hz5)
      refine .inr (.inr ⟨τ', hz', hτ, h.two_mul_le_mid z τ' hz' fun e => ?_⟩)
      simp [SaddlePair.relHeight, e] at hz5
      linarith
  set Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => R (1 / 2 - u / (3 * X.unit))
  have hQ : IsDiffeoPath Q := hR.reparam (contDiff_const.sub (contDiff_id.div_const _))
  set w := 3 / 2 * X.unit
  have hw : 0 < w := by positivity
  have htime : ∀ u, |u| ≤ w → 1 / 2 - u / (3 * X.unit) ∈ Icc (0 : ℝ) 1 := fun u hu' => by
    have e : |u / (3 * X.unit)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * X.unit), div_le_iff₀ (by positivity)]
      simp only [w] at hu'
      linarith
    rw [abs_le] at e
    constructor <;> linarith
  have hheight : ∀ u, X.unit * (3 / 2 - 3 * (1 / 2 - u / (3 * X.unit))) = u := fun u => by
    field_simp
    ring
  have hsplit : ∀ u, |u| ≤ w → ∀ z τ, IsTangency (Q u '' unitBall) z τ →
      (z = (X.chart 0 0, X.level + u) ∧ 0 < τ) ∨ (z = (X.chart 1 0, X.level - u) ∧ τ < 0) ∨
      ∃ τ', IsTangency (Ω 0 '' unitBall) z τ' ∧ 0 < τ' * τ ∧ 2 * η ≤ |z.2 - X.level| :=
    fun u hu' z τ hz => by
      have := hcls _ (htime u hu') z τ hz
      rwa [hheight u] at this
  have hQ0 : IsSplitting Q G η X.level (X.chart 0 0, X.level) (X.chart 1 0, X.level) := by
    refine h.congr hQ (fun _ => hRpos _) (fun z τ hz => ?_) ?_
    · obtain ⟨τx, hτx, hx⟩ := hxt
      obtain ⟨τy, hτy, hy⟩ := hyt
      rcases hsplit 0 (by rw [abs_zero]; exact hw.le) z τ hz with
        ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨τ', hz', hτ, -⟩
      · exact ⟨τx, by simpa using hx, _root_.mul_pos hτx hτ⟩
      · exact ⟨τy, by simpa using hy, mul_pos_of_neg_of_neg hτy hτ⟩
      · exact ⟨τ', hz', hτ⟩
    · filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hw]
        with u hu' z τ hz hzc
      rcases hsplit u hu'.le z τ hz with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨τ', -, -, hfar⟩
      · exact .inl ⟨hτ, rfl⟩
      · exact .inr ⟨hτ, rfl⟩
      · linarith [h.margin.pos]
  have hvQ : ∀ u, |u| ≤ w → u ≠ 0 → IsValid (insert X.level G) (Q u '' unitBall) := by
    intro u hu' hu0
    have huη : |u| < η := by
      simp only [w] at hu'
      linarith
    refine h.isValid_of_near hu0 huη fun z τ hz => ?_
    obtain ⟨τx, hτx, hx⟩ := hxt
    obtain ⟨τy, hτy, hy⟩ := hyt
    rcases hsplit u hu' z τ hz with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨τ', hz', hτ, hfar⟩
    · exact ⟨_, τx, hx, _root_.mul_pos hτx hτ, by simpa using huη,
        fun _ => ⟨fun _ => rfl, fun hn => absurd hτ hn.not_gt⟩⟩
    · exact ⟨_, τy, hy, mul_pos_of_neg_of_neg hτy hτ, by simpa using huη,
        fun _ => ⟨fun hp => absurd hτ hp.not_gt, fun _ => rfl⟩⟩
    · refine ⟨z, τ', hz', hτ, by simpa using h.margin.pos, fun e => ?_⟩
      rw [e, sub_self, abs_zero] at hfar
      linarith [h.margin.pos]
  -- straighten away from the band
  have hQw : Q w = R 0 := by
    show R _ = R 0
    congr 1
    simp only [w]
    field_simp
    ring
  have hQnw : Q (-w) = R 1 := by
    show R _ = R 1
    congr 1
    simp only [w]
    field_simp
    ring
  have hv0 : IsValid (insert X.level G) (R 0 '' unitBall) :=
    hQw ▸ hvQ w (abs_of_pos hw).le hw.ne'
  have hv1 : IsValid (insert X.level G) (R 1 '' unitBall) :=
    hQnw ▸ hvQ (-w) (by rw [abs_neg, abs_of_pos hw]) (neg_ne_zero.2 hw.ne')
  obtain ⟨Θ, hΘ, hΘ0, hΘz, hΘfix, hst⟩ := exists_straight_band (φ := R 0) (G := G)
    (c := X.level) (δ := 5 * X.unit) (fun a ha => hv0.1 a (Finset.mem_insert_of_mem ha))
    (by positivity) (fun a ha => by linarith [h.gap_mid a ha])
  set S : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s => (R s).trans (Θ 1)
  have hS : IsDiffeoPath S := hR.trans_const _
  have hΘpos : Gamma4.IsPositive (Θ 1) := isPositive_of_path_refl hΘ hΘ0 1
  have hmemS : ∀ s p, |X.relHeight p| ≤ 5 → (p ∈ S s '' unitBall ↔ p ∈ R s '' unitBall) := by
    intro s p hp
    have e : Θ 1 p = p := hΘfix 1 p (by rw [X.abs_sub_level, abs_of_pos hu]; nlinarith)
    rw [image_trans]
    conv_lhs => rw [← e]
    exact (EquivLike.injective (Θ 1)).mem_set_image
  have hSband : ∀ s ∈ Icc (0 : ℝ) 1,
      X.IsBandBall (3 / 2 - 3 * s) (-(3 / 2) + 3 * s) (S s '' unitBall) := fun s hs =>
    ⟨⟨S s, (hRpos s).trans hΘpos, rfl⟩, fun p hp => (hmemS s p (by linarith)).trans
      ((hRball s hs).2 p (by linarith))⟩
  have hSout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 4 < |X.relHeight p| →
      (p ∈ S s '' unitBall ↔ p ∈ S 0 '' unitBall) := fun s hs p hp => by
    have hq : 2 ≤ |X.relHeight ((Θ 1).symm p)| := by
      rw [SaddlePair.relHeight, symm_snd_of_height (hΘz 1)]
      exact le_trans (by norm_num) hp.le
    have key : ∀ t, p ∈ S t '' unitBall ↔ (Θ 1).symm p ∈ R t '' unitBall := fun t => by
      rw [image_trans]
      conv_lhs => rw [← (Θ 1).apply_symm_apply p]
      exact (EquivLike.injective (Θ 1)).mem_set_image
    rw [key, key, hRout s hs _ hq, hRout 0 (left_mem_Icc.2 zero_le_one) _ hq]
  set A := X.levels ∪ G
  have hA : ∀ a ∈ A, a ∈ X.levels ∨ 4 < |(a - X.level) / X.unit| := fun a ha =>
    (Finset.mem_union.1 ha).imp_right fun ha => by
      rw [abs_div, abs_of_pos hu, lt_div_iff₀ hu]
      linarith [h.gap_mid a ha]
  have hS0b : X.IsSlabBall 4 (3 / 2) (-(3 / 2)) (S 0 '' unitBall) :=
    X.isBandBall_iff.1 (by simpa using hSband 0 (left_mem_Icc.2 zero_le_one))
  have hS1b : X.IsSlabBall 4 (-(3 / 2)) (-(-(3 / 2))) (S 1 '' unitBall) := by
    have := hSband 1 (right_mem_Icc.2 zero_le_one)
    norm_num at this ⊢
    exact this
  have hband : ∀ a ∈ A, a ∈ X.levels → a ∈ X.bandLevels := fun a _ =>
    fun ha => Finset.mem_union_left _ ha
  have hvA : ∀ {s : ℝ} {r : ℝ}, (r = 3 / 2 ∨ r = -(3 / 2)) →
      IsValid (insert X.level G) (R s '' unitBall) → X.IsSlabBall 4 r (-r) (S s '' unitBall) →
      IsValid A (S s '' unitBall) := fun hr hv hb => by
    refine IsValid.of_subset (A := insert X.level G) (by rw [image_trans]; exact hv.image (hΘz 1))
      (Finset.insert_subset (Finset.mem_union_left _ (by simp [SaddlePair.levels]))
        Finset.subset_union_right) fun a ha hna => hb.isRegularLevel_band hr
      (hband a ha ((Finset.mem_union.1 ha).resolve_right fun hG =>
        hna (Finset.mem_insert_of_mem hG)))
  have hvA0 := hvA (.inl rfl) hv0 hS0b
  have hvA1 := hvA (.inr rfl) hv1 hS1b
  obtain ⟨e, he, hG0⟩ := hst
  have hs0 : IsStraight A (S 0 '' unitBall) := ⟨min e (X.unit / 4), lt_min he (by positivity),
    fun a ha x z hz => by
      rcases Finset.mem_union.1 ha with ha' | ha'
      · exact hS0b.frontier_iff_band (.inl rfl) (hband a ha ha') x
          (by rw [abs_of_pos hu]; exact hz.trans (min_le_right _ _))
      · exact hG0 a ha' x z (hz.trans (min_le_left _ _))⟩
  have hs1 : IsStraight A (S 1 '' unitBall) := ⟨min e (X.unit / 4), lt_min he (by positivity),
    fun a ha x z hz => by
      rcases Finset.mem_union.1 ha with ha' | ha'
      · exact hS1b.frontier_iff_band (.inr rfl) (hband a ha ha') x
          (by rw [abs_of_pos hu]; exact hz.trans (min_le_right _ _))
      · have hfr : ∀ z', |z' - a| ≤ X.unit / 4 →
            ((x, z') ∈ frontier (S 1 '' unitBall) ↔ (x, z') ∈ frontier (S 0 '' unitBall)) :=
          fun z' hz' => mem_frontier_congr
            (isOpen_lt continuous_const X.contDiff_relHeight.continuous.abs)
            (fun p hp => hSout 1 (right_mem_Icc.2 zero_le_one) p hp) (by
              show 4 < |(z' - X.level) / X.unit|
              rw [abs_div, abs_of_pos hu, lt_div_iff₀ hu]
              have := abs_sub_le a z' X.level
              rw [abs_sub_comm a z'] at this
              linarith [h.gap_mid a ha'])
        rw [hfr z (hz.trans (min_le_right _ _)),
          hfr a (by simpa using div_nonneg hu.le zero_le_four)]
        exact hG0 a ha' x z (hz.trans (min_le_left _ _))⟩
  have hball : ∀ s, IsBall (S s '' unitBall) := fun s => ⟨S s, (hRpos s).trans hΘpos, rfl⟩
  obtain ⟨χ, -, hχ⟩ := exists_isValue (hball 0) hs0 hvA0.isAdmissible
  obtain ⟨χ', -, hχ'⟩ := exists_isValue (hball 1) hs1 hvA1.isAdmissible
  have hSS : SameValue (S 0) (S 1) :=
    SameValue.of_value ((hRpos 0).trans hΘpos) ((hRpos 1).trans hΘpos) hvA0 hvA1
      (hχ.isValueOn hvA0 hs0) (hχ'.isValueOn hvA1 hs1)
      (X.markingEquiv_exchange hconn hS hSband hSout Finset.subset_union_left hA hs0 hvA0
        hχ hχ')
  have hends : SameValue (Q w) (Q (-w)) := by
    rw [hQw, hQnw]
    exact ((SameValue.of_height (hRpos 0) hΘ hΘ0 hΘz hv0).trans hSS ((hRpos 0).trans hΘpos)
      hvA0).trans (SameValue.of_height (hRpos 1) hΘ hΘ0 hΘz hv1).symm ((hRpos 1).trans hΘpos) hvA1
  refine ⟨Q, hQ0, ?_, w, hw, fun u hu' => ?_⟩
  · have h01 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 ∧ t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith [ht.1], by linarith [ht.2]⟩
    have := markingEquiv_of_paths (Φ := fun t => E (1 - t)) (Ψ := fun t => R (t / 2))
      (hE.reparam (contDiff_const.sub contDiff_id)) (hR.reparam (contDiff_id.div_const 2))
      (fun t ht => Set.ext fun p => by
        obtain ⟨hb1, ho1, -⟩ := hEs _ (h01 t ht).1
        rcases le_or_gt |X.relHeight p| 5 with hp | hp
        · rw [hb1.2 p hp, (hRball _ (h01 t ht).2).2 p hp]
          ring_nf
        · rw [ho1 p (by linarith), hRout _ (h01 t ht).2 p (by linarith)])
      (by rw [sub_zero, zero_div, hR0]; exact .refl _)
    rw [sub_self, hE0] at this
    simpa [Q] using this
  · -- move to the ends through valid levels
    have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → SameValue (Q (s * u)) (Q (s * w)) := fun s hs => by
      have hP := SameValue.of_path (P := fun t => Q (s * (u + t * (w - u)))) (A := insert X.level G)
        (hQ.reparam (contDiff_const.mul (contDiff_const.add (contDiff_id.mul contDiff_const))))
        (fun t => hRpos _) fun t ht => by
          have h1 : 0 < u + t * (w - u) := by nlinarith [hu'.1, hu'.2, ht.1]
          have h2 : u + t * (w - u) ≤ w := by nlinarith [hu'.1, hu'.2, ht.2]
          refine hvQ _ ?_ ?_
          · rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;>
              rwa [abs_of_pos h1]
          · rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, ne_eq, neg_eq_zero] <;>
              exact h1.ne'
      simpa using hP
    have h1 := key 1 (.inl rfl)
    have h2 := key (-1) (.inr rfl)
    simp only [one_mul, neg_one_mul] at h1 h2
    exact (h1.trans hends (hRpos _) (hvQ w (abs_of_pos hw).le hw.ne')).trans h2.symm (hRpos _)
      (hvQ (-w) (by rw [abs_neg, abs_of_pos hw]) (neg_ne_zero.2 hw.ne'))

end IsSplitting

end HandleCalculus.Gamma4

end
