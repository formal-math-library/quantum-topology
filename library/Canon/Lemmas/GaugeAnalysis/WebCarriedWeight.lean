/-
The weights of a cylinder datum carried along its loops by the transports of a family.
-/
import Canon.Lemmas.GaugeAnalysis.WebValueDerivative

/-!
# Weights carried along the loops

In a family of transports the weights of the loops, carried by transport, change like sections of
the adjoint bundle, are skew and smooth.  Their pairings with a one-form, summed over the loops,
agree at the times `t` and `t + 2π` near the base disc, by the invariance of the function of the
datum.

## Main definitions

* `GaugeAnalysis.HolonomyFamily.weight`: the carried weights.

## Main results

* `GaugeAnalysis.HolonomyFamily.contDiffAt_weight`: they are smooth.
* `GaugeAnalysis.HolonomyFamily.sum_loopPairing_add_two_pi`: the pairings agree near the base disc.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace FrameSystem

variable {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  {F : FrameSystem n I M ι 𝔸} {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M} {a b : ℝ}
  {u : ℝ → ι → Coord n → 𝔸}

omit [IsManifold I ∞ M] in
/-- Transport only sees the curve over its times. -/
theorem IsTransport.congr_curve (hu : F.IsTransport α c a b u) {c' : ℝ → M}
    (h : EqOn c' c (Icc a b)) : F.IsTransport α c' a b u := by
  refine ⟨fun t ht => by simpa only [h ht] using hu.1 t ht, fun a' b' j γ ha hb hγ hl => ?_⟩
  exact hu.2 a' b' j γ ha hb hγ fun t ht =>
    ⟨(hl t ht).1, (hl t ht).2.trans (h (Icc_subset_Icc ha hb ht))⟩

omit [IsManifold I ∞ M] in
/-- Transport along a periodic curve shifts by a period. -/
theorem IsTransport.comp_add (hu : F.IsTransport α c a b u) {T : ℝ}
    (hT : Function.Periodic c T) :
    F.IsTransport α c (a - T) (b - T) fun t => u (t + T) := by
  refine ⟨fun t ht j k y hy z hz hj hk => hu.1 (t + T)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ j k y hy z hz (hj.trans (hT t).symm)
      (hk.trans (hT t).symm), fun a' b' j γ ha hb hγ hl => ?_⟩
  have hm : ∀ {r}, r ∈ Icc (a' + T) (b' + T) → r - T ∈ Icc a' b' := fun hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨hc, hd⟩ := hu.2 (a' + T) (b' + T) j (fun r => γ (r - T)) (by linarith) (by linarith)
    (hγ.comp (contDiff_id.sub contDiff_const).contDiffOn fun r hr => hm hr) fun r hr =>
      ⟨(hl _ (hm hr)).1, (hl _ (hm hr)).2.trans (hT.sub_eq r)⟩
  refine ⟨(hc.comp (continuous_add_const T).continuousOn fun s hs => ?_).congr fun s _ => by
    simp, fun t ht => ?_⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have h := (hd (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t T
    simpa [deriv_comp_sub_const] using h

end FrameSystem

variable {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {Z : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : CylinderDatum A U w}
  {L : SpinLift P (U \ (S ∪ w))} {Bf : Z → FrameOneForm A}

namespace HolonomyFamily

variable {z₀ : Z} {y₀ : EuclideanSpace ℝ (Fin 2)} (h : HolonomyFamily D L Bf z₀ y₀)

/-- The weight of the `k`-th loop at a parameter, carried to a time on the loop through a point. -/
def weight (k : Fin D.l) (z : Z) (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : A.Index)
    (x : Coord n) : End3 :=
  carriedWeight (h.transport k (z, p.2) p.1) (loopWeight D k (h.pair (z, p.2))) i x

/-- The carried weight is skew. -/
theorem star_weight (k : Fin D.l) (z : Z) (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : A.Index)
    (x : Coord n) : star (h.weight k z p i x) = -h.weight k z p i x := by
  simp [weight, carriedWeight, star_mul, star_loopWeight, mul_assoc]

/-- The carried weight changes with the frame like a section of the adjoint bundle. -/
theorem weight_change (k : Fin D.l) {z : Z} {p : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hz : (z, p.2) ∈ h.dom) (ht : p.1 ∈ Icc h.a h.b) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (hix : A.chart i x = D.q k p.1 p.2) (hjy : A.chart j y = D.q k p.1 p.2) :
    h.weight k z p j y =
      P.transition i j x y * h.weight k z p i x * star (P.transition i j x y) := by
  simp only [weight, carriedWeight]
  rw [((h.isFamily k).1 _ hz).1.1 p.1 ht i j x hx y hy hix hjy, star_mul]
  simp only [mul_assoc]
  rfl

/-- The carried weight is smooth in parameter, time and point, in smooth lifts. -/
theorem contDiffAt_weight (k : Fin D.l) {i : A.Index}
    {δ : Z × (ℝ × EuclideanSpace ℝ (Fin 2)) → Coord n}
    {r₀ : Z × (ℝ × EuclideanSpace ℝ (Fin 2))} (ht : r₀.2.1 ∈ Ioo h.a h.b)
    (hr : (r₀.1, r₀.2.2) ∈ h.dom) (hδ : ContDiffAt ℝ ∞ δ r₀)
    (hl : ∀ᶠ r in 𝓝 r₀, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = D.q k r.2.1 r.2.2) :
    ContDiffAt ℝ ∞ (fun r => h.weight k r.1 r.2 i (δ r)) r₀ := by
  set e : ℝ × (Z × EuclideanSpace ℝ (Fin 2)) → Z × (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun p => (p.2.1, (p.1, p.2.2)) with hedef
  have he : ContDiff ℝ ∞ e :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  have hu := (h.isFamily k).2 i (δ ∘ e) r₀.2.1 (r₀.1, r₀.2.2) ht hr
    (hδ.comp (r₀.2.1, (r₀.1, r₀.2.2)) he.contDiffAt)
    ((he.continuous.tendsto' (r₀.2.1, (r₀.1, r₀.2.2)) r₀ rfl).eventually hl)
  have hu' : ContDiffAt ℝ ∞ (fun r : Z × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      h.transport k (r.1, r.2.2) r.2.1 i (δ r)) r₀ :=
    (hu.comp r₀ (f := fun r => (r.2.1, (r.1, r.2.2)))
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd)))
  have hW : ContDiffAt ℝ ∞ (fun r : Z × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      loopWeight D k (h.pair (r.1, r.2.2))) r₀ :=
    (contDiff_loopWeight D k).contDiffAt.comp r₀
      ((h.contDiffOn_pair.contDiffAt (h.isOpen_dom.mem_nhds hr)).comp r₀
        (contDiffAt_fst.prodMk contDiffAt_snd.snd))
  simp only [weight, carriedWeight]
  exact (hu'.mul hW).mul ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp r₀ hu')

variable (hBc : ∀ z, P.IsConnection (Bf z))

include hBc in
/-- The holonomies of a marked loop in the lift lie over those of rotations. -/
theorem liftsRotation_pair {k : Fin D.l} (hk : D.marked k = true)
    {x : Z × EuclideanSpace ℝ (Fin 2)} (hx : x ∈ h.dom) :
    LiftsRotation (h.spin k x) (h.rot k x) := by
  obtain ⟨hp, hbp⟩ := h.piece_mem x hx ⟨k, hk⟩
  obtain ⟨g, hg, hg0, hg1⟩ := (isSpinHolonomy_iff hp).1 ((h.isSpin k x hx).1 hk)
  rw [← hg1]
  exact liftsRotation_transport L (hBc x.1) (contMDiff_loop D k x.2)
    (fun r _ => marked_mem D hk (h.norm_lt x hx).le r)
    (((h.isFamily k).1 x hx).1.mono h.a_neg.le h.lt_b.le) hg hbp (h.chart_base x hx k)
    (h.transport_base k x hx) hg0 (q := ⟨h.piece, hp⟩) ⟨Real.two_pi_pos.le, le_rfl⟩ hbp
    ((h.chart_base x hx k).trans (loop_closed D k x.2).symm)

include hBc in
/-- **The summed pairings agree at `t` and `t + 2π` near the base disc.** -/
theorem sum_loopPairing_add_two_pi {z : Z} {y : EuclideanSpace ℝ (Fin 2)} (hz : (z, y) ∈ h.dom)
    {b : FrameOneForm A} (hb : P.IsOneForm b) {η : ℝ}
    (hη : ∀ k k' t, |t| ≤ η → D.q k t y = D.q k' t y) {t : ℝ} (ht : |t| < η)
    (hta : h.a ≤ t) (htb : t + 2 * Real.pi ≤ h.b) :
    ∑ k, loopPairing (fun r => D.q k r y) (h.weight k z (t + 2 * Real.pi, y)) b
        (t + 2 * Real.pi) =
      ∑ k, loopPairing (fun r => D.q k r y) (h.weight k z (t, y)) b t := by
  rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
  · simp
  have h2π := Real.two_pi_pos
  have hy : ‖y‖ ≤ 1 := (h.norm_lt _ hz).le
  obtain ⟨i, x, hx, hix⟩ := exists_isRegularPoint A (D.regular_q k₀ t y hy)
  obtain ⟨δ, hδ, hev⟩ := (rotationFrames P).exists_curveLift (contMDiff_loop D k₀ y) hx hix
  obtain ⟨hδr, hδc⟩ := hev.self_of_nhds
  have hevk : ∀ k, ∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = D.q k r y :=
    fun k => by
      filter_upwards [hev, (continuous_abs.tendsto t).eventually (eventually_le_nhds ht)] with r
        hr hr'
      exact ⟨hr.1, hr.2.trans (hη k₀ k r hr')⟩
  set δ' : ℝ → Coord n := fun r => δ (r - 2 * Real.pi)
  have hδ' : ContDiffAt ℝ 1 δ' (t + 2 * Real.pi) := by
    refine ContDiffAt.comp _ ?_ (contDiffAt_id.sub contDiffAt_const)
    simpa using hδ
  have hper : ∀ k, Function.Periodic (fun r => D.q k r y) (2 * Real.pi) := fun k =>
    D.periodic_q k y
  have hev' : ∀ k, ∀ᶠ r in 𝓝 (t + 2 * Real.pi),
      A.IsRegularPoint i (δ' r) ∧ A.chart i (δ' r) = D.q k r y := fun k => by
    have := ((continuous_sub_right (2 * Real.pi)).tendsto' (t + 2 * Real.pi) t (by ring)).eventually
      (hevk k)
    filter_upwards [this] with r hr
    exact ⟨hr.1, hr.2.trans ((hper k).sub_eq r)⟩
  set u := h.transport k₀ (z, y) t i (δ t) with hu_def
  -- the transports of the loops near the base disc
  set a' := min t 0
  set b' := max t 0
  have ha' : h.a ≤ a' := le_min hta h.a_neg.le
  have hb' : b' + 2 * Real.pi ≤ h.b := by
    rcases le_total t 0 with h0 | h0 <;> simp only [b', max_eq_right, max_eq_left, h0] <;>
      linarith [h.lt_b]
  have hsmall : ∀ r ∈ Icc a' b', |r| ≤ η := fun r hr => by
    rw [abs_le]
    have := abs_lt.1 ht
    constructor <;>
      linarith [le_min this.1.le (by linarith : -η ≤ (0 : ℝ)),
        max_le this.2.le (by linarith : (0 : ℝ) ≤ η), hr.1, hr.2]
  have h0m : (0 : ℝ) ∈ Icc a' b' := ⟨min_le_right _ _, le_max_right _ _⟩
  have htm : t ∈ Icc a' b' := ⟨min_le_left _ _, le_max_left _ _⟩
  have hcov : ∀ r ∈ Icc a' b', ∃ j, ∃ x ∈ (rotationFrames P).dom j,
      (rotationFrames P).chart j x = D.q k₀ r y := fun r _ =>
    exists_isRegularPoint A (D.regular_q k₀ r y hy)
  have hα := isPotential_formPotential (hBc z)
  have hk0 := (((h.isFamily k₀).1 _ hz).1.mono (b' := b') ha' (by linarith))
  have hbase := h.regular_base _ hz
  have hone : star (h.transport k₀ (z, y) 0 h.piece.1 (h.base y)) *
      h.transport k₀ (z, y) 0 h.piece.1 (h.base y) = 1 := by
    rw [h.transport_base k₀ _ hz, star_one, one_mul]
  have hsame : ∀ k, h.transport k (z, y) t i (δ t) = u ∧
      h.transport k (z, y) (t + 2 * Real.pi) i (δ t) = u * h.rot k (z, y) := fun k => by
    have hk : (rotationFrames P).IsTransport (formPotential (Bf z)) (fun r => D.q k₀ r y) a' b'
        (h.transport k (z, y)) :=
      (((h.isFamily k).1 _ hz).1.mono (b' := b') ha' (by linarith)).congr_curve
        fun r hr => hη k₀ k r (hsmall r hr)
    have hk' : (rotationFrames P).IsTransport (formPotential (Bf z)) (fun r => D.q k₀ r y) a' b'
        fun r => h.transport k (z, y) (r + 2 * Real.pi) :=
      ((((h.isFamily k).1 _ hz).1.comp_add (hper k)).mono (a' := a') (b' := b') (by linarith)
        (by linarith)).congr_curve fun r hr => hη k₀ k r (hsmall r hr)
    constructor
    · rw [hk0.eq_mul hk hα (contMDiff_loop D k₀ y) hcov h0m htm hbase hδr (h.chart_base _ hz k₀)
        hδc hone, h.transport_base k₀ _ hz, h.transport_base k _ hz, star_one, one_mul, mul_one]
    · rw [hk0.eq_mul hk' hα (contMDiff_loop D k₀ y) hcov h0m htm hbase hδr (h.chart_base _ hz k₀)
        hδc hone, h.transport_base k₀ _ hz, star_one, one_mul, zero_add]
      rfl
  set β := formPotential b i (δ t) (deriv δ t) with hβdef
  have hβ : star (star u * β * u) = -(star u * β * u) := by
    simp only [β, star_mul, star_star, star_formPotential hb, neg_mul, mul_neg, mul_assoc]
  have hleft : ∀ k, loopPairing (fun r => D.q k r y) (h.weight k z (t, y)) b t =
      loopFunctional D k (h.pair (z, y)) (star u * β * u) := fun k => by
    rw [loopPairing_eq hb (fun i' j x' z' hx' hz' hix' hjz =>
      h.weight_change k (p := (t, y)) hz ⟨hta, by linarith⟩ hx' hz' hix' hjz) hδ (hevk k)]
    simp only [weight, carriedWeight, (hsame k).1, innerEnd_conj_swap]
    exact innerEnd_loopWeight D k _ hβ
  have hright : ∀ k, loopPairing (fun r => D.q k r y) (h.weight k z (t + 2 * Real.pi, y)) b
      (t + 2 * Real.pi) = loopFunctional D k (h.pair (z, y))
        (star (h.rot k (z, y)) * (star u * β * u) * h.rot k (z, y)) := fun k => by
    rw [loopPairing_eq hb (fun i' j x' z' hx' hz' hix' hjz =>
      h.weight_change k (p := (t + 2 * Real.pi, y)) hz ⟨by linarith, htb⟩ hx' hz' hix' hjz) hδ'
      (hev' k)]
    have hd : deriv δ' (t + 2 * Real.pi) = deriv δ t := by
      rw [deriv_comp_sub_const, add_sub_cancel_right]
    simp only [hd, δ', add_sub_cancel_right]
    simp only [weight, carriedWeight, (hsame k).2, innerEnd_conj_swap]
    rw [show star (u * h.rot k (z, y)) * formPotential b i (δ t) (deriv δ t) *
        (u * h.rot k (z, y)) = star (h.rot k (z, y)) * (star u * β * u) * h.rot k (z, y) by
      simp only [star_mul, mul_assoc, β]]
    exact innerEnd_loopWeight D k _ (by
      simp only [star_mul, star_star, β, star_formPotential hb, neg_mul, mul_neg, mul_assoc])
  simp only [hleft, hright]
  have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
  refine sum_loopFunctional_conj D (fun k => mul_eq_one_comm.1 ?_)
    (fun k hk => h.liftsRotation_pair hBc hk hz) (fun k hk => (h.isSpin k _ hz).2 hk) hβ
  have hu := (((h.isFamily k).1 _ hz).1.mono h.a_neg.le h.lt_b.le)
  change star (h.rot k (z, y)) * h.rot k (z, y) = 1
  rw [rot, hu.star_mul_eq hu hα (contMDiff_loop D k y)
    (fun r _ => exists_isRegularPoint A (D.regular_q k r y hy)) ⟨h2π.le, le_rfl⟩ ⟨le_rfl, h2π.le⟩
    hbase hbase ((h.chart_base _ hz k).trans (loop_closed D k y).symm) (h.chart_base _ hz k),
    h.transport_base k _ hz, star_one, one_mul]

end HolonomyFamily

end GaugeAnalysis

end
