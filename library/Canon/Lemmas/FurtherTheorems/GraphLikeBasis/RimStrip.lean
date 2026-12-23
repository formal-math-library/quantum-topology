/-
The strip of a thickened surface swept out by the collar over a banded point.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularBand
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.StatementNotions.Manifold.ArcCoordinates

/-!
# The strip over a banded point

A bicollar of a surface in a thickened surface, horizontal near the level zero, sweeps out over a
banded point of level zero a strip at level zero.  With the interval continued a little at both ends
on the level zero, the strip is an embedded rectangle of the surface beneath.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsRimStrip ρ β γ ε`: the strip over the arc `γ`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_levelArc`: the interval continued on a level.
* `FurtherTheorems.GraphLikeBasis.exists_rimStrip`: the strip.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An open set of the line that contains the interval `[-1, 1]` contains a longer interval. -/
theorem exists_abs_lt_of_isOpen {U : Set ℝ} (hU : IsOpen U) (h : Icc (-1) 1 ⊆ U) :
    ∃ ε > 0, ∀ t : ℝ, |t| < 1 + ε → t ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  refine ⟨ε, hε, fun t ht => hεU (Metric.mem_thickening_iff.2 ⟨max (-1) (min 1 t),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rw [Real.dist_eq, abs_lt]
  rcases max_cases (-1) (min 1 t) with h | h <;> rcases min_cases 1 t with h' | h' <;>
    constructor <;> linarith

/-- **The interval continued on a level.**  The interval of a banded point on which a smooth
function with the regular value zero vanishes is part of a smooth arc on which it vanishes, longer
at both ends, along which another function increases. -/
theorem exists_levelArc {S : ExtendedSurface} (P : BandedPoints S) (i : Fin P.count)
    {v : S.surface.carrier → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ y, v y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) v y ≠ 0)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, v (P.interval i t) = 0) :
    ∃ (γ : ℝ → S.surface.carrier) (ℓ : S.surface.carrier → ℝ) (ε : ℝ), 0 < ε ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ℓ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, γ t = P.interval i t) ∧
      ∀ t, |t| < 1 + ε → v (γ t) = 0 ∧ 0 < deriv (fun t => ℓ (γ t)) t := by
  obtain ⟨E, hE, -, -, -, hEt⟩ := FurtherNotions.PointAction.exists_intervalCharts P
  set γ₀ : ℝ → S.surface.carrier := fun t => E i !₂[t, 0] with hγ₀
  have hγ₀s : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ₀ := by
    refine (hE i).contMDiff.comp (ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_))
    fin_cases j
    exacts [contDiff_id, contDiff_const]
  obtain ⟨δ, hδ, -, hδreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hv (c := 0)
    one_pos (isClosed_Icc.preimage hv.continuous).isCompact hreg
  obtain ⟨Θ, hΘ, hΘ0, -, -, hΘv, -⟩ := Manifold.exists_flow_of_regular_band hv (a := -δ) (b := δ)
    (by linarith) fun y hy => hδreg y (by rw [sub_zero]; exact abs_le.2 hy)
  obtain ⟨ℓ, hℓ, hℓt⟩ := StatementNotions.exists_arc_parameter (P.contMDiffOn_interval i)
    (P.mfderivWithin_interval_ne_zero i)
    fun t ht t' ht' h => (P.interval_injective i i t ht t' ht' h).2
  set γ : ℝ → S.surface.carrier := fun t => Θ (-v (γ₀ t)) (γ₀ t) with hγ
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := hΘ.comp ((hv.comp hγ₀s).neg.prodMk hγ₀s)
  have hγt : ∀ t ∈ Icc (-1 : ℝ) 1, γ t = P.interval i t := fun t ht => by
    show Θ (-v (E i !₂[t, 0])) (E i !₂[t, 0]) = _
    rw [hEt i t ht, h0 t ht, neg_zero, hΘ0]
  have hℓγ : ContDiff ℝ ∞ fun t => ℓ (γ t) := (hℓ.comp hγs).contDiff
  obtain ⟨ε, hε, hU⟩ := exists_abs_lt_of_isOpen (U := {t | |v (γ₀ t)| < δ ∧
      0 < deriv (fun t => ℓ (γ t)) t}) ((isOpen_lt (hv.comp hγ₀s).continuous.abs
        continuous_const).inter (isOpen_lt continuous_const (hℓγ.continuous_deriv (by simp))))
    fun t ht => by
      refine ⟨by simpa [hγ₀, hEt i t ht, h0 t ht] using hδ, ?_⟩
      have h1 : HasDerivWithinAt (fun t => ℓ (γ t)) 1 (Icc (-1) 1) t :=
        (hasDerivWithinAt_id t _).congr (fun u hu => by rw [hγt u hu, hℓt u hu, id])
          (by rw [hγt t ht, hℓt t ht, id])
      rw [(uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht).eq_deriv _
        ((hℓγ.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt) h1]
      exact one_pos
  refine ⟨γ, ℓ, ε, hε, hγs, hℓ, hγt, fun t ht => ⟨?_, (hU t ht).2⟩⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (hU t ht).1
  show v (Θ (-v (γ₀ t)) (γ₀ t)) = 0
  rw [hΘv _ _ ⟨h1.le, h2.le⟩ (by rw [add_neg_cancel]; constructor <;> linarith), add_neg_cancel]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {S : ExtendedSurface} {β : ℝ × S.surface.carrier → F × ℝ} {δ : ℝ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The level of the points of the bottom of a bicollar which is horizontal near the level zero is a
function with the regular value zero. -/
theorem mfderiv_level_ne_zero (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × S.surface.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p)
    (hβv : ∀ p : ℝ × S.surface.carrier, |(β (0, p.2)).2| < δ → (β p).2 = (β (0, p.2)).2)
    {y : S.surface.carrier} (hy : (β (0, y)).2 = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (β (0, y)).2) y ≠ 0 := by
  have h0 := hβ (0, y) (by simpa using hδ)
  have hb : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β (0, y) := fun y =>
    (hβ (0, y) (by simpa using hδ)).contMDiffAt
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y => (β (0, y)).2 := fun y =>
    contMDiffAt_snd.comp y ((hb y).comp y (contMDiffAt_const.prodMk contMDiffAt_id))
  intro h
  have he : (fun p => (β p).2) =ᶠ[𝓝 (0, y)] (fun y => (β (0, y)).2) ∘ Prod.snd := by
    filter_upwards [((hv.continuous.comp continuous_snd).abs.continuousAt
      (x := ((0 : ℝ), y))).eventually_lt continuousAt_const (by simpa [hy] using hδ)] with p hp
    exact hβv p hp
  have h1 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp (0, y) (hv.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
    show (fun p => (β p).2) = Prod.snd ∘ β from rfl,
    mfderiv_comp (0, y) mdifferentiableAt_snd (h0.mdifferentiableAt (by simp)), mfderiv_snd] at h1
  obtain ⟨w, hw⟩ := (h0.mfderivToContinuousLinearEquiv (by simp)).surjective
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have h2 := DFunLike.congr_fun h1 w
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β (0, y) w =
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := hw
  have h4 : (1 : ℝ) = 0 := by
    refine Eq.trans ?_ (h2.trans (DFunLike.congr_fun h _))
    exact (congrArg Prod.snd h3).symm
  exact one_ne_zero h4

/-- The lines of `β` over the arc `γ` sweep out a **strip at level zero**, a plane of the surface in
which they cross the levels of `ρ`, from the rim `ρ = 0`. -/
structure IsRimStrip (ρ : F → ℝ) (β : ℝ × S.surface.carrier → F × ℝ) (γ : ℝ → S.surface.carrier)
    (ε : ℝ) : Prop where
  /-- The strip has a width. -/
  pos : 0 < ε
  /-- The arc is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ
  /-- The arc is simple. -/
  injOn : InjOn γ {t | |t| < 1 + ε}
  /-- The strip lies at level zero. -/
  level : ∀ t s, |t| < 1 + ε → |s| < ε → (β (s, γ t)).2 = 0
  /-- The arc lies over the rim. -/
  eq_zero : ∀ t, |t| < 1 + ε → ρ (β (0, γ t)).1 = 0
  /-- The strip is immersed. -/
  isLocalDiffeomorphAt : ∀ q : ℝ × ℝ, |q.1| < 1 + ε → |q.2| < ε →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => (β (q.2, γ q.1)).1) q
  /-- The function grows along the lines. -/
  deriv_pos : ∀ q : ℝ × ℝ, |q.1| < 1 + ε → |q.2| < ε → 0 < deriv (fun s => ρ (β (s, γ q.1)).1) q.2

omit [T2Space F] in
/-- **The strip over a banded point.**  A bicollar which is horizontal near the level zero sweeps
out over a banded point of level zero a strip at level zero, a plane of the surface in which the
lines cross the levels of `ρ`. -/
theorem exists_rimStrip {ρ : F → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ0 : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × S.surface.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p)
    (hβv : ∀ p : ℝ × S.surface.carrier, |(β (0, p.2)).2| < δ → (β p).2 = (β (0, p.2)).2)
    (hβρ : ∀ p : ℝ × S.surface.carrier, |p.1| < δ → ((β p).2 ^ 2 ≤ ρ (β p).1 ↔ 0 ≤ p.1))
    (P : BandedPoints S) (i : Fin P.count)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, (β (0, P.interval i t)).2 = 0) :
    ∃ (γ : ℝ → S.surface.carrier) (ε : ℝ), ε ≤ δ ∧ IsRimStrip ρ β γ ε ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, γ t = P.interval i t := by
  have hb : ∀ p : ℝ × S.surface.carrier, |p.1| < δ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p := fun p hp =>
    (hβ p hp).contMDiffAt
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y => (β (0, y)).2 := fun y =>
    contMDiffAt_snd.comp y ((hb (0, y) (by simpa using hδ)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))
  obtain ⟨γ, ℓ, ε, hε, hγ, hℓ, hγt, hγv⟩ := exists_levelArc P i hv
    (fun y hy => mfderiv_level_ne_zero hδ hβ hβv hy) h0
  have hγi : InjOn γ {t | |t| < 1 + ε} := by
    have h1 : StrictMonoOn (fun t => ℓ (γ t)) {t | |t| < 1 + ε} := by
      rw [show {t : ℝ | |t| < 1 + ε} = Ioo (-(1 + ε)) (1 + ε) from
        ext fun t => show |t| < 1 + ε ↔ _ from abs_lt]
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hℓ.comp hγ).continuous.continuousOn
        fun t ht => (hγv t ?_).2
      rw [interior_Ioo] at ht
      exact abs_lt.2 ht
    exact fun t ht t' ht' h => h1.injOn ht ht' (congrArg ℓ h)
  set X : ℝ × ℝ → F := fun q => (β (q.2, γ q.1)).1 with hX
  have hXβ : ∀ q : ℝ × ℝ, |q.1| < 1 + ε → β (q.2, γ q.1) = (X q, 0) := fun q hq =>
    Prod.ext rfl ((hβv (q.2, γ q.1) (by simpa [(hγv _ hq).1] using hδ)).trans (hγv _ hq).1)
  set m : ℝ × ℝ → ℝ × S.surface.carrier := fun q => (q.2, γ q.1) with hm
  have hms : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ m :=
    contDiff_snd.contMDiff.prodMk (hγ.comp contDiff_fst.contMDiff)
  have hXs : ∀ q : ℝ × ℝ, |q.2| < δ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X q := fun q hq =>
    contMDiffAt_fst.comp q ((hb (m q) hq).comp q (hms q))
  have hXl : ∀ q : ℝ × ℝ, |q.1| < 1 + ε → |q.2| < δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X q := fun q hq hq' => by
    have hD : ∀ w : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) X q w = 0 → w = 0 := fun w hw => by
      have h1 : β ∘ m =ᶠ[𝓝 q] fun q => (X q, (0 : ℝ)) := by
        filter_upwards [(continuous_fst.abs.continuousAt (x := q)).eventually_lt continuousAt_const
          hq] with q' hq' using hXβ q' hq'
      have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ))
      rw [mfderiv_comp q ((hβ (m q) hq').mdifferentiableAt (by simp))
        (hms.mdifferentiableAt (by simp)), mfderiv_prodMk ((hXs q hq').mdifferentiableAt (by simp))
          mdifferentiableAt_const] at h2
      have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) m q w = 0 := by
        refine ((hβ (m q) hq').mfderivToContinuousLinearEquiv (by simp)).injective
          ((DFunLike.congr_fun h2 w).trans (Eq.trans ?_ (map_zero _).symm))
        exact Prod.ext hw (by rw [mfderiv_const]; rfl)
      have h4 : ∀ f : ℝ × S.surface.carrier → ℝ,
          MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) f (m q) →
          fderiv ℝ (f ∘ m) q w = 0 := fun f hf => by
        rw [← mfderiv_eq_fderiv, mfderiv_comp q hf (hms.mdifferentiableAt (by simp))]
        exact (congrArg (fun z => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) f (m q) z) h3).trans
          (map_zero _)
      have h5 : w.2 = 0 := by
        have := h4 Prod.fst mdifferentiableAt_fst
        rwa [show Prod.fst ∘ m = Prod.snd from rfl, fderiv_snd] at this
      have h6 : w.1 * deriv (fun t => ℓ (γ t)) q.1 = 0 := by
        have h7 : HasDerivAt (fun t => ℓ (γ t)) _ q.1 :=
          ((hℓ.comp hγ).contDiff.differentiable (by simp) q.1).hasDerivAt
        have h8 := h4 (ℓ ∘ Prod.snd) ((hℓ.comp contMDiff_snd).mdifferentiableAt (by simp))
        rw [show (ℓ ∘ Prod.snd) ∘ m = (fun t => ℓ (γ t)) ∘ Prod.fst from rfl,
          (h7.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))).fderiv] at h8
        exact (mul_comm _ _).trans h8
      exact Prod.ext ((mul_eq_zero.1 h6).resolve_right (hγv _ hq).2.ne') h5
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) X q
    have hDi : Injective D := (injective_iff_map_eq_zero D).2 hD
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ⟨hDi,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
          (by simp)).1 hDi⟩
    filter_upwards [(continuous_snd.abs.continuousAt (x := q)).eventually_lt continuousAt_const
      hq'] with q' hq' using hXs q' hq'
  have hr : ∀ q : ℝ × ℝ, |q.1| < 1 + ε → |q.2| < δ → (0 ≤ ρ (X q) ↔ 0 ≤ q.2) := fun q hq hq' => by
    have h1 := hβρ (m q) hq'
    rw [show β (m q) = (X q, 0) from hXβ q hq] at h1
    simpa using h1
  have hRs : ∀ q : ℝ × ℝ, |q.2| < δ → ContDiffAt ℝ ∞ (fun q => ρ (X q)) q := fun q hq =>
    ((hρ _).comp q (hXs q hq)).contDiffAt
  have hsd : ∀ t s : ℝ, |s| < δ → HasDerivAt (fun s => ρ (X (t, s)))
      (fderiv ℝ (fun q => ρ (X q)) (t, s) (0, 1)) s := fun t s hs =>
    ((hRs (t, s) hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have hr0 : ∀ t, |t| < 1 + ε → ρ (X (t, 0)) = 0 := fun t ht => by
    refine le_antisymm (not_lt.1 fun h => ?_) ((hr (t, 0) ht (by simpa using hδ)).2 le_rfl)
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((((hsd t 0 (by simpa using hδ)).continuousAt.eventually
      (lt_mem_nhds h)).and (continuousAt_id.abs.eventually_lt continuousAt_const
        (by simpa using hδ))).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    exact absurd ((hr (t, s) ht h2).1 h1.le) (not_le.2 h3)
  have hpos : ∀ t, |t| < 1 + ε → 0 < fderiv ℝ (fun q => ρ (X q)) (t, 0) (0, 1) := fun t ht => by
    have hδ' : |((t, 0) : ℝ × ℝ).2| < δ := by simpa using hδ
    refine lt_of_le_of_ne ?_ fun h => ?_
    · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hsd t 0 hδ')).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) fun s (hs : 0 < s) => hs.ne')) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuousAt_id.abs.eventually_lt continuousAt_const hδ')] with s hs hs'
      rw [slope_def_field, hr0 t ht, sub_zero, sub_zero]
      exact div_nonneg ((hr (t, s) ht hs').2 (le_of_lt hs)) (le_of_lt hs)
    · have h1 : fderiv ℝ (fun q => ρ (X q)) (t, 0) (1, 0) = 0 := by
        have h2 : HasDerivAt (fun s => ρ (X (s, 0)))
            (fderiv ℝ (fun q => ρ (X q)) (t, 0) (1, 0)) t :=
          ((hRs (t, 0) hδ').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun s => (s, (0 : ℝ))) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))
        refine h2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const ht] with s hs
        exact hr0 s hs
      have h4 : ∀ w : ℝ × ℝ, fderiv ℝ (fun q => ρ (X q)) (t, 0) w = 0 := fun w => by
        rw [show w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
          map_smul, map_smul, h1, ← h, smul_zero, smul_zero, add_zero]
      refine hρ0 (X (t, 0)) (hr0 t ht) (ContinuousLinearMap.ext fun z => ?_)
      obtain ⟨w, rfl⟩ := ((hXl (t, 0) ht hδ').mfderivToContinuousLinearEquiv (by simp)).surjective z
      have h3 := mfderiv_comp (t, 0) (hρ.mdifferentiableAt (by simp))
        ((hXs (t, 0) hδ').mdifferentiableAt (by simp))
      rw [← mfderiv_eq_fderiv] at h4
      exact (DFunLike.congr_fun h3 w).symm.trans (h4 w)
  have hO : IsOpen ({q : ℝ × ℝ | |q.2| < δ} ∩
      (fun q => fderiv ℝ (fun q => ρ (X q)) q (0, 1)) ⁻¹' Ioi 0) :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => ?_)
      (isOpen_lt continuous_snd.abs continuous_const) isOpen_Ioi
  · obtain ⟨u, v, hu, hv', hKu, h0v, huv⟩ := generalized_tube_lemma
      (s := Icc (-(1 + ε / 2)) (1 + ε / 2)) isCompact_Icc (t := {(0 : ℝ)}) isCompact_singleton hO
      (by
        rintro ⟨t, s⟩ ⟨ht, rfl : s = 0⟩
        exact ⟨by simpa using hδ, hpos t ((abs_le.2 ht).trans_lt (by linarith))⟩)
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1 hv' 0 (h0v rfl)
    have h1 : min (ε / 2) (min δ δ') ≤ ε / 2 := min_le_left _ _
    have h2 : min (ε / 2) (min δ δ') ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : min (ε / 2) (min δ δ') ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : ∀ {t : ℝ}, |t| < 1 + min (ε / 2) (min δ δ') → |t| < 1 + ε := fun ht =>
      ht.trans_le (by linarith)
    refine ⟨γ, _, h2, ⟨lt_min (half_pos hε) (lt_min hδ hδ'), hγ, hγi.mono fun t ht => h4 ht,
      fun t s ht _ => congrArg Prod.snd (hXβ (t, s) (h4 ht)), fun t ht => hr0 t (h4 ht),
      fun q hq hq' => hXl q (h4 hq) (hq'.trans_le h2), fun q hq hq' => ?_⟩, hγt⟩
    have h5 := (huv ⟨hKu (abs_le.1 (hq.le.trans (by linarith))), hball (by
      simpa using hq'.trans_le h3)⟩ : q ∈ _)
    rw [(hsd q.1 q.2 h5.1).deriv]
    exact h5.2
  · exact (((hRs q hq).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt

end FurtherTheorems.GraphLikeBasis
