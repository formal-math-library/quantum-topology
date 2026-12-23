/-
Coordinates at a mark on all stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.Tangent.LiftCoordinate
import Canon.Lemmas.GromovWitten.Tangent.MarkCoordinate
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Mathlib.Topology.PartitionOfUnity

/-!
# Existence of coordinates at a mark

Averages of the coordinates given by charts, by a partition of unity of the moduli space, are
coordinates at a mark of all stable curves.

## Main definitions

* `GromovWitten.coordinateField`: the averages.

## Main results

* `GromovWitten.exists_isCoordinateField`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- Converging terms have converging averages by a partition of unity. -/
theorem tendsto_sum_partition {B T : Type*} [TopologicalSpace B] [Fintype T]
    (ρ : PartitionOfUnity T B univ) {b : ℕ → B} {b₀ : B} (hb : Tendsto b atTop (𝓝 b₀))
    {f : T → ℕ → ℂ} {l : T → ℂ} (hf : ∀ t, b₀ ∈ tsupport (ρ t) → Tendsto (f t) atTop (𝓝 (l t))) :
    Tendsto (fun k => ∑ t, (ρ t (b k) : ℂ) * f t k) atTop (𝓝 (∑ t, (ρ t b₀ : ℂ) * l t)) := by
  refine tendsto_finsetSum _ fun t _ => ?_
  by_cases h : b₀ ∈ tsupport (ρ t)
  · exact ((Complex.continuous_ofReal.comp (ρ t).continuous).continuousAt.tendsto.comp hb).mul
      (hf t h)
  · rw [image_eq_zero_of_notMem_tsupport h, Complex.ofReal_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with k hk
    rw [image_eq_zero_of_notMem_tsupport hk, Complex.ofReal_zero, zero_mul]

variable {g n d : ℕ} {T : Type*} [Fintype T]
  {c : T → OrbifoldChart d (StableNodalCurve.Moduli g n)} (K : ∀ t, CurveChart (c t))
  (ρ : PartitionOfUnity T (StableNodalCurve.Moduli g n) univ) (i : Fin n)

/-- The average of the coordinates at the mark `i` given by charts. -/
def coordinateField (C : StableNodalCurve g n) (y : C.carrier) : ℂ :=
  ∑ t, (ρ t (.mk C) : ℂ) * liftCoordinate (K t) i C y

/-- The points in the discs round the mark `i` of all lifts to the charts. -/
def coordinateDomain (C : StableNodalCurve g n) : Set C.carrier :=
  {y | ∀ t, .mk C ∈ tsupport (ρ t) → ∀ q : ChartLift (K t) C, q.InDisc i y}

variable {K ρ i} {C C' : StableNodalCurve g n}

/-- Isomorphisms respect the averages. -/
theorem markDeriv_coordinateField {e : Biholomorph C.carrier C'.carrier} (he : IsNodalIso C C' e)
    (y : C.carrier) :
    markDeriv i e (coordinateField K ρ i C y) = coordinateField K ρ i C' (e.toEquiv y) := by
  rw [coordinateField, coordinateField, map_sum, mk_eq_mk_iff.2 ⟨e, he⟩]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_eq_mul, map_smul, markDeriv_liftCoordinate he, smul_eq_mul]

/-- The averages are zero at the mark. -/
theorem coordinateField_mark (C : StableNodalCurve g n) :
    coordinateField K ρ i C (C.mark i) = 0 := by
  simp only [coordinateField, liftCoordinate, ChartLift.coord_mark, map_zero, finsum_zero, mul_zero,
    Finset.sum_const_zero]

section Subordinate

variable (hρ : ρ.IsSubordinate fun t => (c t).target)
include hρ

omit [Fintype T] in
/-- Lifts exist over the supports. -/
theorem nonempty_chartLift {t : T} (h : .mk C ∈ tsupport (ρ t)) : Nonempty (ChartLift (K t) C) :=
  ChartLift.nonempty_iff.2 (hρ t h)

omit [Fintype T] in
/-- Every curve has lifts. -/
theorem exists_nonempty_chartLift (C : StableNodalCurve g n) :
    ∃ t, Nonempty (ChartLift (K t) C) := by
  obtain ⟨t, ht⟩ := ρ.exists_pos (mem_univ (.mk C))
  exact ⟨t, nonempty_chartLift hρ (subset_tsupport _ ht.ne')⟩

/-- The average number of lifts is not zero. -/
theorem sum_card_chartLift_ne_zero :
    ∑ t, (ρ t (.mk C) : ℂ) * Nat.card (ChartLift (K t) C) ≠ 0 := by
  have h1 : ∑ t, ρ t (.mk C) = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ _)
  have h2 : ∑ t, ρ t (.mk C) ≤ ∑ t, ρ t (.mk C) * Nat.card (ChartLift (K t) C) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h : ρ t (.mk C) = 0
    · simp [h]
    have := nonempty_chartLift (K := K) hρ (subset_tsupport _ h)
    exact le_mul_of_one_le_right (ρ.nonneg t _) (by exact_mod_cast Nat.card_pos)
  rw [h1] at h2
  exact_mod_cast (one_pos.trans_le h2).ne'

variable {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {y : ∀ k, (D k).carrier} {x : C.carrier} {d' : ℕ}
  {c' : OrbifoldChart d' (StableNodalCurve.Moduli g n)} {X : CurveChart c'}
  {r : ∀ k, ChartLift X (D k)} {s : ChartLift X C}
  {H : ∀ k, (X.curve s.point).carrier → (X.curve (r k).point).carrier}

/-- **The averages are continuous** for converging curves with converging points near the mark. -/
theorem TendsToLift.tendsto_coordinateField (hr : TendsToLift h r s H) (hD : IsNearLimit C D h)
    (hy : TendsToPoint i h y x) (hx : x ∈ coordinateDomain K ρ i C) :
    Tendsto (fun k => (r k).frame i (coordinateField K ρ i (D k) (y k))) atTop
      (𝓝 (s.frame i (coordinateField K ρ i C x))) := by
  simp only [coordinateField, map_sum, ← smul_eq_mul, map_smul]
  exact tendsto_sum_partition ρ hD.tendsto_mk fun t ht =>
    hr.tendsto_liftCoordinate hD (nonempty_chartLift hρ ht) hy (hx t ht)

/-- Near the mark the averages are multiples of any coordinate. -/
theorem TendsToLift.tendsto_coordinateField_div (hr : TendsToLift h r s H) (hD : IsNearLimit C D h)
    (hy : TendsToMark i h y) (hne : ∀ k, y k ≠ (D k).mark i) :
    Tendsto (fun k => (r k).frame i (coordinateField K ρ i (D k) (y k)) / (r k).coord i (y k)) atTop
      (𝓝 (∑ t, (ρ t (.mk C) : ℂ) * Nat.card (ChartLift (K t) C))) := by
  simp only [coordinateField, map_sum, ← smul_eq_mul, map_smul, Finset.sum_div, smul_div_assoc]
  exact tendsto_sum_partition ρ hD.tendsto_mk fun t ht =>
    hr.tendsto_liftCoordinate_div hD (nonempty_chartLift hρ ht) hy hne

/-- **The averages are coordinates at the mark** of all stable curves. -/
theorem isCoordinateField_coordinateField :
    IsCoordinateField i (coordinateField K ρ i) (coordinateDomain K ρ i) where
  markDeriv_apply := markDeriv_coordinateField
  apply_mark := coordinateField_mark
  mark_mem _ _ _ q := q.inDisc_mark
  tendsto {C D h y x} hD hy hx := by
    obtain ⟨t, ht⟩ := exists_nonempty_chartLift (K := K) hρ C
    refine tendsto_of_strictMono fun φ hφ => ?_
    obtain ⟨ψ, hψ, r, s, H, hr⟩ := exists_tendsToLift (hD.comp hφ) ht.some
    exact ⟨ψ, hψ, (tangentBundle i).tendsto_total_mk (K t) ⟨s.mem_source,
      (K t).norm_param_lt _ s.mem_source⟩ hr.tendsto_point (fun k => (r k).isNodalIso) s.isNodalIso
      (tendsto_pi_nhds.2 fun _ => hr.tendsto_coordinateField hρ ((hD.comp hφ).comp hψ)
        ((hy.comp hφ).comp hψ) hx)⟩
  eventually_mem {C D h y} hD hy := by
    obtain ⟨t, ht⟩ := exists_nonempty_chartLift (K := K) hρ C
    refine .and (eventually_all.2 fun t => ?_) ?_
    · by_cases h : .mk C ∈ tsupport (ρ t)
      · exact (hy.eventually_inDisc hD (nonempty_chartLift hρ h)).mono fun k hk _ => hk
      · exact (hD.tendsto_mk.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)).mono
          fun k hk hk' => absurd hk' hk
    · by_contra hn
      obtain ⟨φ, hφ, hφn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
      simp only [Classical.not_imp] at hφn
      obtain ⟨ψ, hψ, r, s, H, hr⟩ := exists_tendsToLift (hD.comp hφ) ht.some
      have := hr.tendsto_coordinateField_div (K := K) hρ ((hD.comp hφ).comp hψ)
        ((hy.comp hφ).comp hψ) fun k => (hφn _).2
      simp only [(hφn _).1, map_zero, zero_div] at this
      exact sum_card_chartLift_ne_zero hρ (tendsto_nhds_unique tendsto_const_nhds this).symm
  hasDegreeOneAt C _ := by
    let ξ := (chartAt ℂ (C.mark i)).transHomeomorph
      (affineHomeomorph (-chartAt ℂ (C.mark i) (C.mark i)) one_ne_zero)
    have hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier :=
      transHomeomorph_affine_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) _ _
    have hm : C.mark i ∈ ξ.source := mem_chart_source ℂ (C.mark i)
    have h0 : ξ (C.mark i) = 0 := by
      change -chartAt ℂ (C.mark i) (C.mark i) + 1 * chartAt ℂ (C.mark i) (C.mark i) = 0
      ring
    refine ⟨ξ, hξ, hm, h0, ?_⟩
    have hd := fun t => hasDerivAt_liftCoordinate (K t) hξ hm h0
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun t _ =>
      (hd t).2.const_mul (ρ t (.mk C) : ℂ)
    have hne : ∑ t, (ρ t (.mk C) : ℂ) * (Nat.card (ChartLift (K t) C) * curveDeriv ξ.symm 0 1) ≠
        0 := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      have hξ' : ξ.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
        ⟨(contMDiffOn_symm_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp),
          (contMDiffOn_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp)⟩
      exact mul_ne_zero (sum_card_chartLift_ne_zero hρ) fun h => one_ne_zero (α := ℂ)
        (hξ'.mfderiv_injective (h0 ▸ ξ.map_source hm) (h.trans (map_zero _).symm))
    refine hasDegreeOneAt_of_hasFDerivAt (L := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne))
      (h1.hasFDerivAt.congr_fderiv (by ext; simp)) ?_ ?_
    · rw [show ξ.symm 0 = C.mark i from h0 ▸ ξ.left_inv hm, coordinateField_mark]
    · filter_upwards [eventually_all.2 fun t => (hd t).1] with z hz
      exact (DifferentiableAt.fun_sum fun t _ => (hz t).const_mul _).continuousAt

end Subordinate

/-- **Coordinates at a mark** of all stable curves exist. -/
theorem exists_isCoordinateField (hg : 2 < 2 * g + n) (i : Fin n) :
    ∃ ζ S, IsCoordinateField (g := g) i ζ S := by
  have := compactSpace_moduli g n
  have := t2Space g n
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun b : StableNodalCurve.Moduli g n => (curveAtlas hg b).target)
    (fun b => (curveAtlas hg b).isOpen_target) fun b _ => mem_iUnion.2 ⟨b, by
      have := (curveAtlas hg b).center_mem_target
      rwa [(isOrbifoldAtlas_curveAtlas hg).apply_zero] at this⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun t : T => (curveAtlas hg t).target) (fun t => (curveAtlas hg t).isOpen_target)
    (by simpa [iUnion_subtype] using hT)
  exact ⟨_, _, isCoordinateField_coordinateField (K := fun t : T => curveChart hg t) hρ⟩

end GromovWitten
