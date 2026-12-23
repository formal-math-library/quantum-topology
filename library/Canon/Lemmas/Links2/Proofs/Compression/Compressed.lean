/-
Compression of a surface in a chart of fixed size.
-/
import Canon.Lemmas.Covering.EquivariantChart
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight
import Canon.Published2.Compression

/-!
# Compression of a surface in a chart of fixed size

`Canon.IsCompressionChart S e` describes a disc in the interior of a three-manifold with rim in the
surface `S` by a chart `e` with the fixed domain `B × (-1, 1)`, where `B` is the open disc of radius
two, and `Canon.compressed S e` is the surface after the compression, with two curved discs.  The
official `Published2.Compression.IsThickenedDisc` leaves the domain of the chart free, and
`Published2.Compression.surgery` attaches two flat discs.

## Main results

* `Published2.Links.Compression.isCompressionChart_iff`: compression charts are the official
  thickened discs in the interior of the manifold whose chart has the fixed domain.
* `Published2.Links.Compression.exists_isotopy_surgery`: the compressed surface and the result of
  the official surgery are isotopic inside the chart.
* `Published2.Links.Compression.exists_cutHomeomorph`: up to the final map of this isotopy,
  `Canon.IsCompressionChart.cutHomeomorph` maps the surface without the rim to the result of surgery
  without the two centres and changes nothing outside the thickened disc.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace Published2.Links.Compression

open Canon

section Bend

/-- A monotone map of the line that sends the heights up to `3/4` to zero and fixes those from `7/8`
on. -/
private def squash (t : ℝ) : ℝ :=
  min (max t 0) (max 0 (7 * t - 21 / 4)) + max (min t 0) (min 0 (7 * t + 21 / 4))

private theorem continuous_squash : Continuous squash := by
  unfold squash
  fun_prop

private theorem monotone_squash : Monotone squash := by
  intro s t h
  unfold squash
  gcongr

private theorem squash_of_le {t : ℝ} (h : |t| ≤ 3 / 4) : squash t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [squash, max_eq_left (show 7 * t - 21 / 4 ≤ 0 by linarith),
    min_eq_left (show 0 ≤ 7 * t + 21 / 4 by linarith), min_eq_right (le_max_right t 0),
    max_eq_right (min_le_right t 0), add_zero]

private theorem squash_of_ge {t : ℝ} (h : 7 / 8 ≤ |t|) : squash t = t := by
  rcases le_abs.1 h with h | h
  · rw [squash, max_eq_left (show 0 ≤ t by linarith),
      max_eq_right (show 0 ≤ 7 * t - 21 / 4 by linarith), min_eq_left (by linarith),
      min_eq_right (show 0 ≤ t by linarith), min_eq_left (by linarith), max_self, add_zero]
  · rw [squash, max_eq_right (show t ≤ 0 by linarith),
      max_eq_left (show 7 * t - 21 / 4 ≤ 0 by linarith), min_self,
      min_eq_left (show t ≤ 0 by linarith), min_eq_right (show 7 * t + 21 / 4 ≤ 0 by linarith),
      max_eq_left (by linarith), zero_add]

private theorem abs_squash_sub_le (t : ℝ) : |squash t - t| ≤ 2 := by
  rcases le_or_gt (7 / 8) |t| with h | h
  · simp [squash_of_ge h]
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    have h3 := monotone_squash h1.le
    have h4 := monotone_squash h2.le
    rw [squash_of_ge (t := -(7 / 8)) (by norm_num)] at h3
    rw [squash_of_ge (t := 7 / 8) (by norm_num)] at h4
    rw [abs_le]
    constructor <;> linarith

/-- The part of its height that each point of the flat disc at height `3/4` loses when the disc is
bent into a disc of the compressed surface. -/
private def drop (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - 4 / 3 * compressionHeight (min 1 (‖y‖ ^ 2))

private theorem min_mem (y : EuclideanSpace ℝ (Fin 2)) : min 1 (‖y‖ ^ 2) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩

private theorem continuous_drop : Continuous drop :=
  continuous_const.sub (continuous_const.mul
    (compressionHeight.continuousOn.comp_continuous (by fun_prop) min_mem))

private theorem drop_of_ge {y : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ ‖y‖) : drop y = 0 := by
  rw [drop, min_eq_left (by nlinarith), compressionHeight.apply_one]
  norm_num

private theorem mul_drop_mem (u : unitInterval) (y : EuclideanSpace ℝ (Fin 2)) :
    u * drop y ∈ Ico (0 : ℝ) 1 := by
  have h1 := (compressionHeight.spec (min_mem y)).1.2
  have h2 := compressionHeight.pos (min_mem y)
  have h3 : 0 ≤ drop y ∧ drop y < 1 := by
    unfold drop
    constructor <;> linarith
  exact ⟨mul_nonneg u.2.1 h3.1, by nlinarith [u.2.1, u.2.2]⟩

/-- The height to which the isotopy that bends the flat discs moves a point. -/
private def bend (u : unitInterval) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (1 - u * drop p.1) * p.2 + u * drop p.1 * squash p.2

private theorem continuous_bend :
    Continuous fun q : unitInterval × (EuclideanSpace ℝ (Fin 2) × ℝ) => bend q.1 q.2 := by
  have h1 := continuous_squash
  have h2 := continuous_drop
  unfold bend
  fun_prop

private theorem strictMono_bend (u : unitInterval) (y : EuclideanSpace ℝ (Fin 2)) :
    StrictMono fun t => bend u (y, t) :=
  fun s t h => by
    obtain ⟨h1, h2⟩ := mul_drop_mem u y
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.2 h2))
      (mul_le_mul_of_nonneg_left (monotone_squash h.le) h1)

private theorem bend_of_ge (u : unitInterval) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : 1 ≤ ‖p.1‖ ∨ 7 / 8 ≤ |p.2|) : bend u p = p.2 := by
  rcases h with h | h
  · simp [bend, drop_of_ge h]
  · rw [bend, squash_of_ge h]
    ring

private theorem bend_zero (p : EuclideanSpace ℝ (Fin 2) × ℝ) : bend 0 p = p.2 := by
  simp [bend]

private theorem bend_one {y : EuclideanSpace ℝ (Fin 2)} (h : ‖y‖ ≤ 1) :
    bend 1 (y, 3 / 4) = compressionHeight (‖y‖ ^ 2) ∧
      bend 1 (y, -(3 / 4)) = -compressionHeight (‖y‖ ^ 2) := by
  have h1 : squash (3 / 4) = 0 := squash_of_le (by norm_num)
  have h2 : squash (-(3 / 4)) = 0 := squash_of_le (by norm_num)
  have h3 : min 1 (‖y‖ ^ 2) = ‖y‖ ^ 2 := min_eq_right (by nlinarith [norm_nonneg y])
  simp only [bend, drop, h1, h2, h3, Set.Icc.coe_one]
  constructor <;> ring

/-- The isotopy carries the flat surface to the compressed one. -/
private theorem sq_norm_eq_bend_iff {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    ‖p.1‖ ^ 2 = compressionProfile (bend 1 p) ↔
      ‖p.1‖ = 1 ∧ 3 / 4 ≤ |p.2| ∨ ‖p.1‖ ≤ 1 ∧ |p.2| = 3 / 4 := by
  rw [sq_norm_eq_compressionProfile_iff, abs_eq (by norm_num)]
  refine or_congr (and_congr_right fun h => by rw [bend_of_ge 1 (.inl h.ge)])
    (and_congr_right fun h => ?_)
  obtain ⟨h1, h2⟩ := bend_one h
  rw [← h2, ← h1]
  exact or_congr (strictMono_bend 1 p.1).injective.eq_iff (strictMono_bend 1 p.1).injective.eq_iff

/-- The isotopy of `ℝ² × ℝ` that bends the flat discs. -/
private theorem exists_bend (u : unitInterval) :
    ∃ h : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ,
      ∀ p, h p = (p.1, bend u p) :=
  StatementNotions.StateSurfaceGuts.exists_homeomorph_of_strictMono
    (continuous_bend.comp (Continuous.prodMk_right u)) (strictMono_bend u) fun y =>
      StatementNotions.StateSurfaceGuts.surjective_of_abs_sub_le (C := 2)
        (continuous_bend.comp ((Continuous.prodMk_right u).comp (Continuous.prodMk_right y)))
        fun t => by
          obtain ⟨h1, h2⟩ := mul_drop_mem u y
          rw [show bend u (y, t) - t = u * drop y * (squash t - t) by simp only [bend]; ring,
            abs_mul, abs_of_nonneg h1]
          nlinarith [abs_squash_sub_le t, abs_nonneg (squash t - t)]

end Bend

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- The isotopy of a three-manifold that bends the flat discs in a chart. -/
private theorem exists_isotopy [T2Space M] (he : e.source = ball 0 2 ×ˢ Ioo (-1) 1) :
    ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
      (∀ u, ∀ x ∉ e '' (closedBall 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8)), h u x = x) ∧
      ∀ u, ∀ p ∈ e.source, (p.1, bend u p) ∈ e.source ∧ h u (e p) = e (p.1, bend u p) := by
  choose b hb using exists_bend
  set K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8)
  have hK : K ⊆ e.source := he ▸ prod_mono (closedBall_subset_ball one_lt_two)
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hfix : ∀ u, ∀ p ∉ K, b u p = p := fun u p hp => by
    refine (hb u p).trans (Prod.ext rfl (bend_of_ge u ?_))
    by_contra! h
    exact hp ⟨by simpa using h.1.le, abs_le.1 h.2.le⟩
  have hsrc : ∀ u p, p ∈ e.source ↔ b u p ∈ e.source := fun u p => by
    by_cases hp : p ∈ K
    · refine iff_of_true (hK hp) (hK (by_contra fun h => h ?_))
      rwa [(b u).injective (hfix u _ h)]
    · rw [hfix u p hp]
  let c : e.target ≃ₜ e.source := e.toHomeomorphSourceTarget.symm
  let ψ : unitInterval → e.source ≃ₜ e.source := fun u => (b u).subtype (hsrc u)
  have hC : IsCompact ((↑) ⁻¹' K : Set e.source) :=
    (IsEmbedding.subtypeVal.toIsInducing.isCompact_preimage_iff (by rwa [Subtype.range_coe])).2
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hψ : ∀ u, ∀ x ∉ ((↑) ⁻¹' K : Set e.source), ψ u x = x := fun u x hx =>
    Subtype.ext (hfix u x hx)
  refine ⟨fun u => Homeomorph.chartExtendHomeomorph e.open_target c hC (ψ u) (hψ u),
    Homeomorph.continuous_chartExtend e.open_target c hC (F := fun q => ψ q.1 q.2)
      (continuous_induced_rng.2 ?_) hψ, fun u x hx => ?_,
    fun u p hp => ⟨hb u p ▸ (hsrc u p).1 hp, ?_⟩⟩
  · show Continuous fun q : unitInterval × e.source => b q.1 q.2
    simp only [hb]
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_bend.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  · by_cases hxt : x ∈ e.target
    · exact Homeomorph.chartExtend_of_apply_eq c (ψ u) ⟨x, hxt⟩
        (hψ u _ fun h => hx ⟨_, h, e.right_inv hxt⟩)
    · exact Homeomorph.chartExtend_of_notMem c (ψ u) hxt
  · refine (Homeomorph.chartExtend_coe c (ψ u) ⟨e p, e.map_source hp⟩).trans (congrArg e ?_)
    show b u (e.symm (e p)) = _
    rw [e.left_inv hp, hb]

/-- The chart of a compression as an official chart of the thickened disc: its discs lie at the
heights `-3/4` and `3/4`, which become `-1` and `1`. -/
def discChart (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) :
    OpenPartialHomeomorph M (ℂ × ℝ) :=
  e.symm.transHomeomorph (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.prodCongr
    (Homeomorph.mulLeft₀ (4 / 3 : ℝ) (by norm_num)))

private theorem norm_discChart (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (x : M) : ‖(discChart e x).1‖ = ‖(e.symm x).1‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map _

/-- **Compression charts.**  A chart `e` is a compression chart of the surface `S` exactly when it
has the fixed domain, lies in the interior of the manifold and, with heights rescaled, thickens a
disc with rim in `S` in the official sense. -/
theorem isCompressionChart_iff [ChartedSpace (EuclideanHalfSpace 3) M] :
    IsCompressionChart S e ↔ e.source = ball 0 2 ×ˢ Ioo (-1) 1 ∧ e.target ⊆ (𝓡∂ 3).interior M ∧
      Published2.Compression.IsThickenedDisc S (discChart e) := by
  constructor
  · intro he
    refine ⟨he.source_eq, he.target_subset, fun q hq => ?_, fun x hx => ?_⟩
    · show (Complex.orthonormalBasisOneI.repr q.1, (4 / 3 : ℝ)⁻¹ * q.2) ∈ e.source
      have h1 : ‖q.1‖ ≤ 1 := by simpa using hq.1
      have h2 := hq.2
      refine he.mem_source ?_ (abs_lt.2 ?_)
      · rw [LinearIsometryEquiv.norm_map]
        linarith
      · constructor <;> simp only <;> linarith [h2.1, h2.2]
    · rw [norm_discChart, ← he.mem_iff _ (e.map_target hx), e.right_inv hx]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun p hp => ?_⟩
    rw [h3.mem_iff _ (e.map_source hp), norm_discChart, e.left_inv hp]

section Surgery

variable (he : e.source = ball 0 2 ×ˢ Ioo (-1) 1) {A : Set ℂ} {B : Set ℝ}
include he

/-- Sets of the solid cylinder, read in the chart. -/
private theorem exists_image_discChart (hA : A ⊆ closedBall 0 1) (hB : B ⊆ Icc (-1) 1) :
    ∃ X ⊆ e.source, (discChart e).symm '' (A ×ˢ B) = e '' X ∧
      ∀ p, p ∈ X ↔ Complex.orthonormalBasisOneI.repr.symm p.1 ∈ A ∧ 4 / 3 * p.2 ∈ B := by
  let σ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.prodCongr
    (Homeomorph.mulLeft₀ (4 / 3 : ℝ) (by norm_num))
  refine ⟨σ ⁻¹' (A ×ˢ B), he ▸ fun q hq => ?_, ?_, fun p => Iff.rfl⟩
  · have h1 := mem_closedBall_zero_iff.1 (hA hq.1)
    have h2 : 4 / 3 * q.2 ∈ Icc (-1 : ℝ) 1 := hB hq.2
    have h3 : ‖q.1‖ ≤ 1 := (Complex.orthonormalBasisOneI.repr.symm.norm_map q.1).symm.trans_le h1
    refine ⟨by simpa using h3.trans_lt one_lt_two, ?_⟩
    constructor <;> linarith [h2.1, h2.2]
  · rw [← σ.image_symm, ← image_comp]
    rfl

/-- Sets of the solid cylinder lie in the chart. -/
private theorem image_discChart_subset (hA : A ⊆ closedBall 0 1) (hB : B ⊆ Icc (-1) 1) :
    (discChart e).symm '' (A ×ˢ B) ⊆ e.target := by
  obtain ⟨X, hX, h, -⟩ := exists_image_discChart he hA hB
  exact h ▸ (e.mapsTo.mono_left hX).image_subset

/-- Sets of the solid cylinder in coordinates. -/
private theorem mem_image_discChart_iff (hA : A ⊆ closedBall 0 1) (hB : B ⊆ Icc (-1) 1)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ e.source) : e p ∈ (discChart e).symm '' (A ×ˢ B) ↔
      Complex.orthonormalBasisOneI.repr.symm p.1 ∈ A ∧ 4 / 3 * p.2 ∈ B := by
  obtain ⟨X, hX, h, hmem⟩ := exists_image_discChart he hA hB
  rw [h, e.injOn.mem_image_iff hX hp, hmem]

/-- The result of surgery in coordinates. -/
private theorem mem_surgery_iff (hS : ∀ p ∈ e.source, e p ∈ S ↔ ‖p.1‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ e.source) :
    e p ∈ Published2.Compression.surgery S (discChart e) ↔
      ‖p.1‖ = 1 ∧ 3 / 4 ≤ |p.2| ∨ ‖p.1‖ ≤ 1 ∧ |p.2| = 3 / 4 := by
  rw [Published2.Compression.surgery, mem_union, mem_sdiff, hS p hp,
    mem_image_discChart_iff he sphere_subset_closedBall Ioo_subset_Icc_self hp,
    mem_image_discChart_iff he subset_rfl (by simp [insert_subset_iff]) hp,
    mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, mem_Ioo,
    ← abs_lt]
  have h1 : |4 / 3 * p.2| < 1 ↔ |p.2| < 3 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    constructor <;> intro h <;> linarith
  have h2 : 4 / 3 * p.2 ∈ ({-1, 1} : Set ℝ) ↔ |p.2| = 3 / 4 := by
    rw [abs_eq (by norm_num), or_comm, mem_insert_iff, mem_singleton_iff]
    refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  rw [h1, h2, not_and, not_lt]
  exact or_congr_left ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- Outside the chart surgery changes nothing. -/
private theorem mem_surgery_iff_of_notMem {x : M} (hx : x ∉ e.target) :
    x ∈ Published2.Compression.surgery S (discChart e) ↔ x ∈ S := by
  have h1 : x ∉ (discChart e).symm '' (sphere 0 1 ×ˢ Ioo (-1) 1) := fun h =>
    hx (image_discChart_subset he sphere_subset_closedBall Ioo_subset_Icc_self h)
  have h2 : x ∉ (discChart e).symm '' (closedBall 0 1 ×ˢ {-1, 1}) := fun h =>
    hx (image_discChart_subset he subset_rfl (by simp [insert_subset_iff]) h)
  simp [Published2.Compression.surgery, h1, h2]

end Surgery

variable [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Bending the flat discs carries the result of surgery to the compressed surface. -/
private theorem mem_compressed_iff (he : IsCompressionChart S e) {h : M ≃ₜ M}
    (hfix : ∀ x ∉ e.target, h x = x)
    (hh : ∀ p ∈ e.source, (p.1, bend 1 p) ∈ e.source ∧ h (e p) = e (p.1, bend 1 p)) (x : M) :
    h x ∈ compressed S e ↔ x ∈ Published2.Compression.surgery S (discChart e) := by
  by_cases hx : x ∈ e.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hx, e.right_inv hx⟩
    rw [(hh p hp).2, IsCompressionChart.mem_compressed_iff (hh p hp).1,
      mem_surgery_iff he.source_eq he.mem_iff hp]
    exact sq_norm_eq_bend_iff (p := p)
  · rw [hfix x hx, IsCompressionChart.mem_compressed_iff_of_notMem hx,
      mem_surgery_iff_of_notMem he.source_eq hx]

/-- **The compressed surface.**  The surface `Canon.compressed S e` that results from `S` by
compression in a chart `e` is isotopic to the one that the official surgery along the same disc
gives; the isotopy moves only points of a compact part of the chart. -/
theorem exists_isotopy_surgery [T2Space M] (he : IsCompressionChart S e) :
    ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
      h 0 = Homeomorph.refl M ∧ (∃ K ⊆ e.target, IsCompact K ∧ ∀ t, ∀ x ∉ K, h t x = x) ∧
      h 1 '' Published2.Compression.surgery S (discChart e) = compressed S e := by
  obtain ⟨h, hc, hfix, hh⟩ := exists_isotopy (e := e) he.source_eq
  have hK : closedBall 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8) ⊆ e.source := he.source_eq ▸
    prod_mono (closedBall_subset_ball one_lt_two) (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hKt := (e.mapsTo.mono_left hK).image_subset
  refine ⟨h, hc, Homeomorph.ext fun x => ?_, ⟨_, hKt, ((isCompact_closedBall _ _).prod
    isCompact_Icc).image_of_continuousOn (e.continuousOn.mono hK), hfix⟩, ?_⟩
  · by_cases hx : x ∈ e.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hx, e.right_inv hx⟩
      rw [(hh 0 p hp).2, bend_zero]
      rfl
    · exact hfix 0 x fun h => hx (hKt h)
  · have := mem_compressed_iff he (fun x hx => hfix 1 x fun h => hx (hKt h)) (hh 1)
    rw [(h 1).image_eq_preimage_symm]
    ext x
    rw [mem_preimage, ← this, (h 1).apply_symm_apply]

/-- Bending the flat discs carries their centres to the centres of the bent ones. -/
private theorem mem_compressionCentres_iff (he : IsCompressionChart S e) {h : M ≃ₜ M}
    (hfix : ∀ x ∉ e.target, h x = x)
    (hh : ∀ p ∈ e.source, (p.1, bend 1 p) ∈ e.source ∧ h (e p) = e (p.1, bend 1 p)) (x : M) :
    h x ∈ compressionCentres e ↔ x ∈ (discChart e).symm '' ({0} ×ˢ {-1, 1}) := by
  have hc := centreHeight.pos
  have h0 : ({0} : Set ℂ) ⊆ closedBall 0 1 := by simp
  have h1 : ({-1, 1} : Set ℝ) ⊆ Icc (-1) 1 := by simp [insert_subset_iff]
  have hp1 := he.centre_mem_source (abs_of_pos hc)
  have hp2 := he.centre_mem_source (c := -centreHeight) (by rw [abs_neg, abs_of_pos hc])
  by_cases hx : x ∈ e.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hx, e.right_inv hx⟩
    rw [(hh p hp).2, mem_image_discChart_iff he.source_eq h0 h1 hp, compressionCentres,
      mem_insert_iff, mem_singleton_iff, e.injOn.eq_iff (hh p hp).1 hp1,
      e.injOn.eq_iff (hh p hp).1 hp2, Prod.mk.injEq, Prod.mk.injEq, ← and_or_left,
      mem_singleton_iff, EmbeddingLike.map_eq_zero_iff]
    refine and_congr_right fun h => ?_
    have hb := bend_one (y := p.1) (by simp [h])
    rw [show compressionHeight (‖p.1‖ ^ 2) = centreHeight by simp [h, centreHeight]] at hb
    rw [← hb.2, ← hb.1, or_comm]
    refine (or_congr (strictMono_bend 1 p.1).injective.eq_iff
      (strictMono_bend 1 p.1).injective.eq_iff).trans ?_
    rw [mem_insert_iff, mem_singleton_iff]
    refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  · rw [hfix x hx]
    refine iff_of_false ?_ fun h => hx (image_discChart_subset he.source_eq h0 h1 h)
    rintro (rfl | rfl)
    exacts [hx (e.map_source hp1), hx (e.map_source hp2)]

/-- **The cut homeomorphism.**  The homeomorphism `Canon.IsCompressionChart.cutHomeomorph` from the
surface without the rim of the disc to the compressed surface without two points is a homeomorphism
to the result of surgery without the two centres that changes nothing outside the thickened disc,
followed by a homeomorphism of the manifold that carries this result to the compressed surface. -/
theorem exists_cutHomeomorph [T2Space M] (he : IsCompressionChart S e) :
    ∃ (g : ↥(S \ (discChart e).symm '' (sphere 0 1 ×ˢ {0})) ≃ₜ
        ↥(Published2.Compression.surgery S (discChart e) \ (discChart e).symm '' ({0} ×ˢ {-1, 1})))
      (h : M ≃ₜ M),
      (∀ x : ↥(S \ (discChart e).symm '' (sphere 0 1 ×ˢ {0})),
        (x : M) ∉ (discChart e).symm '' (closedBall 0 1 ×ˢ Icc (-1) 1) → (g x : M) = x) ∧
        h '' Published2.Compression.surgery S (discChart e) = compressed S e ∧
        ∀ (x : ↥(S \ compressionRim e)) (y : ↥(S \ (discChart e).symm '' (sphere 0 1 ×ˢ {0}))),
          (x : M) = y → (he.cutHomeomorph x : M) = h (g y) := by
  obtain ⟨H, -, hfix, hh⟩ := exists_isotopy (e := e) he.source_eq
  have hK : closedBall 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8) ⊆ e.source := he.source_eq ▸
    prod_mono (closedBall_subset_ball one_lt_two) (Icc_subset_Ioo (by norm_num) (by norm_num))
  set h := H 1
  have hfix' : ∀ x ∉ e.target, h x = x := fun x hx =>
    hfix 1 x fun hx' => hx ((e.mapsTo.mono_left hK).image_subset hx')
  have hmem := mem_compressed_iff he hfix' (hh 1)
  have hcen := mem_compressionCentres_iff he hfix' (hh 1)
  have hrim : (discChart e).symm '' (sphere 0 1 ×ˢ {0}) = compressionRim e := by
    obtain ⟨X, -, h, hX⟩ := exists_image_discChart he.source_eq (A := sphere 0 1) (B := {0})
      sphere_subset_closedBall (by simp)
    rw [h, compressionRim]
    refine congrArg (e '' ·) (Set.ext fun p => (hX p).trans (and_congr ?_ (by simp)))
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm]
  have hpq : ∀ x, x ∈ compressed S e \ compressionCentres e ↔
      h.symm x ∈ Published2.Compression.surgery S (discChart e) \
        (discChart e).symm '' ({0} ×ˢ {-1, 1}) := fun x => by
    rw [mem_sdiff, mem_sdiff, ← hmem, ← hcen, h.apply_symm_apply]
  let g := (Homeomorph.setCongr (congrArg (S \ ·) hrim)).trans (he.cutHomeomorph.trans
    (h.symm.subtype hpq))
  refine ⟨g, h, fun x hx => ?_, ?_, fun x y hxy => ?_⟩
  · show h.symm (toCompressed e x) = x
    rw [h.symm_apply_eq]
    by_cases hxt : (x : M) ∈ e.target
    · obtain ⟨h1, -, -⟩ := he.band_coordinates x.2.1 hxt
      have hp := e.map_target hxt
      have h2 : 3 / 4 ≤ |(e.symm x).2| := by
        by_contra! h2
        rw [← e.right_inv hxt, mem_image_discChart_iff he.source_eq subset_rfl subset_rfl hp] at hx
        refine hx ⟨by rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, h1], ?_⟩
        obtain ⟨h3, h4⟩ := abs_lt.1 h2
        constructor <;> linarith
      rw [toCompressed, if_pos hxt, bandToDisc_of_le h2, e.right_inv hxt]
      conv_rhs => rw [← e.right_inv hxt, (hh 1 _ hp).2, bend_of_ge 1 (.inl h1.ge)]
      exact (e.right_inv hxt).symm
    · rw [hfix' x hxt, toCompressed, if_neg hxt]
  · rw [h.image_eq_preimage_symm]
    ext x
    rw [mem_preimage, ← hmem, h.apply_symm_apply]
  · rw [show he.cutHomeomorph x = he.cutHomeomorph (Homeomorph.setCongr (congrArg (S \ ·) hrim) y)
      from congrArg _ (Subtype.ext hxy)]
    exact (h.apply_symm_apply _).symm

end Published2.Links.Compression
