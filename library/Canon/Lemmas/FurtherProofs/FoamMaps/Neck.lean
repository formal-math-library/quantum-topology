/-
The two sides of a neck between cobordisms of bifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.LocalCharts
import Canon.Lemmas.FurtherProofs.FoamMaps.Stretched
import Canon.Lemmas.FurtherProofs.FoamMaps.Times
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# The sides of a neck

An end of a cobordism of bifolds gets a finite length if its time is replaced by the inverse of the
time.  It becomes one side of a neck, with charts and a metric which are products across the middle
of the neck.

## Main definitions

* `FurtherProofs.FoamMaps.IsNeckSide`: ends which are a side of a neck.
* `FurtherProofs.FoamMaps.IsNeckSide.nonempty_localChart`: the charts of the neck come from the
  end.

## Main results

* `FurtherProofs.FoamMaps.exists_isNeckSide_right`,
  `FurtherProofs.FoamMaps.exists_isNeckSide_left`: every end can be made a side of a neck.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.WebProductCylinder
open InstantonWeb.CylinderModel
open FurtherProofs.Orbifold.Official (timeEquiv)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- The factor by which the time of an end is stretched. -/
theorem exists_stretch : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < φ t) ∧ (∀ t < 5 / 4, φ t = 1) ∧
    ∀ t, 2 ≤ t → φ t = ((t - 1) ^ 2)⁻¹ := by
  let σ (t : ℝ) : ℝ := Real.smoothTransition (4 / 3 * t - 5 / 3)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h1 (t : ℝ) : 0 < 1 - σ t + σ t * (t - 1) ^ 2 := by
    have h2 : 0 ≤ σ t := Real.smoothTransition.nonneg _
    rcases lt_or_ge t 2 with h | h
    · have h3 : σ t < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
      nlinarith [mul_nonneg h2 (sq_nonneg (t - 1))]
    · have h3 : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [h3]
      nlinarith
  refine ⟨fun t => (1 - σ t + σ t * (t - 1) ^ 2)⁻¹, ?_, fun t => inv_pos.2 (h1 t), fun t h => ?_,
    fun t h => ?_⟩
  · exact ((contDiff_const.sub hσ).add (hσ.mul ((contDiff_id.sub contDiff_const).pow 2))).inv
      fun t => (h1 t).ne'
  · have h3 : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h3]
  · have h3 : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [h3]

/-- The times `a - s⁻¹` of an end, for the times `s` of one side of the neck. -/
def neckTime (a : ℝ) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∉ J) :
    OpenPartialHomeomorph ℝ ℝ where
  toFun s := a - s⁻¹
  invFun t := -(t - a)⁻¹
  source := J
  target := {a}ᶜ ∩ (fun t => -(t - a)⁻¹) ⁻¹' J
  map_source' s hs := by
    have h1 : s ≠ 0 := fun h => h0 (h ▸ hs)
    simp [h1, hs]
  map_target' t ht := ht.2
  left_inv' s _ := by simp
  right_inv' t _ := by simp
  open_source := hJ
  open_target := (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
    sub_ne_zero.2 ht).neg.isOpen_inter_preimage isOpen_compl_singleton hJ
  continuousOn_toFun := continuousOn_const.sub (continuousOn_id.inv₀ fun s hs h => h0 (h ▸ hs))
  continuousOn_invFun := (ContinuousOn.inv₀ (by fun_prop) fun t ht => sub_ne_zero.2 ht.1).neg

/-- The change of the time in a product chart of the neck. -/
def neckMap (a : ℝ) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∉ J) {V : Set (Coord 3)}
    (hV : IsOpen V) : OpenPartialHomeomorph (Coord 4) (Coord 4) :=
  (timeEquiv.symm.toHomeomorph.transOpenPartialHomeomorph
    ((neckTime a hJ h0).prod (.ofSet V hV))).transHomeomorph timeEquiv.toHomeomorph

variable {a : ℝ} {J : Set ℝ} {hJ : IsOpen J} {h0 : (0 : ℝ) ∉ J} {V : Set (Coord 3)} {hV : IsOpen V}

theorem neckMap_apply (z : Coord 4) :
    neckMap a hJ h0 hV z = timeCons (a - (z 0)⁻¹) (spacePart z) := rfl

theorem contDiffOn_neckMap : ContDiffOn ℝ ∞ (neckMap a hJ h0 hV) (neckMap a hJ h0 hV).source := by
  refine timeEquiv.contDiff.comp_contDiffOn ((contDiffOn_const.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.inv fun z hz h => ?_)).prodMk
      spaceProj.contDiff.contDiffOn)
  exact h0 (h ▸ hz.1)

theorem contDiffOn_neckMap_symm :
    ContDiffOn ℝ ∞ (neckMap a hJ h0 hV).symm (neckMap a hJ h0 hV).target := by
  refine timeEquiv.contDiff.comp_contDiffOn ((((EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 4)).contDiff.contDiffOn.sub contDiffOn_const).inv fun z hz => ?_).neg.prodMk
      spaceProj.contDiff.contDiffOn)
  exact sub_ne_zero.2 hz.1.1

theorem jacobian_neckMap {z : Coord 4} (hz : z 0 ≠ 0) :
    jacobian (neckMap a hJ h0 hV) z = Matrix.diagonal (Fin.cons (z 0 ^ 2)⁻¹ 1) := by
  have h1 : HasFDerivAt (fun y : Coord 4 => a - (y 0)⁻¹)
      ((z 0 ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
    have h2 := ((hasDerivAt_inv hz).const_sub a).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
    rwa [neg_neg] at h2
  have h2 : HasFDerivAt (neckMap a hJ h0 hV) _ z :=
    timeEquiv.hasFDerivAt.comp z (h1.prodMk spaceProj.hasFDerivAt)
  ext ν μ
  rw [jacobian, Matrix.of_apply, h2.fderiv]
  cases ν using Fin.cases <;> cases μ using Fin.cases <;>
    simp [timeCons, spaceProj_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Matrix.diagonal_apply, Fin.succ_inj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {R : Set (ℝ × M)}
  {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) R} {S : Set M} {A : BifoldAtlas 3 I M S}
  {h k : BifoldMetric B} {g : BifoldMetric A} {T : Set ℝ}

/-- The singular set of an end is that of the slices. -/
theorem mem_iff_of_productEnd (e : ProductEnd h g T) {t : ℝ} (ht : t ∈ T) (p : M) :
    (t, p) ∈ R ↔ p ∈ S := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have h1 : timeCons t x ∈ B.domain (e.index i) := by
    rw [e.domain_index]
    exact ⟨ht, hx⟩
  rw [← e.chart_index i t ht x hx, B.chart_mem_iff _ _ h1, e.axes_index, isFree_map,
    A.chart_mem_iff i x hx]
  rfl

/-- The slices of an end are oriented. -/
theorem isOriented_of_productEnd (e : ProductEnd h g T) (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    (hB : B.IsOriented) : A.IsOriented := fun i k U ψ hl r hr => by
  have h1 : B.IsLift (e.index i) (e.index k) {z | z 0 ∈ T ∧ spaceProj z ∈ U}
      fun z => joinTime (z 0) (ψ (spaceProj z)) := by
    refine ⟨(hT.preimage (PiLp.continuous_apply 2 _ 0)).inter (hl.1.preimage spaceProj.continuous),
      fun z hz => ?_, fun z hz => ?_, ?_, fun z hz => ?_⟩
    · rw [e.domain_index]
      exact ⟨hz.1, hl.2.1 hz.2⟩
    · rw [e.domain_index]
      exact ⟨hz.1, hl.2.2.1 hz.2⟩
    · exact contDiff_joinTime.comp_contDiffOn ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 4)).contDiff.contDiffOn.prodMk
          (hl.2.2.2.1.comp spaceProj.contDiff.contDiffOn fun z hz => hz.2))
    · have h2 := e.chart_index i (z 0) hz.1 (spaceProj z) (hl.2.1 hz.2)
      rw [show timeCons (z 0) (spaceProj z) = z from joinTime_spaceProj z] at h2
      rw [h2, ← hl.2.2.2.2 _ hz.2]
      exact e.chart_index k (z 0) hz.1 _ (hl.2.2.1 hz.2)
  have h2 := hB _ _ _ _ h1 (joinTime t r) ⟨ht, by simpa using hr⟩
  rwa [jacobian_joinTime, det_blockOne, spaceProj_joinTime] at h2
  simpa using (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)

variable (h) in
/-- In the time `u` and with the metric `h`, the end `e` is the side of a neck with the times in
`J`, where `s` stands for the time `a - s⁻¹` of the end. -/
structure IsNeckSide (e : ProductEnd k g T) (u : ℝ → ℝ) (ε a : ℝ) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  zero_notMem : 0 ∉ J
  mem {s : ℝ} : s ∈ J → a - s⁻¹ ∈ T
  time_eq {s : ℝ} : s ∈ J → u (a - s⁻¹) = 1 / 2 + ε / 4 * s
  gram_eq (i : A.Index) {s : ℝ} {x : Coord 3} : s ∈ J → x ∈ A.domain i →
    h.gram (e.index i) (timeCons (a - s⁻¹) x) =
      productGram (g.gram i x) + Matrix.single 0 0 ((s ^ 2) ^ 2 - 1)

namespace IsNeckSide

variable {e : ProductEnd k g T} {u : ℝ → ℝ} {ε a : ℝ} {J : Set ℝ} (hs : IsNeckSide h e u ε a J)
include hs

/-- The singular set of the neck is that of the slices. -/
theorem mem_iff {R' : Set (ℝ × M)} (hR : Prod.map u id ⁻¹' R' = R) {s : ℝ} (hJ : s ∈ J) (p : M) :
    (1 / 2 + ε / 4 * s, p) ∈ R' ↔ p ∈ S := by
  rw [← mem_iff_of_productEnd e (hs.mem hJ), ← hR, ← hs.time_eq hJ]
  rfl

/-- The product charts of the neck come from the end. -/
theorem nonempty_localChart {D : Set (Coord 4)} {c : Coord 4 → ℝ × M}
    {G : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ} {i : A.Index}
    (hD : {z | z 0 ∈ J ∧ spacePart z ∈ A.domain i} ⊆ D)
    (hc : ∀ z, c z = (1 / 2 + ε / 4 * z 0, A.chart i (spacePart z)))
    (hG : ∀ z, G z = productGram (g.gram i (spacePart z))) {z : Coord 4} (hz : z 0 ∈ J)
    (hz' : spacePart z ∈ A.domain i) : Nonempty (LocalChart h (Prod.map u id) D c G z) := by
  have h1 : z 0 ≠ 0 := fun h => hs.zero_notMem (h ▸ hz)
  refine ⟨{
    index := e.index i
    map := neckMap a hs.isOpen hs.zero_notMem (A.isOpen_domain i)
    mem_source := ⟨hz, hz'⟩
    source_subset := fun y hy => hD hy
    target_subset := fun y hy => ?_
    contDiffOn_map := contDiffOn_neckMap
    contDiffOn_symm := contDiffOn_neckMap_symm
    chart_eq := fun {y} hy => ?_
    det_pos := ?_
    gram_eq := ?_ }⟩
  · rw [e.domain_index]
    refine ⟨?_, hy.2⟩
    have h2 := hs.mem hy.1.2
    rwa [inv_neg, inv_inv, sub_neg_eq_add, add_sub_cancel] at h2
  · obtain ⟨hy, hy'⟩ : y 0 ∈ J ∧ spacePart y ∈ A.domain i := hy
    rw [hc, neckMap_apply, e.chart_index i _ (hs.mem hy) _ hy', ← hs.time_eq hy]
    rfl
  · rw [jacobian_neckMap h1, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [sq_pos_of_ne_zero h1]
  · rw [jacobian_neckMap h1, hG, neckMap_apply, hs.gram_eq i hz hz']
    ext μ ν
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp [productGram, Matrix.single, (Fin.succ_ne_zero _).symm]
    field_simp

end IsNeckSide

/-- **The later end of a cobordism can be made a side of a neck.** -/
theorem exists_isNeckSide_right {ε : ℝ} {l : ℝ → ℝ} (hl : IsEarlyTime ε l)
    (e : ProductEnd k g (Ioi 1)) : ∃ h : BifoldMetric B, IsNeckSide h e l ε 1 (Ioo (-1) 0) ∧
      ∀ i, ∀ z ∈ B.domain i, (B.chart i z).1 < 5 / 4 → h.gram i z = k.gram i z := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ := exists_stretch
  obtain ⟨h, hh, he⟩ := exists_stretched e (isClosed_Ici (a := 5 / 4))
    (Ici_subset_Ioi.2 (by norm_num)) hφ hφ0 fun t ht => hφ1 t (notMem_Ici.1 ht)
  have h1 {s : ℝ} (hs : s ∈ Ioo (-1) 0) : 2 ≤ 1 - s⁻¹ := by
    have h2 := (one_lt_inv₀ (neg_pos.2 hs.2)).2 (neg_lt.1 hs.1)
    rw [inv_neg] at h2
    linarith
  refine ⟨h, ⟨isOpen_Ioo, fun h => lt_irrefl _ h.2, fun hs => one_lt_two.trans_le (h1 hs),
    fun hs => ?_, fun i {s x} hs hx => ?_⟩, fun i z hz ht => hh i z hz (not_le.2 ht)⟩
  · rw [hl.eq_end (h1 hs), sub_sub_cancel_left, inv_neg, inv_inv]
    ring
  · have h3 := hφ2 _ (h1 hs)
    rw [sub_sub_cancel_left, neg_sq, inv_pow, inv_inv] at h3
    rw [he i _ (one_lt_two.trans_le (h1 hs)) x hx, h3]

/-- **The earlier end of a cobordism can be made a side of a neck.** -/
theorem exists_isNeckSide_left {ε : ℝ} {r : ℝ → ℝ} (hr : IsEarlyTime ε fun t => 1 - r (1 - t))
    (e : ProductEnd k g (Iio 0)) : ∃ h : BifoldMetric B, IsNeckSide h e r ε 0 (Ioo 0 1) ∧
      ∀ i, ∀ z ∈ B.domain i, -(1 / 4) < (B.chart i z).1 → h.gram i z = k.gram i z := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ := exists_stretch
  obtain ⟨h, hh, he⟩ := exists_stretched e (isClosed_Iic (a := -(1 / 4)))
    (Iic_subset_Iio.2 (by norm_num)) (hφ.comp (contDiff_const.sub contDiff_id))
    (fun t => hφ0 (1 - t)) fun t ht => hφ1 (1 - t) (by linarith [notMem_Iic.1 ht])
  have h1 {s : ℝ} (hs : s ∈ Ioo 0 1) : 2 ≤ 1 - (0 - s⁻¹) := by
    linarith [(one_lt_inv₀ hs.1).2 hs.2]
  have h2 {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 - s⁻¹ < 0 := by linarith [h1 hs]
  refine ⟨h, ⟨isOpen_Ioo, fun h => lt_irrefl _ h.1, h2, fun {s} hs => ?_, fun i {s x} hs hx => ?_⟩,
    fun i z hz ht => hh i z hz (not_le.2 ht)⟩
  · have h3 := hr.eq_end (h1 hs)
    rw [sub_sub_cancel, sub_sub_cancel_left, neg_sub, sub_zero, inv_inv] at h3
    linarith
  · have h3 := hφ2 _ (h1 hs)
    rw [sub_sub_cancel_left, neg_sub, sub_zero, inv_pow, inv_inv] at h3
    rw [he i _ (h2 hs) x hx, Function.comp_apply, id, h3]

end FurtherProofs.FoamMaps
