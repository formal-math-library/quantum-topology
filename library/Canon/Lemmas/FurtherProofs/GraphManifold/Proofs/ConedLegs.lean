/-
Parts of a manifold over small discs of the base of a Seifert fibred piece.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PlaneCharts
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.ConedBase
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.InteriorTube
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Products

/-!
# Small discs of the coned base

Over a small disc about a point of the coned base stands a fibred solid torus, or else, if the point
is that of an end, all that lies behind the end, with a collar.

## Main results

* `GraphManifold.IsConedBase.isCircleBundleAt`
* `GraphManifold.IsConedBase.exists_isLeg_solid`
* `GraphManifold.IsConedBase.exists_annulus`
-/

open Topology Manifold3 Metric Set Function
open scoped Manifold unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

variable {Y : Type} [TopologicalSpace Y] {J : Type} {P : Set Y}
  {c : J → (Circle × Circle) × ℝ → Y} {W : J → Set Y}
  {S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ} {X : Type} [TopologicalSpace X]
  {π : Quotient S.fibres → X} {q : Y → X} {x : J → X}

/-- The points that differ from finitely many given ones form an open set. -/
theorem isOpen_setOf_forall_ne [T1Space X] [Finite J] (x : J → X) : IsOpen {a | ∀ j, x j ≠ a} := by
  rw [show {a : X | ∀ j, x j ≠ a} = (range x)ᶜ by ext a; simp]
  exact (finite_range x).isClosed.isOpen_compl

/-- Over the regular fibres the map to the surface is a circle bundle. -/
theorem IsConedBase.isCircleBundleAt [T2Space X] [CompactSpace (Quotient S.fibres)] [Finite J]
    (h : IsConedBase W S π q x) {b : Quotient S.fibres} (hb : ∀ j, x j ≠ π b)
    (hreg : IsCircleBundleAt S.fibreMk b) : IsCircleBundleAt q (π b) := by
  have h1 : IsCircleBundleAt (π ∘ S.fibreMk) (π b) := hreg.map h.continuous_base
    (isOpen_setOf_forall_ne x) (fun a _ => h.surjective_base a)
    (fun _ _ ha hab => h.eq_of_base_eq hab ha) hb
  rw [← show (fun y : ↥(⋃ j, interior (W j))ᶜ => q y) = π ∘ S.fibreMk from funext h.apply_coe] at h1
  refine h1.of_subtype ((isOpen_setOf_forall_ne x).mem_nhds hb) fun y hy hyW => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 hyW
  exact hy j (h.eq_iff.2 (interior_subset hj)).symm

/-- Every point of a surface is the centre of small discs. -/
theorem exists_disc_subset [ChartedSpace ℂ X] {b : X} {O : Set X} (hO : O ∈ 𝓝 b) :
    ∃ D : ℂ → X, IsOpenEmbedding D ∧ D 0 = b ∧ range D ⊆ O := by
  let φ := (chartAt ℂ b).symm
  have hb : chartAt ℂ b b ∈ φ.source := mem_chart_target ℂ b
  have hφb : φ (chartAt ℂ b b) = b := (chartAt ℂ b).left_inv (mem_chart_source ℂ b)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (φ.open_source.mem_nhds hb)
    ((φ.continuousAt hb).preimage_mem_nhds (hφb.symm ▸ hO)))
  have hd := discMap_mem_ball (chartAt ℂ b b) hε
  have hc : IsOpenEmbedding fun z => (⟨discMap (chartAt ℂ b b) ε z, (h (hd z)).1⟩ : φ.source) :=
    ⟨(isOpenEmbedding_discMap _ hε).isEmbedding.codRestrict _ _, by
      convert (isOpenEmbedding_discMap (chartAt ℂ b b) hε).isOpen_range.preimage
        (continuous_subtype_val (p := (· ∈ φ.source))) using 1
      ext z
      simp [Subtype.ext_iff]⟩
  refine ⟨φ ∘ discMap (chartAt ℂ b b) ε, φ.isOpenEmbedding_restrict.comp hc, ?_,
    range_subset_iff.2 fun z => (h (hd z)).2⟩
  rw [comp_apply, discMap_zero, hφb]

/-- Over a small disc about any other point stands a solid torus; if its meridian runs once round
the disc, then the map is a circle bundle there. -/
theorem IsConedBase.exists_isLeg_solid [T2Space X] [ChartedSpace ℂ X]
    [CompactSpace (Quotient S.fibres)] [Finite J] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (hY : HasEnds P c W) (h : IsConedBase W S π q x) {b : X} (hb : ∀ j, x j ≠ b) {O : Set X}
    (hO : O ∈ 𝓝 b) :
    ∃ (D : ℂ → X) (k : ℕ), IsOpenEmbedding D ∧ D 0 = b ∧ range D ⊆ O ∧ k ≠ 0 ∧
      IsLeg q D k .solid ∧ (k = 1 → IsCircleBundleAt q b) := by
  have hU := isOpen_setOf_forall_ne x
  obtain ⟨D, hD, hD0, hDO⟩ := exists_disc_subset (Filter.inter_mem hO (hU.mem_nhds hb))
  obtain ⟨τ, hτ', hτπ, hτc⟩ := exists_continuousOn_inverse h.continuous_base
    ⟨(h.surjective_base b).choose⟩ (U := {a | ∀ j, x j ≠ a}) (fun a _ => h.surjective_base a)
    fun _ _ ha hab => h.eq_of_base_eq hab ha
  have hDx : ∀ z j, x j ≠ D z := fun z => (hDO (mem_range_self z)).2
  have hτ : ∀ z, π (τ (D z)) = D z := fun z => hτ' _ (hDx z)
  have hτD : ∀ y z, q y = D z → ∃ hy : y ∈ (⋃ j, interior (W j))ᶜ, S.fibreMk ⟨y, hy⟩ = τ (D z) :=
    fun y z hyz => by
      have hy : y ∈ (⋃ j, interior (W j))ᶜ := fun hyW => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hyW
        exact hDx z j ((h.eq_iff.2 (interior_subset hj)).symm.trans hyz)
      have h1 : π (S.fibreMk ⟨y, hy⟩) = D z := (h.apply_coe ⟨y, hy⟩).symm.trans hyz
      exact ⟨hy, by rw [← h1, hτπ _ fun j => h1 ▸ hDx z j]⟩
  have hg : IsOpenEmbedding (τ ∘ D) := by
    refine .of_continuous_injective_isOpenMap (hτc.comp_continuous hD.continuous hDx)
      (fun z z' hz => hD.injective (by rw [← hτ z, ← hτ z']; exact congrArg π hz))
      fun V hV => ?_
    convert (hD.isOpenMap V hV).preimage h.continuous_base using 1
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hτ _).symm⟩
    · rintro ⟨z, hz, hza⟩
      exact ⟨z, hz, by rw [comp_apply, hza, hτπ _ fun j => hza ▸ hDx z j]⟩
  obtain ⟨p, k, φ, ρ, hρ, hφ, hk, hφg, hφr, hφ1⟩ :=
    S.exists_tube_of_interior hg fun y z hy hyb => by
    obtain ⟨j, l, hl⟩ := (hY.mem_boundary_iff y).1 hyb
    refine hDx z j ((h.eq_iff.2 (hl ▸ (hY.mem_iff j (l, 0)).2 le_rfl)).symm.trans ?_)
    rw [h.apply_coe, hy]
    exact hτ _
  have hd := isOpenEmbedding_discMap 0 hρ
  have hqφ : ∀ a, q (φ a) = D (discMap 0 ρ (tubeProj p k a)) := fun a => by
    rw [h.apply_coe, hφg]
    exact hτ _
  have hmem : ∀ y v, q y = D (discMap 0 ρ v) → ∃ a, (φ a : Y) = y ∧ tubeProj p k a = v :=
    fun y v hy => by
      obtain ⟨hyK, hy'⟩ := hτD y _ hy
      obtain ⟨a, ha⟩ := hφr.symm.subset (show (⟨y, hyK⟩ : ↥(⋃ j, interior (W j))ᶜ) ∈ _ from
        ⟨v, hy'.symm⟩)
      have hay : (φ a : Y) = y := congrArg Subtype.val ha
      exact ⟨a, hay, hd.injective (hD.injective ((hqφ a).symm.trans (hay ▸ hy)))⟩
  refine ⟨D ∘ discMap 0 ρ, k, hD.comp hd, by simp [discMap_zero, hD0], ?_, hk, ⟨trivial, ?_⟩,
    fun h1 => ?_⟩
  · exact (range_comp_subset_range _ _).trans (hDO.trans inter_subset_left)
  · let F : closedBall (0 : ℂ) 1 × Circle → Y := fun a => φ (a.1, a.2)
    have hF : IsEmbedding F := IsEmbedding.subtypeVal.comp (hφ.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap .id))
    have hn : ∀ a : ℂ × Circle, ‖tubeProj p k a‖ ≤ 1 ↔ ‖a.1‖ ≤ 1 := fun a => by
      rw [norm_tubeProj, pow_le_one_iff_of_nonneg (norm_nonneg _) hk]
    have hFr : range F = q ⁻¹' (D ∘ discMap 0 ρ '' closedBall 0 1) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, mem_closedBall_zero_iff.2 ((hn _).2 (mem_closedBall_zero_iff.1 a.1.2)),
          (hqφ _).symm⟩
      · rintro ⟨v, hv, hvy⟩
        obtain ⟨a, rfl, rfl⟩ := hmem y v hvy.symm
        exact ⟨(⟨a.1, mem_closedBall_zero_iff.2 ((hn a).1 (mem_closedBall_zero_iff.1 hv))⟩,
          a.2), rfl⟩
    have hs : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by simp [z.norm_coe]
    let e := hF.toHomeomorph.trans (Homeomorph.setCongr hFr)
    refine ⟨fun a => φ (a.1, a.2), ⟨fun a => e (⟨a.1, hs a.1⟩, a.2), ⟨e, fun z w => rfl⟩,
      fun a => rfl⟩, ?_, fun _ => ⟨fun u => D (discMap 0 ρ u), k,
      hD.continuous.comp (hd.continuous.comp (by fun_prop)), fun u v huv =>
        Circle.ext (hd.injective (hD.injective huv)), ?_, le_abs_self _, fun z => ?_⟩⟩
    · ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, by simp [norm_tubeProj, Circle.norm_coe], (hqφ _).symm⟩
      · rintro ⟨v, hv, hvy⟩
        obtain ⟨a, rfl, rfl⟩ := hmem y v hvy.symm
        have h1 : ‖a.1‖ = 1 := by
          rw [mem_sphere_zero_iff_norm, norm_tubeProj] at hv
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).1 hv
        exact ⟨(⟨a.1, by simp [Submonoid.unitSphere, h1]⟩, a.2), rfl⟩
    · ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simp [u.norm_coe], rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, by simpa [Submonoid.unitSphere] using hv⟩, rfl⟩
    · rw [hqφ]
      simp [tubeProj]
  · rw [← hD0, ← hτ 0]
    exact h.isCircleBundleAt (fun j => (hτ 0).symm ▸ hDx 0 j) (hφ1 h1)

/-- Over a small disc about the point `x j` stand the set `W j` and a torus times the interval. -/
theorem IsConedBase.exists_annulus [T2Space Y] [CompactSpace Y] [T2Space X] [ChartedSpace ℂ X]
    [Finite J]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (hY : HasEnds P c W) (h : IsConedBase W S π q x)
    {j : J} {φ : closedBall (0 : ℂ) 1 → X} {w : Circle × I → Quotient S.fibres}
    (hφ : IsClosedEmbedding φ) (hw : Continuous w) (hwi : Injective w)
    (hwφ : ∀ (u : Circle) (t : I) (z : closedBall (0 : ℂ) 1),
      ((t : ℝ) : ℂ) * u = z → π (w (u, t)) = φ z)
    (hw0 : ∀ y, (∃ u, w (u, 0) = S.fibreMk y) ↔ ∃ k, c j (k, 0) = y)
    (hwt : ∀ a y, S.fibreMk y = w a → y ∈ TopManifold.boundary 3 ↥(⋃ j, interior (W j))ᶜ →
      a.2 = 0) {O : Set X} (hO : O ∈ 𝓝 (x j)) :
    ∃ (D : ℂ → X) (C : (Circle × Circle) × I → Y), IsOpenEmbedding D ∧ D 0 = x j ∧ range D ⊆ O ∧
      IsCollaredOver q D (W j) (range fun a => c j (a, 0)) C := by
  have : CompactSpace ↥(⋃ j, interior (W j))ᶜ := isCompact_iff_compactSpace.1
    (isOpen_iUnion fun j => isOpen_interior).isClosed_compl.isCompact
  obtain ⟨F, hF, hFreg, hFb⟩ := S.exists_finite_irregular
  have hφ0 : φ ⟨0, mem_closedBall_self zero_le_one⟩ = x j := by
    obtain ⟨y, hy⟩ := S.fibreMk_surjective (w (1, 0))
    obtain ⟨k, hk⟩ := (hw0 y).1 ⟨1, hy.symm⟩
    rw [← hwφ 1 0 _ (by simp), ← hy, ← h.apply_coe, h.eq_iff, ← hk]
    exact (hY.mem_iff j (k, 0)).2 le_rfl
  have hxF : x j ∉ π '' F := by
    rintro ⟨b, hb, hbx⟩
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    refine hFb y hb ((hY.mem_boundary_iff y).2 ?_)
    have hy : (y : Y) ∈ W j := h.eq_iff.1 ((h.apply_coe y).trans hbx)
    rcases hY.mem_piece_iff.1 y.2 with hP | hT
    · exact absurd hP (hY.compl_eq.symm ▸ mem_iUnion.2 ⟨j, hy⟩ : (y : Y) ∈ Pᶜ)
    · exact hT
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (hφ.continuous.continuousAt.preimage_mem_nhds
    (Filter.inter_mem (hφ0.symm ▸ hO)
      ((hF.image π).isClosed.isOpen_compl.mem_nhds (hφ0.symm ▸ hxF))))
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  set ρ := min r 1 with hρ
  obtain ⟨μ, hμ, hμr, hμs⟩ := SeifertIsotopy.exists_planeShrink (half_pos hr1) (half_lt_self hr1)
  have hcl : ∀ v, μ v ∈ closedBall (0 : ℂ) 1 := fun v =>
    mem_closedBall_zero_iff.2 ((hμr v).le.trans (min_le_right _ _))
  have hρO : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < ρ → φ z ∈ O ∧ φ z ∉ π '' F := fun z hz =>
    hrO (by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact hz.trans_le (min_le_left _ _))
  let D : ℂ → X := fun v => φ ⟨μ (((ρ / 2 : ℝ) : ℂ) * v), hcl _⟩
  have hρ2 : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr1).ne'
  have hD : IsOpenEmbedding D := Surface.isOpenEmbedding_of_injective_of_isPlanarAt
    (fun a => ⟨(chartAt ℂ a).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
      mem_chart_source ℂ a⟩)
    (hφ.continuous.comp ((hμ.continuous.comp (by fun_prop)).subtype_mk _)) fun v v' hv =>
      mul_left_cancel₀ hρ2 (hμ.injective (congrArg Subtype.val (hφ.injective hv)))
  -- the points of the disc in polar coordinates
  let κ : ℝ → I := fun t => ⟨ρ / 2 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ), by
    have := (projIcc (0 : ℝ) 1 zero_le_one t).2
    have h1 : ρ ≤ 1 := min_le_right _ _
    constructor <;> nlinarith [this.1, this.2]⟩
  have hκ : Continuous κ := by fun_prop
  have hκI : ∀ t : I, (κ t : ℝ) = ρ / 2 * t := fun t => by simp [κ]
  have hκn : ∀ t, (κ t : ℝ) ≤ ρ / 2 := fun t =>
    mul_le_of_le_one_right (half_pos hr1).le (projIcc (0 : ℝ) 1 zero_le_one t).2.2
  have hD' : ∀ (u : Circle) (t : I), π (w (u, κ t)) = D (((t : ℝ) : ℂ) * u) := fun u t => by
    refine hwφ _ _ _ ?_
    show _ = μ _
    rw [hμs, hκI]
    · push_cast
      ring
    · rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr1).le, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (half_pos hr1).le t.2.2
  have hF' : ∀ u t, w (u, κ t) ∉ F := fun u t hF' => by
    have hn : ‖((κ t : ℝ) : ℂ) * (u : ℂ)‖ = κ t := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (κ t).2.1]
    refine (hρO ⟨((κ t : ℝ) : ℂ) * u, mem_closedBall_zero_iff.2 (hn.trans_le (κ t).2.2)⟩ ?_).2
      ⟨_, hF', hwφ u (κ t) _ rfl⟩
    exact hn.trans_lt ((hκn t).trans_lt (half_lt_self hr1))
  have hκ' : ∀ {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → κ t = κ t' → t = t' :=
    fun {t t'} ht ht' h => by
      have := hκI ⟨t, ht⟩
      have h1 := hκI ⟨t', ht'⟩
      rw [h] at this
      exact mul_left_cancel₀ (half_pos hr1).ne' (this.symm.trans h1)
  have hwI : InjOn (fun a : Circle × ℝ => w (a.1, κ a.2)) (univ ×ˢ Icc 0 1) :=
    fun a ha b hb hab => by
    have h1 := hwi hab
    exact Prod.ext (Prod.ext_iff.1 h1).1 (hκ' ha.2 hb.2 (Prod.ext_iff.1 h1).2)
  obtain ⟨Q, hQ, hQw, hQi, hQs⟩ := S.exists_annulus_param
    (w := fun a => w (a.1, κ a.2)) (hw.comp (by fun_prop)) (fun a => hFreg _ (hF' _ _))
    (a := 0) (b := 1) zero_lt_one (hwI.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)) (by
      rintro y ⟨a, ha, hay⟩ hb
      have h1 := hκI ⟨a.2, Ioo_subset_Icc_self ha.2⟩
      rw [show κ a.2 = 0 from hwt _ y hay.symm hb] at h1
      exact (mul_pos (half_pos hr1) ha.2.1).ne h1)
  let C : (Circle × Circle) × I → Y := fun a => Q ((a.1.1, (a.2 : ℝ)), a.1.2)
  have hCi : Injective C := fun a b hab => by
    have h1 : Q ((a.1.1, (a.2 : ℝ)), a.1.2) = Q ((b.1.1, (b.2 : ℝ)), b.1.2) := Subtype.ext hab
    have h2 : (a.1.1, (a.2 : ℝ)) = (b.1.1, (b.2 : ℝ)) := hwI ⟨trivial, a.2.2⟩ ⟨trivial, b.2.2⟩
      ((hQw _).symm.trans ((congrArg S.fibreMk h1).trans (hQw _)))
    rw [h2] at h1
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 h2).1 (hQi _ h1)) (Subtype.ext (Prod.ext_iff.1 h2).2)
  have hC : IsClosedEmbedding C :=
    (continuous_subtype_val.comp (hQ.comp (by fun_prop))).isClosedEmbedding hCi
  have hCD : ∀ a, q (C a) = D (((a.2 : ℝ) : ℂ) * a.1.1) := fun a => by
    rw [h.apply_coe, hQw, hD']
  have hD0 : D 0 = x j := by
    rw [← hφ0]
    simp [D, hμs 0 (by simpa using (half_pos hr1).le)]
  have key : ∀ (y : Y) (u : Circle) (t : I), q y = D (((t : ℝ) : ℂ) * u) →
      y ∈ W j ∨ ∃ v, C ((u, v), t) = y := fun y u t hy => by
    rw [← hD'] at hy
    by_cases hx : ∀ i, x i ≠ π (w (u, κ t))
    · have hyK : y ∈ (⋃ j, interior (W j))ᶜ := fun hyW => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hyW
        exact hx i ((h.eq_iff.2 (interior_subset hi)).symm.trans hy)
      obtain ⟨v, hv⟩ := hQs (u, t) ⟨y, hyK⟩
        (h.eq_of_base_eq (hy.symm.trans (h.apply_coe ⟨y, hyK⟩)) hx).symm
      exact .inr ⟨v, congrArg Subtype.val hv⟩
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      obtain ⟨z, hz⟩ := S.fibreMk_surjective (w (u, κ t))
      have hzW : (z : Y) ∈ W i := h.eq_iff.1 (by rw [h.apply_coe, hz, hi])
      have h0 : κ t = 0 := hwt _ z hz ((hY.mem_boundary_iff z).2
        ((hY.mem_piece_iff.1 z.2).resolve_left
          (hY.compl_eq.symm ▸ mem_iUnion.2 ⟨i, hzW⟩ : (z : Y) ∈ Pᶜ)))
      rw [h0, hwφ u 0 ⟨0, mem_closedBall_self zero_le_one⟩ (by simp), hφ0, h.eq_iff] at hy
      exact .inl hy
  have hCW : ∀ a, C a ∈ W j ↔ a.2 = 0 := fun a => by
    rw [← h.eq_iff, hCD, ← hD0, hD.injective.eq_iff, mul_eq_zero_iff_right (Circle.coe_ne_zero _),
      Complex.ofReal_eq_zero]
    exact Icc.coe_eq_zero
  have hC0 : (range fun a => C (a, 0)) = range fun a => c j (a, 0) := by
    have h0 : κ ((0 : I) : ℝ) = 0 := Subtype.ext (by rw [hκI]; simp)
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact (hw0 _).1 ⟨a.1, by rw [hQw, h0]⟩
    · rintro ⟨k, rfl⟩
      let z : ↥(⋃ j, interior (W j))ᶜ := ⟨c j (k, 0), hY.mem_piece_iff.2 (.inr ⟨j, k, rfl⟩)⟩
      obtain ⟨u, hu⟩ := (hw0 z).2 ⟨k, rfl⟩
      obtain ⟨v, hv⟩ := hQs (u, ((0 : I) : ℝ)) z (by rw [h0, hu])
      exact ⟨(u, v), congrArg Subtype.val hv⟩
  refine ⟨D, C, hD, hD0, range_subset_iff.2 fun v => (hρO _ (hμr _)).1, hC, hC0, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, by simp [Circle.norm_coe], by rw [hCD]; simp⟩
    · rintro ⟨v, hv, hvy⟩
      let u : Circle := ⟨v, by simpa [Submonoid.unitSphere] using hv⟩
      rcases key y u 1 (by simpa [u] using hvy.symm) with hy | ⟨v', hv'⟩
      · have := hD.injective (hvy.trans ((h.eq_iff.2 hy).trans hD0.symm))
        simp [this] at hv
      · exact ⟨(u, v'), hv'⟩
  · ext y
    constructor
    · rintro (hy | ⟨a, rfl⟩)
      · exact ⟨0, mem_closedBall_self zero_le_one, hD0.trans (h.eq_iff.2 hy).symm⟩
      · refine ⟨_, mem_closedBall_zero_iff.2 ?_, (hCD a).symm⟩
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg a.2.2.1]
        exact a.2.2.2
    · rintro ⟨v, hv, hvy⟩
      obtain ⟨u, t, hut⟩ := exists_radius ⟨v, hv⟩
      exact (key y u t (by rw [hut, hvy])).imp_right fun ⟨v', hv'⟩ => ⟨_, hv'⟩
  · rw [← hC0]
    ext y
    constructor
    · rintro ⟨hy, a, rfl⟩
      exact ⟨a.1, congrArg C (Prod.ext rfl ((hCW a).1 hy).symm)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(hCW _).2 rfl, mem_range_self _⟩

end FurtherProofs.GraphManifold
