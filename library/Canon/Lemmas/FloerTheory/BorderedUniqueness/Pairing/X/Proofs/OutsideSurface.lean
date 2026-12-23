/-
The surface of a represented diagram closed by either part of the boundary.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.SurfaceClosing
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.TypeUnion

/-!
# The closed surfaces of a splitting

In a represented manifold the punctured surface runs out to the marked circle. With the rest of
the boundary outside the marked disc it is a closed surface, the sum of that of the diagram and
of the boundary: its genus is that of the diagram raised by that of the pointed matched circle.
With the marked disc it is the surface of the diagram.

## Main results

* `FloerTheory.BorderedUniqueness.isOfType_outsideSurface`,
  `FloerTheory.BorderedUniqueness.isOfType_insideSurface`: the types of these surfaces.
-/

open scoped Manifold Real Topology
open Set Metric Function BorderedFloer BorderedFloer.Gluing BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The disc of radius `1/4` in the chart at the puncture, parametrised by the plane. -/
private theorem exists_endDisc : ∃ d : E2 → H.Surface, Topology.IsOpenEmbedding d ∧
    d '' ball 0 1 = H.endChart.symm '' ball 0 (1 / 4) ∧
      d '' sphere 0 1 = H.endChart.symm '' sphere 0 (1 / 4) := by
  have hr : (0 : ℝ) < √2 / 4 := by positivity
  have h2 : √2 / 4 < 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  let L := Complex.orthonormalBasisOneI.repr
  let g : E2 → ℂ := fun v => (√2 / 4) • (Homeomorph.unitBall (L.symm v) : ℂ)
  have hn : ∀ v, ‖g v‖ = √2 / 4 * (‖v‖ / √(1 + ‖v‖ ^ 2)) := fun v => by
    simp only [g, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, LinearIsometryEquiv.norm_map]
    rw [abs_of_pos (by positivity : 0 < (√(1 + ‖v‖ ^ 2))⁻¹), ← div_eq_inv_mul]
  have hg : Topology.IsOpenEmbedding g :=
    (Homeomorph.smulOfNeZero _ hr.ne').isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp
        (L.symm.toHomeomorph.trans Homeomorph.unitBall).isOpenEmbedding)
  have hg1 : ∀ v, g v ∈ H.endChart.target := fun v => mem_endChart_target H (by
    rw [hn]
    have : ‖v‖ / √(1 + ‖v‖ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    nlinarith)
  have hd : Topology.IsOpenEmbedding (H.endChart.symm ∘ g) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (H.endChart.continuousOn_symm.comp_continuous hg.continuous hg1)
      (fun v w he => hg.injective (H.endChart.symm.injOn (hg1 v) (hg1 w) he))
      fun O hO => by
        rw [image_comp]
        exact H.endChart.symm.isOpen_image_of_subset_source (hg.isOpenMap O hO)
          (image_subset_iff.2 fun v _ => hg1 v)
  have hiff : ∀ v, (‖g v‖ < 1 / 4 ↔ ‖v‖ < 1) ∧ (‖g v‖ = 1 / 4 ↔ ‖v‖ = 1) := fun v => by
    have hs : 0 < √(1 + ‖v‖ ^ 2) := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
    have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have e1 : (√2 / 4 * ‖v‖) ^ 2 = ‖v‖ ^ 2 / 8 := by rw [mul_pow, div_pow, h22]; ring
    have e2 : (1 / 4 * √(1 + ‖v‖ ^ 2)) ^ 2 = (1 + ‖v‖ ^ 2) / 16 := by rw [mul_pow, hsq]; ring
    rw [hn, ← mul_div_assoc, div_lt_iff₀ hs, div_eq_iff hs.ne',
      ← sq_lt_sq₀ (by positivity) (by positivity), ← sq_eq_sq₀ (by positivity) (by positivity),
      e1, e2, ← sq_lt_one_iff₀ (norm_nonneg v), ← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow]
    constructor <;> constructor <;> intro h <;> linarith
  have hsurj : ∀ z : ℂ, ‖z‖ < √2 / 4 → ∃ v, g v = z := fun z hz => by
    have hz' : (√2 / 4)⁻¹ • z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
        inv_mul_lt_one₀ hr]
      exact hz
    refine ⟨L (Homeomorph.unitBall.symm ⟨_, hz'⟩), ?_⟩
    simp only [g, LinearIsometryEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ hr.ne' z
  have h14 : (1 / 4 : ℝ) < √2 / 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨_, hd, ?_, ?_⟩
  · rw [image_comp]
    congr 1
    ext z
    refine ⟨fun ⟨v, hv, e⟩ => e ▸ mem_ball_zero_iff.2 ((hiff v).1.2 (mem_ball_zero_iff.1 hv)),
      fun hz => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj z ((mem_ball_zero_iff.1 hz).trans h14)
    exact ⟨v, mem_ball_zero_iff.2 ((hiff v).1.1 (mem_ball_zero_iff.1 hz)), rfl⟩
  · rw [image_comp]
    congr 1
    ext z
    refine ⟨fun ⟨v, hv, e⟩ =>
      e ▸ mem_sphere_zero_iff_norm.2 ((hiff v).2.2 (mem_sphere_zero_iff_norm.1 hv)), fun hz => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj z (by rw [mem_sphere_zero_iff_norm.1 hz]; exact h14)
    exact ⟨v, mem_sphere_zero_iff_norm.2 ((hiff v).2.1 (mem_sphere_zero_iff_norm.1 hz)), rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {ψ : Z.Surface → Y}
  {e : H.Surface → Y} {Hα Hβ : Set Y} {turn : ℝ → ℝ}

/-- **The punctured surface closed outside the marked disc.** -/
theorem isOfType_outsideSurface (hP : IsPiece H o ψ e Hα Hβ turn) :
    _root_.Surface.IsOfType ↥(e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement Z)
      (H.genus + k) 0 0 := by
  obtain ⟨htc, hta, ht0, ht1, -⟩ := hP.isTurn
  have hψ := hP.bordered.isEmbedding_boundary.1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ψ (Surface.markedCircle Z t) = ψ (Surface.markedCircle Z t') ↔ SameTurn t t' :=
    fun t ht t' ht' => by
      rw [hψ.injective.eq_iff, Surface.markedCircle, Surface.markedCircle,
        polar_eq_iff hhalf hhalf ht ht']
      simp
  obtain ⟨f, hf, hfr, -, hfp⟩ := exists_pieceEmbedding H (e := e) (turn := turn)
    (bd := fun t => ψ (Surface.markedCircle Z t)) (Θ := fun _ => turn) hP.isEmbedding hbd
    (fun x hx t _ => hP.ne_boundary hx _) hP.isTurn hP.continuousOn_end
    (htc.comp continuousOn_snd fun _ hv => hv.2) (fun _ _ => hta) (fun _ => ht0) (fun _ => ht1)
    (fun _ _ => rfl)
  obtain ⟨d, hd, hball, hsph⟩ := exists_endDisc (H := H)
  have hK : (H.endChart.symm '' ball 0 (1 / 4))ᶜ = (⋃ _j : Fin 1, d '' ball 0 1)ᶜ := by
    rw [iUnion_const, hball]
  let γ : Circle → Y := fun u => ψ (Z.planePoint ((1 / 2 : ℂ) * u))
  have hmem : ∀ u : Circle, ‖(1 / 2 : ℂ) * u‖ = 1 / 2 := fun u => by simp [Circle.norm_coe]
  have hγc : Continuous γ := hψ.continuous.comp (Z.continuousOn_planePoint.comp_continuous
    (by fun_prop) fun u => mem_closedBall_zero_iff.2 (by rw [hmem]; norm_num))
  have hγi : Injective γ := fun u v he => Subtype.ext (mul_left_cancel₀ (by norm_num)
    (Z.eq_of_planePoint_eq (by rw [hmem]; norm_num) (by rw [hmem]; norm_num) (hψ.injective he)))
  have hγr : range γ = ψ '' (Z.planePoint '' sphere 0 (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (hmem u), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨⟨2 * z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.1 hz]
        norm_num
      · simp only [γ]
        congr 2
        ring
  have hcirc : ∀ t, Surface.markedCircle Z t ∈ Z.planePoint '' sphere 0 (1 / 2) := fun t =>
    ⟨_, mem_sphere_zero_iff_norm.2 (norm_polar (by norm_num)),
      (Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩ t).symm⟩
  have hcirc' : ∀ x ∈ Z.planePoint '' sphere 0 (1 / 2),
      ∃ t ∈ Icc (0 : ℝ) 1, Surface.markedCircle Z t = x := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, hzt⟩ := exists_turn_eq (a := fun t => -(2 * π * t)) (z := z) (by fun_prop)
      (by simp) (by simp)
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩]
    congr 1
    rw [hzt, mem_sphere_zero_iff_norm.1 hz,
      show ((2 * π * (1 - t) : ℝ) : ℂ) * Complex.I =
        2 * π * Complex.I + ((-(2 * π * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  set A : Set Y := f '' (H.endChart.symm '' ball 0 (1 / 4))ᶜ
  set B : Set Y := ψ '' Surface.markedComplement Z
  let Φ : ↥(⋃ _j : Fin 1, d '' ball 0 1)ᶜ ≃ₜ ↥A :=
    (Homeomorph.setCongr hK.symm).trans (hf.toHomeomorph.trans
      (Homeomorph.setCongr (Set.range_domRestrict _ _)))
  have hS : _root_.Surface.IsOfType H.Surface H.genus 0 0 := by
    obtain ⟨Ψ⟩ := H.genus_spec
    exact (Manifold3.isOfType_frontier_handlebody _).of_homeomorph Ψ.symm
  have hA : _root_.Surface.IsOfType ↥A H.genus 1 0 :=
    (hS.compl_image_ball hd fun v => hS.isPlanarAt_of_closed _).of_homeomorph
      ((Homeomorph.setCongr (by rw [iUnion_const])).trans Φ)
  have hB : _root_.Surface.IsOfType ↥B k 1 0 :=
    Z.isOfType_markedComplement.of_homeomorph (hψ.homeomorphImage _)
  have hAB : A ∩ B = range γ := by
    rw [hγr]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hyA, z, hz, rfl⟩
      rcases hfr.le hyA with ⟨x, hx, he⟩ | ⟨t, -, he⟩
      · exact absurd he (hP.ne_boundary hx z)
      · exact ⟨_, hcirc t, he⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hcirc' x hx
      exact ⟨hfr.ge (.inr ⟨t, ht, rfl⟩), mem_image_of_mem ψ (markedCircle_mem t).2⟩
  have hγA : ∀ x : ↥A, (x : Y) ∈ range γ → ¬_root_.Surface.IsPlanarAt x := by
    rintro ⟨_, x, hx, rfl⟩ hm
    rw [hγr] at hm
    obtain ⟨z, hz, he⟩ := hm
    obtain ⟨t, ht, rfl⟩ := hcirc' z hz
    have hxt : x = chartPolar H (1 / 4) (turn t) :=
      congrArg Subtype.val (hf.injective (a₁ := ⟨x, hx⟩)
        (a₂ := ⟨chartPolar H (1 / 4) (turn t), fun hm => lt_irrefl _ ((chartPolar_mem_ball_iff H
          ⟨by norm_num, by norm_num⟩ (by norm_num)).1 hm)⟩)
        (show f x = f _ by rw [hfp _ ⟨le_rfl, by norm_num⟩ t ht, if_pos rfl, he]))
    have hx' : x ∈ (⋃ _j : Fin 1, d '' ball 0 1)ᶜ := hK ▸ hx
    rw [show (⟨f x, x, hx, rfl⟩ : ↥A) = Φ ⟨x, hx'⟩ from rfl,
      _root_.Surface.isPlanarAt_homeomorph_iff,
      _root_.Surface.not_isPlanarAt_compl_iUnion_iff (fun s => hS.isPlanarAt_of_closed s)
        fun _ => hd.continuous, iUnion_const, hsph]
    change x ∈ _
    rw [hxt]
    exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_polar (by norm_num)), rfl⟩
  have hγB : ∀ x : ↥B, (x : Y) ∈ range γ → ¬_root_.Surface.IsPlanarAt x := by
    rintro ⟨_, x, hx, rfl⟩ hm
    rw [hγr, hψ.injective.mem_set_image] at hm
    rw [show (⟨ψ x, x, hx, rfl⟩ : ↥B) = hψ.homeomorphImage _ ⟨x, hx⟩ from rfl,
      _root_.Surface.isPlanarAt_homeomorph_iff, Z.not_isPlanarAt_markedComplement_iff]
    exact hm
  have hu := _root_.Surface.IsOfType.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hA hB hγc hγi hAB
    hγA hγB
  refine hu.of_homeomorph (Homeomorph.setCongr ?_)
  simp only [A, B, hfr, union_assoc]
  congr 1
  exact union_eq_right.2 (image_subset_iff.2 fun t _ =>
    mem_image_of_mem ψ (markedCircle_mem t).2)

/-- **The punctured surface closed by the marked disc.** -/
theorem isOfType_insideSurface (hP : IsPiece H o ψ e Hα Hβ turn) :
    _root_.Surface.IsOfType ↥(e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc Z) H.genus 0 0 := by
  obtain ⟨f, hf, hfr, -⟩ := exists_closedEmbedding hP
  obtain ⟨Ψ⟩ := H.genus_spec
  exact (Manifold3.isOfType_frontier_handlebody _).of_homeomorph
    (Ψ.symm.trans (hf.toHomeomorph.trans (Homeomorph.setCongr hfr)))

end FloerTheory.BorderedUniqueness

end
