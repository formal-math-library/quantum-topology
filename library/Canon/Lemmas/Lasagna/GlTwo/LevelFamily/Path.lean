/-
Concatenations and rests of paths in level families.
-/
import Canon.Knot.CobordismStack
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Cobordism

/-!
# Concatenated paths

Two transversal paths that meet give a transversal path, whose cobordism is the stack of theirs.
A path at rest at a regular parameter has the cylinder over its level link.

## Main results

* `Lasagna.GlTwo.pathJoin`: the concatenation.
* `LevelFamily.IsTransversal.join`, `LevelFamily.IsPathCobordism.stack`;
* `LevelFamily.IsRegular.isTransversal_const`, `LevelFamily.isPathCobordism_cylinder`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The path that runs along `γ` up to the time `1 / 2` and then along `γ'`. -/
def pathJoin {Q : Type*} (γ γ' : ℝ → Q) (t : ℝ) : Q :=
  if t ≤ 1 / 2 then γ (2 * t - 0) else γ' (2 * t - 1)

/-- The affine change of height `t ↦ 2 t - c`. -/
def doubleHeight (c : ℝ) (z : R3 × ℝ) : R3 × ℝ := (z.1, 2 * z.2 - c)

theorem hasFDerivAt_doubleHeight (c : ℝ) (z : R3 × ℝ) :
    HasFDerivAt (doubleHeight c)
      ((ContinuousLinearMap.fst ℝ R3 ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ R3 ℝ)) z :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 2).sub_const c)

theorem wedge_rescaleCoframe_two (ab : ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)) (u w : R3 × ℝ) :
    Knot.wedge (Knot.rescaleCoframe 2 ab) u w =
      2⁻¹ * Knot.wedge ab (u.1, 2 * u.2) (w.1, 2 * w.2) := by
  simp [Knot.wedge, Knot.rescaleCoframe, Prod.map]
  ring

theorem frameDet_doubleHeight (u w a b : R3 × ℝ) :
    frameDet (u.1, 2 * u.2) (w.1, 2 * w.2) (a.1, 2 * a.2) (b.1, 2 * b.2) =
      2 * frameDet u w a b := by
  simp [frameDet, minor, stCoord]
  ring

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ γ' : ℝ → Q}

/-- Before `3/4` of the first half and after the middle the concatenation is one of the two. -/
theorem eventually_pathJoin (hγ : W.IsTransversal γ) (hγ' : W.IsTransversal γ')
    (h : γ 1 = γ' 0) (t : ℝ) :
    (t ≤ 1 / 2 → ∀ᶠ s in 𝓝 t, pathJoin γ γ' s = γ (2 * s - 0)) ∧
      (1 / 2 ≤ t → ∀ᶠ s in 𝓝 t, pathJoin γ γ' s = γ' (2 * s - 1)) := by
  obtain ⟨ε, hε, -, htop⟩ := hγ.2.1
  obtain ⟨ε', hε', hbot, -⟩ := hγ'.2.1
  have hmid : ∀ s, |2 * s - 1| < min ε ε' → γ (2 * s - 0) = γ' (2 * s - 1) := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    rw [htop _ (by linarith [min_le_left ε ε']), hbot _ (by linarith [min_le_right ε ε']), h]
  have hm : 0 < min ε ε' := lt_min hε hε'
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · filter_upwards [Iio_mem_nhds (show t < (1 + min ε ε') / 2 by linarith)] with s (hs : s < _)
    unfold pathJoin
    split_ifs with h1
    · rfl
    · exact (hmid s (abs_lt.2 ⟨by linarith [not_le.1 h1], by linarith⟩)).symm
  · filter_upwards [Ioi_mem_nhds (show (1 - min ε ε') / 2 < t by linarith)] with s (hs : _ < s)
    unfold pathJoin
    split_ifs with h1
    · exact hmid s (abs_lt.2 ⟨by linarith, by linarith⟩)
    · rfl

/-- Near a time at which a path is another with doubled speed the equations pull back alike. -/
theorem fderiv_eqn_double {δ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ) {U : Set (Q × R3)}
    {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {c : ℝ} {z : R3 × ℝ}
    (hev : ∀ᶠ s in 𝓝 z.2, δ s = γ (2 * s - c)) (hU : pathPoint δ z ∈ U) (v : R3 × ℝ) :
    pathPoint γ (doubleHeight c z) ∈ U ∧ fderiv ℝ (g ∘ pathPoint δ) z v =
      fderiv ℝ (g ∘ pathPoint γ) (doubleHeight c z) (v.1, 2 * v.2) := by
  have heq : pathPoint γ (doubleHeight c z) = pathPoint δ z := by
    simp [pathPoint, doubleHeight, hev.self_of_nhds]
  obtain ⟨hO, hs, -⟩ := eqn_comp hγ hg
  have hU' : pathPoint γ (doubleHeight c z) ∈ U := heq ▸ hU
  refine ⟨hU', ?_⟩
  have h1 : (g ∘ pathPoint δ) =ᶠ[𝓝 z] ((g ∘ pathPoint γ) ∘ doubleHeight c) := by
    filter_upwards [continuous_snd.continuousAt.eventually hev] with y hy
    simp [pathPoint, doubleHeight, hy]
  rw [h1.fderiv_eq, fderiv_comp z ((hs.contDiffAt (hO.mem_nhds hU')).differentiableAt (by simp))
    (hasFDerivAt_doubleHeight c z).differentiableAt, (hasFDerivAt_doubleHeight c z).fderiv]
  simp

/-- **Concatenations of transversal paths are transversal.** -/
theorem IsTransversal.join (hγ : W.IsTransversal γ) (hγ' : W.IsTransversal γ') (h : γ 1 = γ' 0) :
    W.IsTransversal (pathJoin γ γ') := by
  have hev := eventually_pathJoin hγ hγ' h
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, ?_, fun t => ?_, fun U g hg z hz => ?_⟩
  · rcases le_total t (1 / 2) with ht | ht
    · exact (hγ.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
        |>.congr_of_eventuallyEq ((hev t).1 ht)
    · exact (hγ'.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
        |>.congr_of_eventuallyEq ((hev t).2 ht)
  · obtain ⟨ε, hε, hbot, -⟩ := hγ.2.1
    obtain ⟨ε', hε', -, htop⟩ := hγ'.2.1
    have hm : 0 < min (min ε ε') 1 / 2 := by positivity
    have hle : min (min ε ε') 1 ≤ ε ∧ min (min ε ε') 1 ≤ ε' ∧ min (min ε ε') 1 ≤ 1 :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    refine ⟨_, hm, fun t ht => ?_, fun t ht => ?_⟩
    · simp only [pathJoin, if_pos (show t ≤ 1 / 2 by linarith),
        if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      rw [hbot _ (by linarith), hbot (2 * 0 - 0) (by linarith)]
    · simp only [pathJoin, if_neg (show ¬ t ≤ 1 / 2 by linarith),
        if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)]
      rw [htop _ (by linarith), htop (2 * 1 - 1) (by linarith)]
  · unfold pathJoin
    split_ifs
    exacts [hγ.2.2.1 _, hγ'.2.2.1 _]
  · have key : ∀ {δ : ℝ → Q} {c : ℝ}, W.IsTransversal δ →
        (∀ᶠ s in 𝓝 z.2, pathJoin γ γ' s = δ (2 * s - c)) →
          Function.Surjective (fderiv ℝ (g ∘ pathPoint (pathJoin γ γ')) z) := by
      intro δ c hδ he y
      obtain ⟨hU', -⟩ := fderiv_eqn_double hδ.1 hg he hz.1 0
      have heq : pathPoint δ (doubleHeight c z) = pathPoint (pathJoin γ γ') z := by
        simp [pathPoint, doubleHeight, he.self_of_nhds]
      obtain ⟨v, hv⟩ := hδ.2.2.2 U g hg _ ⟨hU', heq ▸ hz.2⟩ y
      refine ⟨(v.1, v.2 / 2), ?_⟩
      rw [(fderiv_eqn_double hδ.1 hg he hz.1 _).2]
      convert hv using 2
      exact Prod.ext rfl (by simp; ring)
    rcases le_total z.2 (1 / 2) with ht | ht
    exacts [key hγ ((hev _).1 ht), key hγ' ((hev _).2 ht)]

/-- The positive frames at a piece that is a piece of a path cobordism at doubled speed. -/
theorem isPositiveFrame_of_double {δ : ℝ → Q} {L M : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} (hγ : W.IsTransversal γ) (h : W.IsPathCobordism γ S) {c : ℝ}
    {φ : ℝ × ℝ → R3 × ℝ} {r : ℝ × ℝ} (hev : ∀ᶠ s in 𝓝 (φ r).2, δ s = γ (2 * s - c))
    (hφ : DifferentiableAt ℝ φ r) (hmem : ∀ᶠ x in 𝓝 r, doubleHeight c (φ x) ∈ S.carrier)
    (hw : 0 < Knot.wedge (Knot.rescaleCoframe 2 (S.coframe (doubleHeight c (φ r))))
      (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1))) :
    W.IsPositiveFrame δ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) := by
  intro U g hg hU a b ha hb
  obtain ⟨hU', hd⟩ := fderiv_eqn_double hγ.1 hg hev hU a
  rw [ha] at hd
  have hb' := (fderiv_eqn_double hγ.1 hg hev hU b).2
  rw [hb] at hb'
  set Φ := doubleHeight c ∘ φ
  have hΦ : DifferentiableAt ℝ Φ r := (hasFDerivAt_doubleHeight c _).differentiableAt.comp r hφ
  have hΦd : ∀ v, fderiv ℝ Φ r v = ((fderiv ℝ φ r v).1, 2 * (fderiv ℝ φ r v).2) := fun v => by
    rw [fderiv_comp r (hasFDerivAt_doubleHeight c _).differentiableAt hφ,
      (hasFDerivAt_doubleHeight c _).fderiv]
    simp
  obtain ⟨V, ξ, hξ, q, hq, hqr⟩ := S.exists_chart' (Φ r) hmem.self_of_nhds
  obtain ⟨⟨x, p⟩, h1⟩ := hξ.fderiv_mem_range_of_eventually_mem hΦ hmem hq hqr.symm (1, 0)
  obtain ⟨⟨y, p'⟩, h2⟩ := hξ.fderiv_mem_range_of_eventually_mem hΦ hmem hq hqr.symm (0, 1)
  have e1 : fderiv ℝ Φ r (1, 0) = x • fderiv ℝ ξ q (1, 0) + p • fderiv ℝ ξ q (0, 1) := by
    rw [← h1, ← Knot.continuousLinearMap_apply_prodMk]; rfl
  have e2 : fderiv ℝ Φ r (0, 1) = y • fderiv ℝ ξ q (1, 0) + p' • fderiv ℝ ξ q (0, 1) := by
    rw [← h2, ← Knot.continuousLinearMap_apply_prodMk]; rfl
  have hp := (h.isPositiveFrame hγ hξ hq).2 U g hg (by rw [hqr]; exact hU') (a.1, 2 * a.2)
    (b.1, 2 * b.2) (by rw [hqr]; exact hd.symm) (by rw [hqr]; exact hb'.symm)
  have hwx := hξ.wedge_pos hq
  rw [wedge_rescaleCoframe_two, ← hΦd, ← hΦd, e1, e2] at hw
  rw [hqr] at hwx
  have hJ : 0 < x * p' - p * y := by
    by_contra hJ
    simp only [Knot.wedge, map_add, map_smul, smul_eq_mul, Φ, Function.comp_apply] at hw hwx
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hJ)) hwx.le]
  have hf := frameDet_doubleHeight (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) a b
  rw [← hΦd, ← hΦd, e1, e2, frameDet_change_left] at hf
  nlinarith [mul_pos hJ hp]

/-- **The stack is the cobordism of the concatenation.** -/
theorem IsPathCobordism.stack {L M N : SpaceLink} {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism M.2 N.2} (h : W.IsPathCobordism γ S) (h' : W.IsPathCobordism γ' S')
    (hγ : W.IsTransversal γ) (hγ' : W.IsTransversal γ') (he : γ 1 = γ' 0) :
    W.IsPathCobordism (pathJoin γ γ') (S.stack S') := by
  have hev := eventually_pathJoin hγ hγ' he
  have hC : ∀ z : R3 × ℝ, z ∈ (S.stack S').carrier ↔
      pathPoint (pathJoin γ γ') z ∈ W.carrier := by
    intro z
    show (z.2 ≤ 1 / 2 ∧ (z.1, 2 * z.2) ∈ S.carrier) ∨
      (1 / 2 ≤ z.2 ∧ (z.1, 2 * z.2 - 1) ∈ S'.carrier) ↔ _
    rw [h.1, h'.1]
    simp only [mem_ofPred_eq, pathPoint]
    constructor
    · rintro (⟨ht, hm⟩ | ⟨ht, hm⟩)
      · rwa [((hev _).1 ht).self_of_nhds, sub_zero]
      · rwa [((hev _).2 ht).self_of_nhds]
    · intro hm
      rcases le_total z.2 (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by rwa [((hev _).1 ht).self_of_nhds, sub_zero] at hm⟩
      · exact Or.inr ⟨ht, by rwa [((hev _).2 ht).self_of_nhds] at hm⟩
  refine ⟨Set.ext hC, fun V φ hφ r hr U g hg hU a b => ?_⟩
  have hd := hφ.differentiableAt hr
  have key : ∀ {δ : ℝ → Q} {A B : SpaceLink} {T : Knot.LinkCobordism A.2 B.2} {c : ℝ},
      W.IsPathCobordism δ T → (∀ᶠ s in 𝓝 (φ r).2, pathJoin γ γ' s = δ (2 * s - c)) →
        ∀ᶠ x in 𝓝 r, doubleHeight c (φ x) ∈ T.carrier := fun {δ A B T c} hT he' => by
    filter_upwards [hφ.isOpen.mem_nhds hr,
      (continuous_snd.continuousAt.comp hd.continuousAt).eventually he'] with x hx hxe
    rw [hT.1]
    have := (hC _).1 (hφ.mapsTo hx)
    show (δ (2 * (φ x).2 - c), (φ x).1) ∈ W.carrier
    rw [Function.comp_apply] at hxe
    rw [← hxe]
    exact this
  have hw := hφ.wedge_pos hr
  simp only [Knot.LinkCobordism.stack] at hw
  by_cases ht : (φ r).2 ≤ 1 / 2
  · rw [if_pos ht] at hw
    exact isPositiveFrame_of_double hγ h ((hev _).1 ht) hd (key h ((hev _).1 ht))
      (by simpa [doubleHeight] using hw) U g hg hU a b
  · rw [if_neg ht] at hw
    exact isPositiveFrame_of_double hγ' h' ((hev _).2 (le_of_not_ge ht)) hd
      (key h' ((hev _).2 (le_of_not_ge ht))) (by simpa [doubleHeight] using hw) U g hg hU a b

/-- A regular parameter gives a transversal path at rest. -/
theorem IsRegular.isTransversal_const {q : Q} (h : W.IsRegular q) :
    W.IsTransversal fun _ => q := by
  refine ⟨contDiff_const, ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => h.1,
    fun U g hg z hz y => ?_⟩
  obtain ⟨v, hv⟩ := h.2 U g hg z.1 hz y
  exact ⟨(v, 0), by rw [fderiv_comp_pathPoint contDiff_const hg hz.1]; simpa [pathPoint] using hv⟩

/-- **The path at rest gives the cylinder.** -/
theorem isPathCobordism_cylinder {q : Q} (hq : W.IsRegular q) {L : SpaceLink}
    (hL : W.IsLevelLink q L) :
    W.IsPathCobordism (fun _ => q) (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) := by
  refine ⟨Set.ext fun z => Set.ext_iff.1 hL.1 z.1, fun V φ hφ r hr => ?_⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (show (φ r).1 ∈ L.2.carrier from hφ.mapsTo hr)
  have hz : φ r = (L.2 i s, (φ r).2) := Prod.ext hs.symm rfl
  have hc : {z : R3 × ℝ | z.1 ∈ L.2.carrier} =
      {z | pathPoint (fun _ : ℝ => q) z ∈ W.carrier} :=
    Set.ext fun z => Set.ext_iff.1 hL.1 z.1
  have hφ' : Knot.IsPositiveChart {z | pathPoint (fun _ : ℝ => q) z ∈ W.carrier}
      (Knot.LinkCobordism.cylinder L.2).coframe V φ := by
    rw [← hc]; exact hφ
  have hf := isTangentFrame_chart contDiff_const hφ' hr
  have hw := hφ.wedge_pos hr
  simp only [Knot.LinkCobordism.cylinder] at hw
  rw [← hs, L.2.velocityAt_apply] at hw
  rw [hz] at hf ⊢
  exact (collar_wedge_pos_iff hq.isTransversal_const (t := (φ r).2)
    (Eventually.of_forall fun _ => rfl) hL i s hf).1 hw

end LevelFamily

end Lasagna.GlTwo

end
