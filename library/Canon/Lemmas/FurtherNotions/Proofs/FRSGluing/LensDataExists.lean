/-
The data for the comparison of the two gluings of a filling exist.
-/
import Canon.DefectTQFT.Proofs.Collar.Straighten
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Figure
import Canon.DefectTQFT.Proofs.FRS.GluingMap.LensData
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.FurtherTheory.FRSGluing.LensDepth
import Canon.Lemmas.FurtherTheory.FRSGluing.SphereMaps
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.VerticalCollar

/-!
# The data of the comparison exist

Balls with outward arcs have coordinates in which the lines of their collar are vertical near the
poles, that is, near the ends of the arcs.  A gluing cobordism of caps is absorbed in a collar of
small depth, where these coordinates fit the lenses.  So the data that compare the two gluings of a
filling of a surface cut twice exist.

## Main results

* `FurtherNotions.FRSGluing.exists_isArcReading_vertical`: the coordinates.
* `FurtherNotions.FRSGluing.exists_isLensData`: the data.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter
open DefectTQFT DefectTQFT.FRS FurtherTheory.FRSGluing
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint)
open DefectTQFT.RoundSphere (S2 contMDiffAt_ofSpace ofSpace sqLength)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Vertical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {coupon : ∀ i, (U' i)ᘁ ⟶ U i} {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ k : ℝ}

/-- The straight ribbons of a collar that is vertical near the poles lie on the arcs. -/
theorem ribbonsOver_subset_figure (hB : IsArcReading sphere U U' coupon B Ψ δ)
    (hS : IsSpheres sphere U U') (hk : 0 < k)
    {c : EuclideanHalfSpace 1 × H.surface.carrier → B.toBordismB.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) {ε : ℝ}
    (he : ∀ t i u b, halfLineCoord t < ε → 3 / 4 ≤ side b * height u → Ψ (c (t, sphere i u)) =
      (i, (spacePoint u).1, (spacePoint u).2.1, (spacePoint u).2.2 -
        side b * k * collarProfile (collarProfile (halfLineCoord t)))) :
    ribbonsOver (collarLine c true) H.marks
      {v | -outward true * v ∈ Ioo 0 (min ε (3 / (4 * k)))} ⊆ B.graph.figure.1 := by
  intro z hz
  obtain ⟨m, hm, v, hv, α, hα, β, hβ, e, rfl⟩ := mem_ribbonsOver_iff.1 hz
  obtain ⟨i, b, hmp⟩ := hS.marks_only m hm
  obtain ⟨m', hm', hmp', hpos, hcol, a, ha, hvec⟩ := hS.marks i b
  obtain rfl : m' = m := H.injOn_pt hm' hm (hmp'.trans hmp.symm)
  have hpole : spacePoint (ofSpace (pole b)) = pole b :=
    spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole])
  have hpole2 : (pole b).2.2 = side b := by cases b <;> simp [pole, side]
  set t := -outward true * v
  obtain ⟨ht0, ht1⟩ : t ∈ Ioo 0 (min ε (3 / (4 * k))) := hv
  have hcoord : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht0.le
  set φ : ℝ → ℝ := fun t => collarProfile (collarProfile t)
  set w := c (halfLineMk t, m'.pt)
  set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) w
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => collarLine c true (t, m'.pt)) v 1
  set N : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c true (v, y)) m'.pt m'.vec
  have hΨ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) w :=
    hB.contMDiff.mdifferentiableAt (by simp)
  have hline := mdifferentiableAt_collarLine hc (top := true) ht0 m'.pt
  have hφt : 0 < φ t ∧ φ t ≤ t := by
    have h1 : ∀ {s : ℝ}, 0 < s → 0 < collarProfile s ∧ collarProfile s ≤ s := fun {s} hs =>
      ⟨div_pos hs (by linarith), div_le_self hs.le (by linarith)⟩
    exact ⟨(h1 (h1 ht0).1).1, (h1 (h1 ht0).1).2.trans (h1 ht0).2⟩
  have hkφ : k * φ t ≤ 3 / 4 := by
    have h1 : φ t * (4 * k) ≤ 3 :=
      (le_div_iff₀ (by positivity)).1 (hφt.2.trans (ht1.trans_le (min_le_right _ _)).le)
    linarith
  have hu0 : 3 / 4 < side b * height (ofSpace (pole b)) := by
    rw [height, hpole, hpole2]
    cases b <;> norm_num [side]
  have hread : ∀ s, 0 ≤ s → s < ε → Ψ (c (halfLineMk s, m'.pt)) =
      (i, (0 : ℝ), (0 : ℝ), side b - side b * k * φ s) := fun s hs hsε => by
    rw [hmp, he _ i _ b (by rwa [halfLineCoord_mk_of_nonneg hs]) hu0.le, hpole, hpole2,
      halfLineCoord_mk_of_nonneg hs]
    rfl
  have htan : L D = ((0 : ℝ), (0 : ℝ), side b * k * (1 / (1 + 4 * t) ^ 2)) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => collarLine c true (s, m'.pt)) v :=
      MDifferentiableAt.comp (g := collarLine c true) v hline
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have h2 : HasDerivAt (fun s => ((0 : ℝ), (0 : ℝ), side b - side b * k * φ (-outward true * s)))
        ((0 : ℝ), (0 : ℝ), side b * k * (1 / (1 + 4 * t) ^ 2)) v := by
      have h := (((hasDerivAt_profile ht0.le).comp v
        ((hasDerivAt_id v).const_mul (-outward true))).const_mul (side b * k)).const_sub (side b)
      refine (hasDerivAt_const v (0 : ℝ)).prodMk ((hasDerivAt_const v (0 : ℝ)).prodMk
        (h.congr_deriv ?_))
      simp [outward]
    have h3 : (fun x => (Ψ x).2) ∘ (fun s => collarLine c true (s, m'.pt)) =ᶠ[𝓝 v]
        fun s => ((0 : ℝ), (0 : ℝ), side b - side b * k * φ (-outward true * s)) := by
      have h : ∀ᶠ s in 𝓝 v, -outward true * s ∈ Ioo 0 ε :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Ioo_mem_nhds ht0 (ht1.trans_le (min_le_left _ _)))
      filter_upwards [h] with s hs
      exact congrArg Prod.snd (hread _ hs.1.le hs.2)
    refine (mfderiv_comp_apply v hΨ h1 1).symm.trans ?_
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv]
    exact one_smul ℝ ((0 : ℝ), (0 : ℝ), side b * k * (1 / (1 + 4 * t) ^ 2))
  have hnor : L N = ((0 : ℝ), a, (0 : ℝ)) := by
    set g : ℝ × ℝ × ℝ → H.surface.carrier := sphere i ∘ ofSpace
    have hgp : g (pole b) = m'.pt := hmp.symm
    have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) :=
      (contMDiffAt_ofSpace (by cases b <;> simp [sqLength, pole])).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) g (pole b) :=
      ((hS.oriented i _).1.mdifferentiableAt (by simp)).comp _ hs
    set G : H.surface.carrier → ℝ × ℝ × ℝ := fun y => (Ψ (collarLine c true (v, y))).2
    have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c true (v, y)) m'.pt :=
      MDifferentiableAt.comp (g := collarLine c true) m'.pt hline
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hGd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G m'.pt :=
      MDifferentiableAt.comp (g := fun x => (Ψ x).2) m'.pt hΨ hsurf
    set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G m'.pt
    have h1 : L N = A m'.vec := (mfderiv_comp_apply m'.pt hΨ hsurf _).symm
    have h2 : A (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) g (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) =
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      have h3 : G ∘ g =ᶠ[𝓝 (pole b)]
          fun p => spacePoint (ofSpace p) - (0, 0, side b * k * φ t) := by
        have h : ∀ᶠ p in 𝓝 (pole b), 3 / 4 < side b * height (ofSpace p) :=
          ((continuous_const.mul (contMDiff_spacePoint.continuous.snd.snd)).continuousAt.comp
            hs.continuousAt).eventually (lt_mem_nhds hu0)
        filter_upwards [h] with p hp
        show (Ψ (c (halfLineMk t, sphere i (ofSpace p)))).2 = _
        rw [he _ i _ b (by rw [hcoord]; exact ht1.trans_le (min_le_left _ _)) hp.le, hcoord]
        exact Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl)
      have h4 := DefectTQFT.FlatDisc.spaceRate_ofSpace (q := pole b)
        (v := ((0 : ℝ), (1 : ℝ), (0 : ℝ))) (by cases b <;> simp [sqLength, pole]) (by simp [pole])
      have h5 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (spacePoint ∘ ofSpace) (pole b) :=
        (contMDiff_spacePoint.mdifferentiableAt (by simp)).comp _ hs
      have h6 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (G ∘ g) (pole b) :
          (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ (spacePoint ∘ ofSpace) (pole b) := by
        rw [h3.mfderiv_eq, mfderiv_eq_fderiv]
        exact fderiv_sub_const _
      have h7 : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) G (g (pole b)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ) = A := by
        rw [hgp]
      have h8 := mfderiv_comp_apply (pole b) (g := G) (f := g) (hgp.symm ▸ hGd) hgd
        ((0 : ℝ), (1 : ℝ), (0 : ℝ))
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ => L _) h7).symm.trans
        (h8.symm.trans
          ((congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (0, 1, 0)) h6).trans ?_))
      rw [← mfderiv_eq_fderiv]
      exact (mfderiv_comp_apply (pole b) (contMDiff_spacePoint.mdifferentiableAt (by simp)) hs
        _).trans h4
    rw [h1, hvec]
    refine (map_smul A a _).trans ((congrArg (a • ·) h2).trans ?_)
    simp
  rw [hB.figure_fst]
  refine ⟨i, b, 1 - k * φ t, ⟨by linarith, by nlinarith [hφt.1]⟩,
    α * (k * (1 / (1 + 4 * t) ^ 2)), by positivity, β * a, by positivity,
    e * (side b * k * (1 / (1 + 4 * t) ^ 2)), ?_, hcol, ?_, ?_⟩
  · refine (hread t ht0.le (ht1.trans_le (min_le_left _ _))).trans ?_
    rw [mul_sub, mul_one, ← mul_assoc]
  · refine (map_smul L _ D).trans ?_
    rw [htan, hpos]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp [outward]
    ring
  · refine (map_add L _ _).trans ((congrArg₂ (· + ·) (map_smul L β N) (map_smul L e D)).trans ?_)
    rw [htan, hnor]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- **Coordinates of the balls in which their collar is vertical near the poles.** -/
theorem exists_isArcReading_vertical (hB : IsArcReading sphere U U' coupon B Ψ δ)
    (hS : IsSpheres sphere U U') (hk : 0 < k) : ∃ Ψ', IsArcReading sphere U U' coupon B Ψ' δ ∧
      ∀ i b, ∀ᶠ p in 𝓝 ((halfLineMk 0, ofSpace (pole b)) : EuclideanHalfSpace 1 × S2),
        Ψ' (B.toBordismB.outCollar (p.1, sphere i p.2)) = (i, (spacePoint p.2).1,
          (spacePoint p.2).2.1, (spacePoint p.2).2.2 -
            side b * k * collarProfile (collarProfile (halfLineCoord p.1))) := by
  obtain ⟨c, hc, hci, hc0, ε, hε, he⟩ := exists_verticalCollar hB hS.surjective hk
  obtain ⟨ρ, hρ, hst⟩ := B.graph.exists_isStraightBelow_outCollar
  obtain ⟨Φ, d, hd, hΦ, -, hΦo, hΦf⟩ := exists_diffeomorph_straighten B.graph
    (c := B.toBordismB.outCollar) (c' := c) H.finite_marks H.injOn_pt hρ
    (show 0 < min ε (3 / (4 * k)) by positivity) hst B.toBordismB.isLocalDiffeomorph_outCollar
    B.toBordismB.injective_outCollar hc hci hc0 (ribbonsOver_subset_figure hB hS hk hc he)
  refine ⟨Ψ ∘ Φ.symm, isArcReading_comp_symm hB Φ (fun x => ?_) (fun y => ?_) hΦf, fun i b => ?_⟩
  · exact Orientation.preservesAt_neg_neg_iff.1 (hΦo _ _ B.toBordismB.reverses_outCollar x)
  · rw [← hc0, hΦ _ (by rwa [halfLineCoord_mk_of_nonneg le_rfl])]
    exact (hc0 y).symm
  · have hpole : spacePoint (ofSpace (pole b)) = pole b :=
      spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole])
    have h1 : ∀ᶠ p in 𝓝 ((halfLineMk 0, ofSpace (pole b)) : EuclideanHalfSpace 1 × S2),
        halfLineCoord p.1 < min d ε := (continuous_halfLineCoord.comp continuous_fst).continuousAt
      |>.eventually (gt_mem_nhds (by
        show halfLineCoord (halfLineMk 0) < min d ε
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        positivity))
    have h2 : ∀ᶠ p in 𝓝 ((halfLineMk 0, ofSpace (pole b)) : EuclideanHalfSpace 1 × S2),
        3 / 4 < side b * height p.2 :=
      (continuous_const.mul ((contMDiff_spacePoint.continuous.comp
        continuous_snd).snd.snd)).continuousAt.eventually (lt_mem_nhds (by
          show 3 / 4 < side b * (spacePoint (ofSpace (pole b))).2.2
          rw [hpole]
          cases b <;> norm_num [pole, side]))
    filter_upwards [h1, h2] with p hp hp'
    rw [← he _ i _ b (hp.trans_le (min_le_right _ _)) hp'.le]
    exact congrArg Ψ (Φ.symm_apply_eq.2 (hΦ _ (hp.trans_le (min_le_left _ _))).symm)

end Vertical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- **The two gluings of a filling can be compared.** -/
theorem exists_isLensData {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}
    {glue : S.surface.carrier → E.surface.carrier} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}
    {A : DecoratedCobordism DecoratedSurface.empty S}
    {B : DecoratedCobordism DecoratedSurface.empty H} {N : DecoratedCobordism S E}
    {X : DecoratedCobordism DecoratedSurface.empty E} (hσ : Matches T P σ)
    (hc : ∀ i, Arrow.mk (P.coupon (σ i)) = Arrow.mk (coupon i))
    (hg : ∀ x ∉ equators f, glue (T.rest x) = x) (hN : IsFoldedCobordism P glue N)
    (hX : A.IsGluing N X) (hB : IsOutwardArcBalls T.sphere U U' coupon B) :
    ∃ j k, BordismB.IsGluing A.toBordismB N.toBordismB X.toBordismB j k ∧
      ∃ Ψ δ Q D s d ρ, IsLensData T P σ glue coupon A B Ψ δ X j Q D s d ρ := by
  obtain ⟨-, q₀, δ, hq₀⟩ := hN.exists_param
  obtain ⟨q, hq⟩ := hq₀.exists_normal
  obtain ⟨ρ, hρ, hst⟩ := A.graph.exists_isStraightBelow_outCollar
  obtain ⟨c₀, hc₀, hm⟩ := exists_lensDepth (half_pos hρ)
  obtain ⟨j, k, hjk, Q, D, s, hs, hsD, hD, hQ⟩ := IsGluingParam.exists_absorption hq hX
    (show 0 < c₀ / 4 by positivity)
  obtain ⟨-, Ψ₀, δ₀, hΨ₀⟩ := isOutwardArcBalls_iff.1 hB
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_isArcReading_width hΨ₀ hq₀.width
  obtain ⟨Ψ, hΨ, hv⟩ := exists_isArcReading_vertical hΨ₁ T.isSpheres
    (inv_pos.2 (show 0 < 4 * s by positivity))
  exact ⟨j, k, hjk, Ψ, δ, Q, D, s, ρ / 2, ρ, hσ, hc, hg, hΨ, hv, hQ, hs, hst, half_pos hρ,
    half_lt_self hρ, hm _ (by positivity) (by linarith)⟩

end FurtherNotions.FRSGluing

end
