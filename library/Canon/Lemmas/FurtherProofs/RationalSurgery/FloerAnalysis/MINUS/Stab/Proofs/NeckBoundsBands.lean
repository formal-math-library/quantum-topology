/-
Away from few squares a disc of a long neck is split, with the sum near the cross.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.LiftHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsBump
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelGradings

/-!
# The bands of a long neck

A disc of multiplicity `k` has a point on the circle `‖ζ‖ = t ^ 12` or `‖ζ‖ = t ^ 3` only near
the at most `2 k` times at which it meets the divisors of two chosen points of the circles: on the
bands about them the path is `i` and there are bumps of small Dirichlet integral.  Farther from
these times exactly one point is inside either circle, so the disc is split, its sum in the torus
is the pinch of that point and is holomorphic, and having little energy it is near the cross.

## Main results

* `FloerAnalysis.Stab.mdifferentiableAt_torusSum_splitPath`: the sum on the split tuples.
* `FloerAnalysis.Stab.IsNeckModel.exists_band_times`: the times of a band.
* `FloerAnalysis.Stab.IsNeckModel.exists_squares`: the squares.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- The sum of a tuple of which all points but one go to the centre. -/
theorem torusSum_eq_of_points_eq_cons {S : Type*} [TopologicalSpace S] {d : ℕ}
    {π : S → AngleTorus} {x : SymmetricProductSpace S d} {e : S} {s : Multiset S}
    (hx : points x = e ::ₘ s) (hs : ∀ a ∈ s, π a = torusCenter) : torusSum π x = π e := by
  have h : ∀ g : AngleTorus → Circle,
      g torusCenter * ((points x).map fun p => g (π p) / g torusCenter).prod = g (π e) := by
    intro g
    rw [hx, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_eq_one fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      rw [hs a ha, div_self']]
    rw [mul_one, mul_div_cancel]
  exact Prod.ext (h fun q => q.1) (h fun q => q.2)

section Split

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [Nonempty X] {c c₀ : BoundaryCoordinates X 1} {l r ρ B : ℝ} {β : ℂ → ℝ} {d : ℕ}

/-- **The sum on the split tuples** is the pinch of the point inside, so the split path turns its
derivative into `i` when that point is inside the region where the cut-off is one. -/
theorem mdifferentiableAt_torusSum_splitPath (hsh : IsShrunkCoordinate c c₀ l)
    (hβ : IsNeckCutoff β B r) (hlr : 4 * l ≤ r) (hrρ : 2 * r ≤ ρ) (hρ4 : ρ < 4)
    (χ : ModelSurface c → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (s : ℝ)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ (splitChart (d := d) (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ)).target)
    (he : ∀ a ∈ (oldMap c).source, oldMap c a ∈ points y → a ∈ (c₀.coord 0).source →
      ‖c₀.coord 0 a‖ < ρ → ‖c₀.coord 0 a‖ < r) :
    MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
        (torusSum (pinchMap c (neckFunction c₀ β l))) y ∧
      ∀ a : Fin (d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum (pinchMap c (neckFunction c₀ β l))) y
            (splitPath (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
              (disjoint_outerPiece_innerSide c c₀ ρ) χ J s y a) =
          Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
            (torusSum (pinchMap c (neckFunction c₀ β l))) y a) := by
  set π := pinchMap c (neckFunction c₀ β l) with hπ
  set f := outerPiece c c₀ ρ with hfdef
  set Φ := splitChart (d := d) f (isOpen_innerSide c c₀ ρ)
    (disjoint_outerPiece_innerSide c c₀ ρ) with hΦ
  have hlρ : 4 * l ≤ ρ := by linarith [hβ.pos]
  have hfs : ∀ x ∈ f.source, x ∈ (oldMap c).source := fun x hx => hx.1
  have hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source :=
    ((contMDiffOn_oldMap c).1.mono fun x hx => hfs x hx)
  have hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target :=
    ((contMDiffOn_oldMap c).2.mono fun q hq => ((mem_outerPiece_target).1 hq).2).congr
      fun q _ => rfl
  -- on the target the sum is the pinch of the point inside
  have hval : ∀ p ∈ Φ.source, torusSum π (Φ p) = π p.2 := by
    intro p hp
    obtain ⟨hps, hpW⟩ := (mem_splitChart_source _ _ _).1 hp
    refine torusSum_eq_of_points_eq_cons
      (by rw [hΦ, coe_splitChart, points_gluePoint]) fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    refine hsh.pinchMap_eq_center hβ hlr (hfs x (hps x hx)) fun h0 => ?_
    have := (hsh.mem_outerPiece_source hlρ hρ4).1 (hps x hx)
    simp only [h0, true_and, not_le] at this
    exact hrρ.trans this.le
  have hev : torusSum π =ᶠ[𝓝 y] fun y' => π (Φ.symm y').2 := by
    filter_upwards [Φ.open_target.mem_nhds hy] with y' hy'
    conv_lhs => rw [← Φ.right_inv hy']
    exact hval _ (Φ.map_target hy')
  set p := Φ.symm y with hp
  have hps : p ∈ Φ.source := Φ.map_target hy
  obtain ⟨-, hpW⟩ := (mem_splitChart_source _ _ _).1 hps
  -- the pinch is holomorphic at that point
  have hmem : p.2 ∈ points y := by
    rw [← Φ.right_inv hy, hΦ, coe_splitChart, points_gluePoint]
    exact Multiset.mem_cons_self _ _
  have hπd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π p.2 :=
    (hsh.eventually_mdifferentiableAt_pinchMap hβ hlr fun a ha hae ha₀ => Or.inl
      (he a ha (hae ▸ hmem) ha₀ ((hsh.oldMap_mem_innerSide_iff hlρ ha).1
        (hae ▸ hpW)).2)).self_of_nhds
  have hπr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π p.2 :=
    ((hsh.isPinchFunction hβ hlr).contMDiff p.2).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      Φ.symm y :=
    ((contMDiffOn_splitChart_symm f _ _ hf hf').contMDiffAt
      (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (Prod.snd : SymmetricProductSpace X d × ModelSurface c → ModelSurface c) p :=
    mdifferentiableAt_snd
  have hcomp : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y' => π (Φ.symm y').2) y
      ((torusDeriv π p.2).comp ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ).comp
        (splitDerivInv f (isOpen_innerSide c c₀ ρ) (disjoint_outerPiece_innerSide c c₀ ρ) y))) := by
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, ℂ)) p).comp y
      hsymm.hasMFDerivAt
    exact hπr.hasMFDerivAt.comp y h1
  have hts := hcomp.congr_of_eventuallyEq hev
  refine ⟨hts.mdifferentiableAt, fun a => ?_⟩
  rw [hts.mfderiv]
  set w := splitDerivInv f (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ) y a with hw
  obtain ⟨v, τ⟩ := w
  have hinv := splitDeriv_inverse f (isOpen_innerSide c c₀ ρ)
    (disjoint_outerPiece_innerSide c c₀ ρ) hf hf' hps
  have hya : a = splitDeriv f (isOpen_innerSide c c₀ ρ) (disjoint_outerPiece_innerSide c c₀ ρ) p
      (v, τ) := by
    have h := hinv.2 a
    rw [← hΦ, hp, Φ.right_inv hy] at h
    rw [hw]
    exact h.symm
  have happ := splitPath_apply f (isOpen_innerSide c c₀ ρ)
    (disjoint_outerPiece_innerSide c c₀ ρ) hf hf' (χ := χ) (J := J) s (x := p.1) (e := p.2) hps v τ
  rw [← hΦ] at happ
  rw [hp, Φ.right_inv hy] at happ
  show torusDeriv π p.2 (splitDerivInv f (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ) y
      (splitPath f (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ) χ J s y a)).2 = Complex.I * torusDeriv π p.2
          (splitDerivInv f (isOpen_innerSide c c₀ ρ) (disjoint_outerPiece_innerSide c c₀ ρ) y a).2
  rw [← hw]
  conv_lhs => rw [hya]
  rw [happ]
  have h3 := hinv.1 (Scaling.scaleToI (χ p.2) (Scaling.modelMap (J s p.1)) v, Complex.I * τ)
  rw [← hΦ, hp, Φ.right_inv hy] at h3
  rw [h3]
  exact mfderiv_smul_I_of_mdifferentiableAt hπd τ

end Split

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {x y : D.Generator} {k : ℕ}
  {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper))
    (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
    (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper))
    (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ)
  (hmult : ∀ p ∈ (oldMap c).source,
    p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) →
    IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c p) φ k)

include hM hu hmult

/-- **The times of a band.**  The disc has a point on the circle `‖ζ‖ = t ^ n` of a band where
the path is `i` only near at most `k` times. -/
theorem IsNeckModel.exists_band_times {n : ℕ} (hn19 : n + 1 ≤ 18)
    (hband : neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)) ⊆
      neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2)
    {ψ : ModelSurface c → ℝ} {I δ : ℝ}
    (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)))
    (hψ1 : ∀ p ∈ neckCircle c S.coord (t ^ n), 1 ≤ ψ p) (hI0 : 0 ≤ I)
    (hI : ∫⁻ z in ((oldMap c).symm ≫ₕ S.coord.coord 0) ''
        neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap c).symm ≫ₕ S.coord.coord 0).symm) z) ≤
      ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((D.d + 1 : ℕ) * k * I) < δ) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ k ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w ∈ T, δ < dist z w) → ∀ p ∈ points (stripForm u z),
        p ∉ neckCircle c S.coord (t ^ n) := by
  have hsh := hM.shrunk
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  set U := neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)) with hU
  set a : Fin (D.d + 1) → Set (ModelSurface c) :=
    range ∘ (modelDiagram D c hc hdis).lower with ha
  set b : Fin (D.d + 1) → Set (ModelSurface c) :=
    range ∘ (modelDiagram D c hc hdis).upper with hb
  let φ' : WhitneyClass (torus a) (torus b) (modelGenerator hc hdis x).1
    (modelGenerator hc hdis y).1 := φ
  set V : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) :=
    SymmetricProductSpace.mk '' ⋃ j, (fun q : Fin (D.d + 1) → ModelSurface c => q j) ⁻¹' U
  have hV : IsOpen V := SymmetricProductSpace.isOpenMap_mk _
    (isOpen_iUnion fun j => (isOpen_neckBand _ _).preimage (continuous_apply j))
  have hpV : ∀ p ∈ U, ∀ q : Fin (D.d + 1) → ModelSurface c, (∃ j, q j = p) →
      SymmetricProductSpace.mk q ∈ V := fun p hp q ⟨j, hj⟩ =>
    mem_image_of_mem _ (mem_iUnion.2 ⟨j, show q j ∈ U from hj ▸ hp⟩)
  have hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ∀ v : Fin (D.d + 1) → ℂ,
      J' s y v = Complex.I • v := by
    rintro s hs _ ⟨q, hq, rfl⟩ v
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact hM.eq_I_band s hs _ ⟨q j, mem_points_mk.2 ⟨j, rfl⟩, hband hj⟩ v
  have hl20 : 4 * t ^ 20 ≤ t ^ (n + 1) := by
    refine le_trans ?_ (pow_le_pow_of_le_one ht.le ht1.le hn19)
    have h2 : 4 * t ^ 2 ≤ 1 := by nlinarith [hM.lt_half]
    nlinarith [pow_pos ht 18, mul_le_mul_of_nonneg_left h2 (pow_pos ht 18).le]
  -- the points of the band are off the circles, of multiplicity `k`
  have hoff : ∀ p ∈ U, p ∈ offCurves a b ∧
      IsClassMultiplicity a b p φ' (k : ℤ) := by
    rintro _ ⟨q, ⟨hq, hq₀, hqn, -⟩, rfl⟩
    have hqw := S.source_subset hq₀
    refine ⟨(oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (fun hqc => ?_)
      (connectedComponentIn_subset _ _ hqw)).2, hmult q hq hqw⟩
    have := ((hsh.mem_source q).1 hqc).2
    linarith
  have hhol : Bubble.IsHolomorphicIn V u := Bubble.IsHolomorphicIn.of_mem_moduliSpace hJ hu
  obtain ⟨hwd, hcls, -⟩ := hu.2
  have hcount : ∀ p ∈ U,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard ≤ k := by
    intro p hp
    obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le (S := ModelSurface c) (a := a)
        (b := b)
      (φ := φ') (n := (k : ℤ)) hV
      (fun j h => (hoff p hp).1 (Or.inl (mem_iUnion.2 ⟨j, h⟩)))
      (fun j h => (hoff p hp).1 (Or.inr (mem_iUnion.2 ⟨j, h⟩))) (hpV p hp) (hoff p hp).2 hwd hcls
      hhol
    exact ⟨hfin, by exact_mod_cast hle⟩
  obtain ⟨hv, ⟨E, hEf, -, hnd⟩, -⟩ :=
    exists_strip_facts (D := modelDiagram D c hc hdis) A' hM.isPath hu
  have hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (stripForm u z)).Nodup}.Countable :=
    (hEf.subset fun z hz => by_contra fun h =>
      hz.2 (hnd z (prod_mono Ioo_subset_Icc_self subset_rfl hz.1) h)).countable
  -- a point of the circle
  have hcirc_pos : t ^ 20 / 4 < t ^ n := by
    have : t ^ (n + 1) ≤ t ^ n := pow_le_pow_of_le_one ht.le ht1.le (by omega)
    linarith [pow_pos ht 20]
  have hn4 : t ^ n < 4 := (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)
  have hwt : ((t ^ n : ℝ) : ℂ) ∈ (S.coord.coord 0).target := by
    rw [S.target, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hn4
  set q := oldMap c ((S.coord.coord 0).symm ((t ^ n : ℝ) : ℂ)) with hqdef
  have hq : q ∈ neckCircle c S.coord (t ^ n) := by
    refine ⟨_, ⟨hsh.mem_oldMap_source fun h => ?_, (S.coord.coord 0).map_target hwt, ?_⟩, rfl⟩
    · rw [(S.coord.coord 0).right_inv hwt, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h
      linarith [h.2]
    · rw [mem_preimage, (S.coord.coord 0).right_inv hwt, mem_sphere_zero_iff_norm,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hqU : q ∈ U := hψU (subset_tsupport ψ fun h => by linarith [hψ1 q hq])
  obtain ⟨hfin, hle⟩ := hcount q hqU
  refine ⟨hfin.toFinset, by rwa [← ncard_eq_toFinset_card _ hfin], fun z hz hfar p hp hpc => ?_⟩
  let J₂ : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y :=
    fun z => J' z.1
  have hv' : IsStripSolution (torus b) (torus a) J₂ univ (stripForm u) :=
    hv
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  obtain ⟨w, hw, hqw, hzw⟩ := exists_near_divisor_time (S := ModelSurface c) (a := a) (b := b)
    hv' hV (fun z hz => hJ z.1 hz.1) hdiag oldMap_symm_trans_mem_maximalAtlas (isOpen_neckBand _ _)
    (neckBand_subset_chart _ _) hpV
    (fun p hp j => ⟨fun h => (hoff p hp).1 (Or.inl (mem_iUnion.2 ⟨j, h⟩)),
      fun h => (hoff p hp).1 (Or.inr (mem_iUnion.2 ⟨j, h⟩))⟩)
    hcount hψ hψ0 hψU hI0 hI hδ hδ₁ hIδ
    (hsh.isPreconnected_neckCircle hcirc_pos hn4) hψ1 hq hz ⟨p, hp, hpc⟩
  exact (hfar w (hfin.mem_toFinset.2 ⟨hw, hqw⟩)).not_ge hzw

omit hmult in
/-- On the edge `s = 0` one point is inside every circle of the neck. -/
theorem IsNeckModel.countP_edge {ρ : ℝ} (hρ : 4 * t ^ 20 ≤ ρ) (s : ℝ) [DecidablePred
    (· ∈ innerSide c S.coord ρ)] :
    (points (stripForm u (0, s))).countP (· ∈ innerSide c S.coord ρ) = 1 := by
  classical
  obtain ⟨p, hp, hpe⟩ : ∃ p : Fin (D.d + 1) → ModelSurface c,
      (∀ j, p j ∈ range (modelCircles D c D.upper torusUpper j)) ∧
        SymmetricProductSpace.mk p = stripForm u (0, s) :=
    StripDisc.stripForm_mem_of_zero hu.2.1 s
  rw [show points (stripForm u (0, s)) = points (SymmetricProductSpace.mk p) from
    congrArg points hpe.symm]
  erw [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
  obtain ⟨-, hup, -⟩ := notMem_coord_source D S.coord S.disjoint
  obtain ⟨-, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hset : (Finset.univ.filter fun j : Fin (D.d + 1) => p j ∈ innerSide c S.coord ρ) =
      {Fin.last D.d} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hj => ?_, ?_⟩
    · by_contra hne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      obtain ⟨τ, hτ⟩ : p i.castSucc ∈ range (oldMap c ∘ D.upper i) := by
        simpa [modelCircles] using hp i.castSucc
      rw [← hτ, Function.comp_apply, hM.shrunk.oldMap_mem_innerSide_iff hρ
        (oldPiece_source_subset c (hus i (mem_range_self τ)))] at hj
      exact hup i τ hj.1
    · rintro rfl
      obtain ⟨τ, hτ⟩ : p (Fin.last D.d) ∈ range (newMap c ∘ torusUpper) := by
        simpa [modelCircles] using hp (Fin.last D.d)
      rw [← hτ]
      exact Or.inl ((newMap c).map_source
        (torusCircles_subset_source c hc (Or.inr (mem_range_self τ))))
  exact (congrArg Finset.card hset).trans (Finset.card_singleton _)

omit hM hu hmult in
/-- A number outside all squares about the points off the axes is near the cross. -/
theorem proj_mem_crossNbhd_of_notMem_cell {w : ℂ}
    (h : ∀ m n : ℤ, Complex.I * w ∉ Pinch.cell (1 / 4) m n) :
    AngleTorus.proj w ∈ crossNbhd (1 / 2) := by
  by_contra hbad
  simp only [proj_mem_crossNbhd_iff, not_or, not_exists, not_lt] at hbad
  have hπ := Real.pi_gt_three
  have key : ∀ x : ℝ, (∀ m : ℤ, 1 / 2 ≤ |x - 2 * Real.pi * m|) →
      ∃ m : ℤ, x ∈ Ioo (2 * Real.pi * m + 1 / 4) (2 * Real.pi * (m + 1) - 1 / 4) := by
    intro x hx
    refine ⟨⌊x / (2 * Real.pi)⌋, ?_⟩
    have h1 := Int.floor_le (x / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (x / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    have a1 := hx ⌊x / (2 * Real.pi)⌋
    have a2 := hx (⌊x / (2 * Real.pi)⌋ + 1)
    rw [abs_of_nonneg (by linarith)] at a1
    push_cast at a2
    rw [abs_of_nonpos (by linarith)] at a2
    constructor <;> linarith
  obtain ⟨m, hm⟩ := key (-w.im) fun j => by
    have := hbad.2 (-j)
    push_cast at this
    rwa [show -w.im - 2 * Real.pi * j = -(w.im - 2 * Real.pi * -(j : ℝ)) by ring, abs_neg]
  obtain ⟨n, hn⟩ := key w.re hbad.1
  exact h m n ⟨by simpa using hm, by simpa using hn⟩

/-- **The squares.**  Farther than `δ` from at most `2 k` times the disc is split at
`‖ζ‖ = t ^ 3` with the sum in the torus near the cross, if the bumps of both bands have small
Dirichlet integral `I` and `∂F/∂s + i ∂F/∂t` has small square integral `E`. -/
theorem IsNeckModel.exists_squares {I E δ r δ' : ℝ} (hI0 : 0 ≤ I)
    (hbump : ∀ n : ℕ, n = 12 ∨ n = 3 → ∃ ψ : ModelSurface c → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)) ∧
      (∀ p ∈ neckCircle c S.coord (t ^ n), 1 ≤ ψ p) ∧
      ∫⁻ z in ((oldMap c).symm ≫ₕ S.coord.coord 0) ''
          neckBand c S.coord (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap c).symm ≫ₕ S.coord.coord 0).symm) z) ≤
          ENNReal.ofReal I)
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ' : 0 < δ') (hδ'r : (4 * (2 * k : ℕ) + 5) * δ' ≤ r)
    (hrδ : 2 * r ≤ δ) (hIδ : 16 * ((D.d + 1 : ℕ) * k * I) < δ')
    {F : ℝ × ℝ → ℂ} {Ef : Set (ℝ × ℝ)} (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hEf : Ef.Finite) (hEO : Ef ⊆ Pinch.openStrip)
    (hFs : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Efᶜ))
    (hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z))
    (hF0 : ∀ s, (F (0, s)).re = 0) (hF1 : ∀ s, (F (1, s)).im = 0)
    (hFb : ∃ b : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F z‖ ≤ b) (hE0 : 0 ≤ E)
    (hfin : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) ≤ ENNReal.ofReal E)
    (hdb : ∫⁻ z in Pinch.openStrip,
      ENNReal.ofReal (‖Pinch.partialS F z + Complex.I * Pinch.partialT F z‖ ^ 2) ≤
        ENNReal.ofReal E)
    (hEr : 256 * E < r * (1 - Real.cos (1 / 4)) ^ 4) (hEU : E < 1) :
    ∃ Z : Fin (2 * k) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ i, δ < dist z (Z i)) →
      stripForm u z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
        (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _)).target ∧
      torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z) ∈
        crossNbhd (1 / 2) := by
  classical
  have hsh := hM.shrunk
  have ht := hM.pos
  have hth := hM.lt_half
  have ht1 : t < 1 := hth.trans (by norm_num)
  have hpow : ∀ m n : ℕ, m < n → 2 * t ^ n ≤ t ^ m := fun m n hmn => by
    have h := pow_le_pow_of_le_one ht.le ht1.le (Nat.succ_le_of_lt hmn)
    rw [pow_succ] at h
    nlinarith [pow_pos ht m]
  have h20 : ∀ m : ℕ, m ≤ 18 → 4 * t ^ 20 ≤ t ^ m := fun m hm => by
    have h1 := hpow 19 20 (by norm_num)
    have h2 := hpow m 19 (by omega)
    linarith
  have hδ'1 : δ' ≤ 1 := by
    refine le_trans ?_ (hδ'r.trans hr1)
    nlinarith [(Nat.cast_nonneg (2 * k) : (0 : ℝ) ≤ (2 * k : ℕ))]
  obtain ⟨ψ₁, a1, a2, a3, a4, a5⟩ := hbump 12 (Or.inl rfl)
  obtain ⟨ψ₂, b1, b2, b3, b4, b5⟩ := hbump 3 (Or.inr rfl)
  obtain ⟨T₁, hT₁, hfr₁⟩ := hM.exists_band_times hu hmult (n := 12) (by norm_num)
    (by
      rintro _ ⟨q, ⟨hq, hq₀, h1, h2⟩, rfl⟩
      exact Or.inl ⟨q, ⟨hq, hq₀,
        (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)).trans_lt h1,
        h2.trans_le (pow_le_pow_of_le_one ht.le ht1.le (by norm_num))⟩, rfl⟩)
    a1 a2 a3 a4 hI0 a5 hδ' hδ'1 hIδ
  obtain ⟨T₂, hT₂, hfr₂⟩ := hM.exists_band_times hu hmult (n := 3) (by norm_num)
    (by
      rintro _ ⟨q, ⟨hq, hq₀, h1, h2⟩, rfl⟩
      exact Or.inr ⟨q, ⟨hq, hq₀, by simpa using h1,
        h2.trans_le ((pow_le_one₀ ht.le ht1.le).trans (by norm_num))⟩, rfl⟩)
    b1 b2 b3 b4 hI0 b5 hδ' hδ'1 hIδ
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (2 * k) → ℝ × ℝ, ∀ w ∈ T₁ ∪ T₂, ∃ i, Z i = w := by
    refine ⟨fun i => (T₁ ∪ T₂).toList.getD i.val (0, 0), fun w hw => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hw)
    have hlen : (T₁ ∪ T₂).toList.length ≤ 2 * k := by
      rw [Finset.length_toList]
      exact (Finset.card_union_le _ _).trans (by omega)
    exact ⟨⟨j, hj.trans_le hlen⟩, List.getD_eq_getElem _ _ hj⟩
  refine ⟨Z, fun z hz hfar => ?_⟩
  set π := pinchMap c (neckFunction S.coord β (t ^ 20)) with hπ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  -- farther than `r` one point is inside each circle
  have hcnt : ∀ n : ℕ, n = 12 ∨ n = 3 → ∀ q ∈ T, (∀ i, r < dist q (Z i)) →
      (points (stripForm u q)).countP (· ∈ innerSide c S.coord (t ^ n)) = 1 := by
    intro n hn q hq hqfar
    refine countP_eq_of_far (StripDisc.continuousOn_stripForm u) (isOpen_innerSide c S.coord _)
      (fun s => hM.countP_edge hu (h20 n (by omega)) s) (c := Z) (δ := δ') (N := 2 * k) (by simp)
      (fun w hw hwfar p hp hpf => ?_) hq fun i => hδ'r.trans_lt (hqfar i)
    have hpc := hsh.frontier_innerSide (h20 n (by omega))
      ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)) hpf
    have hw' : ∀ w' ∈ T₁ ∪ T₂, δ' < dist w w' := fun w' hw' => by
      obtain ⟨i, rfl⟩ := hZ w' hw'
      exact hwfar i
    rcases hn with rfl | rfl
    · exact hfr₁ w hw (fun w' h => hw' w' (Finset.mem_union_left _ h)) p hp hpc
    · exact hfr₂ w hw (fun w' h => hw' w' (Finset.mem_union_right _ h)) p hp hpc
  -- and the disc is split
  have hsplit : ∀ q ∈ T, (∀ i, r < dist q (Z i)) →
      stripForm u q ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
        (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _)).target := by
    intro q hq hqfar
    refine (mem_splitChart_target_iff _ _ _).2
      ⟨fun a ha => ?_, by convert hcnt 3 (Or.inr rfl) q hq hqfar⟩
    by_cases hin : a ∈ innerSide c S.coord (t ^ 3)
    · exact Or.inr hin
    refine Or.inl (mem_outerPiece_target.2 ⟨fun hcl => ?_, ?_⟩)
    · refine hfr₂ q hq (fun w hw => ?_) a ha (hsh.frontier_innerSide (h20 3 (by norm_num))
        ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
        (by rw [(isOpen_innerSide c S.coord _).frontier_eq]; exact ⟨hcl, hin⟩))
      obtain ⟨i, rfl⟩ := hZ w (Finset.mem_union_right _ hw)
      exact lt_of_le_of_lt (le_trans (le_mul_of_one_le_left hδ'.le
        (by linarith [(Nat.cast_nonneg (2 * k) : (0 : ℝ) ≤ (2 * k : ℕ))])) hδ'r) (hqfar i)
    · obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hin
      exact (oldMap c).map_source hx
  have hzfar : ∀ i, r < dist z (Z i) := fun i => lt_of_le_of_lt (by linarith) (hfar i)
  refine ⟨hsplit z hz hzfar, ?_⟩
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_notMem_cell fun m n => ?_
  -- the lift times `i` is real and imaginary on the edges and holomorphic about `z`
  set G : ℝ × ℝ → ℂ := fun w => Complex.I * F w with hG
  have hGd : ∀ᵐ w ∂(volume.restrict Pinch.openStrip), DifferentiableAt ℝ F w := by
    have hnull : volume Ef = 0 := by
      rw [Measure.volume_eq_prod]
      exact hEf.measure_zero _
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
      measure_eq_zero_iff_ae_notMem.1 ((Measure.absolutelyContinuous_of_le
        (Measure.restrict_le_self (μ := (volume : Measure (ℝ × ℝ))) (s := Pinch.openStrip)))
        hnull)] with w hw hwE
    exact (hFs.contDiffAt (mem_of_superset (((isOpen_Ioo.prod isOpen_univ).inter
      hEf.isClosed.isOpen_compl).mem_nhds ⟨hw, hwE⟩) fun x hx =>
        ⟨prod_mono Ioo_subset_Icc_self subset_rfl hx.1, hx.2⟩)).differentiableAt (by norm_num)
  have hGb : ∃ b : ℝ, ∀ q ∈ T, ‖G q‖ ≤ b := hFb.imp fun b hb q hq => by simpa [hG] using hb q hq
  obtain ⟨b, hb⟩ := hGb
  refine Pinch.exists_near_axes (F := G) hEf hEO (continuousOn_const.mul hFc)
    (contDiffOn_const.mul hFs) (fun s => by simp [hG, hF0 s]) (fun s => by simp [hG, hF1 s]) hb
    ?_ hE0 ?_ (by norm_num) (by linarith [Real.pi_gt_three]) hr hr1 hEr
    (hEU.trans_le (by nlinarith [Real.pi_gt_three])) hz (fun q hq hqb => ?_) m n
  · refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq (lintegral_congr_ae ?_))
      hfin)
    filter_upwards [hGd] with w hw
    rw [hG, (sqLength_I_mul hw).1]
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hdb
    filter_upwards [hGd] with w hw
    rw [hG, (sqLength_I_mul hw).2]
  have hqT : q ∈ T := prod_mono Ioo_subset_Icc_self subset_rfl hq
  have hqfar : ∀ i, r < dist q (Z i) := fun i => by
    have h1 := hfar i
    have h2 := dist_triangle z q (Z i)
    have h3 : dist z q ≤ r := by rw [dist_comm]; exact mem_closedBall.1 hqb
    linarith
  have he : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm q) = q :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  obtain ⟨hv, -, -⟩ := exists_strip_facts (D := modelDiagram D c hc hdis) A' hM.isPath hu
  have hTn : T ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  -- one point is inside the cut-off
  obtain ⟨hsd, hhol⟩ := mdifferentiableAt_torusSum_splitPath hsh hM.cutoff (h20 5 (by norm_num))
    (hpow 3 5 (by norm_num)) ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
    (torusFunction c χ) J q.1 (hsplit q hqT hqfar) fun a ha hap ha₀ hlt => by
      by_contra hge
      have hlt5 : ¬ ‖S.coord.coord 0 a‖ < t ^ 12 := fun h =>
        hge (h.trans_le (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)))
      have h3 := hcnt 3 (Or.inr rfl) q hqT hqfar
      have h12 := hcnt 12 (Or.inl rfl) q hqT hqfar
      rw [← Multiset.cons_erase hap] at h3 h12
      rw [Multiset.countP_cons_of_pos _ ((hsh.oldMap_mem_innerSide_iff (h20 3 (by norm_num))
        ha).2 ⟨ha₀, hlt⟩)] at h3
      rw [Multiset.countP_cons_of_neg _ fun h => hlt5
        ((hsh.oldMap_mem_innerSide_iff (h20 12 (by norm_num)) ha).1 h).2] at h12
      have hsub : innerSide c S.coord (t ^ 12) ⊆ innerSide c S.coord (t ^ 3) :=
        union_subset_union_right _ (image_mono (inter_subset_inter_right _
          (inter_subset_inter_right _ (preimage_mono (ball_subset_ball
            (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)))))))
      rw [Nat.add_eq_right, Multiset.countP_eq_zero] at h3
      rw [Multiset.countP_eq_zero.2 fun b hb hb' => h3 b hb (hsub hb')] at h12
      omega
  have hJ : ∀ a : Fin (D.d + 1) → ℂ, J' q.1 (stripForm u q) a =
      splitPath (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _) (torusFunction c χ) J q.1 (stripForm u q) a :=
    fun a => hM.eq_split q.1 (Ioo_subset_Icc_self hq.1) _ (hsplit q hqT hqfar) a
  let J₂ : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y :=
    fun z => J' z.1
  have hv' : IsStripSolution (torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (S := ModelSurface c) (d := D.d + 1) (range ∘
          (modelDiagram D c hc hdis).lower)) J₂ univ (stripForm u) :=
    hv
  have hd := differentiableAt_lift (S := ModelSurface c) (π := π) hv' (F := F)
    (w := Complex.equivRealProdCLM.symm q) (by rw [he]; exact ⟨mem_univ _, hq⟩)
    (by rw [he]; exact fun a => hM.isPath.1.1 q.1 (Ioo_subset_Icc_self hq.1) _ a)
    (by rw [he]; exact hFc.continuousAt hTn)
    (by rw [he]; filter_upwards [hTn] with w hw using hF w hw)
    (by rw [he]; exact hsd)
    (by rw [he]; exact fun a => (congrArg _ (hJ a)).trans (hhol a))
  exact hd.const_mul Complex.I

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
