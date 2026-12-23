/-
Other bands and other heights with the same diagram.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.MixedLemmas.Skein.Band
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Bands with the same diagram

The projection of a system of bands is a diagram in which only the centre lines are seen, and at a
crossing only the order of the heights.  So it does not change when the rectangles are replaced by
parts of them with the same centre lines, or when the heights over the surface are all lowered by a
function on the surface.  In particular the rectangles may be read at another speed.

## Main results

* `MixedLemmas.Skein.IsDiagramOf.comp`: parts of the rectangles.
* `MixedLemmas.Skein.IsDiagramOf.lower`: lower heights.
* `MixedLemmas.Skein.IsDiagramOf.speed`, `MixedLemmas.Skein.exists_mk_eq_speed`: rectangles read at
  another speed have the same diagram and parametrise an isotopic link.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {D : SurfaceDiagram B}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A part of a flat rectangle is flat. -/
theorem isFlatBand_comp {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g bandRect) (h : IsFlatBand (𝓡∂ 2) g)
    {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hΛs : IsSubStrip (Icc 0 1) Λ) :
    IsFlatBand (𝓡∂ 2) (g ∘ Λ) := by
  intro p hp
  have hm : MapsTo Λ bandRect bandRect := hΛs.mapsTo
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect (Λ p) :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ (hg.mdifferentiableOn (by simp) _ (hm hp))
  have hd := hΛ.differentiable (by simp) p
  have h2 := mfderivWithin_comp p h1 hd.mdifferentiableAt.mdifferentiableWithinAt hm
    (TangleStack.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin, hd.fderivWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.1 TangleStack.uniqueMDiffOn_bandRect p hp)] at h2
  show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ((fun q => (g q).1) ∘ Λ) bandRect p)
  rw [h2]
  exact (h _ (hm hp)).comp (hΛs.immersion p hp)

/-- **Parts of the rectangles** with the same centre lines have the same diagram. -/
theorem IsDiagramOf.comp (h : IsDiagramOf o D c a)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect)
    {Λ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΛ : ∀ j, ContDiff ℝ ∞ (Λ j))
    (hΛs : ∀ j, IsSubStrip (Icc 0 1) (Λ j))
    (hend : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (Λ j p).1 = 0 ∨ (Λ j p).1 = 1)
    (hcore : relCoreSet c (fun j => a j ∘ Λ j) = relCoreSet c a) :
    IsDiagramOf o D c fun j => a j ∘ Λ j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, fun j => isFlatBand_comp (ha j) (h2 j) (hΛ j) (hΛs j),
    fun j p hp he => h3 j _ ((hΛs j).mapsTo hp) (hend j p hp he), hcore ▸ h4, hcore ▸ h5⟩

/-- **Lower heights**: the heights over the surface may be lowered by a function on the surface
which vanishes at the ends of the rectangles. -/
theorem IsDiagramOf.lower (h : IsDiagramOf o D c a) {f : F → ℝ} (hf : Continuous f)
    (he : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → f (a j p).1 = 0) :
    IsDiagramOf o D (fun i p => ((c i p).1, (c i p).2 - f (c i p).1))
      fun j p => ((a j p).1, (a j p).2 - f (a j p).1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let S : F × ℝ ≃ₜ F × ℝ :=
    { toFun := fun x => (x.1, x.2 - f x.1)
      invFun := fun x => (x.1, x.2 + f x.1)
      left_inv := fun x => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun x => Prod.ext rfl (add_sub_cancel_right _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcore : relCoreSet (fun i p => ((c i p).1, (c i p).2 - f (c i p).1))
      (fun j p => ((a j p).1, (a j p).2 - f (a j p).1)) = S '' relCoreSet c a :=
    relCoreSet_comp S c a
  refine ⟨h1, h2, fun j p hp hpe => ?_, ?_, ?_⟩
  · show (a j p).2 - f (a j p).1 = 0
    rw [h3 j p hp hpe, he j p hp hpe, sub_zero]
  · rw [hcore, h4, image_image]
    rfl
  · rw [hcore]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e hlt
    have e' : x.1 = y.1 := e
    have hlt' : y.2 - f y.1 < x.2 - f x.1 := hlt
    rw [e'] at hlt'
    obtain ⟨ψ, hψ, hx1, hx0, ho, hc, hm, hK, hK'⟩ := h5 x hx y hy e' (by linarith)
    refine ⟨ψ, hψ, hx1, hx0, ho, hc, hm, ?_, ?_⟩
    · rw [← S.isEmbedding.map_nhdsWithin_eq]
      exact hK
    · rw [← S.isEmbedding.map_nhdsWithin_eq]
      exact hK'

/-! ### Rectangles read at another speed -/

/-- The strip read at another speed lengthwise and by a factor across is a strip in itself. -/
theorem isSubStrip_speed {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hd : ∀ t, deriv l t ≠ 0)
    (hm : MapsTo l (Icc 0 1) (Icc 0 1)) (hi : InjOn l (Icc 0 1)) {γ : ℝ} (hγ : γ ≠ 0)
    (hγ1 : |γ| ≤ 1) : IsSubStrip (Icc 0 1) fun q => (l q.1, γ * q.2) where
  mapsTo x hx := ⟨hm hx.1, abs_le.1 (by
    rw [abs_mul]
    exact mul_le_one₀ hγ1 (abs_nonneg _) (abs_le.2 hx.2))⟩
  injOn x hx y hy e := Prod.ext (hi hx.1 hy.1 (congrArg Prod.fst e))
    (mul_left_cancel₀ hγ (congrArg Prod.snd e))
  immersion x _ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (l q.1, γ * q.2))
        ((deriv l x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (γ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      (((hl.differentiable (by simp) x.1).hasDerivAt).comp_hasFDerivAt x hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.const_mul γ)
    rw [h1.fderiv]
    exact fun v w e => Prod.ext (mul_left_cancel₀ (hd x.1) (congrArg Prod.fst e))
      (mul_left_cancel₀ hγ (congrArg Prod.snd e))
  core _ _ := mul_zero γ

/-- There are changes of the lengthwise parameter with a given speed near both ends. -/
theorem exists_speed {d : ℝ} (hd : 0 < d) : ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ t, 0 < deriv l t) ∧
    l 0 = 0 ∧ l 1 = 1 ∧
      ∃ δ > 0, δ < 1 / 2 ∧ ∀ s ∈ Icc 0 δ, l s = d * s ∧ l (1 - s) = 1 - d * s := by
  have h0 : ∀ t, HasDerivAt (fun s => d * s) d t := fun t => by
    simpa using (hasDerivAt_id t).const_mul d
  have h1 : ∀ t, HasDerivAt (fun s => 1 - d * (1 - s)) d t := fun t => by
    simpa using (((hasDerivAt_id t).const_sub 1).const_mul d).const_sub 1
  obtain ⟨l, hl, hld, hl0, hl1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    zero_lt_one (ψ₀ := fun s => d * s) (ψ₁ := fun s => 1 - d * (1 - s))
    (Eventually.of_forall fun t => by fun_prop) (Eventually.of_forall fun t => by fun_prop)
    (by norm_num) (by rwa [(h0 0).deriv]) (by rwa [(h1 1).deriv])
  obtain ⟨δ, hδ, hlδ⟩ := Metric.eventually_nhds_iff.1 hl0
  obtain ⟨δ', hδ', hlδ'⟩ := Metric.eventually_nhds_iff.1 hl1
  refine ⟨l, hl, hld, by simpa using hl0.self_of_nhds, by simpa using hl1.self_of_nhds,
    min (min δ δ') 1 / 3, by positivity, ?_, fun s hs => ?_⟩
  · linarith [min_le_right (min δ δ') 1]
  · have h2 : min (min δ δ') 1 ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : min (min δ δ') 1 ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
    have h4 : 0 < min (min δ δ') 1 := by positivity
    refine ⟨hlδ ?_, (hlδ' ?_).trans (by beta_reduce; rw [sub_sub_cancel])⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2]
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hs.1]
      linarith [hs.2]

variable {l : ℝ → ℝ} {γ : Fin m → ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Rectangles read at another speed have the same centre lines. -/
theorem relCoreSet_speed (hl : Continuous l) (hm : MapsTo l (Icc 0 1) (Icc 0 1)) (h0 : l 0 = 0)
    (h1 : l 1 = 1) :
    relCoreSet c (fun j q => a j (l q.1, γ j * q.2)) = relCoreSet c a := by
  have hs : l '' Icc 0 1 = Icc 0 1 := (hm.image_subset).antisymm (by
    have h2 := intermediate_value_Icc (zero_le_one' ℝ) hl.continuousOn
    rwa [h0, h1] at h2)
  have h2 : ∀ j s, a j (l s, γ j * 0) = a j (l s, 0) := fun j s => by rw [mul_zero]
  ext x
  refine or_congr_right (exists_congr fun j => ⟨fun ⟨s, hs0, hs1, e⟩ => ?_,
    fun ⟨s, hs0, hs1, e⟩ => ?_⟩)
  · obtain ⟨h3, h4⟩ := hm ⟨hs0, hs1⟩
    exact ⟨l s, h3, h4, (h2 j s).symm.trans e⟩
  · obtain ⟨t, ht, rfl⟩ := hs.superset ⟨hs0, hs1⟩
    exact ⟨t, ht.1, ht.2, (h2 j t).trans e⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- An increasing function which keeps the ends of the unit interval, as the lengthwise parameter of
a rectangle. -/
theorem speed_props (hl : ContDiff ℝ ∞ l) (hd : ∀ t, 0 < deriv l t) (h0 : l 0 = 0) (h1 : l 1 = 1)
    {δ : ℝ} (hδ : δ ≠ 0) (hδ1 : |δ| ≤ 1) :
    MapsTo l (Icc 0 1) (Icc 0 1) ∧ IsSubStrip (Icc 0 1) (fun q => (l q.1, δ * q.2)) ∧
      ∀ t, l t = 0 ∨ l t = 1 ↔ t = 0 ∨ t = 1 := by
  have hmono : StrictMono l := strictMono_of_deriv_pos hd
  have hm : MapsTo l (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨h0.symm.le.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans h1.le⟩
  refine ⟨hm, isSubStrip_speed hl (fun t => (hd t).ne') hm hmono.injective.injOn hδ hδ1,
    fun t => ?_⟩
  rw [← hmono.injective.eq_iff (a := t), ← hmono.injective.eq_iff (a := t), h0, h1]

/-- **Rectangles read at another speed** have the same diagram. -/
theorem IsDiagramOf.speed (h : IsDiagramOf o D c a)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect)
    (hl : ContDiff ℝ ∞ l) (hd : ∀ t, 0 < deriv l t) (h0 : l 0 = 0) (h1 : l 1 = 1)
    (hγ : ∀ j, γ j ≠ 0) (hγ1 : ∀ j, |γ j| ≤ 1) :
    IsDiagramOf o D c fun j q => a j (l q.1, γ j * q.2) :=
  have hs := fun j => speed_props hl hd h0 h1 (hγ j) (hγ1 j)
  h.comp ha (fun j => by fun_prop) (fun j => (hs j).2.1) (fun j p _ => ((hs j).2.2 p.1).2)
    (relCoreSet_speed hl.continuous (speed_props hl hd h0 h1 one_ne_zero abs_one.le).1 h0 h1)

/-- **Rectangles read at another speed** parametrise an isotopic link. -/
theorem exists_mk_eq_speed [T2Space F] (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) {L : MarkedLink (𝓡∂ 2) B}
    (hL : L.1 = bandSystemSet c a) (hl : ContDiff ℝ ∞ l) (hd : ∀ t, 0 < deriv l t) (h0 : l 0 = 0)
    (h1 : l 1 = 1) (hγ : ∀ j, γ j ≠ 0) (hγ1 : ∀ j, |γ j| ≤ 1) :
    ∃ L' : MarkedLink (𝓡∂ 2) B, L'.1 = bandSystemSet c (fun j q => a j (l q.1, γ j * q.2)) ∧
      IsMarkedLinkParam (𝓡∂ 2) B c (fun j q => a j (l q.1, γ j * q.2)) ∧
      MarkedLinkClass.mk L' = MarkedLinkClass.mk L := by
  have hs := fun j => speed_props hl hd h0 h1 (hγ j) (hγ1 j)
  have hp' : IsMarkedLinkParam (𝓡∂ 2) B c (fun j q => a j (l q.1, γ j * q.2)) := by
    refine isMarkedLinkParam_comp hp hends (Φ := fun _ => id) (fun _ => contDiff_id)
      (fun _ => ⟨mapsTo_id _, injOn_id _, fun x _ => ?_, fun _ _ => rfl⟩) (fun _ x => ?_) id
      injective_id (fun j => ?_) (fun j => (hs j).2.1) fun j p _ => (hs j).2.2 p.1
    · rw [fderiv_id]
      exact injective_id
    · exact Prod.ext rfl (add_zero _).symm
    · fun_prop
  refine ⟨⟨_, n, m, _, _, hp', rfl⟩, rfl, hp', mk_eq_mk_of_subset hp' hp rfl hL hends
    (relCoreSet_speed hl.continuous (speed_props hl hd h0 h1 one_ne_zero abs_one.le).1 h0 h1) ?_⟩
  rw [hL]
  refine union_subset_union_right _ (iUnion_mono fun j => ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, (hs j).2.1.mapsTo hp, rfl⟩

end MixedLemmas.Skein
