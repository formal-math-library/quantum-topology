/-
The extension of a Seifert map over the closure of a knot exterior by an annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.ClosureData
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Sphere

/-!
# The extension of a Seifert map over a closure

Let `θ` be a circle-valued map of the complement of a knot of a closed oriented 3-manifold, with a
Seifert surface as regular fibre over `1`, that is in a tube a collapse of the angle.  In the
closure of the exterior by an annulus it extends over the torus piece as the collapse of the first
coordinate, and its fibre meets the thickened annulus in the strip over a radius.

## Main results

* `GaugeAnalysis.KnotClosure.cappedFun_inclM`: on the exterior the extension is the given map.
* `GaugeAnalysis.KnotClosure.isRegularFibre_cappedFun`: the extension is a smooth map to the circle with
  the capped surface as regular fibre.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- A function with non-zero angular form along a map has non-zero angular form. -/
theorem angularForm_ne_zero_of_comp {F : N' → ℂ} {f : N → N'} {G : N → ℂ} {x : N}
    (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) (hf : MDifferentiableAt I I' f x)
    (h : F ∘ f =ᶠ[𝓝 x] G) (hG : Manifold.angularForm I G x ≠ 0) :
    Manifold.angularForm I' F (f x) ≠ 0 := by
  intro h0
  refine hG ?_
  ext v
  rw [show v = fun _ => v 0 from funext fun i => by rw [Fin.eq_zero i]]
  have h1 := angularForm_comp hF hf (v 0)
  rw [h0] at h1
  refine Eq.trans ?_ h1
  show (2 * π)⁻¹ * ((starRingEnd ℂ) (G x) * mvfderiv I G x (v 0)).im =
    (2 * π)⁻¹ * ((starRingEnd ℂ) ((F ∘ f) x) * mvfderiv I (F ∘ f) x (v 0)).im
  rw [h.self_of_nhds]
  exact congrArg (fun a : ℂ => (2 * π)⁻¹ * ((starRingEnd ℂ) (G x) * a).im)
    (DFunLike.congr_fun h.mfderiv_eq (v 0)).symm

/-- Along a map with surjective differential a non-zero angular form stays non-zero. -/
theorem angularForm_comp_ne_zero {F : N' → ℂ} {f : N → N'} {x : N}
    (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) (hf : MDifferentiableAt I I' f x)
    (hs : Surjective (mfderiv I I' f x)) (h0 : Manifold.angularForm I' F (f x) ≠ 0) :
    Manifold.angularForm I (F ∘ f) x ≠ 0 := by
  intro h
  refine h0 ?_
  ext v
  obtain ⟨u, hu⟩ := hs (v 0)
  rw [show v = fun _ => v 0 from funext fun i => by rw [Fin.eq_zero i], ← hu,
    ← angularForm_comp hF hf u, h]
  rfl

end Angular

/-- The collapse of a coordinate of the torus is regular at its fibre over `1`. -/
theorem angularForm_collapse_torusCoord_ne_zero {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : T3}
    (hy : torusCoord 0 y = 1) :
    Manifold.angularForm (𝓡 3) (fun z => collapse δ (torusCoord 0 z : ℂ)) y ≠ 0 := by
  set γ : ℝ → T3 := fun s => torusPoint (Circle.exp s) (torusCoord 1 y) (torusCoord 2 y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun s =>
    contMDiffAt_torusPoint (contMDiff_circleExp s) contMDiffAt_const contMDiffAt_const
  have hγ0 : γ 0 = y := by
    conv_rhs => rw [← torusPoint_torusCoord y, hy, ← Circle.exp_zero]
  have hG : Manifold.angularForm 𝓘(ℝ, ℝ) (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 ≠ 0 := by
    intro h
    have h1 : (2 * π)⁻¹ * ((starRingEnd ℂ) (collapse δ (Circle.exp 0 : ℂ)) *
        mvfderiv 𝓘(ℝ, ℝ) (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 (1 : ℝ)).im =
        0 := DFunLike.congr_fun h fun _ => (1 : ℝ)
    have he : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) Complex.I 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [Circle.coe_exp]
      · simp
    have h3 : DifferentiableAt ℝ (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 := by
      refine ((contDiffAt_collapse hδ hδ1 (z := (Circle.exp 0 : ℂ))
        (Circle.norm_coe _)).differentiableAt (by simp)).comp (0 : ℝ) he.differentiableAt
    have h4 : HasDerivAt (fun s : ℝ => (collapse δ (Circle.exp s : ℂ)).im) 1 0 := by
      have h5 := (hasFDerivAt_im_collapse (δ := δ) hδ)
      rw [show (1 : ℂ) = (Circle.exp 0 : ℂ) by simp] at h5
      exact (h5.comp_hasDerivAt (0 : ℝ) he).congr_deriv Complex.I_im
    have h6 : (deriv (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0).im = 1 :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3.hasDerivAt).unique h4)
    have h7 : mvfderiv 𝓘(ℝ, ℝ) (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 (1 : ℝ) =
        deriv (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 := by
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => collapse δ (Circle.exp s : ℂ)) 0 (1 : ℝ) = _
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun s : ℝ => collapse δ (Circle.exp s : ℂ))
    rw [h7, Circle.exp_zero, Circle.coe_one, collapse_one hδ, map_one, one_mul, h6] at h1
    simp [Real.pi_ne_zero] at h1
  rw [← hγ0]
  refine angularForm_ne_zero_of_comp ?_ (hγ.mdifferentiableAt (by simp))
    (Eventually.of_forall fun s => by simp [γ]) hG
  exact ((ContMDiffAt.comp (g := collapse δ) (γ 0)
    (contDiffAt_collapse hδ hδ1 (Circle.norm_coe _)).contMDiffAt
    ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)) _)).mdifferentiableAt (by simp))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The exterior of a tube misses the knot. -/
theorem notMem_carrier {y : M} (hy : y ∈ T.exterior) : y ∉ K.carrier := by
  intro h
  rw [GaugeAnalysis.carrier_eq_range] at h
  obtain ⟨t, rfl⟩ := h
  rw [← T.core 0 t] at hy
  have h1 := T.apply_mem_exterior_iff.1 hy
  rw [norm_zero] at h1
  linarith

/-- The segment across the annulus over the angle `1`. -/
def radius : C(unitInterval, Circle × unitInterval) :=
  ⟨fun s => (1, s), continuous_const.prodMk continuous_id⟩

/-- The segment is embedded. -/
theorem isEmbedding_radius : IsEmbedding radius :=
  (radius.continuous.isClosedEmbedding fun _ _ h => congrArg Prod.snd h).isEmbedding


omit [CompactSpace M] in
/-- On the exterior of the knot the extension of a Seifert map is the given map. -/
theorem cappedFun_inclM {δ : ℝ} {θ : M → ℂ}
    (hθT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖))
    (x : Shell T) : cappedFun T θ (collapse δ) (inclM x) = θ x.val := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, h⟩
  · rw [inclM, dif_pos h]
    rfl
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
    rw [inclM_of_norm_eq hw h, cappedFun_inr T hθT, h, coe_toPiece T hw.ge (by linarith),
      torusCoord_zero_toTorus, coe_phase hw0, hθT t w hw0 (by linarith)]

/-- **The extension of a Seifert map over the closure by an annulus** is a smooth map to the circle
with the Seifert surface capped off by the strip over a radius as regular fibre. -/
theorem isRegularFibre_cappedFun {F : Set M} {δ : ℝ} {θ : M → ℂ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ) (hθn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hθF : ∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F)
    (hθd : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hθT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (cappedFun T θ (collapse δ)) ∧
      (∀ p, ‖cappedFun T θ (collapse δ) p‖ = 1) ∧
      (∀ p, cappedFun T θ (collapse δ) p = 1 ↔
        p ∈ inclM '' (Shell.val ⁻¹' F) ∪ inclT '' {q | q.2 ∈ range radius}) ∧
      ∀ p, cappedFun T θ (collapse δ) p = 1 →
        Manifold.angularForm (𝓡 3) (cappedFun T θ (collapse δ)) p ≠ 0 := by
  have hc : ∀ y : exteriorInterior T, y.1 ∉ K.carrier := fun y =>
    notMem_carrier ((mem_exterior_iff T _).2 (le_of_lt y.2))
  have hθat : ∀ y ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ y := fun y hy =>
    hθ.contMDiffAt ((GaugeAnalysis.isCompact_carrier K).isClosed.isOpen_compl.mem_nhds hy)
  have hagree : ∀ x ∈ shellBand T,
      collapse δ (torusCoord 0 (toPiece T x.1).1 : ℂ) = θ x.1 := fun x hx => by
    obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h₁)
    rw [← e, coe_toPiece T h₁.le h₂, torusCoord_zero_toTorus, coe_phase hw, hθT t w hw h₂.le]
  have hM := cappedFun_inclM hθT
  have hinr : ∀ y : piece, cappedFun T θ (collapse δ) ((gluing T).inr y) =
    collapse δ (torusCoord 0 y.1 : ℂ) := cappedFun_inr T hθT
  set Θ : Closed T → ℂ := cappedFun T θ (collapse δ) with hΘ
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ :=
    contMDiff_glueFun T (fun x => (hθat x.1 (hc x)).comp x (contMDiff_subtype_val x))
      (fun y => ((contDiffAt_collapse hδ hδ1 (Circle.norm_coe _)).contMDiffAt.comp y.1
        ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)) y.1)).comp y
          (contMDiff_subtype_val y))
      hagree
  have hA : ∀ q, Θ (inclT q) = collapse δ (q.2.1 : ℂ) := fun q => by
    rw [inclT, hinr]
    simp [annulusPoint]
  refine ⟨hsm, fun p => ?_, fun p => ⟨fun hp => ?_, ?_⟩, fun p hp => ?_⟩
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · exact hθn x.1 (hc x)
    · exact (congrArg norm (hinr y)).trans (norm_collapse hδ hδ1 (Circle.norm_coe _))
  · rcases (range_union_range (T := T)).ge (mem_univ p) with ⟨x, rfl⟩ | ⟨⟨r, c, s⟩, rfl⟩
    · rw [hM] at hp
      exact Or.inl ⟨x, (hθF _ (notMem_carrier (x : ↥T.exterior).2)).1 hp, rfl⟩
    · rw [hA, collapse_eq_one_iff hδ hδ1 (Circle.norm_coe _), Circle.coe_eq_one] at hp
      exact Or.inr ⟨_, ⟨s, Prod.ext hp.symm rfl⟩, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨q, ⟨s, hs⟩, rfl⟩)
    · exact (hM x).trans ((hθF _ (notMem_carrier (x : ↥T.exterior).2)).2 hx)
    · refine (hA q).trans ?_
      rw [show q.2.1 = 1 from (congrArg Prod.fst hs).symm, Circle.coe_one, collapse_one hδ]
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · have hx := hθat x.1 (hc x)
      refine angularForm_ne_zero_of_comp (f := (gluing T).inl) (G := θ ∘ Subtype.val) (x := x)
        ((hsm _).mdifferentiableAt (by simp))
        (((gluing T).contMDiff_inl (isSmooth_gluing T) x).mdifferentiableAt (by simp))
        (Eventually.of_forall fun _ => rfl) ?_
      exact angularForm_comp_ne_zero (hx.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
        (fun v => ⟨v, by rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩) (hθd _ (hc x) hp)
    · replace hp : Θ ((gluing T).inr y) = 1 := hp
      rw [hinr, collapse_eq_one_iff hδ hδ1 (Circle.norm_coe _), Circle.coe_eq_one] at hp
      refine angularForm_ne_zero_of_comp (f := (gluing T).inr)
        (G := (fun z => collapse δ (torusCoord 0 z : ℂ)) ∘ Subtype.val) (x := y)
        ((hsm _).mdifferentiableAt (by simp))
        (((gluing T).contMDiff_inr (isSmooth_gluing T) y).mdifferentiableAt (by simp))
        (Eventually.of_forall hinr) ?_
      exact angularForm_comp_ne_zero
        (((contDiffAt_collapse hδ hδ1 (Circle.norm_coe _)).contMDiffAt.comp y.1
          ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)) y.1)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
        (fun v => ⟨v, by rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩)
        (angularForm_collapse_torusCoord_ne_zero hδ hδ1 hp)

end GaugeAnalysis.KnotClosure

end
