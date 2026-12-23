/-
The discs with a small pole near a hit.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.KernelCurve
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Basic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Curves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleLinear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.ZeroMeans

/-!
# Discs with a small pole near a hit

Near a disc that meets the exceptional set of a blow-down at one point the discs with a small pole
solve an equation with a complex parameter.  If conditions, together with the height of the zero,
are coordinates of the kernel at this disc, then these conditions, the height and the residue are
coordinates of the solutions.

## Main definitions

* `SeidelSmith.BlowDown.hitMap`: the coordinates.

## Main results

* `SeidelSmith.BlowDown.IsHit.fderiv_height`: the height of the zero along the kernel.
* `SeidelSmith.BlowDown.IsHit.exists_coordinates`: the coordinates of the solutions.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections linearisation stripMap chartLead chartZero)

noncomputable section

namespace SeidelSmith

/-- **Coordinates of the zeros.**  If the derivatives of `F` and `P` together are a bijection at a
zero of `F`, then `P` is a coordinate of the zeros of `F` nearby, and there every vector of the
kernel is the velocity of a curve of zeros. -/
theorem exists_zero_coordinates {A Z G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : A → Z} {P : A → G} {a : A}
    (hF : ContDiffAt ℝ ∞ F a) (hP : ContDiffAt ℝ ∞ P a) (h0 : F a = 0)
    (hb : Function.Bijective fun v => (fderiv ℝ F a v, fderiv ℝ P a v)) :
    (∃ σ : G → A, Tendsto σ (𝓝 (P a)) (𝓝 a) ∧ (∀ᶠ z in 𝓝 (P a), F (σ z) = 0 ∧ P (σ z) = z) ∧
      ∀ᶠ b in 𝓝 a, F b = 0 → σ (P b) = b) ∧
    ∀ᶠ b in 𝓝 a, F b = 0 → ∀ v, fderiv ℝ F b v = 0 →
      ∃ γ : ℝ → A, γ 0 = b ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t) = 0 := by
  have hFP := hF.prodMk hP
  have hder : ∀ᶠ b in 𝓝 a, fderiv ℝ (fun b => (F b, P b)) b = (fderiv ℝ F b).prod (fderiv ℝ P b) ∧
      HasStrictFDerivAt (fun b => (F b, P b)) (fderiv ℝ (fun b => (F b, P b)) b) b := by
    filter_upwards [(hF.of_le (m := 1) (by simp)).eventually (by simp),
      (hP.of_le (m := 1) (by simp)).eventually (by simp),
      (hFP.of_le (m := 1) (by simp)).eventually (by simp)] with b h1 h2 h3
    exact ⟨(h1.differentiableAt one_ne_zero).fderiv_prodMk (h2.differentiableAt one_ne_zero),
      h3.hasStrictFDerivAt one_ne_zero⟩
  have hb' : Function.Bijective ((fderiv ℝ F a).prod (fderiv ℝ P a)) := hb
  let E : A ≃L[ℝ] Z × G := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb'.1)
    (LinearMap.range_eq_top.2 hb'.2)
  have hE : (E : A →L[ℝ] Z × G) = fderiv ℝ (fun b => (F b, P b)) a := by
    rw [hder.self_of_nhds.1]
    exact ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hS : HasStrictFDerivAt (fun b => (F b, P b)) (E : A →L[ℝ] Z × G) a :=
    hE ▸ hder.self_of_nhds.2
  have hinv : ∀ᶠ b in 𝓝 a, ∃ E' : A ≃L[ℝ] Z × G,
      (E' : A →L[ℝ] Z × G) = fderiv ℝ (fun b => (F b, P b)) b := by
    have h1 : ContinuousAt (fun b => fderiv ℝ (fun b => (F b, P b)) b) a :=
      (hFP.fderiv_right (m := 0) (by simp)).continuousAt
    exact h1.eventually (hE ▸ ContinuousLinearEquiv.nhds E)
  constructor
  · have hι : Tendsto (fun z : G => ((0 : Z), z)) (𝓝 (P a)) (𝓝 (F a, P a)) := by
      rw [h0]
      exact (continuous_const.prodMk continuous_id).tendsto (P a)
    refine ⟨fun z => hS.localInverse _ E a (0, z), ?_, ?_, ?_⟩
    · have h1 := hS.localInverse_continuousAt.tendsto.comp hι
      rwa [hS.localInverse_apply_image] at h1
    · filter_upwards [hι.eventually hS.eventually_right_inverse] with z hz
      exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    · filter_upwards [hS.eventually_left_inverse] with b hb hFb
      rw [← hFb]
      exact hb
  · filter_upwards [hder, hinv] with b h1 ⟨E', hE'⟩ hFb v hv
    have h2 : HasStrictFDerivAt (fun b => (F b, P b)) (E' : A →L[ℝ] Z × G) b := hE' ▸ h1.2
    have h3 : E' v = (0, fderiv ℝ P b v) := by
      have h4 := DFunLike.congr_fun (hE'.trans h1.1) v
      exact h4.trans (Prod.ext hv rfl)
    have hline : HasDerivAt (fun t : ℝ => ((0 : Z), P b + t • fderiv ℝ P b v))
        (0, fderiv ℝ P b v) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ P b v)).const_add (P b)
      rw [one_smul] at h4
      exact (hasDerivAt_const (0 : ℝ) (0 : Z)).prodMk h4
    refine ⟨fun t => h2.localInverse _ E' b (0, P b + t • fderiv ℝ P b v), ?_, ?_, ?_⟩
    · simp only [zero_smul, add_zero]
      rw [← hFb]
      exact h2.localInverse_apply_image
    · have h4 := h2.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by
        rw [zero_smul, add_zero, hFb])
      rw [ContinuousLinearEquiv.coe_coe, E'.symm_apply_eq.2 h3.symm] at h4
      exact h4
    · have hι : Tendsto (fun t : ℝ => ((0 : Z), P b + t • fderiv ℝ P b v)) (𝓝 0)
          (𝓝 (F b, P b)) := by
        have h4 := hline.continuousAt.tendsto
        rwa [zero_smul, add_zero, ← congrArg (fun z => (z, P b)) hFb] at h4
      filter_upwards [hι.eventually h2.eventually_right_inverse] with t ht
      exact congrArg Prod.fst ht

/-- Linear algebra at a hit: `T` is onto and `P` is bijective on its kernel, and a complex number is
added. -/
theorem bijective_of_ker {Z S G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℂ × S →L[ℝ] Z} {T : S →L[ℝ] Z} (hL : ∀ ζ, L (0, ζ) = T ζ) (hT : Function.Surjective T)
    {P : S →L[ℝ] G} (hP : Function.Bijective fun w : T.ker => P w) {m : ℂ} (hm : m ≠ 0) :
    Function.Bijective (L.prod ((P.comp (.snd ℝ ℂ S)).prod
      ((ContinuousLinearMap.mul ℝ ℂ m).comp (.fst ℝ ℂ S)))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun b hb0 => ?_
    have h1 : L b = 0 := congrArg Prod.fst hb0
    have h2 : P b.2 = 0 := congrArg (fun z => z.2.1) hb0
    have h3 : m * b.1 = 0 := congrArg (fun z => z.2.2) hb0
    have h4 : b.1 = 0 := (mul_eq_zero.1 h3).resolve_left hm
    have h5 : T b.2 = 0 := by
      rw [← hL, ← h4]
      exact h1
    have h6 : (⟨b.2, h5⟩ : T.ker) = 0 := hP.1 (h2.trans (map_zero P).symm)
    exact Prod.ext h4 (congrArg Subtype.val h6)
  · rintro ⟨y, γ, t⟩
    obtain ⟨ζ, hζ⟩ := hT (y - L (m⁻¹ * t, 0))
    obtain ⟨w, hw⟩ := hP.2 (γ - P ζ)
    have hw0 : T w.1 = 0 := w.2
    refine ⟨(m⁻¹ * t, ζ + w.1), Prod.ext ?_ (Prod.ext ?_ (mul_inv_cancel_left₀ hm t))⟩
    · change L (m⁻¹ * t, ζ + w.1) = y
      have h2 : ((m⁻¹ * t, ζ + w.1) : ℂ × S) = (m⁻¹ * t, 0) + (0, ζ + w.1) := by simp
      rw [h2, map_add, hL, map_add, hw0, hζ, add_zero, add_sub_cancel]
    · change P (ζ + w.1) = γ
      rw [map_add, show P w.1 = γ - P ζ from hw, add_sub_cancel]

namespace BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {v : C(closedBall (0 : ℂ) 1, X)}

/-- **The velocity of the zero** along the kernel of the linearised equation. -/
theorem IsHit.fderiv_place (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    {a m : StripSections d p → ℂ} (ha : B.IsZeroPlace c r Φ ξ a m)
    {ζ : StripSections d p} (hζ : linearisation Φ J ξ ζ = 0) :
    fderiv ℝ a ξ ζ = -(derivAt (E := Fin d → ℂ) (B.fst ∘ B.toFun) (stripForm v c)
      (GLUB.fibreDeriv Φ (c, CR.rep ξ c) (CR.rep ζ c)) /
        deriv (planeForm (B.fst ∘ B.toFun) (stripForm v)) (Complex.equivRealProdCLM.symm c)) := by
  set c' := Complex.equivRealProdCLM.symm c with hc'
  have hcc : Complex.equivRealProdCLM c' = c := ContinuousLinearEquiv.apply_symm_apply _ _
  have h3r : 0 < 3 * r := by linarith [h.pos]
  have hcr : StripRep.distFrom c c ≤ 3 * r := by
    rw [distFrom_eq_dist, dist_self]
    exact h3r.le
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ h.toIsDiscChart P
  have hdom := TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set P)) ρ
  set g : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) :=
    fun η => stripMap (p := p) (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (0, η)
  have hg : HasStrictFDerivAt g (linearisation Φ J ξ) ξ :=
    (((TR.contDiffOn_stripMap (p := p) hp hp' hab).contDiffAt (hdom.mem_nhds
      (show ((0 : P), ξ) ∈ _ from ⟨mem_univ _, h.isSectionOf.1⟩))).hasStrictFDerivAt
        (by simp)).comp ξ ((hasStrictFDerivAt_const (0 : P) ξ).prodMk (hasStrictFDerivAt_id ξ))
  have h0 := TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : P => J) (c := 0) h.toIsDiscChart
    hJ.1.1 h.isDiscBetween.isHolomorphicDisk h.isSectionOf
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨γ, hγ0, hγ, hγz⟩ := BorderedFloer.Strips.exists_zeros_of_ker hg hs h0 hζ
  have hγξ : Tendsto γ (𝓝 0) (𝓝 ξ) := hγ0 ▸ hγ.continuousAt.tendsto
  have hda : HasDerivAt (fun t => a (γ t)) (fderiv ℝ a ξ ζ) 0 :=
    (ha.contDiffAt_place.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  -- the values of the first coordinate at the zeros
  have hval : ∀ᶠ t in 𝓝 (0 : ℝ), B.fst (B.toFun (Φ (Complex.equivRealProdCLM (a (γ t)),
      CR.rep (γ t) (Complex.equivRealProdCLM (a (γ t)))))) = 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), a (γ t) ∈ closedBall c' (3 * r) :=
      hda.continuousAt.eventually_mem (closedBall_mem_nhds_of_mem (by
        rw [hγ0, ha.place_eq]
        exact mem_ball_self h3r))
    filter_upwards [hγξ.eventually ha.eventually, h1, hγz, hγξ.eventually ((hdom.preimage
      (by fun_prop : Continuous fun η => ((0 : P), η))).mem_nhds ⟨mem_univ _, h.isSectionOf.1⟩)]
        with t h2 h3 h4 h5
    obtain ⟨u, hu, huJ, huγ⟩ := TR.exists_disc_of_stripMap_eq_zero (J := fun _ : P => J) hp hp'
      h.toIsDiscChart (c := 0) hJ.1 h.isDiscBetween.left_mem h.isDiscBetween.right_mem h5.2 h4
    have hsec : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q = Φ (q, CR.rep (γ t) q) :=
      fun q hq => huγ.2 q (TR.openStrip_subset_strip (h.mem_openStrip hq))
    have h6 := (h2 u huJ (fun q hq => by
      rw [hsec q hq]
      exact ⟨(h.mem_source hq (huγ.mem_ball q)).2, rfl⟩)).1 _ h3 |>.2 rfl
    rw [← hsec _ (by rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]; exact h3)]
    exact h6
  have hsm := (TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab (c := (0 : P)) (ξ := ξ)
    ⟨mem_univ _, h.isSectionOf.1⟩ h0).1
  have hco : c ∈ openStrip := h.mem_openStrip hcr
  have hvc : stripForm v c ∈ B.source := h.isSectionOf.2 c (TR.openStrip_subset_strip hco) ▸
    (h.mem_source hcr (h.isSectionOf.mem_ball c)).2
  have hE : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (B.fst ∘ B.toFun) (stripForm v c) :=
    ((B.fst.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp _
      (B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds hvc))).mdifferentiableAt (n := ∞)
        (by simp)
  have h1 := hasFDerivAt_comp_section hp hp' h.toIsDiscChart hγ (u := v) (hγ0 ▸ h.isSectionOf) hco
    (hγ0 ▸ (hsm.contDiffAt (isOpen_openStrip.mem_nhds hco)).differentiableAt (by simp)) hE
  have h2 : HasDerivAt (fun t => (t, Complex.equivRealProdCLM (a (γ t))))
      (1, Complex.equivRealProdCLM (fderiv ℝ a ξ ζ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk
      (Complex.equivRealProdCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hda)
  have h3 := (h1.comp_hasDerivAt_of_eq 0 h2 (by rw [hγ0, ha.place_eq, hcc])).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hval)
  have hd : DifferentiableAt ℂ (planeForm (B.fst ∘ B.toFun) (stripForm v)) c' :=
    (h.toIsHitChart.diffContOnCl_fst hJ.1 h.isDiscBetween.isHolomorphicDisk fun q hq =>
      h.isSectionOf.2 q (TR.openStrip_subset_strip (h.mem_openStrip hq)) ▸
        (h.mem_source hq (h.isSectionOf.mem_ball q)).2).differentiableAt isOpen_ball
          (mem_ball_self h3r)
  have h4 : fderiv ℝ ((B.fst ∘ B.toFun) ∘ stripForm v) c (Complex.equivRealProdCLM
      (fderiv ℝ a ξ ζ)) = deriv (planeForm (B.fst ∘ B.toFun) (stripForm v)) c' *
        fderiv ℝ a ξ ζ := by
    have h5 := Complex.equivRealProdCLM.comp_right_fderiv
      (f := (B.fst ∘ B.toFun) ∘ stripForm v) (x := c')
    rw [hcc] at h5
    have h6 := DFunLike.congr_fun h5 (fderiv ℝ a ξ ζ)
    refine h6.symm.trans ?_
    have h7 := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    refine (DFunLike.congr_fun h7.fderiv _).trans ?_
    simp [mul_comm]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', h4, hγ0] at h3
  rw [← neg_div, eq_div_iff h.deriv_ne_zero]
  linear_combination h3

/-- The height of the zero, together with one more condition, changes along the kernel by this. -/
theorem IsHit.fderiv_height (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    {a m : StripSections d p → ℂ} (ha : B.IsZeroPlace c r Φ ξ a m)
    {ζ : StripSections d p} (hζ : linearisation Φ J ξ ζ = 0) :
    (fderiv ℝ a ξ ζ).im = hitHeight (B.fst ∘ B.toFun) (stripForm v)
      (Complex.equivRealProdCLM.symm c) fun q =>
        GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q) := by
  rw [h.fderiv_place hp hp' hT hJ hs ha hζ, hitHeight, Complex.neg_im,
    ContinuousLinearEquiv.apply_symm_apply]


variable (Φ) in
/-- The conditions, the height of the zero and the residue of the pole, for a number and a
section. -/
def hitMap {k : ℕ} (g : MeanCondition d X k) (θ : MeanCondition d X 1)
    (a m : StripSections d p → ℂ) (b : ℂ × StripSections d p) : ((Fin k → ℝ) × ℝ) × ℂ :=
  ((g.value fun q => Φ (q, CR.rep b.2 q),
    (a b.2).im + θ.value (fun q => Φ (q, CR.rep b.2 q)) 0), b.1 * m b.2)

section Coordinates

variable (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
  {a m : StripSections d p → ℂ} (ha : B.IsZeroPlace c r Φ ξ a m) {k : ℕ} {g : MeanCondition d X k}
  (hg : g.IsDefinedAt (stripForm v)) {θ : MeanCondition d X 1} (hθ : θ.IsDefinedAt (stripForm v))
include h hp hp' hT hJ hs ha hg hθ

/-- The coordinates are smooth, with this derivative at the hit. -/
theorem IsHit.contDiffAt_hitMap : ContDiffAt ℝ ∞ (hitMap Φ g θ a m) (0, ξ) ∧
    ∃ P : StripSections d p →L[ℝ] (Fin k → ℝ) × ℝ,
      fderiv ℝ (hitMap Φ g θ a m) (0, ξ) = (P.comp (.snd ℝ ℂ (StripSections d p))).prod
        ((ContinuousLinearMap.mul ℝ ℂ (m ξ)).comp (.fst ℝ ℂ (StripSections d p))) ∧
      ∀ ζ, linearisation Φ J ξ ζ = 0 → P ζ =
        (g.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q),
          hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c)
            (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q)) +
          θ.slope (stripForm v) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q)) 0) := by
  have hval {l : ℕ} {q : MeanCondition d X l} (hq : q.IsDefinedAt (stripForm v)) :
      ContDiffAt ℝ ∞ (fun η : StripSections d p => q.value fun z => Φ (z, CR.rep η z)) ξ := by
    obtain ⟨hO, hs, -⟩ := q.contDiffOn_value hp hp' h.toIsDiscChart
    exact hs.contDiffAt (hO.mem_nhds fun z hz =>
      ⟨h.subset_source ⟨q.support_subset_strip hz, h.isSectionOf.mem_ball z⟩,
        h.isSectionOf.2 z (q.support_subset_strip hz) ▸ hq z hz⟩)
  have hc : ContDiffAt ℝ ∞ (hitMap Φ g θ a m) (0, ξ) := by
    have h1 : ContDiffAt ℝ ∞ (Prod.snd : ℂ × StripSections d p → _) (0, ξ) := contDiffAt_snd
    exact (((hval hg).comp (0, ξ) h1).prodMk ((Complex.imCLM.contDiff.contDiffAt.comp (0, ξ)
      (ha.contDiffAt_place.comp (0, ξ) h1)).add ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 => ℝ) 0).contDiff.contDiffAt.comp (0, ξ)
          ((hval hθ).comp (0, ξ) h1)))).prodMk
            (contDiffAt_fst.mul (ha.contDiffAt_inverse.comp (0, ξ) h1))
  refine ⟨hc, ?_⟩
  let x₀ : ↥(Tα ∩ Tβ) := ⟨x, h.isDiscBetween.left_mem⟩
  let y₀ : ↥(Tα ∩ Tβ) := ⟨y, h.isDiscBetween.right_mem⟩
  obtain ⟨Lg, hLg, hLg'⟩ := g.hasStrictFDerivAt_value (a := x₀) (a' := y₀) hp hp' h.toIsDiscChart
    h.isSectionOf hg
  obtain ⟨Lθ, hLθ, hLθ'⟩ := θ.hasStrictFDerivAt_value (a := x₀) (a' := y₀) hp hp' h.toIsDiscChart
    h.isSectionOf hθ
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℂ (StripSections d p))
    ((0 : ℂ), ξ) := hasFDerivAt_snd
  have hP : HasFDerivAt (fun η : StripSections d p => (g.value fun q => Φ (q, CR.rep η q),
      (a η).im + θ.value (fun q => Φ (q, CR.rep η q)) 0))
      (Lg.prod (Complex.imCLM.comp (fderiv ℝ a ξ) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp Lθ)) ξ :=
    hLg.hasFDerivAt.prodMk ((Complex.imCLM.hasFDerivAt.comp ξ
      (ha.contDiffAt_place.differentiableAt (by simp)).hasFDerivAt).add
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp ξ
          hLθ.hasFDerivAt))
  have hM : HasFDerivAt (fun b : ℂ × StripSections d p => b.1 * m b.2)
      ((ContinuousLinearMap.mul ℝ ℂ (m ξ)).comp
        (ContinuousLinearMap.fst ℝ ℂ (StripSections d p))) (0, ξ) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℂ), ξ))).mul
      ((ha.contDiffAt_inverse.differentiableAt (by simp)).hasFDerivAt.comp ((0 : ℂ), ξ) hsnd)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
    simp
  refine ⟨_, ((hP.comp ((0 : ℂ), ξ) hsnd).prodMk hM).fderiv, fun ζ hζ => ?_⟩
  have h1 := h.fderiv_height hp hp' hT hJ hs ha hζ
  have h2 := congrFun (hLθ' ζ) 0
  exact Prod.ext (hLg' ζ) (congrArg₂ (· + ·) h1 h2)

/-- **Coordinates of the discs with a small pole near a hit**: the conditions, the height of the
zero and the residue, if the first two are coordinates of the kernel.  There every vector of the
kernel is the velocity of a curve of solutions. -/
theorem IsHit.exists_coordinates
    (hb : Function.Bijective fun w : (linearisation Φ J ξ).ker =>
      (g.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q),
        hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c)
          (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) +
        θ.slope (stripForm v) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) 0)) :
    (∃ σ : ((Fin k → ℝ) × ℝ) × ℂ → ℂ × StripSections d p,
      Tendsto σ (𝓝 (hitMap Φ g θ a m (0, ξ))) (𝓝 (0, ξ)) ∧
      (∀ᶠ z in 𝓝 (hitMap Φ g θ a m (0, ξ)),
        stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) (σ z) = 0 ∧
          hitMap Φ g θ a m (σ z) = z) ∧
      ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
        σ (hitMap Φ g θ a m b) = b) ∧
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      ∀ w, fderiv ℝ (stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r)) b w = 0 →
        ∃ γ : ℝ → ℂ × StripSections d p, γ 0 = b ∧ HasDerivAt γ w 0 ∧
          ∀ᶠ t in 𝓝 0, stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) (γ t) = 0 := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  have hmem : ((0 : ℂ), ξ) ∈ TR.stripDomain univ ρ := ⟨mem_univ _, h.isSectionOf.1⟩
  have hF := (TR.contDiffOn_stripMap (p := p) hp hp' hab).contDiffAt
    ((TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ)) ρ).mem_nhds hmem)
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨hP, P, hPd, hPker⟩ := h.contDiffAt_hitMap hp hp' hT hJ hs ha hg hθ
  have h0 : stripMap (p := p) (chartLead Φ fun _ => J) (B.poleZero Φ c r) (0, ξ) = 0 :=
    (IsHitChart.stripMap_zero ξ).trans
      (TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
        h.toIsDiscChart hJ.1.1 h.isDiscBetween.isHolomorphicDisk h.isSectionOf)
  have hL : ∀ ζ, fderiv ℝ (stripMap (p := p) (chartLead Φ fun _ => J) (B.poleZero Φ c r)) (0, ξ)
      (0, ζ) = linearisation Φ J ξ ζ := fun ζ => by
    rw [h.fderiv_stripMap_zero hT hJ hp hp' h.isSectionOf.1,
      hT.fderiv_equation hJ hp hp' h.toIsDiscChart h.isSectionOf]
  have hb' : Function.Bijective fun w : (linearisation Φ J ξ).ker => P w := by
    have h1 := fun w : (linearisation Φ J ξ).ker => hPker w.1 w.2
    simpa only [h1] using hb
  have h1 := bijective_of_ker hL hs hb' ha.inverse_ne_zero
  rw [← hPd] at h1
  exact exists_zero_coordinates hF hP h0 h1

end Coordinates

end BlowDown

end SeidelSmith
