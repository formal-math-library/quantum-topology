/-
The zero of the first coordinate of a blow-down and the residue of the discs with a small pole.
-/
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleSolutions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.OverCircle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# Zeros near a hit

A holomorphic disc that meets the exceptional set of a blow-down transversally has there a simple
zero of the first coordinate.  The place of the zero of the discs nearby, and the derivative there,
are smooth functions of their sections.  They give the place and the residue of the pole of the
discs with a small pole.

## Main definitions

* `SeidelSmith.BlowDown.IsHit`: the discs with their chart families.
* `SeidelSmith.BlowDown.IsZeroPlace`: the place of the zero as a function of the section.

## Main results

* `SeidelSmith.BlowDown.IsHit.exists_isZeroPlace`: the zeros.
* `SeidelSmith.BlowDown.IsPoleChange.hasResidue`: the residues.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.TR (StripSections)

noncomputable section

namespace SeidelSmith

namespace BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] (B : BlowDown J O f e F)

/-- Off the centre a submersion of the values of the coordinates is one of the manifold. -/
theorem surjective_derivAt_comp {x : X} (hx : x ∈ B.source)
    (h0 : B.fst (B.toFun x) ≠ 0 ∨ B.snd (B.toFun x) ≠ 0) {Q : F → ℂ} {L : F →L[ℝ] ℂ}
    (hQ : HasFDerivAt Q L (B.toFun x)) (hL : Function.Surjective L) :
    Function.Surjective (derivAt (E := Fin d → ℂ) (fun x => Q (B.toFun x)) x) := by
  have h1 := ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h2 := (hQ.hasMFDerivAt.comp x h1).mfderiv
  have h3 := hL.comp (B.bijective_derivAt hx h0).2
  exact (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => Function.Surjective L) h2).mpr h3

variable {B} {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}

/-- **The zero of the first coordinate is a smooth function of the section**: so are the inverse
of the derivative there and its product with the zero. -/
theorem IsHitChart.exists_zeroMeans (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hξ : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ) :
    ∃ Z : StripSections d p → ℂ × ℂ, ContDiffAt ℝ ∞ Z ξ ∧
      ∀ ζ : StripSections d p, (∃ ρ' < ρ, ∀ q, ‖CR.rep ζ q‖ ≤ ρ') → ∀ (α : ℂ → ℂ) (a : ℂ),
        DiffContOnCl ℂ α (ball (Complex.equivRealProdCLM.symm c) (3 * r)) →
        a ∈ ball (Complex.equivRealProdCLM.symm c) (3 * r) →
        (∀ z ∈ closedBall (Complex.equivRealProdCLM.symm c) (3 * r), α z = 0 ↔ z = a) →
        deriv α a ≠ 0 →
        (∀ z ∈ sphere (Complex.equivRealProdCLM.symm c) (3 * r), α z =
          B.fst (B.toFun (Φ (Complex.equivRealProdCLM z, CR.rep ζ (Complex.equivRealProdCLM z))))) →
        Z ζ = ((deriv α a)⁻¹, a * (deriv α a)⁻¹) := by
  set c' := Complex.equivRealProdCLM.symm c with hc'
  have h3r : 0 < 3 * r := by linarith [h.pos]
  have hdist : ∀ z, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z c' := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hsph : ∀ z ∈ sphere c' (3 * r), r ≤ StripRep.distFrom c (Complex.equivRealProdCLM z) ∧
      StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r := fun z hz => by
    rw [hdist, mem_sphere.1 hz]
    exact ⟨by linarith [h.pos], le_rfl⟩
  obtain ⟨L⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ)) := by
    refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun]
  have hSo : IsOpen (B.source ∩ B.toFun ⁻¹' {y | B.fst y ≠ 0}) :=
    B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source
      (isOpen_ne_fun B.fst.continuous continuous_const)
  obtain ⟨g, -, hsupp, hdef, hval⟩ := MeanCondition.exists_overCircle (d := d) (a := c') hSo
    (f := fun x => (B.fst (B.toFun x))⁻¹) (fun x hx => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      exact (ContDiffAt.contMDiffAt (𝕜 := ℝ) (n := ∞) (f := fun y : F => (B.fst y)⁻¹)
        ((contDiffAt_inv ℝ hx.2).comp _ (B.fst.restrictScalars ℝ).contDiff.contDiffAt)).comp x
          (B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds hx.1)))
    (fun x hx => by
      have h1 : HasFDerivAt (fun y : F => (B.fst y)⁻¹) _ (B.toFun x) :=
        ((hasDerivAt_inv hx.2).hasFDerivAt.restrictScalars ℝ).comp _
          (B.fst.restrictScalars ℝ).hasFDerivAt
      refine B.surjective_derivAt_comp hx.1 (.inl hx.2) h1 fun w =>
        ⟨(-w * B.fst (B.toFun x)) • B.toFun x, ?_⟩
      have h2 : B.fst (B.toFun x) ≠ 0 := hx.2
      change B.fst ((-w * B.fst (B.toFun x)) • B.toFun x) • -(B.fst (B.toFun x) ^ 2)⁻¹ = w
      rw [map_smul, smul_eq_mul, smul_eq_mul]
      field_simp) h3r (fun z hz => h.interior _ (hsph z hz).2) (L : ℂ × ℂ →L[ℝ] (Fin 4 → ℝ))
  have hmem : ∀ ζ : StripSections d p, (∀ q, CR.rep ζ q ∈ ball (0 : Fin d → ℂ) ρ) →
      ∀ z ∈ sphere c' (3 * r),
        Φ (Complex.equivRealProdCLM z, CR.rep ζ (Complex.equivRealProdCLM z)) ∈
          B.source ∩ B.toFun ⁻¹' {y | B.fst y ≠ 0} := fun ζ hζ z hz =>
    ⟨(h.mem_source (hsph z hz).2 (hζ _)).2, h.fst_ne_zero _ (hsph z hz).1 (hsph z hz).2 _ (hζ _)⟩
  refine ⟨fun ζ => L.symm (g.value fun q => Φ (q, CR.rep ζ q)), ?_, fun ζ hζ α a hα ha hzero hd
    heq => ?_⟩
  · obtain ⟨hD, hs, -⟩ := g.contDiffOn_value hp hp' h.toIsDiscChart
    refine L.symm.contDiff.contDiffAt.comp ξ (hs.contDiffAt (hD.mem_nhds fun q hq => ⟨?_, ?_⟩))
    · obtain ⟨z, hz, rfl⟩ := hsupp ▸ hq
      exact (h.mem_source (hsph z hz).2 (hξ _)).1
    · exact (hdef fun q => Φ (q, CR.rep ξ q)).2 (hmem ξ hξ) q hq
  · obtain ⟨ρ', hρ', hle⟩ := hζ
    have hball : ∀ q, CR.rep ζ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
      mem_ball_zero_iff.2 ((hle q).trans_lt hρ')
    obtain ⟨w, -, hw⟩ := GLUB.exists_whitneyDisk_of_isBallSection h.toIsDiscChart hx hy
      (TR.isBallSection_rep hp hp' ⟨ρ', hρ', hle⟩)
    have hws : ∀ z ∈ sphere c' (3 * r), stripForm w (Complex.equivRealProdCLM z) =
        Φ (Complex.equivRealProdCLM z, CR.rep ζ (Complex.equivRealProdCLM z)) := fun z hz =>
      hw _ (TR.openStrip_subset_strip (h.mem_openStrip (hsph z hz).2))
    have hwd : g.IsDefinedAt (stripForm w) := (hdef _).2 fun z hz => hws z hz ▸ hmem ζ hball z hz
    have hcirc : ∀ {P : ℂ → ℂ}, Differentiable ℂ P → (2 * π * Complex.I)⁻¹ *
        (∮ z in C(c', 3 * r), P z * planeForm (fun x => (B.fst (B.toFun x))⁻¹) (stripForm w) z) =
          P a * (deriv α a)⁻¹ := fun {P} hP => by
      rw [circleIntegral.integral_congr h3r.le (g := fun z => P z / α z) fun z hz => by
        simp only [planeForm, Function.comp_apply, heq z hz, hws z hz, div_eq_mul_inv],
        circleIntegral_div_eq hα hP.diffContOnCl ha hzero hd, inv_mul_cancel_left₀
          Complex.two_pi_I_ne_zero, div_eq_mul_inv]
    have h1 := hcirc (differentiable_const 1)
    simp only [one_mul] at h1
    have h2 := hval w hwd
    rw [h1, hcirc differentiable_fun_id] at h2
    change L.symm (g.value fun q => Φ (q, CR.rep ζ q)) = _
    rw [ContinuousLinearEquiv.symm_apply_eq, ← ContinuousLinearEquiv.coe_coe, ← h2]
    refine g.value_congr fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := hsupp ▸ hq
    exact (hws z hz).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {v : C(closedBall (0 : ℂ) 1, X)}

variable (B) in
/-- The holomorphic disc `v` without poles, which is the section `ξ` of a chart family at the point
`c`, meets the zeros of the first coordinate there, transversally, and at no other point nearby. -/
structure IsHit (Θ : OpenPartialHomeomorph X F) (Tα Tβ : Set X) (x y : X) (c : ℝ × ℝ) (r : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (v : C(closedBall (0 : ℂ) 1, X)) (ξ : StripSections d p) : Prop
    extends B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R where
  isDiscBetween : IsDiscBetween Tα Tβ J x y v
  isSectionOf : TR.IsSectionOf Φ ρ ξ v
  eq_zero_iff : ∀ q, StripRep.distFrom c q ≤ 3 * r →
    (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c)
  deriv_ne_zero : deriv (planeForm (B.fst ∘ B.toFun) (stripForm v))
    (Complex.equivRealProdCLM.symm c) ≠ 0
  ne_zero : ∀ z, v z ∈ O → f (v z) ≠ 0

/-- Along a holomorphic disc the first coordinate is holomorphic. -/
theorem IsHitChart.diffContOnCl_fst (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hs : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source) :
    DiffContOnCl ℂ (planeForm (B.fst ∘ B.toFun) (stripForm u))
      (ball (Complex.equivRealProdCLM.symm c) (3 * r)) := by
  refine DifferentiableOn.diffContOnCl fun z hz => ?_
  rw [closure_ball _ (by linarith [h.pos] : 3 * r ≠ 0)] at hz
  have h1 : StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r := by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
    exact hz
  exact (B.fst.differentiableAt.comp z (B.differentiableAt_planeForm hJ hu (h.interior _ h1)
    (h.mem_times _ h1) (hs _ h1))).differentiableWithinAt

variable (B) in
/-- The holomorphic discs whose first coordinate near the point `c` is that of a section `ζ` near
`ξ` have one zero there, a simple one, at the place `a ζ`; the inverse of the derivative is `m ζ`.
These are smooth functions of the section. -/
structure IsZeroPlace (c : ℝ × ℝ) (r : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ξ : StripSections d p)
    (a m : StripSections d p → ℂ) : Prop where
  contDiffAt_place : ContDiffAt ℝ ∞ a ξ
  contDiffAt_inverse : ContDiffAt ℝ ∞ m ξ
  place_eq : a ξ = Complex.equivRealProdCLM.symm c
  inverse_ne_zero : m ξ ≠ 0
  eventually : ∀ᶠ ζ in 𝓝 ξ, ∀ u : C(closedBall (0 : ℂ) 1, X),
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
    (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source ∧
      B.fst (B.toFun (stripForm u q)) = B.fst (B.toFun (Φ (q, CR.rep ζ q)))) →
    (∀ z ∈ closedBall (Complex.equivRealProdCLM.symm c) (3 * r),
      planeForm (B.fst ∘ B.toFun) (stripForm u) z = 0 ↔ z = a ζ) ∧
    deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) (a ζ) ≠ 0 ∧
    m ζ = (deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) (a ζ))⁻¹

/-- **The zeros nearby** are a smooth function of the section. -/
theorem IsHit.exists_isZeroPlace (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ∃ a m : StripSections d p → ℂ, B.IsZeroPlace c r Φ ξ a m := by
  obtain ⟨Z, hZ, hZ'⟩ := h.toIsHitChart.exists_zeroMeans h.isDiscBetween.left_mem
    h.isDiscBetween.right_mem hp hp' h.isSectionOf.mem_ball
  set c' := Complex.equivRealProdCLM.symm c with hc'
  have h3r : 0 < 3 * r := by linarith [h.pos]
  have hdist : ∀ z, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z c' := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hsrc : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q = Φ (q, CR.rep ξ q) := fun q hq =>
    h.isSectionOf.2 q (TR.openStrip_subset_strip (h.mem_openStrip hq))
  have hmem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ B.source := fun q hq =>
    hsrc q hq ▸ (h.mem_source hq (h.isSectionOf.mem_ball q)).2
  have hd₀ := h.toIsHitChart.diffContOnCl_fst hJ h.isDiscBetween.isHolomorphicDisk hmem
  have hzero₀ : ∀ z ∈ closedBall c' (3 * r),
      planeForm (B.fst ∘ B.toFun) (stripForm v) z = 0 ↔ z = c' := fun z hz => by
    have h1 := h.eq_zero_iff (Complex.equivRealProdCLM z) (by rw [hdist]; exact hz)
    rw [← ContinuousLinearEquiv.eq_symm_apply] at h1
    exact h1
  obtain ⟨δ, hδ, hnear⟩ := exists_simple_zero_near h3r hd₀
    ((hd₀.differentiableAt isOpen_ball (mem_ball_self h3r)).hasDerivAt) h.deriv_ne_zero hzero₀
      one_pos
  have hbound : ∀ᶠ ζ in 𝓝 ξ, ∃ ρ' < ρ, ∀ q, ‖CR.rep ζ q‖ ≤ ρ' := by
    filter_upwards [((TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ))
      ρ).preimage (by fun_prop : Continuous fun η => ((0 : ℂ), η))).mem_nhds
        ⟨mem_univ _, h.isSectionOf.1⟩] with ζ hζ using hζ.2
  have hE : ∀ᶠ ζ in 𝓝 ξ, ∀ q ∈ {q | StripRep.distFrom c q ≤ 3 * r},
      ‖B.fst (B.toFun (Φ (q, CR.rep ζ q))) - B.fst (B.toFun (stripForm v q))‖ < δ := by
    refine eventually_forall_rep hp hp' (isCompact_distFrom_le c (3 * r)) (fun q hq =>
      TR.openStrip_subset_strip (h.mem_openStrip (q := q) hq)) (P := fun a =>
        ‖B.fst (B.toFun (Φ a)) - B.fst (B.toFun (stripForm v a.1))‖ < δ) fun q hq => ?_
    have h1 := (h.contDiffAt_toFun hq (h.isSectionOf.mem_ball q)).continuousAt
    have h2 : ContinuousAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => B.toFun (stripForm v a.1))
        (q, CR.rep ξ q) :=
      ContinuousAt.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => stripForm v a.1)
        (B.contMDiffOn_toFun.continuousOn.continuousAt (B.isOpen_source.mem_nhds (hmem q hq)))
          (ContinuousAt.comp (f := Prod.fst) ((StripDisc.continuousOn_stripForm v).continuousAt
            (mem_of_superset (isOpen_openStrip.mem_nhds (h.mem_openStrip (q := q) hq))
              TR.openStrip_subset_strip)) continuousAt_fst)
    refine ((B.fst.continuous.continuousAt.comp h1).sub
      (B.fst.continuous.continuousAt.comp h2)).norm.eventually_lt continuousAt_const ?_
    simp [hsrc q hq, hδ]
  have hev : ∀ᶠ ζ in 𝓝 ξ, ∀ u : C(closedBall (0 : ℂ) 1, X),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source ∧
        B.fst (B.toFun (stripForm u q)) = B.fst (B.toFun (Φ (q, CR.rep ζ q)))) →
      ∃ b, (∀ z ∈ closedBall c' (3 * r), planeForm (B.fst ∘ B.toFun) (stripForm u) z = 0 ↔ z = b) ∧
        deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) b ≠ 0 ∧
        Z ζ = ((deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) b)⁻¹,
          b * (deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) b)⁻¹) := by
    filter_upwards [hbound, hE] with ζ h1 h2 u hu hus
    have hdu := h.toIsHitChart.diffContOnCl_fst hJ hu fun q hq => (hus q hq).1
    obtain ⟨b, -, hb, hzero, hd, -⟩ := hnear _ hdu fun z hz => by
      have h3 : StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r := by
        rw [hdist]
        exact hz
      have h4 := h2 _ h3
      rw [← (hus _ h3).2] at h4
      exact h4
    refine ⟨b, hzero, hd, hZ' ζ h1 _ b hdu hb hzero hd fun z hz => (hus _ ?_).2⟩
    rw [hdist]
    exact sphere_subset_closedBall hz
  obtain ⟨b, hb, hd, hZξ⟩ := hev.self_of_nhds v h.isDiscBetween.isHolomorphicDisk fun q hq =>
    ⟨hmem q hq, by rw [hsrc q hq]⟩
  obtain rfl : c' = b := (hb c' (mem_closedBall_self h3r.le)).1
    ((hzero₀ c' (mem_closedBall_self h3r.le)).2 rfl)
  have hZ0 : (Z ξ).1 ≠ 0 := by
    rw [hZξ]
    exact inv_ne_zero hd
  refine ⟨fun ζ => (Z ζ).2 * (Z ζ).1⁻¹, fun ζ => (Z ζ).1, (contDiff_snd.contDiffAt.comp ξ hZ).mul
    ((contDiff_fst.contDiffAt.comp ξ hZ).inv hZ0), contDiff_fst.contDiffAt.comp ξ hZ, ?_, hZ0, ?_⟩
  · change (Z ξ).2 * (Z ξ).1⁻¹ = c'
    rw [hZξ]
    field_simp
  · filter_upwards [hev] with ζ hζ u hu hus
    obtain ⟨b, hb, hd, hZζ⟩ := hζ u hu hus
    have h1 : (Z ζ).2 * (Z ζ).1⁻¹ = b := by
      rw [hZζ]
      field_simp
    rw [h1]
    exact ⟨hb, hd, by rw [hZζ]⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The values of the sections near that of a disc without poles are not poles. -/
theorem IsHit.eventually_ne_zero (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hf : IsClosed {x | x ∈ O ∧ f x = 0}) :
    ∀ᶠ ζ in 𝓝 ξ, ∀ q ∈ HeegaardFloer.strip, Φ (q, CR.rep ζ q) ∈ O →
      f (Φ (q, CR.rep ζ q)) ≠ 0 := by
  have hN : {w : C(closedBall (0 : ℂ) 1, X) | MapsTo w univ {x | x ∈ O ∧ f x = 0}ᶜ} ∈ 𝓝 v :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hf.isOpen_compl).mem_nhds fun z _ hz =>
      h.ne_zero z hz.1 hz.2
  filter_upwards [TR.eventually_forall_disc_mem h.toIsDiscChart hp hp' h.isDiscBetween.isWhitneyDisk
    h.isSectionOf hN, ((TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ))
      ρ).preimage (by fun_prop : Continuous fun η => ((0 : ℂ), η))).mem_nhds
        ⟨mem_univ _, h.isSectionOf.1⟩] with ζ h1 h2 q hq h3 h4
  obtain ⟨w, hw, hwΦ⟩ := GLUB.exists_whitneyDisk_of_isBallSection h.toIsDiscChart
    h.isDiscBetween.left_mem h.isDiscBetween.right_mem (TR.isBallSection_rep hp hp' h2.2)
  obtain ⟨z, hz⟩ : ∃ z, w z = stripForm w q := by
    rw [stripForm, diskExtension]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  rw [← hwΦ q hq, ← hz] at h3 h4
  exact h1 w hw ⟨h2.2, hwΦ⟩ (mem_univ z) ⟨h3, h4⟩

/-- **The residue of a disc with a small pole.** -/
theorem IsPoleChange.hasResidue {u : C(closedBall (0 : ℂ) 1, X)} {w : ℝ × ℝ → X} {t a : ℂ}
    (h : B.IsPoleChange Θ c r (poleCut c r) t w (stripForm u))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hw : ∀ q ∈ HeegaardFloer.strip, w q ∈ O → f (w q) ≠ 0)
    (ha : a ∈ ball (Complex.equivRealProdCLM.symm c) r)
    (hzero : ∀ z ∈ closedBall (Complex.equivRealProdCLM.symm c) (3 * r),
      planeForm (B.fst ∘ B.toFun) (stripForm u) z = 0 ↔ z = a)
    (hd : deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) a ≠ 0) :
    HasResidue O f (stripForm u) a
      (t * (deriv (planeForm (B.fst ∘ B.toFun) (stripForm u)) a)⁻¹) := by
  set c' := Complex.equivRealProdCLM.symm c with hc'
  set α := planeForm (B.fst ∘ B.toFun) (stripForm u) with hα
  have hdist : ∀ z, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z c' := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have har : StripRep.distFrom c (Complex.equivRealProdCLM a) < r := by
    rw [hdist]
    exact ha
  have ha3 : StripRep.distFrom c (Complex.equivRealProdCLM a) < 3 * r := by
    linarith [h.radius_pos]
  have hre : a.re ∈ Ioo (0 : ℝ) 1 := h.interior _ ha3.le
  have hsa := h.mem_source _ ha3.le
  have h0 : B.fst (B.toFun (stripForm u (Complex.equivRealProdCLM a))) = 0 :=
    (hzero a (mem_closedBall.2 (hdist a ▸ ha3.le))).2 rfl
  have hsnd : B.snd (B.toFun (stripForm u (Complex.equivRealProdCLM a))) = t := by
    have h1 := h.toFun_eq _ ha3.le
    rw [poleCut_eq_one h.radius_pos har.le, Complex.ofReal_one, one_mul] at h1
    have h2 : B.fst (B.toFun (w (Complex.equivRealProdCLM a))) = 0 := by
      rwa [h1, map_add, map_smul, B.fst_vector, smul_zero, add_zero] at h0
    rw [h1, map_add, map_smul, B.snd_vector, B.snd_eq _ (h.isChart.subset (h.mem_chart _ ha3.le)),
      h2, zero_mul, zero_add, smul_eq_mul, mul_one]
  have ht := h.ne_zero
  have haO := B.mem_of_snd_ne_zero _ hsa (hsnd.symm ▸ ht)
  refine ⟨hre, fun z hz => ⟨fun hz' => ?_, ?_⟩, mul_ne_zero ht (inv_ne_zero hd), ?_⟩
  · rcases le_or_gt (StripRep.distFrom c (Complex.equivRealProdCLM z)) (3 * r) with h1 | h1
    · have h2 := B.mul_snd _ ⟨h.mem_source _ h1, hz'.1⟩
      have h3 : f (stripForm u (Complex.equivRealProdCLM z)) = 0 := hz'.2
      rw [h3, zero_mul] at h2
      exact (hzero z (mem_closedBall.2 (hdist z ▸ h1))).1 h2.symm
    · have h2 : Complex.equivRealProdCLM z ∈ HeegaardFloer.strip := ⟨hz, mem_univ _⟩
      have h3 := h.eq_outside _ h2 (by linarith [h.radius_pos])
      have h4 : f (stripForm u (Complex.equivRealProdCLM z)) = 0 := hz'.2
      exact absurd (h3 ▸ h4) (hw _ h2 (h3 ▸ hz'.1))
  · rintro rfl
    refine ⟨haO, ?_⟩
    have h2 := B.mul_snd _ ⟨hsa, haO⟩
    rw [h0, hsnd] at h2
    exact (mul_eq_zero.1 h2).resolve_right ht
  · have h1 := B.differentiableAt_planeForm hJ hu hre (h.mem_times _ ha3.le) hsa
    have hαd : HasDerivAt α (deriv α a) a := (B.fst.differentiableAt.comp a h1).hasDerivAt
    have hβd := (B.snd.differentiableAt.comp a h1).hasDerivAt
    have hβ : (B.snd ∘ planeForm B.toFun (stripForm u)) a = t := hsnd
    have hα0 : α a = 0 := h0
    have h2 := hαd.div hβd (by rwa [hβ])
    rw [hβ, hα0, zero_mul, sub_zero] at h2
    have h3 : planeForm f (stripForm u) =ᶠ[𝓝 a]
        α / (B.snd ∘ planeForm B.toFun (stripForm u)) := by
      have h4 : IsOpen (B.source ∩ B.toFun ⁻¹' {y | B.snd y ≠ 0}) :=
        B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source
          (isOpen_ne_fun B.snd.continuous continuous_const)
      have h5 : ContinuousAt (fun z => stripForm u (Complex.equivRealProdCLM z)) a :=
        ContinuousAt.comp (f := Complex.equivRealProdCLM) (g := stripForm u)
          ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds
            (Icc_mem_nhds hre.1 hre.2) univ_mem)) Complex.equivRealProdCLM.continuous.continuousAt
      filter_upwards [h5.eventually_mem (h4.mem_nhds ⟨hsa, fun h6 => ht (hsnd.symm.trans h6)⟩)]
        with z hz
      exact eq_div_of_mul_eq hz.2 (B.mul_snd _ ⟨hz.1, B.mem_of_snd_ne_zero _ hz.1 hz.2⟩)
    refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
    field_simp

end BlowDown

end SeidelSmith
