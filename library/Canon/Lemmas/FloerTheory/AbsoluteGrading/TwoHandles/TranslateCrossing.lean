/-
Two transversal bands near a common point of their cores.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Two transversal bands near a crossing

The height in a band is smooth.  Near a point where the cores of two bands cross transversally the
two heights are coordinates, so the quarters are connected and the core of the first band passes
from one side of the second to the other.  A function that jumps by `k` across a circle takes
values that differ by `k` or `-k` on the two sides of the band about it.

## Main results

* `FloerTheory.AbsoluteGrading.exists_height`: the height.
* `FloerTheory.AbsoluteGrading.exists_crossing_coordinates`: the heights as coordinates.
* `FloerTheory.AbsoluteGrading.exists_sides_of_core`: the two sides of a point of the core.
* `FloerTheory.AbsoluteGrading.natAbs_sub_of_hasCircleJump`: the values on the two sides.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G H : ℝ × ℝ → S}

/-- A band maps open subsets of the strip to open sets. -/
theorem isOpen_image_band (hG : IsBand G) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : ∀ p ∈ O, |p.2| < 1) : IsOpen (G '' O) :=
  (FloerAnalysis.Isotopy.isBandSystem (G := fun _ : Unit => G) (fun _ => hG)
    fun _ _ _ _ _ _ _ => rfl).isOpen_image () O hO fun p hp => ⟨mem_univ _, abs_lt.1 (hOs p hp)⟩

/-- The strip is open. -/
theorem isOpen_strip : IsOpen {p : ℝ × ℝ | |p.2| < 1} :=
  isOpen_Iio.preimage (continuous_abs.comp continuous_snd)

/-- **The height in a band** is smooth. -/
theorem exists_height (hG : IsBand G) :
    ∃ h : S → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h (G '' {p | |p.2| < 1}) ∧
      ∀ p : ℝ × ℝ, |p.2| < 1 → h (G p) = p.2 := by
  classical
  set h : S → ℝ := fun x =>
    if hx : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x then hx.choose.2 else 0
  have hh : ∀ p : ℝ × ℝ, |p.2| < 1 → h (G p) = p.2 := fun p hp => by
    have hx : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = G p := ⟨p, hp, rfl⟩
    simp only [h, dif_pos hx]
    exact (hG.injective _ p hx.choose_spec.1 hp hx.choose_spec.2).1
  refine ⟨h, ?_, hh⟩
  rintro _ ⟨p, hp, rfl⟩
  have hloc := hG.isLocalDiffeomorphAt p hp
  set L := hloc.localInverse
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ L (G p) :=
    hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have hval : L (G p) = p := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hev : h =ᶠ[𝓝 (G p)] fun x => (L x).2 := by
    filter_upwards [hloc.localInverse_eventuallyEq_right,
      hc.continuousAt.preimage_mem_nhds (hval.symm ▸ isOpen_strip.mem_nhds hp)] with x hx hx'
    conv_lhs => rw [← show G (L x) = x from hx]
    exact hh _ hx'
  exact ((contDiff_snd.contMDiff.contMDiffAt.comp (G p) hc).congr_of_eventuallyEq hev).contMDiffWithinAt

/-- In a band the height vanishes exactly on the core. -/
theorem height_eq_zero_iff (hG : IsBand G) {h : S → ℝ}
    (hh : ∀ p : ℝ × ℝ, |p.2| < 1 → h (G p) = p.2) {x : S} (hx : x ∈ G '' {p | |p.2| < 1}) :
    h x = 0 ↔ x ∈ range fun s => G (s, 0) := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [hh p hp]
  refine ⟨fun h0 => ⟨p.1, by rw [← h0]⟩, fun ⟨s, hs⟩ => ?_⟩
  exact ((hG.injective (s, 0) p (by simp) hp hs).1).symm

/-- **The two heights are coordinates at a transversal crossing** of the cores. -/
theorem exists_crossing_coordinates (hG : IsBand G) (hH : IsBand H) {g h : S → ℝ}
    (hg : ∀ p : ℝ × ℝ, |p.2| < 1 → g (G p) = p.2) (hh : ∀ p : ℝ × ℝ, |p.2| < 1 → h (H p) = p.2)
    (hhs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h (H '' {p | |p.2| < 1})) {a b : ℝ}
    (hab : H (b, 0) = G (a, 0))
    (hx : signedArea (bandDeriv G (a, 0) (1, 0)) (bandDeriv H (b, 0) (1, 0)) ≠ 0) :
    ∃ (e : ℝ × ℝ → S) (ε d : ℝ), 0 < ε ∧ d ≠ 0 ∧ HasDerivAt (fun s => h (G (s, 0))) d a ∧
      ContinuousOn e (ball 0 ε) ∧ IsOpen (e '' ball 0 ε) ∧ e 0 = G (a, 0) ∧
      ∀ u ∈ ball (0 : ℝ × ℝ) ε, e u ∈ G '' {p | |p.2| < 1} ∧ e u ∈ H '' {p | |p.2| < 1} ∧
        h (e u) = u.1 ∧ g (e u) = u.2 := by
  have hsrc : G (a, 0) ∈ H '' {p | |p.2| < 1} := ⟨(b, 0), by simp, hab⟩
  have hopen := isOpen_image_band hH isOpen_strip fun p hp => hp
  set O : Set (ℝ × ℝ) := G ⁻¹' (H '' {p | |p.2| < 1}) ∩ {p | |p.2| < 1}
  have hO : IsOpen O := (hopen.preimage hG.contMDiff.continuous).inter isOpen_strip
  have hOa : (a, (0 : ℝ)) ∈ O := ⟨hsrc, by simp⟩
  have hF : ContDiffAt ℝ ∞ (fun p => h (G p)) (a, 0) :=
    ((hhs.contMDiffAt (hopen.mem_nhds hsrc)).comp (a, (0 : ℝ)) (hG.contMDiff _)).contDiffAt
  set A := fderiv ℝ (fun p => h (G p)) (a, 0)
  have hA : HasFDerivAt (fun p => h (G p)) A (a, 0) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  set γ : ℝ → S := fun s => G (s, 0)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    hG.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  obtain ⟨Q, hQc, hQa, hQe, -⟩ :=
    hH.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hγ (q := (b, 0)) (by simp) hab
  have hQd := (hQc.differentiableAt (by simp)).hasDerivAt
  have hd : HasDerivAt (fun s => h (G (s, 0))) (A (1, 0)) a :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) a hA
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ)))
  have hev : (fun s => h (G (s, 0))) =ᶠ[𝓝 a] fun s => (Q s).2 := by
    filter_upwards [hQe, hQc.continuousAt.preimage_mem_nhds
      (hQa.symm ▸ isOpen_strip.mem_nhds (show |((b, 0) : ℝ × ℝ).2| < 1 by simp))] with s hs hs'
    show h (γ s) = _
    rw [hs]
    exact hh _ hs'
  have hd0 : A (1, 0) ≠ 0 := by
    intro h0
    have h2 : (deriv Q a).2 = 0 :=
      (((hasFDerivAt_snd (p := Q a)).comp_hasDerivAt a hQd).congr_of_eventuallyEq hev).unique hd
        |>.trans h0
    refine hx ?_
    have e1 : curveVelocity γ a = bandDeriv G (a, 0) (1, 0) :=
      hG.curveVelocity_eq (q := fun s => (s, (0 : ℝ)))
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ))) (Eventually.of_forall fun _ => rfl)
    rw [← e1, hH.curveVelocity_eq hQd hQe, hQa, show deriv Q a = (deriv Q a).1 • ((1 : ℝ), (0 : ℝ))
      from Prod.ext (by simp) (by simp [h2]), map_smul]
    simp [signedArea]
    ring
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (h (G p), p.2)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ : ContDiffAt ℝ ∞ Φ (a, 0) := hF.prodMk contDiffAt_snd
  have hL : HasFDerivAt Φ L (a, 0) := hA.prodMk hasFDerivAt_snd
  have hLi : Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    have hv1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
    have h1 : A v = 0 := congrArg Prod.fst hv
    rw [hv1, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hd0] at h1
    exact Prod.ext h1 h2
  set E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hLi).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a, 0) := by
    rwa [show (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L from ContinuousLinearMap.ext fun v => rfl]
  set Ψ := hΦ.toOpenPartialHomeomorph Φ hE (by simp)
  have hΦa : Φ (a, 0) = 0 := by
    simp only [Φ]
    rw [← hab, hh _ (by simp)]
    rfl
  have h0t : (0 : ℝ × ℝ) ∈ Ψ.target := hΦa ▸ hΦ.image_mem_toOpenPartialHomeomorph_target hE (by simp)
  have has : (a, (0 : ℝ)) ∈ Ψ.source := hΦ.mem_toOpenPartialHomeomorph_source hE (by simp)
  have hsymm : Ψ.symm 0 = (a, 0) := by
    rw [← hΦa]
    exact Ψ.left_inv has
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Ψ.isOpen_inter_preimage_symm hO) 0
    ⟨h0t, show Ψ.symm 0 ∈ O from hsymm.symm ▸ hOa⟩
  have hsub : ball (0 : ℝ × ℝ) ε ⊆ Ψ.target := fun u hu => (hball hu).1
  refine ⟨fun u => G (Ψ.symm u), ε, A (1, 0), hε, hd0, hd,
    hG.contMDiff.continuous.comp_continuousOn (Ψ.continuousOn_symm.mono hsub), ?_,
    congrArg G hsymm, fun u hu => ?_⟩
  · rw [← image_image G Ψ.symm]
    exact isOpen_image_band hG (Ψ.isOpen_image_symm_of_subset_target isOpen_ball hsub)
      fun p ⟨u, hu, hp⟩ => hp ▸ (hball hu).2.2
  · have hO' : Ψ.symm u ∈ O := (hball hu).2
    have he : Φ (Ψ.symm u) = u := Ψ.right_inv (hsub hu)
    refine ⟨⟨_, hO'.2, rfl⟩, hO'.1, congrArg Prod.fst he, ?_⟩
    rw [hg _ hO'.2]
    exact (congrArg Prod.snd he :)

/-- The two sides of a point of the core off a closed set. -/
theorem exists_sides_of_core (hG : IsBand G) {g : S → ℝ}
    (hg : ∀ p : ℝ × ℝ, |p.2| < 1 → g (G p) = p.2) {C : Set S} (hC : IsClosed C) {s : ℝ}
    (hs : G (s, 0) ∉ C) :
    ∃ N ∈ 𝓝 (G (s, 0)), N ⊆ G '' {p | |p.2| < 1} ∧ Disjoint N C ∧
      IsPreconnected (N ∩ {x | 0 < g x}) ∧ IsPreconnected (N ∩ {x | g x < 0}) ∧
      G (s, 0) ∈ closure (N ∩ {x | 0 < g x}) ∧ G (s, 0) ∈ closure (N ∩ {x | g x < 0}) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((hC.isOpen_compl.preimage hG.contMDiff.continuous).inter isOpen_strip) (s, 0)
    ⟨hs, by simp⟩
  set B := ball ((s, 0) : ℝ × ℝ) ε
  have hpos : G '' B ∩ {x | 0 < g x} = G '' (B ∩ {p | 0 < p.2}) := by
    ext x
    refine ⟨fun ⟨⟨p, hp, e⟩, hx⟩ => ⟨p, ⟨hp, ?_⟩, e⟩, fun ⟨p, ⟨hp, hp2⟩, e⟩ => ⟨⟨p, hp, e⟩, ?_⟩⟩
    · simpa [← e, hg p (hball hp).2] using hx
    · simpa [← e, hg p (hball hp).2] using hp2
  have hneg : G '' B ∩ {x | g x < 0} = G '' (B ∩ {p | p.2 < 0}) := by
    ext x
    refine ⟨fun ⟨⟨p, hp, e⟩, hx⟩ => ⟨p, ⟨hp, ?_⟩, e⟩, fun ⟨p, ⟨hp, hp2⟩, e⟩ => ⟨⟨p, hp, e⟩, ?_⟩⟩
    · simpa [← e, hg p (hball hp).2] using hx
    · simpa [← e, hg p (hball hp).2] using hp2
  have hconv := convex_ball ((s, 0) : ℝ × ℝ) ε
  have hlin := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hcl : ∀ σ : ℝ, σ ≠ 0 → G (s, 0) ∈ closure (G '' (B ∩ {p | 0 < σ * p.2})) := fun σ hσ => by
    refine image_closure_subset_closure_image hG.contMDiff.continuous
      ⟨(s, 0), ?_, rfl⟩
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    set m := min r ε / 2
    have hm : 0 < m := half_pos (lt_min hr hε)
    have hm' : m < r ∧ m < ε :=
      ⟨(half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _),
        (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)⟩
    refine ⟨(s, σ * m / |σ|), ⟨?_, ?_⟩, ?_⟩
    · simpa [B, Prod.dist_eq, Real.dist_eq, abs_of_pos hm, abs_div, abs_mul, hσ] using
        ⟨hε, hm'.2⟩
    · show 0 < σ * (σ * m / |σ|)
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_pos (mul_pos (mul_self_pos.2 hσ) hm) (abs_pos.2 hσ)
    · simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hm, abs_div, abs_mul, hσ] using ⟨hr, hm'.1⟩
  refine ⟨G '' B, (isOpen_image_band hG isOpen_ball fun p hp => (hball hp).2).mem_nhds
    ⟨_, mem_ball_self hε, rfl⟩, image_mono fun p hp => (hball hp).2,
    disjoint_left.2 fun x ⟨p, hp, e⟩ hx => (hball hp).1 (show G p ∈ C from e ▸ hx), ?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact (hconv.inter (convex_halfSpace_gt hlin 0)).isPreconnected.image _
      hG.contMDiff.continuous.continuousOn
  · rw [hneg]
    exact (hconv.inter (convex_halfSpace_lt hlin 0)).isPreconnected.image _
      hG.contMDiff.continuous.continuousOn
  · rw [hpos]
    simpa using hcl 1 one_ne_zero
  · rw [hneg]
    simpa using hcl (-1) (by norm_num)

variable [RiemannSurface S]

/-- **A jump seen in a band**: a function constant on each side of the band near a point of the
circle takes values there that differ by the jump, up to sign. -/
theorem natAbs_sub_of_hasCircleJump {e : Circle → S} (hinj : Injective e)
    (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hv : ∀ s, velocity e s ≠ 0) {P : S → ℤ} {O : Set S} (hO : IsClosed O) {k : ℤ}
    (hP : HasCircleJump P O e k) (hk : k ≠ 0) {θ : ℝ} (hθ : e (Circle.exp θ) ∉ O) {g : S → ℝ}
    {N : Set S} (hN : N ∈ 𝓝 (e (Circle.exp θ))) (hNe : ∀ x ∈ N, g x = 0 → x ∈ range e) {p m : ℤ}
    (hp : ∀ x ∈ N, 0 < g x → P x = p) (hm : ∀ x ∈ N, g x < 0 → P x = m) :
    (p - m).natAbs = k.natAbs := by
  have : Nonempty S := ⟨e 1⟩
  have hnear := ((tendsto_sidePoint e θ).eventually hN)
  obtain ⟨r, ⟨⟨⟨h₁, h₂⟩, hr⟩, hjump⟩⟩ :=
    (((eventually_sidePoint_notMem hinj he hv hO hθ).and
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hnear).filter_mono
          nhdsWithin_le_nhds))).and (hP _ hθ)).exists
  have e₁ : (chartAt ℂ (e (Circle.exp θ))).symm (chartAt ℂ (e (Circle.exp θ)) (e (Circle.exp θ)) -
      (r : ℂ) * (Complex.I * velocity e (Circle.exp θ))) = sidePoint e θ (-r) := by
    simp only [sidePoint, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  rw [e₁] at hjump
  change P (sidePoint e θ r) - P (sidePoint e θ (-r)) = k at hjump
  have hval : ∀ x ∈ N, x ∉ range e → (0 < g x ∧ P x = p) ∨ (g x < 0 ∧ P x = m) := fun x hx hxe =>
    (lt_trichotomy (g x) 0).elim (fun h => Or.inr ⟨h, hm x hx h⟩) fun h =>
      h.elim (fun h => absurd (hNe x hx h) hxe) fun h => Or.inl ⟨h, hp x hx h⟩
  rcases hval _ hr.1 (fun h => h₁ (Or.inl h)) with ⟨-, hx⟩ | ⟨-, hx⟩ <;>
    rcases hval _ hr.2 (fun h => h₂ (Or.inl h)) with ⟨-, hy⟩ | ⟨-, hy⟩ <;>
    rw [hx, hy] at hjump <;> omega

end FloerTheory.AbsoluteGrading
