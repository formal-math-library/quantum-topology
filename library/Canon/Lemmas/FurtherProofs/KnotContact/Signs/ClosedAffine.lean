/-
The sign of a problem on the closed disc in affine coordinates of the half plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSpaces

/-!
# Closed problems in affine coordinates

The affine maps of the half plane are automorphisms of the closed disc that fix infinity.  They
carry problems to problems, and the constant real vectors to themselves, with their values at
another point.  So the sign of a problem does not depend on the affine coordinate.

## Main definitions

* `KnotContact.EndProblem.affine`: a problem in an affine coordinate.

## Main results

* `KnotContact.HasClosedSign.affine`, `KnotContact.EndProblem.HasClosedSign.affine`: the sign of a
  border and of a problem.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff ComplexConjugate
open FarTopology.InstantonClosed (BorderEquiv)

noncomputable section

namespace KnotContact

variable {α : ℝ}

private theorem affine_mem_iff (hα : 0 < α) (β : ℝ) {z : ℂ} :
    α * z + β ∈ upperHalf ↔ z ∈ upperHalf := by
  simp [upperHalf, hα]

/-- Maps on the half plane that extend to infinity, in an affine coordinate. -/
private theorem exists_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (hα : 0 < α) (β : ℝ) (n : ℕ) {f g : ℂ → F}
    (hf : ContDiffOn ℝ ∞ f upperHalf) (hg : ContDiffOn ℝ ∞ g upperHalf)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → g z = (conj z ^ n)⁻¹ • f (invert z)) :
    ∃ g', ContDiffOn ℝ ∞ g' upperHalf ∧ g' 0 = ((α : ℂ) ^ n)⁻¹ • g 0 ∧
      ∀ z ∈ upperHalf, z ≠ 0 → g' z = (conj z ^ n)⁻¹ • f (α * invert z + β) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  refine ⟨fun z => if z = 0 then ((α : ℂ) ^ n)⁻¹ • g 0 else (conj z ^ n)⁻¹ • f (α * invert z + β),
    fun z hz => ?_, if_pos rfl, fun z _ h0 => if_neg h0⟩
  rcases eq_or_ne z 0 with rfl | h0
  · have hc : ∀ᶠ z : ℂ in 𝓝[upperHalf] 0, (α - β * z : ℂ) ≠ 0 :=
      ((by fun_prop : Continuous fun z : ℂ => (α - β * z : ℂ)).continuousAt.eventually_ne
        (by simpa using hα.ne')).filter_mono nhdsWithin_le_nhds
    have hm {z : ℂ} (h0 : z ≠ 0) : invert (α * invert z + β) = z / (α - β * z) := by
      have h : (α * invert z + β : ℂ) = -((α - β * z) / z) := by
        rw [invert]
        field_simp
        ring
      rw [h, invert, neg_div_neg_eq, one_div_div]
    have hm' {z : ℂ} (hz : z ∈ upperHalf) : z / (α - β * z) ∈ upperHalf := by
      rcases eq_or_ne z 0 with rfl | h0
      · simpa using hz
      · exact hm h0 ▸ invert_mem_upperHalf ((affine_mem_iff hα β).2 (invert_mem_upperHalf hz))
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (α - β * z : ℂ)) 0 := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => z / (α - β * z)) 0 := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_id.mul (h1.inv (by simpa using hα.ne'))
    have h3 : ContDiffWithinAt ℝ ∞ (fun z : ℂ => (conj (α - β * z) ^ n)⁻¹ • g (z / (α - β * z)))
        upperHalf 0 := by
      refine ContDiffWithinAt.smul (((Complex.conjCLE.contDiff.contDiffAt.comp _ h1).pow n).inv
        ?_).contDiffWithinAt (ContDiffWithinAt.comp (t := upperHalf) _ ?_
          h2.contDiffWithinAt fun z hz => hm' hz)
      · simpa using fun h => absurd h hα.ne'
      · simpa using hg 0 hz
    refine h3.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [hc, self_mem_nhdsWithin] with z hz1 hz2
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    have h4 : (α * invert z + β : ℂ) ≠ 0 := fun h4 => div_ne_zero h0 hz1 (by
      rw [← hm h0, h4, invert, div_zero])
    rw [if_neg h0, h _ (hm' hz2) (div_ne_zero h0 hz1), smul_smul, ← mul_inv, ← mul_pow, ← map_mul,
      mul_div_cancel₀ _ hz1, ← hm h0, invert_invert h4]
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (conj z ^ n)⁻¹) z :=
      (Complex.conjCLE.contDiff.contDiffAt.pow n).inv
        (pow_ne_zero n ((map_ne_zero (starRingEnd ℂ)).2 h0))
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (α * invert z + β : ℂ)) z :=
      (contDiffAt_const.mul (contDiffAt_invert h0)).add contDiffAt_const
    refine ((h1.contDiffWithinAt.smul ((hf _ ((affine_mem_iff hα β).2
      (invert_mem_upperHalf hz))).comp z h2.contDiffWithinAt fun w hw =>
        (affine_mem_iff hα β).2 (invert_mem_upperHalf hw)))).congr_of_eventuallyEq ?_ (if_neg h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw
    exact if_neg hw

private theorem affine_affine (hα : 0 < α) (β : ℝ) (z : ℂ) :
    (α⁻¹ : ℝ) * (α * z + β : ℂ) + (-(β / α) : ℝ) = z := by
  have := Complex.ofReal_ne_zero.2 hα.ne'
  push_cast
  field_simp
  ring

/-- Sections over the closed disc in an affine coordinate. -/
private theorem comp_affine_mem_closedSections_iff (hα : 0 < α) (β : ℝ) {ξ : ℂ → Vec} :
    (fun z => ξ (α * z + β)) ∈ closedSections ↔ ξ ∈ closedSections := by
  have key {α : ℝ} (hα : 0 < α) (β : ℝ) {ξ : ℂ → Vec} (h : ξ ∈ closedSections) :
      (fun z => ξ (α * z + β)) ∈ closedSections := by
    obtain ⟨h0, hs, hr, g, hg, hg0, h⟩ := h
    obtain ⟨g', hg', h0', h'⟩ := exists_extension hα β 0 hs hg (by simpa using h)
    exact ⟨fun z hz => h0 _ (mt (affine_mem_iff hα β).1 hz), hs.comp (by fun_prop) fun z hz =>
      (affine_mem_iff hα β).2 hz, fun s i => by simpa using hr (α * s + β) i, g', hg',
      by simpa [h0'] using hg0, by simpa using h'⟩
  refine ⟨fun h => ?_, key hα β⟩
  simpa only [affine_inverse hα.ne'] using key (inv_pos.2 hα) (-(β / α)) h

/-- Forms on the closed disc in an affine coordinate. -/
private theorem comp_affine_mem_closedTargets_iff (hα : 0 < α) (β : ℝ) {f : ℂ → Vec} :
    (fun z => α • f (α * z + β)) ∈ closedTargets ↔ f ∈ closedTargets := by
  have key {α : ℝ} (hα : 0 < α) (β : ℝ) {f : ℂ → Vec} (h : f ∈ closedTargets) :
      (fun z => α • f (α * z + β)) ∈ closedTargets := by
    obtain ⟨h0, hs, g, hg, h⟩ := h
    obtain ⟨g', hg', -, h'⟩ := exists_extension hα β 2 hs hg h
    exact ⟨fun z hz =>
      (congrArg (α • ·) (h0 _ (mt (affine_mem_iff hα β).1 hz))).trans (smul_zero α),
      (hs.comp (by fun_prop) fun z hz => (affine_mem_iff hα β).2 hz).const_smul α,
      fun z => α • g' z, hg'.const_smul α,
      fun z hz h0 => by simp only [h' z hz h0, invertForm, smul_comm α]⟩
  refine ⟨fun h => ?_, key hα β⟩
  simpa only [affine_inverse hα.ne', inv_smul_smul₀ hα.ne'] using key (inv_pos.2 hα) (-(β / α)) h

/-- Sections, forms and equations on the closed disc in an affine coordinate. -/
private def closedEquiv (hα : 0 < α) (β : ℝ) :
    BorderEquiv closedSections closedTargets (discForms (Fin.elim0 : Fin 0 → ℝ)) closedSections
      closedTargets (discForms (Fin.elim0 : Fin 0 → ℝ)) where
  unknown := LinearEquiv.funCongrLeft ℝ Vec (affineMap hα β)
  rhs := (LinearEquiv.funCongrLeft ℝ Vec (affineMap hα β)).trans
    (LinearEquiv.smulOfNeZero ℝ _ α hα.ne')
  mem_unknown _ := comp_affine_mem_closedSections_iff hα β
  mem_rhs _ := comp_affine_mem_closedTargets_iff hα β
  mem_form := (affineEquiv hα (fun i : Fin 0 => i.elim0) 0 0).mem_form

/-- **The sign of a border on the closed disc in an affine coordinate.** -/
theorem HasClosedSign.affine (hα : 0 < α) (β : ℝ) {B B' : ℂ → Vec →L[ℝ] Vec}
    (h : ∀ z ∈ upperHalf, B' z = α • B (α * z + β)) {b : Border (ℂ → Vec) (ℂ → Vec)} {s : ℤ}
    (hs0 : s ≠ 0) (hs : HasClosedSign B b s) :
    HasClosedSign B' ⟨b.m, b.n, fun j z => α • b.ψ j (α * z + β),
      fun ξ => b.Q fun z => ξ ((z - β) / α), b.M⟩ s := by
  let D : ℝ → (ℂ → Vec) → ℂ → Vec := fun t =>
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B' z
  let f : Border (ℂ → Vec) (ℂ → Vec) := ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩
  have h0 (A : Vec →L[ℝ] Vec) : ((1 : ℝ) - 1) • A = 0 := (congrArg (· • A) (sub_self 1)).trans
    (zero_smul ℝ A)
  have h1 : D 1 = dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => ((1 : ℝ) - 1) • B z := by
    simp only [D, h0]
  have key := (closedEquiv hα β).transportSign_push (fun _ h _ h' => closedTargetSpace.sub_mem h h')
    closedTargetSpace.zero_mem (D' := D) (fun t ξ => ?_) hs
  · have e : (closedEquiv hα β).push f = (⟨0, 3, Fin.elim0, fun ξ i => standardForms i fun z =>
        ξ ((z - β) / α), 0⟩ : Border (ℂ → Vec) (ℂ → Vec)) :=
      congrArg (fun ψ => (⟨0, 3, ψ, fun ξ i => standardForms i fun z => ξ ((z - β) / α), 0⟩ :
        Border (ℂ → Vec) (ℂ → Vec))) (Subsingleton.elim _ _)
    rw [e] at key
    have hf : f.IsFraming (D 1) closedSectionSpace closedTargetSpace
        (discForms (Fin.elim0 : Fin 0 → ℝ)) := h1 ▸ (TransportSign.isFraming hs hs0).2
    have hl : IsLinearMap ℝ fun u : closedSectionSpace => D 1 u := by
      obtain ⟨⟨E, hE, hl⟩, -⟩ := key.1 1 ⟨zero_le_one, le_rfl⟩
      obtain rfl : E = closedSectionSpace := SetLike.coe_injective hE
      exact hl
    have h2 := (TransportSign.isFraming key hs0).2
    have h3 := FloerAnalysis.Orientation.transportSign_change_right (U0 := closedSectionSpace)
      (T0 := closedTargetSpace) hl h2 hf key
    have hc {z : ℂ} (hz : z ∈ upperHalf) :
        (Matrix.of fun i j => ((constSection (Pi.single j 1)).1 z i).re) = 1 := by
      ext i j
      rw [constSection]
      simp [indicator_of_mem hz, Matrix.one_apply, Pi.single_apply]
    have h4 := relSign_mul_sign_det (D := D 1) (U0 := closedSectionSpace) (T0 := closedTargetSpace)
      hl h2 hf (P := 1) (h := Fin.elim0) (fun j => j.elim0)
      (k := fun j => constSection (Pi.single j 1)) (p := 0) (fun j => ?_)
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.mul_zero,
        standardForms, hc (show Complex.I ∈ upperHalf by simp [upperHalf]),
        hc (show (Complex.I - β) / α ∈ upperHalf by
          simp [upperHalf, Complex.div_ofReal_im, hα.le]), Matrix.det_one, sign_one,
        SignType.coe_one, mul_one] at h4
      exact (congrArg (TransportSign D closedSections closedTargets _ _ f)
        ((congrArg (s * ·) h4).trans (mul_one s))).mp h3
    · funext z
      by_cases hz : z ∈ upperHalf
      · have h5 : fderivWithin ℝ (constSection (Pi.single j 1)).1 upperHalf z = 0 :=
          (fderivWithin_congr (fun w hw => indicator_of_mem hw _) (indicator_of_mem hz _)).trans
            (fderivWithin_const_apply _)
        simp [D, dbarOperator_apply _ _ hz, h5]
      · simp [D, dbarOperator, puncturedHalf_elim0, hz]
  · have h2 : D t = dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => α • ((1 - t) • B (α * z + β)) :=
      dbarOperator_eq_of_forall fun z hz => by rw [h z hz, smul_comm]
    rw [h2]
    exact funext (dbarOperator_comp_affine hα (fun i : Fin 0 => i.elim0) (fun z => (1 - t) • B z) ξ)

/-- A trivialisation over the closed disc in an affine coordinate. -/
theorem EndProblem.IsClosedGauge.affine {E E' : EndProblem} {Φ : ℂ → Vec →L[ℂ] Vec}
    (hΦ : E.IsClosedGauge Φ) (hα : 0 < α) (β : ℝ) (h : ∀ s, E'.frame s = E.frame (α * s + β)) :
    E'.IsClosedGauge fun z => Φ (α * z + β) := by
  obtain ⟨hs, hb, ⟨Ψ, hΨ, hΨ0, hΨΦ⟩, hF⟩ := hΦ
  obtain ⟨g, hg, hg0, h'⟩ := exists_extension hα β 0 hs hΨ (by simpa using hΨΦ)
  exact ⟨hs.comp (by fun_prop) fun z hz => (affine_mem_iff hα β).2 hz, fun z hz =>
    hb _ ((affine_mem_iff hα β).2 hz), ⟨g, hg, by simpa [hg0] using hΨ0, by simpa using h'⟩,
    fun s v => by simp [h, hF]⟩

/-- The problem in the coordinate `(z - β) / α`. -/
def EndProblem.affine (E : EndProblem) (α β : ℝ) : EndProblem where
  frame s := E.frame (α * s + β)
  potential z := α • E.potential (α * z + β)
  unknowns := E.unknowns
  image j z := α • E.image j (α * z + β)
  equations := E.equations
  form i ξ := E.form i fun z => ξ ((z - β) / α)

/-- **The sign of a problem on the closed disc does not depend on the affine coordinate.** -/
theorem EndProblem.HasClosedSign.affine {E : EndProblem} {σ : ℤˣ} (hE : E.HasClosedSign σ)
    (hα : 0 < α) (β : ℝ) : (E.affine α β).HasClosedSign σ := by
  obtain ⟨⟨Φ, hΦ⟩, hE⟩ := hE
  refine ⟨⟨_, hΦ.affine hα β fun _ => rfl⟩, fun Ψ hΨ => ?_⟩
  have h1 := hΨ.affine (E' := E) (inv_pos.2 hα) (-(β / α)) fun s => by
    change _ = E.frame (α * (α⁻¹ * s + -(β / α)) + β)
    congr 1
    field_simp
    ring
  have h2 := (hE _ h1).affine hα β (fun z hz => gaugePotential_comp_affine hα β _ _ hz) σ.ne_zero
  simp only [affine_affine hα β] at h2
  refine (congrArg (KnotContact.HasClosedSign _ · _) ?_).mp h2
  refine congrArg₂ (fun ψ Q => (⟨E.unknowns, E.equations, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)))
    (funext₂ fun j z => ?_) (funext₂ fun ξ i => ?_)
  · change α • (Ψ ((α⁻¹ : ℝ) * (α * z + β : ℂ) + (-(β / α) : ℝ))).inverse (E.image j (α * z + β)) =
      (Ψ z).inverse (α • E.image j (α * z + β))
    rw [affine_affine hα, ContinuousLinearMap.map_smul_of_tower]
  · change E.form i (fun z => Ψ ((α⁻¹ : ℝ) * z + (-(β / α) : ℝ)) (ξ ((z - β) / α))) =
      E.form i fun z => Ψ ((z - β) / α) (ξ ((z - β) / α))
    congr! 4 with z
    push_cast
    ring

end KnotContact

end
