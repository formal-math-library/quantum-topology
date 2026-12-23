/-
Velocities of arcs of discs are official solutions of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcVelocity
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace

/-!
# Velocities of arcs as solutions

The velocity of an arc of discs near a regular disc is a section in a weighted space, up to the
velocity of a motion of the punctures.  The section is admitted, since it decays at the ends, and
the velocity of the motion is a combination of the variations at the punctures up to admitted
sections.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.mem_sections`: smooth solutions that decay are admitted.
* `KnotContact.Gluing.MarkedDisc.exists_isSolution`: velocities of arcs are solutions.
-/

open MeasureTheory Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target Cylinders IsSetting IsEndDisc cylinderMaps punctured)
open Gluing (MarkedDisc HasRate bump endField endWeight discMotion)
open ScaledHalfPlane

/-- Smooth solutions in the spaces of sections that decay at all ends are admitted. -/
theorem DiscProblem.IsGaugedBy.mem_sections {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec}
    {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec} (h : P.IsGaugedBy Φ T) {X : Finset ℂ}
    (hX : P.IsMarkedBy X) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * δ') {v : ℂ → Vec}
    (hv0 : ∀ z ∉ puncturedHalf P.puncture, v z = 0)
    (hv : ContDiffOn ℝ ∞ v (puncturedHalf P.puncture))
    (hF : ∀ s : ℝ, (∀ i, s ≠ P.puncture i) → v s ∈ range (P.frame s))
    (hm : MemLp (jet X v) 4 (area X (endWeight X δ δ')))
    (hg : P.operator v ∈ discTargets P.puncture) : v ∈ P.sections := by
  obtain ⟨ξ, hξ⟩ := ScaledHalfPlane.exists_section (F := fun s => (P.frame s).range) hX.1
    (hX.sdiff_eq ▸ hv) (fun s hs => hF s fun i hi => hs ((hX.2 s).2 ⟨i, hi⟩)) hm
  obtain ⟨v', hv', -, hξ'⟩ := h.exists_mem_sections_of_decay hX hδ hδ' hg (h.operator_ae_eq hX hξ)
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ δ'
  have heq := ScaledHalfPlane.eqOn_of_ae_eq hX.1 hw (hX.sdiff_eq ▸ hv'.2.1.continuousOn)
    (hX.sdiff_eq ▸ hv.continuousOn) ((hξ'.symm.trans hξ).fun_comp Prod.fst)
  rwa [show v = v' from funext fun z => by
    by_cases hz : z ∈ puncturedHalf P.puncture
    exacts [(heq (hX.sdiff_eq ▸ hz)).symm, (hv0 z hz).trans (hv'.1 z hz).symm]]

/-- The linearised equation of a velocity in two complex frames. -/
theorem FramedTarget.IsComplex.dbarOperator_field_eq {F₁ F₂ : FramedTarget} (h₁ : F₁.IsComplex)
    (h₂ : F₂.IsComplex) (h : F₁.acs = F₂.acs) {k : ℕ} {x : Fin k → ℝ} {u V : ℂ → Phase} {z : ℂ}
    (hz : z ∈ puncturedHalf x) (hu : DifferentiableWithinAt ℝ u upperHalf z) (h0 : (u z).2 ≠ 0)
    (hV : DifferentiableWithinAt ℝ V upperHalf z) :
    dbarOperator x (F₁.potential u) (F₁.field x u V) z =
      FramedTarget.change F₁ F₂ u z (dbarOperator x (F₂.potential u) (F₂.field x u V) z) := by
  rw [h₁.dbarOperator_field hz hu h0 hV, h₂.dbarOperator_field hz hu h0 hV, FramedTarget.change,
    ContinuousLinearMap.comp_apply, (h₂.isInvertible h0).self_apply_inverse, h]

/-- In another complex frame sections stay in the weighted spaces, if the change of frame is bounded
at the scale. -/
theorem FramedTarget.IsBoundedChange.memLp_jet {F₁ F₂ : FramedTarget} {k : ℕ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {X : Finset ℂ} {C : ℝ} (h : F₁.IsBoundedChange F₂ X C u) (hX : IsMarking X)
    (hx : upperHalf \ X = puncturedHalf x)
    (hc : ContDiffOn ℝ ∞ (F₁.change F₂ u) (puncturedHalf x)) {w : ℂ → ℝ} {v ξ : ℂ → Vec}
    (hv : ContDiffOn ℝ ∞ v (puncturedHalf x)) (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (hξv : ∀ z ∈ puncturedHalf x, v z = F₁.change F₂ u z (ξ z))
    (hm : MemLp (jet X ξ) 4 (area X w)) : MemLp (jet X v) 4 (area X w) := by
  refine hm.of_le_mul (c := 1 * (C + C)) ((aestronglyMeasurable_of_continuousOn
    (continuousOn_jet hX (hx ▸ hv))).mono_ac (area_absolutelyContinuous _ _)) ?_
  filter_upwards [ae_mem_area X w] with z hz
  have hz' : z ∈ puncturedHalf x := hx ▸ hz
  have hn := puncturedHalf_mem_nhdsWithin hz'
  have hs := scale_pos hX.1 hz.2
  have h1 : jet X v z = jet X (fun y => F₁.change F₂ u y (ξ y)) z := by
    rw [jet, jet, Filter.EventuallyEq.fderivWithin_eq (mem_of_superset hn hξv) (hξv z hz'),
      hξv z hz']
  rw [h1, jet_clm_apply hX.1 hz
    (((hc z hz').mono_of_mem_nhdsWithin hn).differentiableWithinAt (by simp))
    (((hξ z hz').mono_of_mem_nhdsWithin hn).differentiableWithinAt (by simp))]
  exact ContinuousLinearMap.le_of_opNorm_le _ ((norm_productRule_le le_rfl hs hs.le
    (one_mul _).ge).trans (mul_le_mul_of_nonneg_left (add_le_add (h z hz).2 (h z hz).1)
      zero_le_one)) _

/-- Sums of admitted sections and of combinations of the variations at the punctures. -/
theorem FramedTarget.exists_sub_mem_sections {T : FramedTarget} {k : ℕ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {r : Vec} {v : ℂ → Vec} (h : v ∈ discSectionSpace x (T.boundaryFrame u) r ⊔
      Submodule.span ℝ (range (T.endVariation x u))) : ∃ c : Fin (k * 2) → ℝ,
        v - ∑ j, c j • T.endVariation x u j ∈ (T.problem x u r).sections := by
  obtain ⟨w, hw, e, he, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 he
  exact ⟨c, by rwa [add_sub_cancel_right]⟩

/-- Up to admitted sections the velocities along the motions of a disc are combinations of the
variations at the punctures. -/
theorem FramedTarget.HasEndSpeeds.motion_mem {T : FramedTarget} {L : Set Phase} {k n : ℕ}
    {D : MarkedDisc k n} {r : Vec} {κ : Option (Fin k) → ℝ} (h : T.HasEndSpeeds D.point D.map r κ)
    (hD : D.IsSpread) {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
    (hu : IsDisc L T.acs D.point D.map top ends) (hT : T.IsComplex) (j : Fin k × Fin 2 ⊕ Unit) :
    (T.field D.point D.map fun z => fderivWithin ℝ D.map upperHalf z
      (Sum.elim (endField D.point D.radius) (fun _ y => (1 - bump 0 D.radius⁻¹ y) • y) j z)) ∈
        discSectionSpace D.point (T.boundaryFrame D.map) r ⊔
          Submodule.span ℝ (range (T.endVariation D.point D.map)) := by
  have key {v : ℂ → Vec} {a : ℝ} {l : Fin (k * 2)}
      (hv : v - a • T.endVariation D.point D.map l ∈ (T.problem D.point D.map r).sections) :
      v ∈ discSectionSpace D.point (T.boundaryFrame D.map) r ⊔
        Submodule.span ℝ (range (T.endVariation D.point D.map)) := by
    have h1 := Submodule.add_mem_sup (S := discSectionSpace D.point (T.boundaryFrame D.map) r) hv
      (Submodule.smul_mem (Submodule.span ℝ (range (T.endVariation D.point D.map))) a
        (Submodule.subset_span ⟨l, rfl⟩))
    rwa [sub_add_cancel] at h1
  obtain ⟨i, l⟩ | - := j
  · fin_cases l
    exacts [key (h.shift_mem hu hT hD.radius_pos hD.apart i),
      key (h.dilation_mem hu hT hD.radius_pos hD.apart i)]
  · exact Submodule.mem_sup_left (h.top_mem hu hT (inv_pos.2 hD.radius_pos) fun i => by
      linarith [hD.abs_lt i, hD.radius_pos]).1

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι : Type*} {R : ℝ} {V : Cylinders ι}

/-- **Velocities of arcs of discs are solutions** of the linearised equation. -/
theorem Gluing.MarkedDisc.exists_isSolution (h : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hV : HasRate 𝒯 L R V δ₀) {k n : ℕ} (D : MarkedDisc k n)
    (hD : D.IsRegular 𝒯 L N) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {T : FramedTarget} (hT : T.IsTame L)
    (hJ : EqOn D.target.acs T.acs punctured)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (T.boundary y).range) {top : ℂ → Phase}
    {ends : Fin k → ℂ → Phase} (hu : IsDisc L T.acs D.point D.map top ends) {r : Vec}
    {κ : Option (Fin k) → ℝ} (hκ : T.HasInvariantEnds D.point D.map top ends r κ) {m : ℤ}
    (hi : (T.problem D.point D.map r).HasIndex m) {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (ht : ∀ z : ℍ, γ t z = D.map z)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ cylinderMaps D.target L R V c e) :
    ∃ W : ℂ → Phase, (∀ z : ℍ, W z = arcVelocity γ t z) ∧
      T.IsSolution D.point D.map r (T.field D.point D.map W) := by
  obtain ⟨hs, δ₁, hδ₁, hreg⟩ := hD
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ hδ₁)
  rw [lt_min_iff] at hδ'
  obtain ⟨⟨m, C₁, M, hf⟩, -⟩ := hreg δ ⟨hδ, hδ'.2⟩
  obtain ⟨ξ, p, hξ, hξb, hξm, heq, hv⟩ := D.exists_arcVelocity h hN hδ hδ'.1 hV hs hu.strictMono
    hdisc hf hγ ht hmem
  have hX : (T.problem D.point D.map r).IsMarkedBy D.marks :=
    ⟨D.isMarking, fun a => D.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩
  have hF : T.standard.IsComplex := FramedTarget.isComplex_standard hT.contDiffOn_acs fun y hy =>
    hJ hy ▸ ⟨h.isFamily.apply_apply _ hf.mem y hy, h.isFamily.liouvillePairing_pos _ hf.mem y hy⟩
  obtain ⟨_, -, -, ρ, hρ, hρT⟩ := hT.exists_boundary
  obtain ⟨C, hC⟩ := hu.exists_isBoundedChange (P := T.problem D.point D.map r)
    (U := fun e => e.elim top ends) (κ := κ)
    (Option.rec hκ.isCylinderMap_top hκ.isCylinderMap) hκ.ne_zero hX hT.toIsComplex hF hρ
    fun c y hc hy h => ⟨(hρT c y hc hy h).2.1,
      FramedTarget.standard_frame_scaleFibre (hρT c y hc hy h).1⟩
  obtain ⟨-, -, Φ, Θ, -, hΦ, -⟩ := hi
  replace hκ := hu.hasEndSpeeds hT.toIsComplex hκ
  replace hT := hT.toIsComplex
  set x := D.point
  set u := D.map
  have hJ' {z : ℂ} (hz : z ∈ puncturedHalf x) :
      complexFrame D.target.acs (u z) = complexFrame T.acs (u z) :=
    complexFrame_congr (hJ (hu.fibre_ne_zero z hz))
  have hx : upperHalf \ (D.marks : Set ℂ) = puncturedHalf x := hX.sdiff_eq
  have h0 := hu.fibre_ne_zero
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℂ → E} {z : ℂ}
      (hv : ContDiffOn ℝ ∞ v (puncturedHalf x)) (hz : z ∈ puncturedHalf x) :
      DifferentiableWithinAt ℝ v upperHalf z :=
    ((hv z hz).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)
  -- the velocities along the motions
  let Y : Fin k × Fin 2 ⊕ Unit → ℂ → ℂ :=
    Sum.elim (endField x D.radius) fun _ y => (1 - bump 0 D.radius⁻¹ y) • y
  have hm : (Gluing.Motion.ofFields Y _).IsMotion (Finset.univ.image x) := hs.isMotion
  have hY : ∀ j, ContDiff ℝ ∞ (Y j) := by
    rintro (i | -)
    exacts [Gluing.contDiff_endField hs.radius_pos i, (contDiff_const.sub
      (Gluing.contDiff_bump (inv_pos.2 hs.radius_pos))).smul contDiff_id]
  let v₁ (j : Fin k × Fin 2 ⊕ Unit) : ℂ → Vec :=
    T.field x u fun w => fderivWithin ℝ u upperHalf w (Y j w)
  have hv₁ (j) : ContDiffOn ℝ ∞ (v₁ j) (puncturedHalf x) :=
    hu.contDiffOn_field_fderivWithin hT (hY j)
  -- the section in the official frame
  let V₀ (z : ℂ) : Phase := complexFrame T.acs (u z) (ξ z)
  have hV₀ : ContDiffOn ℝ ∞ V₀ (puncturedHalf x) :=
    (hF.contDiffOn_frame.comp hu.contDiffOn h0).clm_apply (hx ▸ hξ)
  set v₀ := T.field x u V₀ with hv₀
  have hv₀s : ContDiffOn ℝ ∞ v₀ (puncturedHalf x) := hT.contDiffOn_field hu.contDiffOn h0 hV₀
  have hop : dbarOperator x (T.potential u) v₀ =
      ∑ j, p j • dbarOperator x (T.potential u) (v₁ j) := by
    ext1 z
    by_cases hz : z ∈ puncturedHalf x
    · have hFx (y) (hy : y ∈ puncturedHalf x) : T.standard.field x u V₀ y = ξ y :=
        (if_pos hy).trans ((hF.isInvertible (h0 y hy)).inverse_apply_self _)
      have h1 : dbarOperator x (T.standard.potential u) (T.standard.field x u V₀) z =
          -∑ j, p j • (D.closedPiece.operator N (endWeight D.marks δ δ)).vector j z := by
        rw [dbarOperator, if_pos hz, Filter.EventuallyEq.fderivWithin_eq
          (mem_of_superset (puncturedHalf_mem_nhdsWithin hz) hFx) (hFx z hz), hFx z hz]
        refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (heq z (hx ▸ hz)))
        rw [linearTerm_eq_linearPotential hN.contDiffOn hT.contDiffOn_acs hJ hz.1
          (hd hu.contDiffOn hz) (h0 z hz) (hF.isInvertible (h0 z hz)) (hu.holomorphic z hz)]
        rfl
      rw [hT.dbarOperator_field_eq hF rfl hz (hd hu.contDiffOn hz) (h0 z hz) (hd hV₀ hz), h1,
        map_neg, map_sum, ← Finset.sum_neg_distrib, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : dbarOperator x (T.standard.potential u) (T.standard.field x u fun w =>
          fderivWithin ℝ u upperHalf w (Y j w)) z =
            -(D.closedPiece.operator N (endWeight D.marks δ δ)).vector j z := by
        rw [IsDisc.dbarOperator_ofFields (T := T.standard) hu hF hm
          (fun j => (hY j).differentiable (by simp)) j hz]
        change _ = -(_ • (complexFrame D.target.acs (u z)).inverse _)
        rw [hJ' hz]
        rfl
      rw [map_smul, ← smul_neg, ← map_neg, ← h2, Pi.smul_apply, hT.dbarOperator_field_eq hF rfl hz
        (hd hu.contDiffOn hz) (h0 z hz)
        (hd ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply (hY j).contDiffOn) hz)]
    · simp [dbarOperator, hz]
  have hv₀m : v₀ ∈ (T.problem x u r).sections := by
    refine hΦ.mem_sections hX hδ (δ' := δ) (by linarith) (fun z hz => if_neg hz) hv₀s
      (fun s hs => ?_) ?_ ?_
    · have hs' : (s : ℂ) ∈ puncturedHalf x :=
        ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
      obtain ⟨a, ha⟩ : V₀ s ∈ (T.boundary (u s)).range := by
        have h1 := hξb s (hx.symm ▸ hs' : (s : ℂ) ∈ upperHalf \ _).2
        rw [boundarySpace, hJ' hs'] at h1
        exact hL _ (hu.boundary s hs) ▸ h1
      exact ⟨a, (congrArg (T.frame (u s)).inverse ha).trans (if_pos hs').symm⟩
    · exact hC.memLp_jet D.isMarking hx (hT.contDiffOn_change hF hu.contDiffOn h0) hv₀s (hx ▸ hξ)
        (fun z hz => if_pos hz) hξm
    · change dbarOperator x (T.potential u) v₀ ∈ discTargets x
      exact hop ▸ (discTargetSpace x).sum_mem fun j _ =>
        (discTargetSpace x).smul_mem _ (hu.dbarOperator_ofFields_mem hT hm hY j)
  have hfield : (T.field x u fun z => V₀ z - fderivWithin ℝ u upperHalf z (∑ j, p j • Y j z)) =
      v₀ - ∑ j, p j • v₁ j := by
    ext1 z
    by_cases hz : z ∈ puncturedHalf x
    · simp only [v₁, hv₀, FramedTarget.field, if_pos hz, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, map_sub, map_sum, map_smul]
    · simp [v₁, hv₀, FramedTarget.field, hz]
  refine ⟨fun z => V₀ z - fderivWithin ℝ u upperHalf z (∑ j, p j • Y j z), fun z => ?_, ?_, ?_⟩
  · have h1 := hv z
    rw [hJ' ⟨z.im_pos.le, fun i h => z.im_pos.ne' (by simpa using congrArg Complex.im h)⟩] at h1
    have h2 : upperHalf ∈ 𝓝 (z : ℂ) := Filter.mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds z.im_pos) fun y (hy : 0 < y.im) => hy.le
    refine sub_eq_of_eq_add ?_
    rw [fderivWithin_of_mem_nhds h2]
    exact h1
  · rw [hfield, dbarOperator_sub hv₀s (dbarOperator_sum (B := T.potential u) hv₁ p).1, hop,
      (dbarOperator_sum hv₁ p).2, sub_self]
  · rw [hfield]
    refine FramedTarget.exists_sub_mem_sections (Submodule.sub_mem _ (Submodule.mem_sup_left hv₀m)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hκ.motion_mem hs hu hT j)))

end KnotContact

end
