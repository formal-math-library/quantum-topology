/-
Chains of three pieces are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NestedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.PatchedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Preglue
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarNecks

/-!
# Chains of three pieces

A framed piece hangs at a puncture of another one, and further ones hang at its own punctures.  The
map that arises is a framed piece, with bounds that do not depend on the scales.  The target need
agree with that of the middle piece only up to the necks: the linearised equation of the middle
piece with the others in it is made from two targets, one up to the neck at infinity and one beyond.

## Main definition

* `KnotContact.Gluing.mixedOperator`: the linearised equation of a glued map for two targets.

## Main results

* `KnotContact.Gluing.exists_isInvertible_mixedOperator`: it is invertible.
* `KnotContact.Gluing.exists_isFramed_chain`: chains of three pieces are framed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone relDist)
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- Structures that agree along a map agree near the values of near maps. -/
theorem AgreeAlong.eventuallyEq {T T' : Target} {u v : ℂ → Phase} {O : Set ℂ} {z : ℂ}
    (h : AgreeAlong T T' u O) (hz : z ∈ O) (huv : relDist (v z) (u z) < 1 / 2) :
    T.acs =ᶠ[𝓝 (v z)] T'.acs := by
  have h1 : Continuous fun y => relDist y (u z) := by
    unfold relDist
    fun_prop
  exact (h1.continuousAt.eventually_lt_const huv).mono fun y hy => h z hz y hy.le

theorem IsJoined.mono_size {ι : Type*} {D u : ℂ → Phase} {E : ι → ℂ → Phase} {x lam c τ : ι → ℝ}
    {C C' r Λ : ℝ} (h : IsJoined L D E x lam c τ C r Λ u) (hl : ∀ i, 0 < lam i) (hC : C ≤ C') :
    IsJoined L D E x lam c τ C' r Λ u :=
  { h with
    contDiffWithinAt := fun i z hz h1 => h.contDiffWithinAt i z hz
      ((mul_le_mul_of_nonneg_right hC (hl i).le).trans_lt h1)
    boundary := fun i s h1 => h.boundary i s
      ((mul_le_mul_of_nonneg_right hC (hl i).le).trans_lt h1) }

variable {ι U Q : Type} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] [Fintype Q]
  {U' Q' : ι → Type} [∀ i, Fintype (U' i)] [∀ i, DecidableEq (U' i)] [∀ i, Fintype (Q' i)]

/-- The linearised equation of a glued map whose target is `T` on the set `A`, and that of the first
piece elsewhere. -/
def mixedOperator {ι U Q : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq U] {U' Q' : ι → Type*}
    [∀ i, DecidableEq (U' i)] (N : Phase → Phase) (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
    (x lam : ι → ℝ) (δ : ℝ) (T : Target) (u : ℂ → Phase) (A : Set ℂ) :
    BorderedOperator 3 (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i) :=
  open Classical in
  { (P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ 0) with
    boundary := fun s => boundarySpace N (if (s : ℂ) ∈ A then T.acs else P₀.target.acs) (u s)
    term := fun z => linearTerm N (if z ∈ A then T.acs else P₀.target.acs) u z }

/-- **The middle piece of a chain.** -/
theorem exists_isInvertible_mixedOperator (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (n : ℕ) (C M : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ Λ₀ η₀ C₁ M₁ : ℝ, 0 < η₀ ∧ ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
      (x lam c : ι → ℝ) (T : Target) (u : ℂ → Phase) (l Λ η : ℝ),
      Λ₀ ≤ Λ → 0 ≤ η → η ≤ η₀ → P₀.IsFramed 𝒯 L N n C M (endWeight P₀.marks δ 0) →
      (∀ i, (P i).IsFramed 𝒯 L N n C M (endWeight (P i).marks δ 0)) → IsNest P₀ P x r C →
      (∀ z, C ≤ ‖z‖ → P₀.motion.part z = 0) → (∀ i, IsSmallScale C r Λ (lam i) ∧ 0 < c i) →
      √l * (C + r) < Real.exp Λ → T ∈ 𝒯 →
      IsJoined L P₀.map (fun i => (P i).map) x lam c (fun _ => η) C r Λ u →
      AgreeAlong P₀.target T P₀.map {z ∈ upperHalf \ P₀.marks |
        √l * ‖z‖ < Real.exp Λ ∧ ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} →
      (∀ i, AgreeAlong (P i).target (T.scale (c i)) (P i).map
        {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}) →
      IsBoundedMap L (P₀.glue P x lam δ T u).marks C₁ u ∧
      (∀ j, eLpNorm (fun z => (P₀.glue P x lam δ T u).motion.part z (Pi.single j 1)) 4
        (area (P₀.glue P x lam δ T u).marks (endWeight (P₀.glue P x lam δ T u).marks δ 0)) ≤
          ENNReal.ofReal C₁) ∧
      (mixedOperator N P₀ P x lam δ T u {z | √l * ‖z‖ < Real.exp Λ}).IsAdmissible
        (n + Fintype.card ι * n) C₁ ∧
      (mixedOperator N P₀ P x lam δ T u {z | √l * ‖z‖ < Real.exp Λ}).IsInvertible M₁ := by
  obtain ⟨ρ, hρ, K, κ, hκ, near⟩ := exists_isNear_glue_of_isBounded (ι := ι) (U := U) (Q := Q)
    (U' := U') (Q' := Q') h𝒯 hL hN n C hr hδ 0
  obtain ⟨Λ₁, η₁, C₁, M₁, hη₁, patch⟩ := BorderedOperator.exists_isInvertible_of_isAssembled
    (ι := ι) (U := U) (Q := Q) (U' := U') (Q' := Q') 3 n (n + Fintype.card ι * n) C
    (|C| + (δ + |0| * (2 + 2 * |C|))) M hκ
  refine ⟨max Λ₁ 1, min (min (ρ / 2) (1 / 8)) (η₁ / (2 * (|K| + 1))),
    max C₁ (max (κ * (2 * (|C| + 1))) (κ ^ 3 * C)), M₁, by positivity,
    fun P₀ P x lam c T u l Λ η hΛ hη0 hη h₀ h hnest htop hl hlA hT hu ha ha' => ?_⟩
  obtain ⟨hΛ₁, hΛ1⟩ := max_le_iff.1 hΛ
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  obtain ⟨hη', hηK⟩ := le_min_iff.1 hη
  obtain ⟨hηρ, hη8⟩ := le_min_iff.1 hη'
  have hX₀ : IsMarking P₀.marks := h₀.isAdmissible.isMarking
  have hX (i : ι) : IsMarking (P i).marks := (h i).isAdmissible.isMarking
  have hr' (i : ι) : Real.exp Λ * √(lam i) < r := (hl i).1.inner_le.trans_lt (half_lt_self hr)
  have hmn := hnest.isMarkNest hr hΛ1 hX₀.1 (fun i => (hX i).1) h₀.isAdmissible.card_le
    (fun i => (h i).isAdmissible.card_le) fun i => (hl i).1
  have hu' := hu.mono_size (fun i => (hl i).1.pos) (le_abs_self C)
  -- the glued map for the target of the first piece
  let P₁ : ∀ i, Piece (U' i) (Q' i) := fun i => { P i with target := P₀.target.scale (c i) }
  have hG₁ : IsGluedMap L P₀ P₁ x lam c r C Λ (2 * η) δ P₀.target u :=
    hu'.isGluedMap (P := P₁) hL hmn (fun i => (hl i).2) hr' h₀.isBoundedMap
      (fun i => (h i).isBoundedMap) (by linarith) (fun _ => ⟨hη0, le_rfl⟩) (fun _ _ _ _ => rfl)
      fun _ _ _ _ _ => rfl
  -- the glued map for the target `T`
  let P₂ : Piece U Q := { P₀ with target := T }
  have hG₂ : IsGluedMap L P₂ P x lam c r C Λ (2 * η) δ T u :=
    IsJoined.isGluedMap (P₀ := P₂) hu' hL hmn (fun i => (hl i).2) hr' h₀.isBoundedMap
      (fun i => (h i).isBoundedMap) (by linarith) (fun _ => ⟨hη0, le_rfl⟩) (fun _ _ _ _ => rfl) ha'
  have hK : K * (2 * η) ≤ η₁ := by
    rw [le_div_iff₀ (by positivity)] at hηK
    have h1 : K * (2 * η) ≤ (|K| + 1) * (2 * η) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by linarith)
    linarith
  have hnest₁ : IsNest P₀ P₁ x r C := { hnest with }
  have hnest₂ : IsNest P₂ P x r C := { hnest with }
  have hn₁ := near P₀ P₁ x lam c P₀.target u Λ (2 * η) hΛ0.le h₀.isBounded
    (fun i => ⟨h𝒯.scale_mem _ h₀.mem _ (hl i).2, hX i, (h i).isAdmissible.card_le,
      (h i).isBoundedMap⟩) hnest₁ hl h₀.mem hG₁ (by linarith)
  have hn₂ := near P₂ P x lam c T u Λ (2 * η) hΛ0.le ⟨hT, hX₀, h₀.isAdmissible.card_le,
      h₀.isBoundedMap⟩ (fun i => (h i).isBounded) hnest₂ hl hT hG₂ (by linarith)
  set S := P₀.glue P x lam δ T u with hS
  set A : Set ℂ := {z | √l * ‖z‖ < Real.exp Λ} with hA
  set B := mixedOperator N P₀ P x lam δ T u A with hB
  have hb : IsBoundedMap L S.marks (κ * (2 * (|C| + 1))) u :=
    hG₁.isBoundedMap h₀.isBoundedMap (fun i => (h i).isBoundedMap) hX₀.1 (fun i => (hX i).1)
      (fun i => ⟨(hl i).1.pos, (hl i).2⟩) hΛ0 (by linarith) hκ hn₁.1 hn₁.2
  have hmem {z : ℂ} (hz : z ∉ P₀.marks) (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :
      z ∉ S.marks := hnest.notMem_marks_of_outer (fun i => (hl i).1) hz hzx
  have hJ {z : ℂ} (hz : z ∈ upperHalf \ P₀.marks)
      (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) (hzA : z ∈ A) :
      P₀.target.acs =ᶠ[𝓝 (u z)] T.acs := by
    refine ha.eventuallyEq ⟨hz, hzA, hzx⟩ ?_
    have h1 := relDist_le_jetDist (u := u) (y := P₀.map) (z := z)
      (ScaledHalfPlane.scale_pos hX₀.1 hz.2).le
    linarith [hG₁.outer z hz hzx]
  have hterm {z : ℂ} (hz : z ∈ upperHalf \ P₀.marks)
      (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :
      B.term z = linearTerm N P₀.target.acs u z := by
    by_cases hzA : z ∈ A
    · refine (congrArg (fun J => linearTerm N J u z) (if_pos hzA)).trans ?_
      exact (linearTerm_congr hN.contDiffOn (hb.fibre_ne_zero z ⟨hz.1, hmem hz.2 hzx⟩)
        (hJ hz hzx hzA)).symm
    · exact congrArg (fun J => linearTerm N J u z) (if_neg hzA)
  have hboundary {s : ℝ} (hz : (s : ℂ) ∉ P₀.marks)
      (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖(s : ℂ) - x i‖) :
      B.boundary s = boundarySpace N P₀.target.acs (u s) := by
    by_cases hzA : (s : ℂ) ∈ A
    · refine (congrArg (fun J => boundarySpace N J (u s)) (if_pos hzA)).trans ?_
      simp only [boundarySpace, complexFrame, (hJ ⟨by simp [upperHalf], hz⟩ hzx hzA).self_of_nhds]
    · exact congrArg (fun J => boundarySpace N J (u s)) (if_neg hzA)
  have hO₀ : (P₀.operator N (endWeight P₀.marks δ 0)).IsNear B
      {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ (K * (2 * η)) :=
    hn₁.1.congr rfl rfl rfl rfl (fun _ _ => rfl) (fun s hs => hboundary hs.2 hs.1)
      (fun _ _ => rfl) fun z hz => hterm ⟨hz.1.2, hz.2⟩ hz.1.1
  have hinner {i : ι} {z : ℂ} (hz : ‖z - x i‖ < Real.exp Λ * √(lam i)) : z ∈ A := by
    have h1 := norm_le_norm_add_norm_sub' z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact (mul_le_mul_of_nonneg_left (by linarith [hnest.abs_le i, hr' i])
      (Real.sqrt_nonneg l)).trans_lt hlA
  have hO (i : ι) : (((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i)
      (lam i ^ δ)).IsNear B {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ (K * (2 * η)) :=
    (hn₂.2 i).congr rfl rfl rfl rfl (fun _ _ => rfl)
      (fun s hs => congrArg (fun J => boundarySpace N J (u s)) (if_pos (hinner hs.1)))
      (fun _ _ => rfl) fun z hz => congrArg (fun J => linearTerm N J u z) (if_pos (hinner hz.1.1))
  have hl' (i : ι) : 0 < lam i ∧ 2 * (C * lam i) ≤ r :=
    ⟨(hl i).1.pos, (hl i).1.two_mul_le hΛ0.le hr.le⟩
  have hm : Continuous S.motion.part :=
    (hnest.isMotion_glue hr h₀.isMotion (fun i => (h i).isMotion) hl').continuous_part
  have hw : IsWeight S.marks (|C| + (δ + |0| * (2 + 2 * |C|))) (endWeight S.marks δ 0) :=
    hnest.isWeight_glue hX₀ hX (fun i => ⟨(hl i).1.pos, (hl i).1.le_one⟩) hδ
      h₀.isAdmissible.isWeight
  have hSX : IsMarking S.marks := Piece.isMarking_glue hX₀ hX fun i => (hl i).1.pos
  have hcard : S.marks.card ≤ n + Fintype.card ι * n :=
    Piece.card_marks_glue_le h₀.isAdmissible.card_le fun i => (h i).isAdmissible.card_le
  have hmem' {z : ℂ} (hz : z ∉ S.marks) (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :
      z ∉ P₀.marks := fun h1 => hz (Piece.mem_marks_glue.2 (.inl ⟨h1, fun i h2 => by
        have h3 := hzx i
        rw [h2, sub_self, norm_zero] at h3
        exact h3.not_ge (by positivity)⟩))
  have hv₀ (j : U) : ∀ z ∈ upperHalf \ S.marks,
      B.vector (.inl j) z = (P₀.operator N (endWeight P₀.marks δ 0)).vector j z := fun z hz => by
    by_cases hz0 : P₀.motion.part z = 0
    · refine Eq.trans ?_ (Piece.vector_eq_zero hz0 j).symm
      change (S.operator N (endWeight S.marks δ 0)).vector (.inl j) z = 0
      rw [Piece.operator_vector, show S.motion.part z (Pi.single (.inl j) 1) = _ from
        Motion.glue_part_inl z j, hz0]
      simp
    · have hzx (i : ι) : Real.exp (-Λ) * √(lam i) < ‖z - x i‖ :=
        ((hl i).1.outer_le hΛ0.le hr.le).trans_lt
          (not_le.1 fun h1 => hz0 (hnest.part_eq_zero i z h1))
      have hzA : z ∈ A := (mul_le_mul_of_nonneg_left (by
        linarith [not_le.1 fun h1 => hz0 (htop z h1)]) (Real.sqrt_nonneg l)).trans_lt hlA
      refine Eq.trans ?_ (hG₁.vector_inl hnest₁ hr.le
        (fun i => (hl i).1.outer_le hΛ0.le hr.le) hz j (w := endWeight S.marks δ 0))
      have h1 : complexFrame T.acs (u z) = complexFrame P₀.target.acs (u z) := by
        simp only [complexFrame, (hJ ⟨hz.1, hmem' hz.2 hzx⟩ hzx hzA).self_of_nhds]
      exact congrArg (fun F : Vec →L[ℝ] Phase => _ • F.inverse _) h1
  have hv (i : ι) (j : U' i) : ∀ z ∈ upperHalf \ S.marks, B.vector (.inr ⟨i, j⟩) z =
      (((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i)
        (lam i ^ δ)).vector j z := fun z hz =>
    hG₂.vector_inr hnest₂ (hl i).1.pos (hl i).2 ((hl i).1.sqrt_mul_lt hΛ0.le).le hz j
      (w := endWeight S.marks δ 0)
  have hp := hnest.isAssembled (T := T) (u := u) (R := B) hr hΛ0 (fun i => (hl i).1)
    (Piece.isOperator_operator fun j z hz => (h₀.isAdmissible.form_mem j z hz).2)
    (fun i => Piece.isOperator_operator fun j z hz => ((h i).isAdmissible.form_mem j z hz).2) rfl
    rfl hv₀ hv hO₀ hO
  obtain ⟨_, hlin⟩ := hN.exists_norm_linearTerm_le h𝒯 (κ * (2 * (|C| + 1)))
  have hBt : ContinuousOn B.term (upperHalf \ S.marks) := fun z hz => by
    by_cases hzA : z ∈ A
    · refine ((hlin T hT S.marks u hSX hb).1 z hz).congr_of_eventuallyEq ?_
        (congrArg (fun J => linearTerm N J u z) (if_pos hzA))
      have hAo : IsOpen A := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [nhdsWithin_le_nhds (hAo.mem_nhds hzA)] with y hy using
        congrArg (fun J => linearTerm N J u y) (if_pos hy)
    · have hzx (i : ι) : Real.exp (-Λ) * √(lam i) < ‖z - x i‖ := by
        refine lt_of_lt_of_le ?_ (not_lt.1 fun h1 => hzA (hinner h1))
        exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith))
          (Real.sqrt_pos.2 (hl i).1.pos)
      have hO' : ∀ᶠ y : ℂ in 𝓝 z, ∀ i, Real.exp (-Λ) * √(lam i) < ‖y - x i‖ :=
        eventually_all.2 fun i => (by fun_prop :
          Continuous fun y : ℂ => ‖y - x i‖).continuousAt.eventually_const_lt (hzx i)
      refine ((hlin _ h₀.mem S.marks u hSX hb).1 z hz).congr_of_eventuallyEq ?_
        (hterm ⟨hz.1, hmem' hz.2 hzx⟩ hzx)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO'] with y hy hyx using
        hterm ⟨hy.1, hmem' hy.2 hyx⟩ hyx
  obtain ⟨hB₁, hB₂⟩ := patch _ _ B x (fun i => √(lam i)) Λ (K * (2 * η)) h₀.isAdmissible
    (fun i => (h i).isAdmissible.placed (x i) (hl i).1.pos (Real.rpow_pos_of_pos (hl i).1.pos δ))
    h₀.isInvertible
    (fun i => (h i).isInvertible.placed (h i).isAdmissible (x i) (hl i).1.pos
      (Real.rpow_pos_of_pos (hl i).1.pos δ)) hSX
    hcard hw hBt (fun j => Piece.continuousOn_vector (P := S) (N := N) (w := endWeight S.marks δ 0)
      h𝒯 hT hb hm j) hΛ₁ hK hp
  refine ⟨hb.mono ((le_max_left _ _).trans (le_max_right _ _)), fun j => ?_,
    hB₁.mono le_rfl (le_max_left _ _), hB₂⟩
  exact (hnest.eLpNorm_part_glue_le (T := T) (u := u) (R := B) hr.le hΛ0.le (fun i => (hl i).1)
    h₀.isAdmissible (fun i => (h i).isAdmissible) hSX hw hκ hO₀ hO h₀.isMotion.continuous_part
    (fun i => (h i).isMotion.continuous_part) h₀.eLpNorm_part_le (fun i => (h i).eLpNorm_part_le)
    j).trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Chains of three pieces are framed**, with bounds that do not depend on the scales.  The target
need agree with that of the middle piece only up to the necks. -/
theorem exists_isFramed_chain (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    {ι U₀ Q₀ U₁ Q₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype U₀] [DecidableEq U₀] [Fintype Q₀]
    [Fintype U₁] [DecidableEq U₁] [Fintype Q₁] {U' Q' : ι → Type} [∀ i, Fintype (U' i)]
    [∀ i, DecidableEq (U' i)] [∀ i, Fintype (Q' i)] (n : ℕ) (C M : ℝ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (δ' : ℝ) :
    ∃ Λ η lam₀ : ℝ, 1 < Λ ∧ 0 < η ∧ 0 < lam₀ ∧ ∃ (n' : ℕ) (C' M' : ℝ),
      ∀ (P₀ : Piece U₀ Q₀) (P₁ : Piece U₁ Q₁) (P : ∀ i, Piece (U' i) (Q' i)) (x₀ l₀ c₀ : ℝ)
        (x lam c : ι → ℝ) (T : Target) (v u : ℂ → Phase),
        P₀.IsFramed 𝒯 L N n C M (endWeight P₀.marks δ δ') →
        P₁.IsFramed 𝒯 L N n C M (endWeight P₁.marks δ 0) →
        (∀ i, (P i).IsFramed 𝒯 L N n C M (endWeight (P i).marks δ 0)) →
        IsNest P₀ (fun _ : Unit => P₁) (fun _ => x₀) r C → IsNest P₁ P x r C →
        0 < l₀ ∧ l₀ < lam₀ ∧ 0 < c₀ → (∀ i, 0 < lam i ∧ lam i < lam₀ ∧ 0 < c i) → T ∈ 𝒯 →
        IsJoined L P₁.map (fun i => (P i).map) x lam c (fun _ => η) C r Λ v →
        IsJoined L P₀.map (fun _ : Unit => v) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀) (fun _ => η)
          (2 * C) r Λ u →
        AgreeAlong P₀.target T P₀.map {z ∈ upperHalf \ P₀.marks | Real.exp (-Λ) * √l₀ < ‖z - x₀‖} →
        AgreeAlong P₁.target (T.scale c₀) P₁.map {z ∈ upperHalf \ P₁.marks |
          √l₀ * ‖z‖ < Real.exp Λ ∧ ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} →
        (∀ i, AgreeAlong (P i).target (T.scale (c₀ * c i)) (P i).map
          {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}) →
        (P₀.glue (fun _ : Unit => P₁.glue P x lam δ T v) (fun _ => x₀) (fun _ => l₀) δ T u).IsFramed
          𝒯 L N n' C' M' (endWeight (P₀.glue (fun _ : Unit => P₁.glue P x lam δ T v) (fun _ => x₀)
            (fun _ => l₀) δ T u).marks δ δ') := by
  obtain ⟨Λ₁, η₁, C₁, M₁, hη₁, middle⟩ := exists_isInvertible_mixedOperator (ι := ι) (U := U₁)
    (Q := Q₁) (U' := U') (Q' := Q') h𝒯 hL hN n C M hr hδ
  set m := n + Fintype.card ι * n
  set D : ℝ := 2 * |C| + |C₁| + r
  obtain ⟨ρ, hρ, K, κ, hκ, near⟩ := exists_isNear_glue_of_isBounded (ι := Unit) (U := U₀) (Q := Q₀)
    (U' := fun _ => U₁ ⊕ Σ i, U' i) (Q' := fun _ => Q₁ ⊕ Σ i, Q' i) h𝒯 hL hN m D hr hδ δ'
  obtain ⟨Λ₂, η₂, C₂, M₂, hη₂, patch⟩ := BorderedOperator.exists_isInvertible_of_isAssembled
    (ι := Unit) (U := U₀) (Q := Q₀) (U' := fun _ => U₁ ⊕ Σ i, U' i) (Q' := fun _ => Q₁ ⊕ Σ i, Q' i)
    3 m (m + Fintype.card Unit * m) D (|D| + (δ + |δ'| * (2 + 2 * |D|))) (max M M₁) hκ
  set Λ := max (max Λ₁ Λ₂) 2
  obtain ⟨l₁, hl₁, hsmall₁⟩ := exists_isSmallScale C Λ hr
  obtain ⟨l₂, hl₂, hsmall₂⟩ := exists_isSmallScale D Λ hr
  have hΛ2 : 2 ≤ Λ := le_max_right _ _
  set η := min (min η₁ (min (ρ / 2) (1 / 8))) (η₂ / (2 * (|K| + 1)))
  have hη : 0 < η := by positivity
  set E : ℝ := |C| + Fintype.card ι * |C|
  refine ⟨Λ, η, min l₁ l₂, by linarith, hη, lt_min hl₁ hl₂, m + Fintype.card Unit * m,
    max (max C₂ (κ * (2 * (|D| + 1)))) (max (κ ^ 3 * D) (E + Fintype.card Unit * E)), M₂,
    fun P₀ P₁ P x₀ l₀ c₀ x lam c T v u h₀ h₁ h hn₀ hn hl₀ hl hT hv hu ha₀ ha₁ ha => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hn₀.abs_le ())
  have hC0 : |C| = C := abs_of_nonneg hC
  have hCD : 2 * C ≤ D ∧ C ≤ D ∧ C₁ ≤ D ∧ C + r ≤ D := by
    have h1 := abs_nonneg C₁
    have h2 := le_abs_self C₁
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [D, hC0] <;> linarith
  have hl₁' (i : ι) : IsSmallScale C r Λ (lam i) :=
    hsmall₁ (lam i) (hl i).1 ((hl i).2.1.trans_le (min_le_left _ _))
  have hl₂' : IsSmallScale D r Λ l₀ := hsmall₂ l₀ hl₀.1 (hl₀.2.1.trans_le (min_le_right _ _))
  have hT' : T.scale c₀ ∈ 𝒯 := h𝒯.scale_mem T hT _ hl₀.2.2
  obtain ⟨hvb, hvp, hB, hB'⟩ := middle P₁ P x lam c (T.scale c₀) v l₀ Λ η
    ((le_max_left _ _).trans (le_max_left _ _)) hη.le ((min_le_left _ _).trans (min_le_left _ _)) h₁
    h hn (hn₀.part_eq_zero_top ()) (fun i => ⟨hl₁' i, (hl i).2.2⟩)
    ((mul_le_mul_of_nonneg_left hCD.2.2.2 (Real.sqrt_nonneg _)).trans_lt (hl₂'.sqrt_mul_lt hΛ0.le))
    hT' hv ha₁ fun i => by
      rw [Target.scale_scale]
      exact ha i
  set S := P₁.glue P x lam δ (T.scale c₀) v
  set B := mixedOperator N P₁ P x lam δ (T.scale c₀) v {z | √l₀ * ‖z‖ < Real.exp Λ}
  have hX₀ : IsMarking P₀.marks := h₀.isAdmissible.isMarking
  have hSX : IsMarking S.marks := hB.isMarking
  have hnest : IsNest P₀ (fun _ : Unit => S) (fun _ => x₀) r D := (hn₀.glue hn hr fun i =>
    ⟨(hl i).1, (hl₁' i).le_one, (hl₁' i).two_mul_le hΛ0.le hr.le⟩).mono hCD.1
  have hP₀b := h₀.isBoundedMap.mono hCD.2.1
  have hvb' := hvb.mono hCD.2.2.1
  have hmn := hnest.isMarkNest hr (by linarith : 1 ≤ Λ) hX₀.1 (fun _ => hSX.1)
    (h₀.isAdmissible.card_le.trans (Nat.le_add_right _ _)) (fun _ => hB.card_le) fun _ => hl₂'
  have hηρ : 2 * η ≤ ρ ∧ 2 * η ≤ 1 / 2 := by
    obtain ⟨h1, h2⟩ := le_min_iff.1 (((min_le_left _ _).trans (min_le_right _ _) :
      η ≤ min (ρ / 2) (1 / 8)))
    exact ⟨by linarith, by linarith⟩
  have hK : K * (2 * η) ≤ η₂ := by
    have h1 : η ≤ η₂ / (2 * (|K| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : K * (2 * η) ≤ (|K| + 1) * (2 * η) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by linarith)
    linarith
  have hG : IsGluedMap L P₀ (fun _ : Unit => S) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀) r D Λ
      (2 * η) δ T u :=
    (hu.mono_size (fun _ => hl₀.1) (hCD.1.trans (le_abs_self D))).isGluedMap (P := fun _ => S) hL
      hmn (fun _ => hl₀.2.2) (fun _ => hl₂'.inner_le.trans_lt (half_lt_self hr)) hP₀b
      (fun _ => hvb') (by linarith) (fun _ => ⟨hη.le, le_rfl⟩)
      (fun z hz => ha₀ z ⟨hz.1, hz.2 ()⟩) fun _ _ _ _ _ => rfl
  obtain ⟨hn₁, hn₂⟩ := near P₀ (fun _ => S) (fun _ => x₀) (fun _ => l₀) (fun _ => c₀) T u Λ (2 * η)
    hΛ0.le ⟨h₀.mem, hX₀, h₀.isAdmissible.card_le.trans (Nat.le_add_right _ _), hP₀b⟩
    (fun _ => ⟨hT', hSX, hB.card_le, hvb'⟩) hnest (fun _ => ⟨hl₂', hl₀.2.2⟩) hT hG hηρ.1
  set R := P₀.glue (fun _ : Unit => S) (fun _ => x₀) (fun _ => l₀) δ T u
  have hub : IsBoundedMap L R.marks (κ * (2 * (|D| + 1))) u :=
    hG.isBoundedMap hP₀b (fun _ => hvb') hX₀.1 (fun _ => hSX.1) (fun _ => ⟨hl₀.1, hl₀.2.2⟩) hΛ0
      hηρ.2 hκ hn₁ hn₂
  have hA {z : ℂ} (hz : ‖z - x₀‖ < Real.exp Λ * √l₀) : √l₀ * ‖(z - x₀) / l₀‖ < Real.exp Λ := by
    have h1 := mul_lt_mul_of_pos_left hz (Real.sqrt_pos.2 hl₀.1)
    rw [mul_left_comm, Real.mul_self_sqrt hl₀.1.le] at h1
    rwa [norm_div, Complex.norm_of_nonneg hl₀.1.le, mul_div_assoc', div_lt_iff₀ hl₀.1]
  have hO (i : Unit) : (B.placed x₀ l₀ (l₀ ^ δ)).IsNear (R.operator N (endWeight R.marks δ δ'))
      {z | ‖z - x₀‖ < Real.exp Λ * √l₀} κ (K * (2 * η)) := by
    refine (hn₂ i).congr rfl rfl rfl rfl (fun s hs => ?_) (fun _ _ => rfl) (fun z hz => ?_)
      fun _ _ => rfl
    · have h1 := hA hs.1
      refine congrArg (fun J => boundarySpace N J (v ((s - x₀) / l₀ : ℝ))) (if_pos ?_)
      push_cast
      exact h1
    · exact congrArg (fun J => (l₀ : ℂ)⁻¹ • linearTerm N J v ((z - x₀) / l₀)) (if_pos (hA hz.1.1))
  have hSm : S.motion.IsMotion S.punctures := hn.isMotion_glue hr h₁.isMotion
    (fun i => (h i).isMotion) fun i => ⟨(hl i).1, (hl₁' i).two_mul_le hΛ0.le hr.le⟩
  have hRm : R.motion.IsMotion R.punctures := hnest.isMotion_glue hr h₀.isMotion (fun _ => hSm)
    fun _ => ⟨hl₀.1, hl₂'.two_mul_le hΛ0.le hr.le⟩
  have hRX : IsMarking R.marks := Piece.isMarking_glue hX₀ (fun _ => hSX) fun _ => hl₀.1
  have hRc : R.marks.card ≤ m + Fintype.card Unit * m := Piece.card_marks_glue_le
    (h₀.isAdmissible.card_le.trans (Nat.le_add_right _ _)) fun _ => hB.card_le
  have hRw : IsWeight R.marks (|D| + (δ + |δ'| * (2 + 2 * |D|))) (endWeight R.marks δ δ') :=
    hnest.isWeight_glue hX₀ (fun _ => hSX) (fun _ => ⟨hl₀.1, hl₂'.le_one⟩) hδ
      (h₀.isAdmissible.isWeight.mono hCD.2.1)
  have hA₀ := h₀.isAdmissible.mono (Nat.le_add_right n (Fintype.card ι * n)) hCD.2.1
  have hA₁ := hB.mono le_rfl hCD.2.2.1
  have hp := hnest.isAssembled (T := T) (u := u) (R := R.operator N (endWeight R.marks δ δ')) hr hΛ0
    (fun _ => hl₂') (Piece.isOperator_operator fun j z hz => (h₀.isAdmissible.form_mem j z hz).2)
    (B := fun _ => B) (fun _ => ⟨rfl, rfl, fun _ hz j => Piece.vector_eq_zero (N := N)
      (w := endWeight S.marks δ 0) hz j, fun j z hz => (hB.form_mem j z hz).2⟩) rfl rfl
    (fun j z hz => hG.vector_inl hnest hr.le (fun _ => hl₂'.outer_le hΛ0.le hr.le) hz j)
    (fun i j z hz => hG.vector_inr hnest hl₀.1 hl₀.2.2 (hl₂'.sqrt_mul_lt hΛ0.le).le hz j
      (w' := endWeight S.marks δ 0)) hn₁ hO
  obtain ⟨_, hlin⟩ := hN.exists_norm_linearTerm_le h𝒯 (κ * (2 * (|D| + 1)))
  have hs := Real.rpow_pos_of_pos hl₀.1 δ
  obtain ⟨hR₁, hR₂⟩ := patch _ _ (R.operator N (endWeight R.marks δ δ')) (fun _ => x₀)
    (fun _ => √l₀) Λ (K * (2 * η)) hA₀ (fun _ => hA₁.placed x₀ hl₀.1 hs)
    (h₀.isInvertible.mono (le_max_left _ _))
    (fun _ => (hB'.mono (le_max_right _ _)).placed hB x₀ hl₀.1 hs) hRX hRc hRw
    (hlin T hT R.marks u hRX hub).1
    (fun j => Piece.continuousOn_vector (P := R) h𝒯 hT hub hRm.continuous_part j)
    ((le_max_right _ _).trans (le_max_left _ _)) hK hp
  refine ⟨hT, hR₁.mono le_rfl ((le_max_left _ _).trans (le_max_left _ _)), hR₂,
    hub.mono ((le_max_right _ _).trans (le_max_left _ _)), hRm, fun z => ?_, fun j => ?_⟩
  · have h1 (l : ℝ) (hl : 0 < l ∧ l ≤ 1) : |l ^ δ| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hl.1.le δ)]
      exact Real.rpow_le_one hl.1.le hl.2 hδ.le
    have h2 (z : ℂ) : ‖S.motion.part z‖ ≤ E := by
      simp only [E, hC0]
      exact Motion.norm_glue_part_le h₁.norm_part_le (fun i => (h i).norm_part_le)
        (fun i => h1 _ ⟨(hl i).1, (hl₁' i).le_one⟩) z
    have h3 (z : ℂ) : ‖P₀.motion.part z‖ ≤ E := (h₀.norm_part_le z).trans (by
      simp only [E, hC0]
      exact le_add_of_nonneg_right (by positivity))
    exact (Motion.norm_glue_part_le h3 (fun _ => h2) (fun _ => h1 _ ⟨hl₀.1, hl₂'.le_one⟩) z).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hnest.eLpNorm_part_glue_le (T := T) (u := u) (B := fun _ => B)
      (R := R.operator N (endWeight R.marks δ δ')) hr.le hΛ0.le (fun _ => hl₂') hA₀ (fun _ => hA₁)
      hRX hRw hκ hn₁ hO h₀.isMotion.continuous_part (fun _ => hSm.continuous_part)
      (fun j => (h₀.eLpNorm_part_le j).trans (ENNReal.ofReal_le_ofReal hCD.2.1))
      (fun _ j => (hvp j).trans (ENNReal.ofReal_le_ofReal hCD.2.2.1)) j).trans
        (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))

end KnotContact.Gluing

end
