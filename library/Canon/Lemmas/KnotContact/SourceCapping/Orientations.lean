/-
Orientations of the capping operators of a smooth family.
-/
import Canon.Lemmas.KnotContact.ReversedOrientation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule

/-!
# Orientations of families of capping operators

The capping operators of a smooth family that starts with a given one have orientations that vary
continuously: near each time one system of equations carries them.  They are those with the sign one
against the given operator.

## Main results

* `KnotContact.EndOperator.IsFamily.eventually_frames`: equations that frame an operator of a family
  frame those near it.
* `KnotContact.CappingOperator.exists_orientations`: orientations of a family of capping operators.
-/

open Filter Set SingularInstanton Topology
open FloerAnalysis.Orientation (bordered)
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℝ → ℂ → Vec →L[ℝ] Vec} {n : ℕ}

/-- **Framings persist.**  Equations that depend continuously on the time and frame the operator of
a continuous family at one time do so near that time. -/
theorem EndOperator.IsFamily.eventually_frames (hB : top.IsFamily univ B)
    (R : EndRealisation top r W E) {ψ : ℝ → Fin 0 → ℂ → Vec} {q : ℝ → Fin n → (ℂ → Vec) → ℝ}
    (hq : ∀ i, IsContinuousForm fun t => q t i) {t₀ : ℝ}
    (h : top.Frames r ⟨0, n, ψ t₀, fun ξ i => q t₀ i ξ, 0⟩ (B t₀)) :
    ∀ᶠ t in 𝓝 t₀, top.Frames r ⟨0, n, ψ t, fun ξ i => q t i ξ, 0⟩ (B t) := by
  choose N z l hz hql using hq
  let ℓ (t : ℝ) (i : Fin n) : W →L[ℝ] ℝ := ∑ k, (l i k t).comp (R.value (z i k t))
  have hℓ : Continuous ℓ := continuous_pi fun i => continuous_finsetSum _ fun k _ =>
    (hz i k).2.1.clm_comp (R.continuousOn_value.comp_continuous (hz i k).1 (hz i k).2.2)
  let L (t : ℝ) := bordered (R.operator (B t)) (Fin.elim0 : Fin 0 → E) (ℓ t) 0
  have hiff (t : ℝ) : top.Frames r ⟨0, n, ψ t, fun ξ i => q t i ξ, 0⟩ (B t) ↔
      Function.Bijective (L t) := by
    have h1 := R.spaces.isFraming_iff (R.realises _ (hB.mem t trivial))
      (R.isFredholm _ (hB.mem t trivial))
      (⟨0, n, ψ t, fun ξ i => q t i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)) (fun j => j.elim0)
      (fun i => mem_discForms_iff.2 ⟨_, _, _, fun k => (hz i k).2.2 t, hql i t⟩) (ℓ t)
      fun i u => (hql i t u).trans (by simp [ℓ, R.value_emb _ ((hz _ _).2.2 t)])
    rw [R.coe_source, R.coe_target] at h1
    exact h1.trans (iff_of_eq (congrArg (fun e : Fin 0 → E => Function.Bijective
      (bordered (R.operator (B t)) e (ℓ t) 0)) (Subsingleton.elim _ _)))
  have hc : Continuous L := by
    have h1 : Continuous fun t => R.operator (B t) :=
      continuousOn_univ.1 (hB.continuousOn_operator R)
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (((h1.clm_comp continuous_const).add
      continuous_const).prodMk ((((ContinuousLinearMap.piEquivL ℝ W fun _ => ℝ).continuous.comp
        hℓ).clm_comp continuous_const).add continuous_const))
  have h0 := (hiff t₀).1 h
  have hopen := (ContinuousLinearEquiv.isOpen (E := W × (Fin 0 → ℝ)) (F := E × (Fin n → ℝ))
    (𝕜 := ℝ)).mem_nhds ⟨ContinuousLinearEquiv.ofBijective (L t₀) (LinearMap.ker_eq_bot.2 h0.1)
      (LinearMap.range_eq_top.2 h0.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  filter_upwards [hc.continuousAt.eventually hopen] with t ⟨u, hu⟩
  rw [hiff, ← hu]
  exact u.bijective

namespace EndProblem

variable {Q : Fin n → (ℂ → Vec) → ℝ} {t₀ : ℝ}

omit [CompleteSpace W] [CompleteSpace E] in
/-- Equations frame an operator if they frame it in another frame. -/
private theorem IsGauge.isFramed {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : IsGauge ⟨F, B, 0, Fin.elim0, n, Q⟩ top Φ)
    (R : EndRealisation top r W E) (hP : IsOver ⟨F, B, 0, Fin.elim0, n, Q⟩ top)
    (hQ : ∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    (h : top.Frames r (gaugedBorder ⟨F, B, 0, Fin.elim0, n, Q⟩ Φ) (gaugePotential Φ B)) :
    IsFramed ⟨F, B, 0, Fin.elim0, n, Q⟩ r := by
  obtain ⟨U, C, hU, hout, hback, hC⟩ := R.exists_sectionChange hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
  unfold EndOperator.Frames at h
  rw [← R.coe_source, ← R.coe_target] at h
  have h1 := C.isFraming (hC _ (hΦ.gaugePotential_mem hP)) h
  rw [hout, hback, hU, R.coe_target] at h1
  have e : (gaugedBorder ⟨F, B, 0, Fin.elim0, n, Q⟩ Φ).transport (frameMul Φ)
      (frameMul fun z => (Φ z).inverse) = border ⟨F, B, 0, Fin.elim0, n, Q⟩ := by
    refine congrArg₂ (fun ψ Q => (⟨0, n, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)))
      (Subsingleton.elim _ _) (funext₂ fun ξ i => ?_)
    obtain ⟨N, z, l, hz, h⟩ := mem_discForms_iff.1 (hQ i)
    refine (h _).trans ((Finset.sum_congr rfl fun k _ => ?_).trans (h _).symm)
    exact congrArg (l k) ((isInvertible_of_bijective (hΦ.2.1 _ (hz k))).self_apply_inverse _)
  rw [e] at h1
  exact h1

/-- **Framings persist in moving frames.**  Equations that frame the operator of a smooth family at
one time do so near that time. -/
theorem eventually_isFramed (R : EndRealisation top r W E) {ρ : ℝ}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf))
    (hfar : ∀ t, (∀ s : ℝ, ρ ≤ |s| → F t s = top.frame s) ∧
      ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B t z = top.potential z)
    (hr : ∀ t s, LinearIndependent ℂ fun i => F t s (Pi.single i 1)) (h0 : F 0 = top.frame)
    (h : IsFramed ⟨F t₀, B t₀, 0, Fin.elim0, n, Q⟩ r) :
    ∀ᶠ t in 𝓝 t₀, IsFramed ⟨F t, B t, 0, Fin.elim0, n, Q⟩ r := by
  obtain ⟨Φ, hΦ, hg, ρ', hρ'⟩ : ∃ Φ : ℝ → ℂ → Vec →L[ℂ] Vec,
      ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf) ∧
      (∀ t, IsGauge ⟨F t, B t, 0, Fin.elim0, n, Q⟩ top (Φ t)) ∧
      ∃ R : ℝ, ∀ t, ∀ z ∈ upperHalf, R ≤ ‖z‖ → Φ t z = .id ℂ Vec := by
    obtain ⟨N, hN, hNb, -, hNF, ρ', hρ'⟩ := exists_gauge_of_family hF hr fun t s hs =>
      ((hfar t).1 s hs).trans ((hfar 0).1 s hs).symm
    exact ⟨fun t z => N (t, z), hN, fun t =>
      ⟨hN.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩, hNb t,
        ⟨ρ', hρ' t⟩, fun s v => h0 ▸ (hNF t s v).symm⟩, ρ', hρ'⟩
  have hover (t : ℝ) : IsOver ⟨F t, B t, 0, Fin.elim0, n, Q⟩ top :=
    ⟨hF.comp (contDiff_const.prodMk contDiff_id), hr t,
      hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩, ρ,
      hfar t⟩
  have hfam : top.IsFamily univ fun t => gaugePotential (Φ t) (B t) := by
    refine ⟨fun t _ => (hg t).gaugePotential_mem (hover t),
      (contDiffOn_gaugePotential hΦ (fun t => (hg t).2.1) hB).continuousOn, max ρ ρ' + 1,
      fun t _ z hz h => ?_⟩
    rw [gaugePotential_of_eventuallyEq hz, (hfar t).2 z hz (by linarith [le_max_left ρ ρ'])]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_const_lt (show ρ' < ‖z‖ by
        linarith [le_max_right ρ ρ']))] with w hw hw'
    exact hρ' t w hw hw'.le
  let ψ : Fin 0 → ℂ → Vec := Fin.elim0
  exact (hfam.eventually_frames R (ψ := fun t j z => (Φ t z).inverse (ψ j z))
    (q := fun t i ξ => Q i fun z => Φ t z (ξ z))
    (fun i => (isContinuousForm_const (h.2.1 i)).comp_frame hΦ.continuousOn)
      (h.gauge (hg t₀))).mono fun t ht => (hg t).isFramed R (hover t) h.2.1 ht

end EndProblem

namespace CappingOperator

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}
  {C A A' : CappingOperator J c} {Q₀ Q Q' : Fin (c.degree + 2) → (ℂ → Vec) → ℝ} {σ : ℤˣ}

/-- With positive equations the operator `A` has the sign `σ` against `C`. -/
private abbrev IsPositive.HasSign (hQ₀ : C.IsPositive Q₀) (hQ : A.IsPositive Q) (σ : ℤˣ) : Prop :=
  (A.framed hQ).toEndOperator.toProblem.HasSign (C.framed hQ₀).toEndOperator (radialVector J c) σ

/-- All positive equations of an operator give the same sign. -/
private theorem IsPositive.HasSign.congr (h : HasMorseChords K) {hQ₀ : C.IsPositive Q₀}
    {hQ : A.IsPositive Q} (hσ : hQ₀.HasSign hQ σ) (hQ' : A.IsPositive Q') : hQ₀.HasSign hQ' σ := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  obtain ⟨W', E', _, _, _, _, _, _, ⟨R'⟩⟩ := (hQ.isCap h).exists_realisation
  have h0 := (hQ₀.isCap h).isFramed
  have h1 := (hQ.isCap h).isFramed
  obtain ⟨τ, hτ, -⟩ := (hQ.isComparable h hQ₀).existsUnique_hasSign R' h1
  have key {Q' : Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (hQ' : A.IsPositive Q') :=
    EndProblem.HasSign.trans R' h1 h0 (hQ.isComparable h hQ₀).isOver
      (hQ.isComparable h hQ').isOver (hQ.isComparable h hQ').isFramed (hQ.hasSign h hQ') hτ
  rw [((hQ₀.isComparable h hQ).existsUnique_hasSign R h0).unique hσ (key hQ)]
  exact key hQ'

/-- The other orientation has the other sign. -/
private theorem IsPositive.HasSign.neg (h : HasMorseChords K) {hQ₀ : C.IsPositive Q₀}
    {hQ : A.IsPositive Q} (hσ : hQ₀.HasSign hQ σ) : hQ₀.HasSign hQ.neg (-σ) := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  let w : Fin (c.degree + 2) → ℤˣ := Function.update 1 0 (-1)
  have e : (fun i ξ => ((w i : ℤ) : ℝ) * Q i ξ) = Function.update Q 0 fun ξ => -Q 0 ξ :=
    funext₂ fun i ξ => by by_cases hi : i = 0 <;> simp [w, hi]
  exact (congrArg (fun q => EndProblem.HasSign ⟨A.frame, A.potential, 0, Fin.elim0, _, q⟩
    (C.framed hQ₀).toEndOperator (radialVector J c) (-σ)) e).mpr
      (EndProblem.HasSign.neg R hσ (0 : Fin (c.degree + 2)))

/-- Every operator has an orientation with the sign one. -/
private theorem IsPositive.exists_hasSign_one (h : HasMorseChords K) (hQ₀ : C.IsPositive Q₀)
    (A : CappingOperator J c) : ∃ A' : CappingOperator J c, A'.frame = A.frame ∧
      A'.potential = A.potential ∧ ∃ (Q : _) (hQ : A'.IsPositive Q), hQ₀.HasSign hQ 1 := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  obtain ⟨Q, hQ⟩ := A.exists_isPositive
  obtain ⟨σ, hσ, -⟩ := (hQ₀.isComparable h hQ).existsUnique_hasSign R (hQ₀.isCap h).isFramed
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨A, rfl, rfl, Q, hQ, hσ⟩
  · have h1 := IsPositive.HasSign.neg h hσ
    rw [neg_neg] at h1
    exact ⟨{ A with orientation := -A.orientation }, rfl, rfl, _, hQ.neg, h1⟩

/-- Only one orientation has a given sign. -/
private theorem IsPositive.HasSign.eq (h : HasMorseChords K) {hQ₀ : C.IsPositive Q₀}
    {hQ : A.IsPositive Q} {hQ' : A'.IsPositive Q'} (hσ : hQ₀.HasSign hQ σ)
    (hσ' : hQ₀.HasSign hQ' σ) (hF : A'.frame = A.frame) (hB : A'.potential = A.potential) :
    A' = A := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  have := A.finiteDimensional
  have hd := A.finrank_eq
  obtain ⟨F, B, o, _, _, _, _, _, _, _⟩ := A
  obtain ⟨F', B', o', _, _, _, _, _, _, _⟩ := A'
  obtain rfl : F' = F := hF
  obtain rfl : B' = B := hB
  rcases o'.eq_or_eq_neg o (by rw [hd, Fintype.card_fin]) with rfl | rfl
  · rfl
  · have h1 := ((hQ₀.isComparable h hQ').existsUnique_hasSign R (hQ₀.isCap h).isFramed).unique hσ'
      (IsPositive.HasSign.congr h (IsPositive.HasSign.neg h hσ) hQ')
    exact absurd h1 (by rcases Int.units_eq_one_or σ with rfl | rfl <;> decide)

/-- **Orientations of a family of capping operators.**  The capping operators of a smooth family
that starts with a given one have orientations, that of the given one at the start, such that near
each time one system of equations carries them. -/
theorem exists_orientations (h : HasMorseChords K) (C : CappingOperator J c)
    {F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℝ → ℂ → Vec →L[ℝ] Vec} {ρ : ℝ}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf))
    (hfar : ∀ t, (∀ s : ℝ, ρ ≤ |s| → F t s = C.frame s) ∧
      ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B t z = C.potential z)
    (hA : ∀ t, ∃ A : CappingOperator J c, A.frame = F t ∧ A.potential = B t)
    (h0 : F 0 = C.frame) (h0' : B 0 = C.potential) :
    ∃ A : ℝ → CappingOperator J c, A 0 = C ∧ (∀ t, (A t).frame = F t ∧ (A t).potential = B t) ∧
      ∀ t, ∃ Q, ∀ᶠ t' in 𝓝 t, (A t').IsPositive Q := by
  obtain ⟨Q₀, hQ₀⟩ := C.exists_isPositive
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  have htop := (hQ₀.isCap h).isFramed
  have hex (t : ℝ) : ∃ A : CappingOperator J c, (t = 0 → A = C) ∧ A.frame = F t ∧
      A.potential = B t ∧ ∃ (Q : _) (hQ : A.IsPositive Q), hQ₀.HasSign hQ 1 := by
    by_cases ht : t = 0
    · subst ht
      exact ⟨C, fun _ => rfl, h0.symm, h0'.symm, Q₀, hQ₀, EndProblem.hasSign_self R htop⟩
    · obtain ⟨A', h1, h2⟩ := hA t
      obtain ⟨A, h3, h4, h5⟩ := hQ₀.exists_hasSign_one h A'
      exact ⟨A, fun h => absurd h ht, h3.trans h1, h4.trans h2, h5⟩
  choose A hA0 hAF hAB Q hQ hs using hex
  have hr (t s : ℝ) : LinearIndependent ℂ fun i => F t s (Pi.single i 1) :=
    hAF t ▸ (A t).totallyReal s
  refine ⟨A, hA0 0 rfl, fun t => ⟨hAF t, hAB t⟩, fun t => ⟨Q t, ?_⟩⟩
  let P (t' : ℝ) : EndProblem := ⟨F t', B t', 0, Fin.elim0, c.degree + 2, Q t⟩
  have hP (t' : ℝ) : P t' = ⟨(A t').frame, (A t').potential, 0, Fin.elim0, c.degree + 2, Q t⟩ := by
    rw [hAF, hAB]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (EndProblem.eventually_isFramed
    (top := (C.framed hQ₀).toEndOperator) R hF hB hfar hr h0
      ((hP t).symm.subst (motive := (EndProblem.IsFramed · _)) (hQ t).isFraming))
  filter_upwards [Metric.ball_mem_nhds t hε] with t' ht'
  have h1 := EndProblem.HasSign.of_family R htop (F := fun s => F (t + s * (t' - t)))
    (B := fun s => B (t + s * (t' - t))) (ψ := fun _ => Fin.elim0) (q := fun _ => Q t) (ρ := ρ)
    (σ := 1) (hF.comp (f := fun x : ℝ × ℝ => (t + x.1 * (t' - t), x.2)) (by fun_prop))
    (hB.comp (f := fun x : ℝ × ℂ => (t + x.1 * (t' - t), x.2)) (by fun_prop)
      fun x hx => ⟨mem_univ _, hx.2⟩) (fun j => j.elim0) (fun _ j => j.elim0)
    (fun i => isContinuousForm_const ((hQ t).1 i)) (fun s => hfar _) (fun s => hr _)
    (fun s hs => hball _ ((convex_ball t ε).add_smul_sub_mem (Metric.mem_ball_self hε) ht' hs))
    (by simpa using (hP t).symm.subst (motive := (EndProblem.HasSign · _ _ _)) (hs t))
  rw [one_mul, add_sub_cancel] at h1
  let D : FramedCapping J c :=
    { A t' with
      forms := Q t
      isFraming := (hP t').subst (motive := (EndProblem.IsFramed · _)) (hball t' ht') }
  obtain ⟨C', hC', hD⟩ := D.exists_framed_eq
  have h2 : hQ₀.HasSign hC' 1 := by
    rw [IsPositive.HasSign, hD]
    exact (hP t').subst (motive := (EndProblem.HasSign · _ _ _)) h1
  exact IsPositive.HasSign.eq h (hs t') h2 (congrArg FramedCapping.frame hD)
    (congrArg FramedCapping.potential hD) ▸ hC'

end CappingOperator

end KnotContact

end
