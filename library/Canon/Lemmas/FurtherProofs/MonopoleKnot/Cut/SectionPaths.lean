/-
The zeros of two sections of one line bundle over the monopoles on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PathEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.RegularPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.RegularZeros

/-!
# Two sections of one line bundle

Two sections of one line bundle over the monopoles on a four-manifold with ends, which have regular
zeros there, are joined by a regular path.  So the numbers of their zeros differ by the number of
the zeros on the path which lose a trajectory.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.exists_zeroNumber_sub_eq`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  (τ : W.SignSystem r d o₀) (hE : finrank ℝ E = 4) {P : S.Family Unit} (hP : P.IsOver W)
include τ hE

/-- **A regular path** of conditions changes the number of zeros by the lost trajectories. -/
theorem exists_zeroNumber_sub_eq_of_isCondition {F G : ℤˣ → (M → PairSpace) → ℂ}
    (h : ∀ i, P.HasRegularZeros W (F i) (G i)) {C : (Unit × ℝ) × ℝ → (M → PairSpace) → ℂ × ℝ}
    (hC : S.theory.IsCondition C)
    (hCF : ∀ i : ℤˣ, ∀ᶠ t in 𝓝 ((i : ℤ) : ℝ), ∀ l v, C (l, t) v = zeroPair (F i v) (G i v) l.2)
    (hr : ∀ x, ((P.constant ((Unit × ℝ) × ℝ)).problem C).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 1)
    (h0 : ∀ x, ∀ z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem C).solutions
      {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
        ((P.constant ((Unit × ℝ) × ℝ)).problem C).HasDimension z d → z.1.1.2 = 0) :
    ∃ (U : Set ((Unit × ℝ) × ℝ)) (hU : (P.constant ((Unit × ℝ) × ℝ)).IsRegularOver W C U 1) (t : ℤ),
      ∀ x {b : κ → ℤ}, (∀ k, W.HasLoss x ((P.constant ((Unit × ℝ) × ℝ)).problem C) U
        ((τ.signs hU.hasRegularEnds.toIsCylindrical x).sgn (Ψ := (ℂ × ℝ) × ℝ)) k (b k)) →
      τ.zeroNumber hP (F 1) (G 1) x - τ.zeroNumber hP (F (-1)) (G (-1)) x = t * ∑ k, b k := by
  let R := P.constant ((Unit × ℝ) × ℝ)
  let Q := P.constant (Unit × ℝ)
  let c (i : ℤˣ) (l : Unit × ℝ) (v : M → PairSpace) : ℂ × ℝ := zeroPair (F i v) (G i v) l.2
  have hR : R.HasRegularEnds W C := (h 1).hasRegularEnds.comp contDiff_fst hC
  have hc (i) : S.theory.IsCondition (c i) := (h i).hasRegularEnds.isCondition
  have hQ : Q.IsCylindrical W := (hP.comp contDiff_const).isCylindrical
  have hRQ (i : ℤˣ) (l) :
      (R.problem C).AgreesNear ((Q.problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    ((continuous_snd.tendsto _).eventually (hCF i)).mono fun m hm =>
      ⟨rfl, rfl, funext fun v => hm m.1 v⟩
  -- The function `f` of the parameters vanishes near zero and bounds them.
  let f (l : Unit × ℝ) : ℝ := 3 * Real.smoothTransition (4 * l.2 ^ 2 - 1)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hfc : IsCompact {l : (Unit × ℝ) × ℝ | f l.1 + l.2 ^ 2 ≤ 2} := by
    refine ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod
      (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
        (isClosed_le (hf.continuous.fst'.add (by fun_prop)) continuous_const) fun l hl => ?_
    have h1 : f l.1 + l.2 ^ 2 ≤ 2 := hl
    have h2 : 0 ≤ f l.1 := mul_nonneg zero_le_three (Real.smoothTransition.nonneg _)
    refine ⟨⟨trivial, abs_le.1 (abs_le_of_sq_le_sq ?_ zero_le_one)⟩,
      abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_two)⟩
    by_contra! h3
    have h4 : f l.1 = 3 * 1 := congrArg _ (Real.smoothTransition.one_of_one_le (by linarith))
    linarith [sq_nonneg l.2]
  have hf0 (x) : ∀ z ∈ (R.problem C).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
      (R.problem C).HasDimension z d → f =ᶠ[𝓝 z.1.1] 0 := fun z hz d hd hzd => by
    have h1 : ∀ᶠ l : Unit × ℝ in 𝓝 z.1.1, 4 * l.2 ^ 2 - 1 < 0 :=
      (Continuous.tendsto (by fun_prop) z.1.1).eventually_lt_const (by simp [h0 x z hz d hd hzd])
    filter_upwards [h1] with l hl
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos hl.le)
  obtain ⟨t, -, ht⟩ := Family.exists_number_sub_eq (P := fun _ => Q) (c := c) hR hRQ hr hf hfc hf0
    (o := τ.signs hR.toIsCylindrical) (o' := fun _ => τ.signs hQ) hE
    (τ.isCoherent hR.toIsCylindrical).isInvariant (fun _ => (τ.isCoherent hQ).isInvariant) hc
    fun i x l _ hv hv' _ _ L => τ.sign_eq hR.toIsCylindrical hQ ⟨rfl, rfl⟩ x hv hv' L
  refine ⟨_, Family.isRegularOver_path (P := fun _ => Q) (c := c) hR hRQ hr hf hfc hf0, t,
    fun x b hb => ?_⟩
  have h1 (i) : τ.zeroNumber hP (F i) (G i) x =
      (Q.problem (c i)).number {z | z.2 ∈ withLimits W.toEnd x} (τ.signs hQ x).sgn := by
    refine (Family.number_congr (hc i) ((τ.isCoherent hQ).isInvariant _) (U := {l | |l.2| < 1})
      (U' := univ) fun z hz hz0 => ⟨fun _ => trivial, fun _ => ?_⟩).trans
        (congrArg ((Q.problem (c i)).number · _) (ext fun z => and_iff_left (mem_univ z.1)))
    have h2 := hRQ i z.1
    have h3 := h0 _ ((z.1, ((i : ℤ) : ℝ)), z.2) ⟨h2.isSolution_iff.2 hz.1, hz.2⟩ _ le_rfl
      (h2.hasDimension_iff.2 hz0)
    exact (congrArg abs h3).trans_lt (by simp)
  rw [h1, h1]
  exact ht x hb

variable (hr : P.IsRegularOver W (fun _ _ => ()) univ 2) {ψ : (M → ℂ) → ℂ}
  (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
  {F G F' G' : (M → PairSpace) → ℂ} (hF : S.IsSection ψ F) (hG : S.IsSection ψ G)
  (hF' : S.IsSection ψ F') (hG' : S.IsSection ψ G') (h : P.HasRegularZeros W F G)
  (h' : P.HasRegularZeros W F' G')
include hr hψ hF hG hF' hG' h h'

/-- **The zeros of two sections** of one line bundle differ by lost trajectories. -/
theorem exists_zeroNumber_sub_eq : ∃ (C : (Unit × ℝ) × ℝ → (M → PairSpace) → ℂ × ℝ)
    (U : Set ((Unit × ℝ) × ℝ)) (hU : (P.constant ((Unit × ℝ) × ℝ)).IsRegularOver W C U 1) (t : ℤ),
      ∀ x {b : κ → ℤ}, (∀ k, W.HasLoss x ((P.constant ((Unit × ℝ) × ℝ)).problem C) U
        ((τ.signs hU.hasRegularEnds.toIsCylindrical x).sgn (Ψ := (ℂ × ℝ) × ℝ)) k (b k)) →
      τ.zeroNumber hP F G x - τ.zeroNumber hP F' G' x = t * ∑ k, b k := by
  let F₁ (i : ℤˣ) := if i = 1 then F else F'
  let G₁ (i : ℤˣ) := if i = 1 then G else G'
  have key {p : ℤˣ → Prop} (h : p 1) (h' : p (-1)) (i) : p i :=
    (Int.units_eq_one_or i).elim (fun hi => hi ▸ h) fun hi => hi ▸ h'
  have h1 : ∀ i, P.HasRegularZeros W (F₁ i) (G₁ i) := key h h'
  obtain ⟨C, hC, hCF, hC'⟩ := P.exists_isCondition_of_hasRegularZeros hE hr hψ
    (key (p := fun i => S.IsSection ψ (F₁ i)) hF hF')
    (key (p := fun i => S.IsSection ψ (G₁ i)) hG hG') h1
  exact ⟨C, τ.exists_zeroNumber_sub_eq_of_isCondition hE hP h1 hC hCF (fun x => (hC' x).1)
    fun x => (hC' x).2⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem
