/-
The calculus of signs on the closed disc.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying
import Canon.Lemmas.KnotContact.HalfPlane.Kernel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSpaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The calculus of signs on the closed disc

Terms of order zero over the closed disc that depend continuously on a parameter give a norm
continuous family of Fredholm operators.  So every framing on the closed disc has exactly one sign.
It is constant in families, and it changes with the framing by the relative sign.

## Main definitions

* `KnotContact.IsClosedFamily`: families of terms of order zero.
* `KnotContact.ClosedFrames b B`: framings.

## Main results

* `KnotContact.closedFrames_standard`: the real constants.
* `KnotContact.exists_hasClosedSign`, `KnotContact.HasClosedSign.unique`: the sign of a framing.
* `KnotContact.HasClosedSign.of_family`: it is constant in families.
* `KnotContact.HasClosedSign.of_relSign`: two framings of one operator.
-/

open Filter FloerAnalysis.Orientation Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Multiples of terms of order zero. -/
theorem smul_mem_closedPotentials {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials) (c : ℝ) :
    (fun z => c • B z) ∈ closedPotentials := by
  obtain ⟨h, b, hb, hbB⟩ := hB
  exact ⟨h.const_smul c, fun z => c • b z, hb.const_smul c, fun z hz h0 => by
    simp only [hbB z hz h0, invertForm, smul_comm c]⟩

section Families

variable {X : Type*} [TopologicalSpace X] {K : Set X} {V F : Type*} [NormedAddCommGroup V]
  [NormedAddCommGroup F] {f : X → ℂ → V} {C : ℝ}

/-- A continuous family of functions on the half plane that decay with the square of the distance is
uniformly continuous in the parameter, with the distance as a factor. -/
theorem eventually_mul_norm_sub_le
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (K ×ˢ upperHalf))
    (hC : ∀ x ∈ K, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖f x z‖ ≤ C) {x₀ : X} (hx₀ : x₀ ∈ K) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[K] x₀, ∀ z ∈ upperHalf, (1 + ‖z‖) * ‖f x z - f x₀ z‖ ≤ η := by
  set ρ : ℝ := max 1 (4 * C / η)
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hk : IsCompact (upperHalf ∩ Metric.closedBall 0 ρ) :=
    (isCompact_closedBall _ _).inter_left ScaledHalfPlane.isClosed_upperHalf
  obtain ⟨v, hv, hvk⟩ := hk.mem_uniformity_of_prod (f := f)
    (hf.mono (prod_mono_right inter_subset_left)) hx₀
    (Metric.dist_mem_uniformity (div_pos hη (by positivity : 0 < 1 + ρ)))
  filter_upwards [hv, self_mem_nhdsWithin] with x hx hxK z hz
  rcases le_total ‖z‖ ρ with h | h
  · have h1 := hvk x hx z ⟨hz, mem_closedBall_zero_iff.2 h⟩
    have h2 : ‖f x z - f x₀ z‖ ≤ η / (1 + ρ) := by
      rw [← dist_eq_norm]
      exact le_of_lt h1
    calc _ ≤ (1 + ρ) * (η / (1 + ρ)) := by gcongr
      _ = η := by field_simp
  · have h0 : 0 < ‖z‖ := one_pos.trans_le (hρ.trans h)
    have h1 : 4 * C ≤ η * ‖z‖ := by
      rw [← div_le_iff₀' hη]
      exact (le_max_right _ _).trans h
    have h2 := norm_sub_le (f x z) (f x₀ z)
    have h3 := hC x hxK z hz
    have h4 := hC x₀ hx₀ z hz
    have h5 : 1 ≤ ‖z‖ := hρ.trans h
    refine le_of_mul_le_mul_right ?_ h0
    calc (1 + ‖z‖) * ‖f x z - f x₀ z‖ * ‖z‖ ≤
        2 * ((1 + ‖z‖ ^ 2) * ‖f x z‖ + (1 + ‖z‖ ^ 2) * ‖f x₀ z‖) := by
          have h6 : (1 + ‖z‖) * ‖z‖ ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith
          calc _ = (1 + ‖z‖) * ‖z‖ * ‖f x z - f x₀ z‖ := by ring
            _ ≤ 2 * (1 + ‖z‖ ^ 2) * (‖f x z‖ + ‖f x₀ z‖) := by gcongr
            _ = _ := by ring
      _ ≤ η * ‖z‖ := by linarith

/-- A map that satisfies a Lipschitz condition is continuous along such a family. -/
theorem continuousOn_of_mul_norm_sub_le
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (K ×ˢ upperHalf))
    (hC : ∀ x ∈ K, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖f x z‖ ≤ C) {g : X → F} {C' : ℝ}
    (hg : ∀ x ∈ K, ∀ y ∈ K, ∀ η : ℝ, (∀ z ∈ upperHalf, (1 + ‖z‖) * ‖f x z - f y z‖ ≤ η) →
      ‖g x - g y‖ ≤ C' * η) : ContinuousOn g K := by
  intro x₀ hx₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (|C'| + 1) := by positivity
  filter_upwards [eventually_mul_norm_sub_le hf hC hx₀ hη, self_mem_nhdsWithin] with x hx hxK
  rw [dist_eq_norm]
  refine (hg x hxK x₀ hx₀ _ hx).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self C']

/-- Terms of order zero over the closed disc that depend continuously on a parameter. -/
structure IsClosedFamily (K : Set X) (B : X → ℂ → Vec →L[ℝ] Vec) : Prop where
  mem : ∀ x ∈ K, B x ∈ closedPotentials
  continuousOn : ContinuousOn (fun x : X × ℂ => B x.1 x.2) (K ×ˢ upperHalf)
  exists_norm_le : ∃ C : ℝ, ∀ x ∈ K, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖B x z‖ ≤ C

namespace IsClosedFamily

variable {B : X → ℂ → Vec →L[ℝ] Vec}

/-- The operators of a family depend continuously on the parameter. -/
theorem continuousOn_operator (hB : IsClosedFamily K B) :
    ContinuousOn (fun x => closedOperator (B x)) K := by
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  exact continuousOn_of_mul_norm_sub_le (F := ClosedDomain →L[ℝ] ClosedCodomain) hB.continuousOn hC
    (C' := 1) fun x hx y hy η h => by
      rw [one_mul]
      exact norm_closedOperator_sub_le (hB.mem x hx) (hB.mem y hy) h

/-- Multiples of a family by numbers at most one. -/
theorem smul {Y : Type*} [TopologicalSpace Y] {L : Set Y} {g : Y → X} {a : Y → ℝ}
    (hB : IsClosedFamily K B) (hg : ContinuousOn g L) (hm : MapsTo g L K) (ha : ContinuousOn a L)
    (ha' : ∀ y ∈ L, |a y| ≤ 1) : IsClosedFamily L fun y z => a y • B (g y) z where
  mem y hy := smul_mem_closedPotentials (hB.mem _ (hm hy)) _
  continuousOn := (ha.comp continuousOn_fst fun _ h => h.1).smul
    (hB.continuousOn.comp ((hg.comp continuousOn_fst fun _ h => h.1).prodMk continuousOn_snd)
      fun _ h => ⟨hm h.1, h.2⟩)
  exists_norm_le := hB.exists_norm_le.imp fun C hC y hy z hz => by
    refine le_trans ?_ (hC _ (hm hy) z hz)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (ha' y hy))
      (by positivity)

end IsClosedFamily

/-- A term of order zero as a constant family. -/
theorem isClosedFamily_const {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials) :
    IsClosedFamily K fun _ => B := by
  obtain ⟨h1, b, hb, hbB⟩ := id hB
  obtain ⟨C, hC⟩ := exists_norm_le_of_form h1.continuousOn hb.continuousOn hbB
  exact ⟨fun _ _ => hB, h1.continuousOn.comp continuousOn_snd fun _ h => h.2, C, fun _ _ => hC⟩

end Families

/-- The border `b` frames the operator with the term of order zero `B` on the closed disc. -/
def ClosedFrames (b : Border (ℂ → Vec) (ℂ → Vec)) (B : ℂ → Vec →L[ℝ] Vec) : Prop :=
  b.IsFraming (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) closedSections closedTargets
    (discForms (Fin.elim0 : Fin 0 → ℝ))

theorem zero_mem_closedPotentials : (0 : ℂ → Vec →L[ℝ] Vec) ∈ closedPotentials :=
  ⟨contDiffOn_const, 0, contDiffOn_const, fun _ _ _ => by simp [invertForm]⟩

/-- A solution of the equation without a term of order zero is constant. -/
theorem eq_of_dbarOperator_zero {ξ : ℂ → Vec} (hξ : ξ ∈ closedSections)
    (h : dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ = 0) {z : ℂ} (hz : z ∈ upperHalf) :
    ξ z = ξ 0 := by
  obtain ⟨-, hs, hr, g, hg, -, hgξ⟩ := hξ
  obtain ⟨C, hC⟩ := exists_norm_le_of_closed hs.continuousOn hg.continuousOn fun z hz h0 =>
    (congrArg norm (hgξ z hz h0)).ge
  refine funext fun i => eq_const_of_equation (η := fun z => ξ z i) (C := C) (γ := 0)
    ((continuous_apply i).comp_continuousOn hs.continuousOn) (fun z hz => ?_) (fun s => hr s i)
    (fun z hz => by simpa using (norm_le_pi_norm _ i).trans (hC z hz)) le_rfl one_pos hz
  have hn : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hz) fun w hw => (le_of_lt hw : 0 ≤ w.im)
  have h3 := congrFun (congrFun h z) i
  rw [dbarOperator_apply _ _ (mem_of_mem_nhds hn), fderivWithin_of_mem_nhds hn] at h3
  have h4 := hasFDerivAt_pi'.1 ((hs.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt i
  refine ⟨h4.differentiableAt, ?_⟩
  rw [h4.fderiv]
  simpa using h3

/-- The real constants are framed by the coordinates of the value at `i`. -/
theorem closedFrames_standard :
    ClosedFrames ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ 0 := by
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  refine closedRealisation.isFraming_of_injective (realises_closed zero_mem_closedPotentials)
    (isFredholm_closedOperator zero_mem_closedPotentials).1 (fun j => j.elim0)
    (fun i => Submodule.subset_span ⟨Complex.I, puncturedHalf_elim0 ▸ hI,
      Complex.reCLM.comp (ContinuousLinearMap.proj i), rfl⟩) ?_ fun ξ hξ p h => ?_
  · rw [(isFredholm_closedOperator zero_mem_closedPotentials).2]
    rfl
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
    have h3 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ = 0 := by simpa using h1
    have h4 (i : Fin 3) : (ξ 0 i).re = 0 := by
      rw [← eq_of_dbarOperator_zero hξ h3 hI]
      simpa [Border.Q, Border.M, standardForms] using congrFun h2 i
    refine ⟨funext fun z => ?_, Subsingleton.elim _ _⟩
    by_cases hz : z ∈ upperHalf
    · rw [eq_of_dbarOperator_zero hξ h3 hz]
      exact funext fun i => Complex.ext (h4 i) (by simpa using hξ.2.2.1 0 i)
    · exact hξ.1 z hz

theorem HasClosedSign.unique {B : ℂ → Vec →L[ℝ] Vec} {b : Border (ℂ → Vec) (ℂ → Vec)} {s t : ℤ}
    (h : HasClosedSign B b s) (h' : HasClosedSign B b t) : s = t :=
  h.eq_sign h'

/-- The segment to zero starts at its first end. -/
theorem segment_start (B : ℂ → Vec →L[ℝ] Vec) : (fun z => (1 - (0 : ℝ)) • B z) = B :=
  funext fun z => by rw [sub_zero, one_smul]

/-- The segment to zero ends there. -/
theorem segment_end (B : ℂ → Vec →L[ℝ] Vec) : (fun z => (1 - (1 : ℝ)) • B z) = 0 :=
  funext fun z => by
    rw [sub_self]
    exact zero_smul ℝ (B z)

theorem isClosedFamily_segment {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials) :
    IsClosedFamily (Icc (0 : ℝ) 1) fun t z => (1 - t) • B z :=
  (isClosedFamily_const (K := univ) hB).smul (a := fun t : ℝ => 1 - t) (g := fun _ => (0 : ℝ))
    continuousOn_const (fun _ _ => mem_univ _) (by fun_prop) fun t ht => by
      rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith [ht.1]

/-- Every framing has a sign. -/
theorem exists_hasClosedSign {B : ℂ → Vec →L[ℝ] Vec} {b : Border (ℂ → Vec) (ℂ → Vec)}
    (hB : B ∈ closedPotentials) (hb : ClosedFrames b B) : ∃ σ : ℤˣ, HasClosedSign B b σ := by
  have hfam := isClosedFamily_segment hB
  have hR := fun t ht => realises_closed (hfam.mem t ht)
  obtain ⟨s, hs⟩ := closedRealisation.exists_transportSign hR
    (fun t ht => (isFredholm_closedOperator (hfam.mem t ht)).1) hfam.continuousOn_operator b
    ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩
  have hu := TransportSign.isUnit (fun t ht => (hR t ht).isLinearMap) hs
    (by rw [segment_start]; exact hb) (by rw [segment_end]; exact closedFrames_standard)
  exact ⟨hu.unit, by rwa [hu.unit_spec]⟩

/-- **Triangles.**  The sign along a path of operators, times that of its end, is that of its
start. -/
theorem HasClosedSign.eq_mul {B : ℝ → ℂ → Vec →L[ℝ] Vec} {b c : Border (ℂ → Vec) (ℂ → Vec)}
    {r s t : ℤ} (hs : HasClosedSign (B 0) b s) (hB : IsClosedFamily (Icc (0 : ℝ) 1) B)
    (hb : ClosedFrames b (B 0)) (hc : ClosedFrames c (B 1))
    (hr : TransportSign (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) (B t)) closedSections
      closedTargets (discForms (Fin.elim0 : Fin 0 → ℝ)) b c r) (ht : HasClosedSign (B 1) c t) :
    s = r * t := by
  have hfam : IsClosedFamily (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun p z => (1 - p.2) • B p.1 z :=
    hB.smul continuousOn_fst (fun p hp => hp.1) (by fun_prop) fun p hp => by
      rw [abs_of_nonneg (sub_nonneg.2 hp.2.2)]
      linarith [hp.2.1]
  refine closedRealisation.transportSign_eq_mul (fun p hp => realises_closed (hfam.mem p hp))
    (fun p hp => (isFredholm_closedOperator (hfam.mem p hp)).1) hfam.continuousOn_operator
    (f := b) (g := c) (h := ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩) ?_ ?_
    (fun σ _ => ?_) ?_ ht hs
  · rw [segment_start]
    exact hb
  · rw [segment_start]
    exact hc
  · rw [segment_end]
    exact closedFrames_standard
  · simp only [segment_start]
    exact hr

/-- **Families.**  The sign is constant along a path of framings. -/
theorem HasClosedSign.of_family {m n : ℕ} {B : ℝ → ℂ → Vec →L[ℝ] Vec} {ψ : ℝ → Fin m → ℂ → Vec}
    {q : ℝ → Fin n → (ℂ → Vec) → ℝ} {M : ℝ → Matrix (Fin n) (Fin m) ℝ} {C : ℝ} {s : ℤ}
    (hB : IsClosedFamily (Icc (0 : ℝ) 1) B)
    (hψ : ∀ j, ContinuousOn (fun x : ℝ × ℂ => ψ x.1 j x.2) (Icc (0 : ℝ) 1 ×ˢ upperHalf))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖ψ t j z‖ ≤ C)
    (hq : ∀ i, IsContinuousForm fun t => q t i) (hM : ContinuousOn M (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ClosedFrames ⟨m, n, ψ t, fun ξ i => q t i ξ, M t⟩ (B t))
    (h : HasClosedSign (B 0) ⟨m, n, ψ 0, fun ξ i => q 0 i ξ, M 0⟩ s) :
    HasClosedSign (B 1) ⟨m, n, ψ 1, fun ξ i => q 1 i ξ, M 1⟩ s := by
  classical
  obtain ⟨C', hC'⟩ := exists_norm_closedTgt_le
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ψ t j ∈ closedTargetSpace := fun t ht j => (hf t ht).1 j
  have hval : ∀ i, ∃ ℓ : ℝ → ClosedDomain →L[ℝ] ℝ, Continuous ℓ ∧
      ∀ t, ∀ u : closedSectionSpace, q t i u = ℓ t (closedEmb u) := fun i => by
    obtain ⟨N, z, l, hz, hql⟩ := hq i
    refine ⟨fun t => ∑ k, (l k t).comp (closedValue (z k t)), continuous_finsetSum _ fun k _ => ?_,
      fun t u => ?_⟩
    · exact (hz k).2.1.clm_comp (continuousOn_closedValue.comp_continuous (hz k).1 (hz k).2.2)
    · simp [hql, closedValue_closedEmb ((hz _).2.2 t)]
  choose ℓ hℓc hℓ using hval
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key := closedRealisation.transportSign_of_varying
    (Dt := fun t => dbarOperator Fin.elim0 (B t)) (Q := fun t ξ i => q t i ξ) (M := M)
    (ℓ := fun t i => ℓ i t)
    (eψ := fun t j => if h : ψ t j ∈ closedTargetSpace then closedRealisation.tgt ⟨_, h⟩ else 0)
    (fun t ht => realises_closed (hB.mem t ht))
    (fun t ht => (isFredholm_closedOperator (hB.mem t ht)).1) hB.continuousOn_operator hf
    (fun t ht j h => dif_pos h) (continuousOn_pi.2 fun j => ?_) (fun t _ i u => hℓ i t u)
    (continuous_pi hℓc).continuousOn hM
  · obtain ⟨σ, hσ⟩ := exists_hasClosedSign (hB.mem 1 h1) (hf 1 h1)
    rw [h.eq_mul hB (hf 0 h0) (hf 1 h1) key hσ, one_mul]
    exact hσ
  · refine continuousOn_of_mul_norm_sub_le (F := ClosedCodomain) (hψ j) (fun t ht => hC t ht j)
      (C' := C') fun t ht t' ht' η hη => ?_
    simp only [dif_pos (hmem t ht j), dif_pos (hmem t' ht' j), ← map_sub]
    exact hC' _ η hη

/-- Two framings of one operator: their signs differ by the relative sign. -/
theorem HasClosedSign.of_relSign {B : ℂ → Vec →L[ℝ] Vec} {b c : Border (ℂ → Vec) (ℂ → Vec)} {s : ℤ}
    (hs : HasClosedSign B b s) (hB : B ∈ closedPotentials) (hb : ClosedFrames b B)
    (hc : ClosedFrames c B) : HasClosedSign B c (relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B)
      closedSections closedTargets (discForms (Fin.elim0 : Fin 0 → ℝ)) c b * s) := by
  obtain ⟨σ, hσ⟩ := exists_hasClosedSign hB hc
  have hr := FarFloer.Taubes.transportSign_const (realises_closed hB).isLinearMap
    (T0 := closedTargetSpace) (Q0 := discForms (Fin.elim0 : Fin 0 → ℝ)) (b := c) (c := b) hb
  have := hσ.eq_mul (B := fun _ => B) (isClosedFamily_const hB) hc hb hr hs
  rw [this] at hσ
  exact hσ

end KnotContact

end
