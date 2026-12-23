/-
Signs along paths of Cauchy-Riemann operators with a given end.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndRealisation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Signs along paths of operators with a given end

Terms of order zero that far out are that of one operator `top`, uniformly in a parameter, and that
depend continuously on it, give a norm continuous family of Fredholm operators.  So framings of the
ends of a path differ by a sign, which is one when they are the ends of a continuous path of
framings, and the signs of the three sides of a triangle with the corner `top` multiply.

## Main definitions

* `KnotContact.EndOperator.IsFamily`: continuous families of terms of order zero.
* `KnotContact.EndOperator.Transports`: the sign by which framings differ along a path.

## Main results

* `KnotContact.EndOperator.IsFamily.exists_transports`: the sign exists.
* `KnotContact.EndOperator.IsFamily.transports_one`: it is one along a path of framings.
* `KnotContact.EndOperator.IsFamily.eq_mul`: the signs of a triangle multiply.
-/

open Filter FloerAnalysis.Orientation Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- A continuous family of functions on the half plane that does not change far out is uniformly
continuous in the parameter. -/
theorem eventually_norm_sub_le {V : Type*} [NormedAddCommGroup V] {f : X → ℂ → V} {ρ : ℝ}
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (K ×ˢ upperHalf))
    (hfar : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → f x z = f y z) {x₀ : X} (hx₀ : x₀ ∈ K)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ x in 𝓝[K] x₀, ∀ z ∈ upperHalf, ‖f x z - f x₀ z‖ ≤ η := by
  have hk : IsCompact (upperHalf ∩ Metric.closedBall 0 ρ) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨v, hv, hvk⟩ := hk.mem_uniformity_of_prod (f := f)
    (hf.mono (prod_mono_right inter_subset_left)) hx₀ (Metric.dist_mem_uniformity hη)
  filter_upwards [hv, self_mem_nhdsWithin] with x hx hxK z hz
  rcases le_total ρ ‖z‖ with h | h
  · rw [hfar x hxK x₀ hx₀ z hz h, sub_self, norm_zero]
    exact hη.le
  · rw [← dist_eq_norm]
    exact le_of_lt (hvk x hx z ⟨hz, mem_closedBall_zero_iff.2 h⟩)

/-- A map that satisfies a Lipschitz condition for the supremum over the half plane is continuous
along a continuous family that does not change far out. -/
theorem continuousOn_of_norm_sub_le {V F : Type*} [NormedAddCommGroup V] [NormedAddCommGroup F]
    {f : X → ℂ → V} {g : X → F} {ρ C : ℝ}
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (K ×ˢ upperHalf))
    (hfar : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → f x z = f y z)
    (hg : ∀ x ∈ K, ∀ y ∈ K, ∀ η : ℝ, (∀ z ∈ upperHalf, ‖f x z - f y z‖ ≤ η) →
      ‖g x - g y‖ ≤ C * η) : ContinuousOn g K := by
  intro x₀ hx₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (|C| + 1) := by positivity
  filter_upwards [eventually_norm_sub_le hf hfar hx₀ hη, self_mem_nhdsWithin] with x hx hxK
  rw [dist_eq_norm]
  refine (hg x hxK x₀ hx₀ _ hx).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

namespace EndOperator

variable {top : EndOperator} {r : Vec} {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {B B' : X → ℂ → Vec →L[ℝ] Vec}

/-- Only the values on the half plane matter. -/
theorem potentials_congr {B B' : ℂ → Vec →L[ℝ] Vec} (h : ∀ z ∈ upperHalf, B z = B' z)
    (hB : B ∈ top.potentials) : B' ∈ top.potentials :=
  ⟨hB.1.congr fun z hz => (h z hz).symm,
    hB.2.imp fun _ hρ z hz hz' => (h z hz).symm.trans (hρ z hz hz')⟩

/-- Terms of order zero that depend continuously on a parameter in `K` and are that of `top` outside
one bounded set. -/
structure IsFamily (top : EndOperator) (K : Set X) (B : X → ℂ → Vec →L[ℝ] Vec) : Prop where
  mem : ∀ x ∈ K, B x ∈ top.potentials
  continuousOn : ContinuousOn (fun x : X × ℂ => B x.1 x.2) (K ×ˢ upperHalf)
  eq_top : ∃ ρ : ℝ, ∀ x ∈ K, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B x z = top.potential z

/-- A term of order zero as a constant family. -/
theorem isFamily_const {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ top.potentials) :
    top.IsFamily K fun _ => B :=
  ⟨fun _ _ => hB, hB.1.continuousOn.comp continuousOn_snd fun _ h => h.2,
    hB.2.imp fun _ h _ _ => h⟩

/-- A family along a continuous map of the parameters. -/
theorem IsFamily.comp {Y : Type*} [TopologicalSpace Y] {L : Set Y} {g : Y → X}
    (hB : top.IsFamily K B) (hg : ContinuousOn g L) (hm : MapsTo g L K) :
    top.IsFamily L fun y => B (g y) :=
  ⟨fun _ hy => hB.mem _ (hm hy),
    hB.continuousOn.comp ((hg.comp continuousOn_fst fun _ h => h.1).prodMk continuousOn_snd)
      fun _ h => ⟨hm h.1, h.2⟩,
    hB.eq_top.imp fun _ h _ hy => h _ (hm hy)⟩

/-- Two families joined by segments. -/
theorem IsFamily.segment {a : X → ℝ} (hB : top.IsFamily K B) (hB' : top.IsFamily K B')
    (ha : ContinuousOn a K) : top.IsFamily K fun x z => (1 - a x) • B x z + a x • B' x z := by
  obtain ⟨ρ, hρ⟩ := hB.eq_top
  obtain ⟨ρ', hρ'⟩ := hB'.eq_top
  have key : ∀ x ∈ K, ∀ z ∈ upperHalf, max ρ ρ' ≤ ‖z‖ →
      (1 - a x) • B x z + a x • B' x z = top.potential z := fun x hx z hz h => by
    rw [hρ x hx z hz ((le_max_left _ _).trans h), hρ' x hx z hz ((le_max_right _ _).trans h)]
    module
  have ha' : ContinuousOn (fun x : X × ℂ => a x.1) (K ×ˢ upperHalf) :=
    ha.comp continuousOn_fst fun _ h => h.1
  exact ⟨fun x hx => ⟨((hB.mem x hx).1.const_smul _).add ((hB'.mem x hx).1.const_smul _),
      _, key x hx⟩,
    ((continuousOn_const.sub ha').smul hB.continuousOn).add (ha'.smul hB'.continuousOn), _, key⟩

/-- The operators of a family depend continuously on the parameter. -/
theorem IsFamily.continuousOn_operator (hB : top.IsFamily K B) (R : EndRealisation top r W E) :
    ContinuousOn (fun x => R.operator (B x)) K := by
  obtain ⟨ρ, hρ⟩ := hB.eq_top
  have hfar : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → B x z = B y z :=
    fun x hx y hy z hz h => (hρ x hx z hz h).trans (hρ y hy z hz h).symm
  obtain ⟨C, hC⟩ := R.norm_operator_sub_le ρ
  exact continuousOn_of_norm_sub_le hB.continuousOn hfar fun x hx y hy =>
    hC _ (hB.mem x hx) _ (hB.mem y hy) (hfar x hx y hy)

/-- The borders `f` and `g` at the ends of the path of operators with the terms of order zero `B t`
differ by the sign `s`. -/
def Transports (top : EndOperator) (r : Vec) (B : ℝ → ℂ → Vec →L[ℝ] Vec)
    (f g : Border (ℂ → Vec) (ℂ → Vec)) (s : ℤ) : Prop :=
  TransportSign (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) (B t))
    (discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
    (discForms (Fin.elim0 : Fin 0 → ℝ)) f g s

/-- The border `f` frames the operator with the term of order zero `B`. -/
def Frames (top : EndOperator) (r : Vec) (f : Border (ℂ → Vec) (ℂ → Vec))
    (B : ℂ → Vec →L[ℝ] Vec) : Prop :=
  f.IsFraming (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B)
    (discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
    (discForms (Fin.elim0 : Fin 0 → ℝ))

variable [CompleteSpace W] [CompleteSpace E] {B B' : ℝ → ℂ → Vec →L[ℝ] Vec}
  {f g h : Border (ℂ → Vec) (ℂ → Vec)} {s t u : ℤ}

/-- Borders at the ends of a path differ by a sign. -/
theorem IsFamily.exists_transports (hB : top.IsFamily (Icc (0 : ℝ) 1) B)
    (R : EndRealisation top r W E) (f g : Border (ℂ → Vec) (ℂ → Vec)) :
    ∃ s, top.Transports r B f g s := by
  have := R.spaces.exists_transportSign (fun t ht => R.realises _ (hB.mem t ht))
    (fun t ht => R.isFredholm _ (hB.mem t ht)) (hB.continuousOn_operator R) f g
  rwa [R.coe_source, R.coe_target] at this

omit [CompleteSpace W] [CompleteSpace E] in
/-- The sign by which framings differ is `1` or `-1`. -/
theorem IsFamily.isUnit (hB : top.IsFamily (Icc (0 : ℝ) 1) B) (R : EndRealisation top r W E)
    (hf : top.Frames r f (B 0)) (hg : top.Frames r g (B 1)) (hs : top.Transports r B f g s) :
    IsUnit s := by
  simp only [Transports, Frames, ← R.coe_source, ← R.coe_target] at hf hg hs
  exact TransportSign.isUnit (fun t ht => (R.realises _ (hB.mem t ht)).isLinearMap) hs hf hg

/-- **Paths of framings** are transported with the sign one. -/
theorem IsFamily.transports_one (hB : top.IsFamily (Icc (0 : ℝ) 1) B) (R : EndRealisation top r W E)
    {m n : ℕ} {ψ : ℝ → Fin m → ℂ → Vec} {q : ℝ → Fin n → (ℂ → Vec) → ℝ}
    (hψ : ∀ j, ContinuousOn (fun x : ℝ × ℂ => ψ x.1 j x.2) (Icc 0 1 ×ˢ upperHalf))
    (hfar : ∃ ρ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → ψ t j z = ψ 0 j z)
    (hq : ∀ i, IsContinuousForm fun t => q t i)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, top.Frames r ⟨m, n, ψ t, fun ξ i => q t i ξ, 0⟩ (B t)) :
    top.Transports r B ⟨m, n, ψ 0, fun ξ i => q 0 i ξ, 0⟩ ⟨m, n, ψ 1, fun ξ i => q 1 i ξ, 0⟩ 1 := by
  classical
  obtain ⟨ρ, hρ⟩ := hfar
  obtain ⟨C, hC⟩ := R.norm_tgt_le ρ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ψ t j ∈ R.target := fun t ht j => by
    rw [← SetLike.mem_coe, R.coe_target]
    exact (hf t ht).1 j
  have hval : ∀ i, ∃ ℓ : ℝ → W →L[ℝ] ℝ, Continuous ℓ ∧
      ∀ t, ∀ u : R.source, q t i u = ℓ t (R.spaces.emb u) := fun i => by
    obtain ⟨N, z, l, hz, hql⟩ := hq i
    refine ⟨fun t => ∑ k, (l k t).comp (R.value (z k t)), continuous_finsetSum _ fun k _ => ?_,
      fun t u => ?_⟩
    · exact (hz k).2.1.clm_comp (R.continuousOn_value.comp_continuous (hz k).1 (hz k).2.2)
    · simp [hql, R.value_emb _ ((hz _).2.2 t)]
  choose ℓ hℓc hℓ using hval
  have key := R.spaces.transportSign_of_varying (Dt := fun t => dbarOperator Fin.elim0 (B t))
    (Q := fun t ξ i => q t i ξ) (M := fun _ => 0) (ℓ := fun t i => ℓ i t)
    (eψ := fun t j => if h : ψ t j ∈ R.target then R.spaces.tgt ⟨_, h⟩ else 0)
    (fun t ht => R.realises _ (hB.mem t ht)) (fun t ht => R.isFredholm _ (hB.mem t ht))
    (hB.continuousOn_operator R) (by rw [R.coe_source, R.coe_target]; exact hf)
    (fun t ht j h => dif_pos h) (continuousOn_pi.2 fun j => ?_) (fun t _ i u => hℓ i t u)
    (continuous_pi hℓc).continuousOn continuousOn_const
  · rwa [R.coe_source, R.coe_target] at key
  · have hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ →
        ψ t j z = ψ t' j z := fun t ht t' ht' z hz h =>
      (hρ t ht j z hz h).trans (hρ t' ht' j z hz h).symm
    refine continuousOn_of_norm_sub_le (hψ j) hfar (C := C) fun t ht t' ht' η hη => ?_
    simp only [dif_pos (hmem t ht j), dif_pos (hmem t' ht' j), ← map_sub]
    exact hC _ (fun z hz h => sub_eq_zero.2 (hfar t ht t' ht' z hz h)) η hη

/-- A segment starts at its first end. -/
theorem segment_zero (A A' : Vec →L[ℝ] Vec) : (1 - (0 : ℝ)) • A + (0 : ℝ) • A' = A := by
  module

/-- A segment ends at its second end. -/
theorem segment_one (A A' : Vec →L[ℝ] Vec) : (1 - (1 : ℝ)) • A + (1 : ℝ) • A' = A' := by
  module

/-- **Triangles.**  The sign along a path, times that along the segment from its end to `top`, is
the sign along the segment from its start to `top`. -/
theorem IsFamily.eq_mul (hB : top.IsFamily (Icc (0 : ℝ) 1) B) (R : EndRealisation top r W E)
    (htop : top.potential ∈ top.potentials) (hf : top.Frames r f (B 0)) (hg : top.Frames r g (B 1))
    (hh : top.Frames r h top.potential) (hs : top.Transports r B f g s)
    (ht : top.Transports r (fun t z => (1 - t) • B 1 z + t • top.potential z) g h t)
    (hu : top.Transports r (fun t z => (1 - t) • B 0 z + t • top.potential z) f h u) :
    u = s * t := by
  have e : ∀ σ τ : ℝ, dbarOperator (Fin.elim0 : Fin 0 → ℝ) (fun z =>
      (1 - max (2 * τ - 1) 0) • B (σ * min (2 * τ) 1) z + max (2 * τ - 1) 0 • top.potential z) =
        if τ ≤ 1 / 2 then dbarOperator Fin.elim0 (B (σ * (2 * τ))) else
          dbarOperator Fin.elim0 fun z =>
            (1 - (2 * τ - 1)) • B σ z + (2 * τ - 1) • top.potential z := fun σ τ => by
    split_ifs with hτ
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      simp only [segment_zero]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_one]
  have hH := (hB.comp (L := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (g := fun p : ℝ × ℝ => p.1 * min (2 * p.2) 1) (by fun_prop) fun p hp =>
      ⟨mul_nonneg hp.1.1 (le_min (by linarith [hp.2.1]) zero_le_one),
        mul_le_one₀ hp.1.2 (le_min (by linarith [hp.2.1]) zero_le_one) (min_le_right _ _)⟩).segment
    (isFamily_const htop) (a := fun p : ℝ × ℝ => max (2 * p.2 - 1) 0) (by fun_prop)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  simp only [Transports, Frames, ← R.coe_source, ← R.coe_target] at hf hg hh hs ht hu
  have hlin := fun τ hτ => (R.realises _ (hB.mem τ hτ)).isLinearMap
  have hc := FarFloer.Taubes.transportSign_const (hlin 0 h0) (b := f) hf
  rw [relSign_self hf R.source.zero_mem R.target.zero_mem (hlin 0 h0).map_zero] at hc
  have hu' := TransportSign.trans (hlin 0 h0) (by simp only [segment_zero]) hf hc hu
  have hs' := TransportSign.trans (hlin 1 h1) (by simp only [segment_zero]) hg hs ht
  rw [one_mul] at hu'
  refine R.spaces.transportSign_eq_of_square (fun p hp => R.realises _ (hH.mem p hp))
    (fun p hp => R.isFredholm _ (hH.mem p hp)) (hH.continuousOn_operator R) (f0 := f) (f1 := h)
    (fun σ _ => ?_) (fun σ _ => ?_) ?_ ?_
  · rw [e, if_pos (by norm_num)]
    simpa using hf
  · rw [e, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    simpa only [segment_one] using hh
  · exact (congrArg (TransportSign · _ _ _ f h u) (funext fun τ => by rw [e, zero_mul])).mp hu'
  · exact (congrArg (TransportSign · _ _ _ f h _) (funext fun τ => by rw [e, one_mul])).mp hs'

end EndOperator

end KnotContact

end
