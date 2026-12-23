/-
The linearised equation on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatKernel
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.CurvatureFamily
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.SecondOrder
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticForms
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Uniqueness

/-!
# The linearised equation on four-orbifolds with a static part

On a four-orbifold with a static part let a solution have no curvature in the direction of the time,
and let flat connections be rigid off the static part.  Then the linearised equation with gauge
fixing has no solutions which decay exponentially.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.eq_zero_of_deformation_add_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

section Rigid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : X → ℍ[ℝ]}

/-- Imaginary sections with the same covariant derivative agree over rigid parts. -/
private theorem IsRigidOver.eqOn {S : Set X} (hS : F.IsRigidOver S) (hA : F.IsFlatOver S A)
     (hf : ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x)
    (hg : ∀ x ∈ S, F.IsSmoothAt g x ∧ (g x).re = 0 ∧ F.covForm A g x = a x) : EqOn f g S := by
  obtain ⟨r, hr⟩ := hS.exists_eq_const (f := fun x => f x - g x) hA fun x hx => by
    obtain ⟨hf, -, hfa⟩ := hf x hx
    obtain ⟨hg, -, hga⟩ := hg x hx
    refine ⟨(ContMDiffAt.sub hf hg).congr_of_eventuallyEq (.of_forall fun y => map_sub _ _ _),
      PiLp.ext fun k => ?_⟩
    have h1 := congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v k) (hfa.trans hga.symm)
    beta_reduce at h1
    rw [covForm_apply, covForm_apply] at h1
    have h2 : ⁅A x k, f x - g x⁆ = ⁅A x k, f x⁆ - ⁅A x k, g x⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul]
      abel
    rw [covForm_apply, MetricBundle.deriv_sub hf.isDiffAt hg.isDiffAt, h2, sub_add_sub_comm, h1,
      sub_self, PiLp.zero_apply]
  intro x hx
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) (hr x hx)
  rw [Quaternion.re_sub, (hf x hx).2.1, (hg x hx).2.1, sub_self, Quaternion.re_coe] at h1
  have h2 := hr x hx
  rwa [← h1, Quaternion.coe_zero, sub_eq_zero] at h2

end Rigid

namespace Ends.HasStaticPart

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} (h : W.HasStaticPart P.toFun Y j O K e i)
  {A a : M → FormSpace}
include h

/-- One-forms which are closed in the direction of the line almost everywhere are so everywhere. -/
private theorem covExtDeriv_zero_eq_zero (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h1 : ∀ᵐ x ∂T.volume, ∀ k : Fin 3, F.covExtDeriv A a 0 k.succ x = 0) {p : ℝ × Y.Slice}
    (hp : p ∈ j.source) (k : Fin 3) : F.covExtDeriv A a 0 k.succ (j p) = 0 := by
  obtain ⟨L, hL, hpL, hLO⟩ := exists_compact_subset h.isOpen (h.source_eq.le hp).2
  obtain ⟨θ, hθ, -, -, hc, -⟩ := h.exists_isConnection_smul hL.isClosed hLO
  have hB := hc A hA
  have hb := hc a ha
  set B : ℝ × Y.Slice → FormSpace := fun p => θ p.2 • A (j p)
  set b : ℝ × Y.Slice → FormSpace := fun p => θ p.2 • a (j p)
  have h2 (q : ℝ × Y.Slice) (hq : q.2 ∈ L) (k : Fin 3) :
      Y.bundle.cylinder.covExtDeriv B b 0 k.succ q = F.covExtDeriv A a 0 k.succ (j q) :=
    h.covExtDeriv_eq (h.mem_source (hLO hq)) ha (hθ A q.1 q.2 hq).eq_of_nhds (hθ a q.1 q.2 hq) 0 _
  have hs : Y.bundle.forms.cylinder.IsSmooth fun q => WithLp.toLp 2 fun k : Fin 3 =>
      Y.bundle.cylinder.covExtDeriv B b 0 k.succ q := by
    have h3 := ((hB.add hb).isSmooth_curvature_cylinder_zero.sub
      (hB.add (hb.const_smul (-1))).isSmooth_curvature_cylinder_zero).const_smul (2⁻¹ : ℝ)
    refine (congrArg _ (funext fun q => PiLp.ext fun k => ?_)).mp h3
    have h4 := curvature_add (hB.1.isDiffAt q) (hb.1.isDiffAt q) 0 k.succ
    have h5 := curvature_add (hB.1.isDiffAt q) ((hb.const_smul (-1)).1.isDiffAt q) 0 k.succ
    rw [covExtDeriv_smul (hb.1.isDiffAt q)] at h5
    refine (congrArg ((2⁻¹ : ℝ) • ·) (congrArg₂ (· - ·) h4 h5)).trans ?_
    simp only [Pi.smul_apply, PiLp.smul_apply, Ring.lie_def, smul_mul_smul_comm]
    module
  have h3 := MetricBundle.eqOn_of_ae_eq (F := Y.bundle.forms.cylinder)
    (isOpen_univ.prod (isOpen_interior (s := L))) (fun q _ => hs.isSmoothAt q)
    (fun q _ => MetricBundle.isSmooth_zero.isSmoothAt q) ?_ (x := p) ⟨mem_univ _, hpL⟩
  · exact (h2 p (interior_subset hpL) k).symm.trans
      (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v k) h3)
  · filter_upwards [h.isIdentification.toIsIdentification.ae_comp h1] with q hq hqL
    have hqL' := interior_subset hqL.2
    exact PiLp.ext fun k => (h2 q hqL' k).trans (hq (h.mem_source (hLO hqL')) k)

variable [T2Space M]

omit [J.Boundaryless] in
/-- One-forms which solve the linearised equation off the static part are closed there if they are
closed in the direction of the time almost everywhere. -/
private theorem covExtDeriv_eq_zero (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h1 : ∀ᵐ x ∂T.volume, ∀ k : Fin 3, F.covExtDeriv A a 0 k.succ x = 0)
    (hd : ∀ x, F.deformation A a x + P.deriv A a x = 0) {x : M} (hx : x ∉ j '' (univ ×ˢ K))
    (l m : Fin 4) : F.covExtDeriv A a l m x = 0 := by
  have hO := h.isClosed_image.isOpen_compl
  have h2 := MetricBundle.eqOn_of_ae_eq (F := F.forms.forms) hO
    (fun x _ => (isSmooth_covExtDeriv hA.1 ha.1).isSmoothAt x)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ hx
  · exact congrArg (fun v : PiLp 2 fun _ : Fin 4 => FormSpace => v l m) h2
  · filter_upwards [h1] with y hy hyK
    refine PiLp.ext fun l => PiLp.ext fun m => eq_zero_of_selfDual
      (P := fun i j => F.covExtDeriv A a i j y) (fun i j => by
        simp only [covExtDeriv, MetricBundle.extDeriv]; abel) hy (fun k => ?_) l m
    have h3 := congrArg (fun v : FormSpace => v k.succ) (hd y)
    beta_reduce at h3
    rw [P.deriv_eq_zero_of_isOpen hA ha hO (fun B hB x hx => h.term_eq_zero hB hx) hyK,
      add_zero] at h3
    exact h3

/-- **The linearised equation at a solution without curvature in the direction of the time** has no
solutions which decay exponentially, if flat connections are rigid off the static part. -/
theorem eq_zero_of_deformation_add_eq_zero [Finite κ] {μ : Type*} {Z : μ → Set M} {k : κ}
    (hZ : W.HasRigidParts j K k Z) (hA : F.IsSolution P.toFun A) (hb : ∃ C, ∀ x, ‖A x‖ ≤ C)
    {x : (N (e true)).CriticalClass} {R : ℝ} (hx : (W.toEnd (e true)).IsConstantAfter A x R)
    (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0) (ha : a ∈ W.decayingForms)
    (hd : ∀ x, F.deformation A a x + P.deriv A a x = 0) : a = 0 := by
  have hc := ha.1
  have h1 : ∀ᵐ x ∂T.volume, ∀ k : Fin 3, F.covExtDeriv A a 0 k.succ x = 0 :=
    ae_covExtDeriv_zero_eq_zero hA.isConnection hb h0 (fun x k => hA.selfDualCurvature_add k x) ha
      hd fun t => h.integral_sum_inner_eq_zero hA.isConnection h0 (W.decayingForms.smul_mem t ha)
  -- the section over the static part
  obtain ⟨f, hf⟩ : ∃ f : M → ℍ[ℝ], ∀ x ∈ j.target,
      F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x := by
    refine h.exists_covForm_eq hA.isConnection hb (R := max R 0 + 1) (fun t ht y hy => ?_)
      (fun p _ => h0 (j p)) ha fun p hp => h.covExtDeriv_zero_eq_zero hA.isConnection hc h1 hp
    obtain ⟨X, -, hX⟩ := hx
    have hε : ε (e true) = 1 := h.sign_eq true
    have h2 : max R 0 < ε (e true) * (t - ε (e true)) := by
      rw [hε]
      linarith
    have h3 := h.endAt_map true hy ((le_max_right R 0).trans_lt h2)
    rw [sub_add_cancel] at h3
    rw [← h3]
    exact congrArg (fun v : FormSpace => v 0) (hX _ (i true y) ((le_max_left R 0).trans_lt h2))
  -- the sections over the rigid parts
  have key (m : μ) : ∃ g : M → ℍ[ℝ], (∀ x ∈ Z m, F.IsSmoothAt g x ∧ (g x).re = 0 ∧
      F.covForm A g x = a x) ∧ EqOn g f (Z m ∩ j.target) := by
    have hZK : Z m ⊆ (j '' (univ ×ˢ K))ᶜ := hZ.iUnion_eq ▸ subset_iUnion Z m
    obtain ⟨g, hg⟩ := (hZ.isRigidOver m).exists_covForm_eq (h.isFlatOver hA h0 hZK) hc
      fun l n x hx => h.covExtDeriv_eq_zero hA.isConnection hc h1 hd (hZK hx) l n
    refine ⟨g, hg, fun x hx => ?_⟩
    obtain ⟨Q, -, -, hP⟩ := hZ.exists_isRigidOver m
    obtain ⟨P', hP', hxP, hPZ, -⟩ := hP x hx
    exact hP'.eqOn (h.isFlatOver hA h0 ((hPZ.trans inter_subset_left).trans hZK))
      (fun y hy => hg y (hPZ hy).1) (fun y hy => hf y (hPZ hy).2) hxP
  choose g hg hgf using key
  classical
  set u : M → ℍ[ℝ] := fun x => if x ∈ j.target then f x else
    if hx : ∃ m, x ∈ Z m then g hx.choose x else 0 with hudef
  have huf : EqOn u f j.target := fun x hx => if_pos hx
  have hug (m : μ) : EqOn u (g m) (Z m) := fun x hx => by
    by_cases hxj : x ∈ j.target
    · exact (huf hxj).trans (hgf m ⟨hx, hxj⟩).symm
    · have h2 : ∃ m, x ∈ Z m := ⟨m, hx⟩
      have h3 : h2.choose = m := by
        by_contra h3
        exact (hZ.pairwise_disjoint h3).le_bot ⟨h2.choose_spec, hx⟩
      rw [hudef]
      simp only [hxj, if_false, h2, dif_pos, h3]
  have hcongr {f : M → ℍ[ℝ]} {x : M} (hf : F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x)
      (hu : u =ᶠ[𝓝 x] f) : F.IsSmoothAt u x ∧ F.covForm A u x = a x := by
    refine ⟨hf.1.congr_of_eventuallyEq hu, (PiLp.ext fun k => ?_).trans hf.2.2⟩
    rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq hu, hu.self_of_nhds]
  have hu (x : M) : F.IsSmoothAt u x ∧ F.covForm A u x = a x := by
    by_cases hx : x ∈ j.target
    · exact hcongr (hf x hx) (huf.eventuallyEq_of_mem (j.open_target.mem_nhds hx))
    · have h2 : x ∉ j '' (univ ×ˢ K) := fun ⟨p, hp, hpx⟩ =>
        hx (hpx ▸ j.map_source (h.mem_source (h.subset hp.2)))
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hZ.iUnion_eq ▸ h2 : x ∈ ⋃ m, Z m)
      exact hcongr (hg m x hm) ((hug m).eventuallyEq_of_mem ((hZ.isRigidOver m).isOpen.mem_nhds hm))
  obtain ⟨δ, hδ, hs⟩ := ha.2
  obtain ⟨C, hC⟩ := hs 1
  have hi : Integrable a T.volume := ((W.isEndSystem.integrable_exp hδ).const_mul C).mono'
    hc.1.stronglyMeasurable.aestronglyMeasurable
      (.of_forall (exists_norm_le_of_exp (W := W) hc.1 hδ hC).1)
  have hdiv : F.covDivergence A a = 0 := by
    refine funext fun x => MetricBundle.eqOn_of_ae_eq (F := F.toMetricBundle) isOpen_univ
      (fun x _ => (isSmooth_covDivergence hA.isConnection.1 hc.1).isSmoothAt x)
      (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)
    filter_upwards [P.ae_majorant_ne_top_of_isConnection hc] with y hy _
    have h2 := congrArg (fun v : FormSpace => v 0) (hd y)
    have h3 := Perturbation.apply_deriv_eq_zero hA.isConnection hc y
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) (fun B hB => P.apply_zero y hB) hy
    exact (add_zero _).symm.trans ((congrArg (_ + ·) h3.symm).trans h2)
  exact MetricBundle.eq_zero_of_integrable (F := (F.recentre hA.isConnection.1).toMetricBundle)
    W.isEndSystem.isExhaustion hc.1 hi (fun x => (divergence_recentre hA.isConnection.1 a x).trans
      (congrFun hdiv x)) (MetricBundle.isSmooth_iff.2 fun x => (hu x).1)
    ((gradient_recentre hA.isConnection.1 u).trans (funext fun x => (hu x).2))

end Ends.HasStaticPart

end FurtherProofs.Orbifold.QuaternionBundle
