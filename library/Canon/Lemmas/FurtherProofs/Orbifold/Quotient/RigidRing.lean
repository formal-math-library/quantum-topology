/-
Orbifolds which consist of two parts over which flat connections are rigid.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations

/-!
# Flat connections over two parts

Let two open parts of an orbifold meet in two open parts, and let flat connections be rigid over all
four.  Then the flat connections are irreducible and non-degenerate, and there are at most two
classes.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidRing`

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTransformOver.eq_or_eq_neg`: gauge transformations
  between flat connections are unique up to the sign.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidRing.eq_zero`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsRigidRing.exists_covForm_eq`: parallel sections and
  closed one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidRing.isGaugeEquivalent_carry`: **the two
  classes**.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : X → ℍ[ℝ]} {x : X} {S S' P N : Set X}

/-- Sections over two open parts which agree on the intersection. -/
theorem exists_eventuallyEq {V : Type*} {f g : X → V} (hS : IsOpen S) (hS' : IsOpen S')
    (h : ∀ x ∈ S ∩ S', f x = g x) :
    ∃ u : X → V, (∀ x ∈ S, u =ᶠ[𝓝 x] f) ∧ ∀ x ∈ S', u =ᶠ[𝓝 x] g := by
  classical
  refine ⟨S.piecewise f g, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hS.mem_nhds hx] with y hy using S.piecewise_eq_of_mem _ _ hy
  · filter_upwards [hS'.mem_nhds hx] with y hy
    by_cases hyS : y ∈ S
    · exact (S.piecewise_eq_of_mem _ _ hyS).trans (h y ⟨hyS, hy⟩)
    · exact S.piecewise_eq_of_notMem _ _ hyS

/-- Over a part where flat connections are irreducible, transforms are unique up to the sign. -/
theorem IsTransformOver.eq_or_eq_neg (hS : F.IsRigidOver S) (hA : F.IsFlatOver S A)
    (hu : F.IsTransformOver S u A B) (hv : F.IsTransformOver S v A B) :
    (∀ x ∈ S, u x = v x) ∨ ∀ x ∈ S, u x = -v x := by
  obtain ⟨r, hr⟩ := hS.exists_eq_const (f := fun x => u x * (v x)⁻¹) hA fun x hx => by
    obtain ⟨hu, hu1, huB⟩ := hu x hx
    obtain ⟨hv, hv1, hvB⟩ := hv x hx
    refine ⟨isSmoothAt_mul hu (isSmoothAt_inv hv (norm_ne_zero_iff.1 (by simp [hv1]))), ?_⟩
    have h1 := norm_defect_mul_inv (A := A) (B := A) hu hu1 hv hv1
    rw [huB, hvB, sub_self, norm_zero, norm_eq_zero] at h1
    refine Eq.trans (PiLp.ext fun i => ?_) h1
    rw [covForm_apply, defect_apply, Ring.lie_def, add_sub_assoc]
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact .inl fun x hx => absurd hx (notMem_empty x)
  have h1 (x : X) (hx : x ∈ S) : u x = r * v x :=
    (mul_inv_eq_iff_eq_mul₀ (norm_ne_zero_iff.1 (by simp [(hv x hx).2.1]))).1 (hr x hx)
  have h2 := congrArg norm (h1 y hy)
  rw [norm_mul, (hu y hy).2.1, (hv y hy).2.1, mul_one, Quaternion.norm_coe, eq_comm,
    Real.norm_eq_abs, abs_eq zero_le_one] at h2
  refine h2.imp (fun h2 x hx => ?_) fun h2 x hx => ?_
  · simp [h1 x hx, h2]
  · simp [h1 x hx, h2]

theorem IsTransformOver.mono {S' : Set X} (h : F.IsTransformOver S u A B) (hS : S' ⊆ S) :
    F.IsTransformOver S' u A B := fun x hx => h x (hS hx)

theorem IsTransformOver.neg (h : F.IsTransformOver S u A B) :
    F.IsTransformOver S (fun x => -u x) A B := fun x hx => by
  obtain ⟨h1, h2, h3⟩ := h x hx
  refine ⟨(ContMDiffAt.neg h1).congr_of_eventuallyEq (.of_forall fun y => map_neg _ _),
    by rwa [norm_neg], ?_⟩
  rw [← h3]
  exact gaugeTransform_neg h1.isDiffAt A

theorem IsTransformOver.inv_mul {C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hu : F.IsTransformOver S u A C) (hv : F.IsTransformOver S v A B) :
    F.IsTransformOver S (fun x => (u x)⁻¹ * v x) C B := fun x hx => by
  obtain ⟨hu, hu1, huB⟩ := hu x hx
  obtain ⟨hv, hv1, hvB⟩ := hv x hx
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have h1 := isSmoothAt_inv hu h0
  have h2 : ‖(u x)⁻¹ * v x‖ = 1 := by simp [hu1, hv1]
  refine ⟨isSmoothAt_mul h1 hv, h2, ?_⟩
  have h3 : F.defect C A (fun y => (u y)⁻¹) x = 0 := by
    refine Eq.trans (PiLp.ext fun i => ?_) (defect_gaugeTransform_inv (A := A) hu h0)
    rw [defect_apply, defect_apply, huB]
  have h4 : F.defect A B v x = 0 := by
    rw [← norm_eq_zero, ← norm_gaugeTransform_sub hv1, hvB, sub_self, norm_zero]
  rw [← sub_eq_zero, ← norm_eq_zero, norm_gaugeTransform_sub (f := fun x => (u x)⁻¹ * v x) h2,
    norm_eq_zero]
  refine PiLp.ext fun i => ?_
  rw [defect_mul_apply h1.isDiffAt hv.isDiffAt (B := A), h3, h4]
  simp

/-- Over a part where flat connections are irreducible, primitives with imaginary values are unique.
-/
theorem IsRigidOver.eq_of_covForm_eq (hS : F.IsRigidOver S) (hA : F.IsFlatOver S A) {f g : X → ℍ[ℝ]}
    {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hf : ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x)
    (hg : ∀ x ∈ S, F.IsSmoothAt g x ∧ (g x).re = 0 ∧ F.covForm A g x = a x) {x : X} (hx : x ∈ S) :
    f x = g x := by
  obtain ⟨r, hr⟩ := hS.exists_eq_const (f := fun x => f x - g x) hA fun x hx => by
    obtain ⟨h1, -, h2⟩ := hf x hx
    obtain ⟨h3, -, h4⟩ := hg x hx
    refine ⟨(ContMDiffAt.sub h1 h3).congr_of_eventuallyEq (.of_forall fun y => map_sub _ _ _),
      PiLp.ext fun i => ?_⟩
    have h5 := congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i) (h2.trans h4.symm)
    simp only [covForm_apply, Ring.lie_def] at h5 ⊢
    rw [MetricBundle.deriv_sub h1.isDiffAt h3.isDiffAt, PiLp.zero_apply, ← sub_eq_zero.2 h5]
    noncomm_ring
  have h1 := congrArg QuaternionAlgebra.re (hr x hx)
  rw [Quaternion.re_sub, (hf x hx).2.1, (hg x hx).2.1, sub_zero, Quaternion.re_coe] at h1
  rw [← sub_eq_zero, hr x hx, ← h1, Quaternion.coe_zero]

variable (F) in
/-- Over two parts whose union is the orbifold flat connections are rigid, and so are they over two
parts whose union is the intersection. -/
structure IsRigidRing (S S' P N : Set X) : Prop where
  left : F.IsRigidOver S
  right : F.IsRigidOver S'
  pos : F.IsRigidOver P
  neg : F.IsRigidOver N
  union_eq : S ∪ S' = univ
  inter_eq : S ∩ S' = P ∪ N

namespace IsRigidRing

variable (h : F.IsRigidRing S S' P N) (hA : F.IsFlat A)
include h hA

/-- There are no parallel sections with imaginary values. -/
theorem eq_zero {f : X → ℍ[ℝ]} (hf : ∀ x, F.IsSmoothAt f x) (h0 : ∀ x, (f x).re = 0)
    (hfA : F.covForm A f = 0) : f = 0 := by
  have key {S : Set X} (hS : F.IsRigidOver S) (x : X) (hx : x ∈ S) : f x = 0 := by
    obtain ⟨r, hr⟩ := hS.exists_eq_const (hA.isFlatOver S) fun x _ => ⟨hf x, congrFun hfA x⟩
    have h1 := h0 x
    rw [hr x hx, Quaternion.re_coe] at h1
    rw [hr x hx, h1, Quaternion.coe_zero]
  exact funext fun x => (h.union_eq ▸ mem_univ x : x ∈ S ∪ S').elim (key h.left x) (key h.right x)

/-- **Closed one-forms are exact.** -/
theorem exists_covForm_eq [I.Boundaryless] {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.IsConnection a) (hd : ∀ i j x, F.covExtDeriv A a i j x = 0) :
    ∃ f, F.IsSmooth f ∧ F.covForm A f = a := by
  obtain ⟨f, hf⟩ := h.left.exists_covForm_eq (hA.isFlatOver S) ha fun i j x _ => hd i j x
  obtain ⟨g, hg⟩ := h.right.exists_covForm_eq (hA.isFlatOver S') ha fun i j x _ => hd i j x
  have key {R : Set X} (hR : F.IsRigidOver R) (hRS : R ⊆ S ∩ S') (x : X) (hx : x ∈ R) :
      f x = g x :=
    hR.eq_of_covForm_eq (hA.isFlatOver R) (fun x hx => hf x (hRS hx).1)
      (fun x hx => hg x (hRS hx).2) hx
  obtain ⟨u, hu, hu'⟩ := exists_eventuallyEq (f := f) (g := g) h.left.isOpen h.right.isOpen
    fun x hx => (h.inter_eq ▸ hx : x ∈ P ∪ N).elim
      (key h.pos (h.inter_eq ▸ subset_union_left) x) (key h.neg (h.inter_eq ▸ subset_union_right) x)
  have h1 {S : Set X} {f : X → ℍ[ℝ]} (hf : ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧
      F.covForm A f x = a x) (hu : ∀ x ∈ S, u =ᶠ[𝓝 x] f) (x : X) (hx : x ∈ S) :
      F.IsSmoothAt u x ∧ F.covForm A u x = a x := by
    obtain ⟨h1, -, h2⟩ := hf x hx
    refine ⟨h1.congr_of_eventuallyEq (hu x hx), h2 ▸ PiLp.ext fun i => ?_⟩
    rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq (hu x hx),
      (hu x hx).self_of_nhds]
  have h2 (x : X) := (h.union_eq ▸ mem_univ x : x ∈ S ∪ S').elim (h1 hf hu x) (h1 hg hu' x)
  exact ⟨u, MetricBundle.isSmooth_iff.2 fun x => (h2 x).1, funext fun x => (h2 x).2⟩

omit hA in
/-- Transforms which agree on the intersection of the two parts. -/
private theorem isGaugeEquivalent [I.Boundaryless] (hu : F.IsTransformOver S u A B)
    (hv : F.IsTransformOver S' v A B) (huv : ∀ x ∈ S ∩ S', u x = v x) :
    F.IsGaugeEquivalent A B := by
  obtain ⟨w, hw, hw'⟩ := exists_eventuallyEq h.left.isOpen h.right.isOpen huv
  have h1 {S : Set X} {u : X → ℍ[ℝ]} (hu : F.IsTransformOver S u A B) (hw : ∀ x ∈ S, w =ᶠ[𝓝 x] u)
      (x : X) (hx : x ∈ S) : F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧ F.gaugeTransform w A x = B x := by
    obtain ⟨h1, h2, h3⟩ := hu x hx
    refine ⟨h1.congr_of_eventuallyEq (hw x hx), (hw x hx).self_of_nhds ▸ h2,
      h3 ▸ PiLp.ext fun i => ?_⟩
    rw [gaugeTransform_apply, gaugeTransform_apply,
      MetricBundle.deriv_congr_of_eventuallyEq (hw x hx), (hw x hx).self_of_nhds]
  have h2 (x : X) := (h.union_eq ▸ mem_univ x : x ∈ S ∪ S').elim (h1 hu hw x) (h1 hv hw' x)
  exact ⟨w, ⟨MetricBundle.isSmooth_iff.2 fun x => (h2 x).1, fun x => (h2 x).2.1⟩,
    funext fun x => (h2 x).2.2⟩

/-- **There are two classes of flat connections**, and an automorphism which is the conjugation by
sections over the two parts exchanges them if these sections differ by the sign over one part of the
intersection only. -/
theorem isGaugeEquivalent_carry [I.Boundaryless] [T2Space X] {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : F.IsTurn F U b)
    (hu : ∀ x ∈ S, F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ ∀ q, U x q = u x * q * (u x)⁻¹)
    (hv : ∀ x ∈ S', F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ ∀ q, U x q = v x * q * (v x)⁻¹)
    (hP : ∀ x ∈ P, u x = v x) (hN : ∀ x ∈ N, u x = -v x) :
    ¬F.IsGaugeEquivalent (hU.carry A) A ∧ ∀ B, F.IsFlat B →
      F.IsGaugeEquivalent B A ∨ F.IsGaugeEquivalent B (hU.carry A) := by
  have key {S : Set X} {u : X → ℍ[ℝ]} (hS : IsOpen S)
      (hu : ∀ x ∈ S, F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ ∀ q, U x q = u x * q * (u x)⁻¹) :
      F.IsTransformOver S u A (hU.carry A) := fun x hx => ⟨(hu x hx).1, (hu x hx).2.1,
    (hU.carry_eq_gaugeTransform (by filter_upwards [hS.mem_nhds hx] with y hy using hu y hy)).symm⟩
  have h1 := key h.left.isOpen hu
  have h2 := key h.right.isOpen hv
  have hPS : P ⊆ S ∩ S' := h.inter_eq ▸ subset_union_left
  have hNS : N ⊆ S ∩ S' := h.inter_eq ▸ subset_union_right
  refine ⟨fun h3 => ?_, fun B hB => ?_⟩
  · obtain ⟨w, hw, hwA⟩ := h3.symm
    have h3 (S : Set X) : F.IsTransformOver S w A (hU.carry A) := fun x _ =>
      ⟨hw.1.isSmoothAt x, hw.2 x, congrFun hwA x⟩
    obtain ⟨p, hp⟩ := h.pos.nonempty
    obtain ⟨q, hq⟩ := h.neg.nonempty
    have h4 {x : X} (h4 : w x = -w x) : False := by
      rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h4
      simpa [h4] using hw.2 x
    obtain h5 | h5 := (h3 S).eq_or_eq_neg h.left (hA.isFlatOver S) h1 <;>
      obtain h6 | h6 := (h3 S').eq_or_eq_neg h.right (hA.isFlatOver S') h2
    · exact h4 ((h5 q (hNS hq).1).trans ((hN q hq).trans (congrArg _ (h6 q (hNS hq).2).symm)))
    · exact h4 ((h5 p (hPS hp).1).trans
        ((hP p hp).trans (neg_eq_iff_eq_neg.2 (h6 p (hPS hp).2)).symm))
    · exact h4 ((h5 p (hPS hp).1).trans (congrArg _ ((hP p hp).trans (h6 p (hPS hp).2).symm)))
    · exact h4 ((h5 q (hNS hq).1).trans (congrArg _ ((hN q hq).trans (h6 q (hNS hq).2).symm)))
  · obtain ⟨f, hf⟩ := h.left.exists_isTransformOver (hA.isFlatOver S) (hB.isFlatOver S)
    obtain ⟨g, hg, hfg⟩ : ∃ g, F.IsTransformOver S' g A B ∧ ∀ x ∈ P, f x = g x := by
      obtain ⟨g, hg⟩ := h.right.exists_isTransformOver (hA.isFlatOver S') (hB.isFlatOver S')
      obtain h3 | h3 := (hf.mono (hPS.trans inter_subset_left)).eq_or_eq_neg h.pos (hA.isFlatOver P)
        (hg.mono (hPS.trans inter_subset_right))
      · exact ⟨g, hg, h3⟩
      · exact ⟨_, hg.neg, h3⟩
    obtain h3 | h3 := (hf.mono (hNS.trans inter_subset_left)).eq_or_eq_neg h.neg (hA.isFlatOver N)
        (hg.mono (hNS.trans inter_subset_right))
    · exact .inl (h.isGaugeEquivalent hf hg fun x hx =>
        (h.inter_eq ▸ hx : x ∈ P ∪ N).elim (hfg x) (h3 x)).symm
    · refine .inr (h.isGaugeEquivalent (h1.inv_mul hf) (h2.inv_mul hg) fun x hx =>
        (h.inter_eq ▸ hx : x ∈ P ∪ N).elim (fun hx => ?_) fun hx => ?_).symm
      · rw [hfg x hx, hP x hx]
      · rw [h3 x hx, hN x hx, inv_neg, neg_mul_neg]

end IsRigidRing

end FurtherProofs.Orbifold.QuaternionBundle
