/-
Open parts of an orbifold over which flat connections are rigid.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.FlatConnections

/-!
# Flat connections over open parts

Let an open part of an orbifold be the quotient of a simply connected manifold by four moves, each
of which but the identity acts on the fibre of a bundle of quaternion algebras at a point which it
keeps.  All connections which are flat over this part are gauge equivalent, irreducible and
non-degenerate there.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsFlat`: flat connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsFlatOver`: connections which are flat over a part.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTransformOver`: gauge equivalence over a part.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidOver`: parts over which flat connections are
  gauge equivalent, irreducible and non-degenerate.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_of_agreesAlong`: bundles are
  carried along embeddings with their metrics and connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsFourfold.isRigidOver`: quotients by four moves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- **A bundle is carried along an embedding** of an orbifold, with its metric and its
connection. -/
theorem QuaternionBundle.exists_isIdentification_of_agreesAlong [T2Space X']
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {k : OpenPartialHomeomorph X' X}
    (h : F'.AgreesAlong F.toMetricBundle k) (hk : k.source = univ) :
    ∃ (T₁ : MetricFrame I' X' n) (F₁ : QuaternionBundle T₁),
      F'.IsCovered F₁.toMetricBundle (.refl X') (fun _ => .refl ℝ ℍ[ℝ]) ∧
        F₁.toMetricBundle.IsIdentification F.toMetricBundle k := by
  obtain ⟨T₁, F₁, h1, h2, -⟩ := exists_isIdentification_of_restrOpen (F := F') (F' := F)
    (j := k.symm) h.symm.isPositive h.symm.isCovered isOpen_empty (by simp [hk]) isOpen_empty
    (fun x hx => absurd hx.2 (notMem_empty x)) fun x _ hx => absurd hx (notMem_empty _)
  exact ⟨T₁, F₁, h1.2, h2.symm⟩

namespace QuaternionBundle

/-- The connection `A` is flat. -/
def IsFlat (F : QuaternionBundle T) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  F.IsConnection A ∧ ∀ i j x, F.curvature A i j x = 0

/-- The connection `A` is flat over `S`. -/
def IsFlatOver (F : QuaternionBundle T) (S : Set X) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  F.IsConnection A ∧ ∀ i j, ∀ x ∈ S, F.curvature A i j x = 0

/-- Over `S` the unit section `u` carries the connection `A` to `B`. -/
def IsTransformOver (F : QuaternionBundle T) (S : Set X) (u : X → ℍ[ℝ])
    (A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ x ∈ S, F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ F.gaugeTransform u A x = B x

/-- Connections which are flat over `S` are gauge equivalent, irreducible and non-degenerate
there. -/
structure IsRigidOver (F : QuaternionBundle T) (S : Set X) : Prop where
  isOpen : IsOpen S
  nonempty : S.Nonempty
  exists_isTransformOver {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} :
    F.IsFlatOver S A → F.IsFlatOver S B → ∃ u, F.IsTransformOver S u A B
  exists_eq_const {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} : F.IsFlatOver S A →
    (∀ x ∈ S, F.IsSmoothAt f x ∧ F.covForm A f x = 0) → ∃ r : ℝ, ∀ x ∈ S, f x = r
  exists_covForm_eq {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : F.IsFlatOver S A →
    F.IsConnection a → (∀ i j, ∀ x ∈ S, F.covExtDeriv A a i j x = 0) →
      ∃ f : X → ℍ[ℝ], ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x

variable {F : QuaternionBundle T} {F₁ : QuaternionBundle T'} {k : OpenPartialHomeomorph X' X}
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [I.Boundaryless] in
theorem IsFlat.isFlatOver (hA : F.IsFlat A) (S : Set X) : F.IsFlatOver S A :=
  ⟨hA.1, fun i j x _ => hA.2 i j x⟩

variable (hk : F₁.toMetricBundle.IsIdentification F.toMetricBundle k) (hs : k.source = univ)
include hk hs

private theorem isConnection_comp (hA : F.IsConnection A) : F₁.IsConnection (A ∘ k) :=
  ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (hk.forms.isSmoothAt_comp_iff (hs ▸ mem_univ x)).2 (hA.1.isSmoothAt _), fun x i => hA.2 (k x) i⟩

private theorem isFlat_comp (hA : F.IsFlatOver k.target A) : F₁.IsFlat (A ∘ k) :=
  ⟨isConnection_comp hk hs hA.1, fun i j x => (curvature_comp hk (hs ▸ mem_univ x)
    (hA.1.1.isDiffAt _) i j).trans (hA.2 i j _ (k.map_source (hs ▸ mem_univ x)))⟩

/-- Sections over the part. -/
private theorem isSmoothAt_comp_symm {f : X' → ℍ[ℝ]} (hf : F₁.IsSmooth f) {x : X'} :
    F.IsSmoothAt (f ∘ k.symm) (k x) := by
  have hx (x : X') : x ∈ k.source := hs ▸ mem_univ x
  rw [← hk.isSmoothAt_comp_iff (hx x)]
  exact (hf.isSmoothAt x).congr_of_eventuallyEq (.of_forall fun y => congrArg f (k.left_inv (hx y)))

omit hs in
private theorem covForm_comp {f : X → ℍ[ℝ]} {x : X'} (hx : x ∈ k.source) (hf : F.IsDiffAt f (k x)) :
    F₁.covForm (A ∘ k) (f ∘ k) x = F.covForm A f (k x) :=
  PiLp.ext fun i => congrArg (· + ⁅A (k x) i, f (k x)⁆) (hk.deriv_comp hx hf i)

omit hs in
/-- The transform of a connection which is carried along an identification. -/
theorem gaugeTransform_comp_apply {u : X → ℍ[ℝ]} {x : X'} (hx : x ∈ k.source)
    (hu : F.IsDiffAt u (k x)) :
    F₁.gaugeTransform (u ∘ k) (A ∘ k) x = F.gaugeTransform u A (k x) :=
  PiLp.ext fun i => congrArg (fun p => (u (k x))⁻¹ * A (k x) i * u (k x) + (u (k x))⁻¹ * p)
    (hk.deriv_comp hx hu i)

/-- **Parts which are quotients by four moves.** -/
theorem IsFourfold.isRigidOver [SimplyConnectedSpace (Cover I' X')] {s : Finset (Move I' X')}
    {e : Move I' X'} (h : F₁.IsFourfold s e) : F.IsRigidOver k.target := by
  have hx (x : X') : x ∈ k.source := hs ▸ mem_univ x
  have hc (f : X' → ℍ[ℝ]) : (f ∘ k.symm) ∘ k = f := funext fun y => congrArg f (k.left_inv (hx y))
  refine ⟨k.open_target, ?_, fun {A B} hA hB => ?_, fun {A f} hA hf => ?_,
    fun {A a} hA ha hd => ?_⟩
  · obtain ⟨y⟩ : Nonempty (Cover I' X') := inferInstance
    exact ⟨_, k.map_source (hx (proj y))⟩
  · obtain ⟨u, hu, hAB⟩ := h.isGaugeEquivalent (isFlat_comp hk hs hA).1 (isFlat_comp hk hs hA).2
      (isFlat_comp hk hs hB).1 (isFlat_comp hk hs hB).2
    refine ⟨u ∘ k.symm, fun x hx' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := k.image_source_eq_target ▸ hx'
    have h1 := isSmoothAt_comp_symm hk hs hu.1 (x := y)
    refine ⟨h1, hu.2 _, ?_⟩
    rw [← gaugeTransform_comp_apply hk hy h1.isDiffAt, hc]
    exact congrFun hAB y
  · obtain ⟨r, hr⟩ := h.exists_eq_const (isFlat_comp hk hs hA).1 (isFlat_comp hk hs hA).2
      (f := f ∘ k) (MetricBundle.isSmooth_iff.2 fun x =>
        (hk.isSmoothAt_comp_iff (hx x)).2 (hf _ (k.map_source (hx x))).1)
      (funext fun x => (covForm_comp hk (hx x) (hf _ (k.map_source (hx x))).1.isDiffAt).trans
        (hf _ (k.map_source (hx x))).2)
    refine ⟨r, fun x hx => ?_⟩
    rw [← k.right_inv hx]
    exact hr _
  · obtain ⟨f, hf, hf0, hfa⟩ := h.exists_covForm_eq (isFlat_comp hk hs hA).1
      (isFlat_comp hk hs hA).2 (isConnection_comp hk hs ha) fun i j x =>
        (congrArg (· + ⁅A (k x) i, a (k x) j⁆ - ⁅A (k x) j, a (k x) i⁆)
          (hk.extDeriv_comp (hx x) (ha.1.isDiffAt _) i j)).trans (hd i j _ (k.map_source (hx x)))
    refine ⟨f ∘ k.symm, fun x hx' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := k.image_source_eq_target ▸ hx'
    have h1 := isSmoothAt_comp_symm hk hs hf (x := y)
    refine ⟨h1, hf0 _, ?_⟩
    rw [← covForm_comp hk hy h1.isDiffAt, hc, hfa]
    rfl

end QuaternionBundle

end FurtherProofs.Orbifold
