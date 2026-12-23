/-
Prescribed metrics with the cone angle `π` along a surface.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFrame

/-!
# Prescribed metrics with the cone angle `π`

A manifold with a surface of cone angle `π` and another orbifold on the same manifold are the same
where the other one has the same local equations.  So the first one has metrics which are those of
the other near a closed part of this set.

## Main definitions

* `FurtherProofs.Orbifold.ConeStructure.agreeSet C C'`: where the equations agree.
* `FurtherProofs.Orbifold.ConeStructure.stillSet C D`: where they do not depend on the time.
* `FurtherProofs.Orbifold.ConeStructure.part D q hA`: an open part as one of the orbifold.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.isLocalDiffeomorphAt_change`,
  `FurtherProofs.Orbifold.ConeManifold.isLocalDiffeomorphAt_cylinderChange`: there the orbifolds
  are the same.
* `FurtherProofs.Orbifold.MetricFrame.IsPositiveOver.exists_agreesAt`: prescribed metrics.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- The points near which two submanifolds have the same equations. -/
def ConeStructure.agreeSet (C C' : ConeStructure J M) : Set M :=
  {x | ∃ k l, x ∈ C.source k ∧ x ∈ C'.source l ∧ IsConformalAt J (C'.equation l) (C.equation k) x}

theorem ConeStructure.isOpen_agreeSet (C C' : ConeStructure J M) : IsOpen (C.agreeSet C') :=
  isOpen_iff_mem_nhds.2 fun x ⟨k, l, hk, hl, h⟩ => by
    filter_upwards [(C.isEquationSystem.isOpen k).mem_nhds hk,
      (C'.isEquationSystem.isOpen l).mem_nhds hl, h.eventually] with y h1 h2 h3
      using ⟨k, l, h1, h2, h3⟩

/-- The points near which the equations do not depend on the time. -/
def ConeStructure.stillSet (C : ConeStructure J M) (D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)) :
    Set (ℝ × M) :=
  {p | ∃ k l, p.2 ∈ C.source k ∧ p ∈ D.source l ∧
    IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation l) (C.equation k ∘ Prod.snd) p}

theorem ConeStructure.isOpen_stillSet (C : ConeStructure J M)
    (D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)) : IsOpen (C.stillSet D) :=
  isOpen_iff_mem_nhds.2 fun p ⟨k, l, hk, hl, h⟩ => by
    filter_upwards [((C.isEquationSystem.isOpen k).preimage continuous_snd).mem_nhds hk,
      (D.isEquationSystem.isOpen l).mem_nhds hl, h.eventually] with y h1 h2 h3
      using ⟨k, l, h1, h2, h3⟩

end

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {n : ℕ}

/-- An open part `A` of the manifold as a part of the orbifold. -/
def ConeStructure.part (D : ConeStructure J M) {X : Type*} [TopologicalSpace X] (q : X ≃ₜ M)
    {A : Set M} (hA : IsOpen A) : OpenPartialHomeomorph X (ConeManifold D) :=
  q.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet (X := M) A hA)

/-- Two orbifolds on a manifold have the same points. -/
def ConeManifold.change (C D : ConeStructure J M) : ConeManifold C ≃ₜ ConeManifold D :=
  Homeomorph.refl M

/-- Where the equations agree, the orbifolds are the same. -/
theorem ConeManifold.isLocalDiffeomorphAt_change {C : ConeStructure J M} {x : ConeManifold C}
    (hx : x ∈ C.agreeSet D) :
    OrbifoldSpace.IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) (ConeManifold.change C D) x := by
  obtain ⟨k, l, hk, hl, h⟩ := hx
  exact isLocalDiffeomorphAt (M := M) (M' := M) (ψ := id)
    ((Diffeomorph.refl J M ∞).isLocalDiffeomorph x) hk hl h

/-- A cylinder and an orbifold on the same manifold have the same points. -/
def ConeManifold.cylinderChange (C : ConeStructure J M)
    (D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)) : ℝ × ConeManifold C ≃ₜ ConeManifold D :=
  Homeomorph.refl (ℝ × M)

/-- Where the equations do not depend on the time, the orbifold is a cylinder. -/
theorem ConeManifold.isLocalDiffeomorphAt_cylinderChange {C : ConeStructure J M}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)} {p : ℝ × ConeManifold C} (hp : p ∈ C.stillSet D) :
    OrbifoldSpace.IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ × F)
      (ConeManifold.cylinderChange C D) p := by
  obtain ⟨k, l, hk, hl, h⟩ := hp
  exact isLocalDiffeomorphAt_prod (N := M) (M := ℝ × M) (ψ := id)
    ((Diffeomorph.refl (𝓘(ℝ, ℝ).prod J) (ℝ × M) ∞).isLocalDiffeomorph p) hk hl h

namespace MetricFrame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {S : InstantonKnot.MetricFrame J M n} {T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n}

namespace AgreesAt

variable {C C' C'' : ConeStructure J M} {U : MetricFrame 𝓘(ℝ, F) (ConeManifold C) n}
  {U' : MetricFrame 𝓘(ℝ, F) (ConeManifold C') n} {U'' : MetricFrame 𝓘(ℝ, F) (ConeManifold C'') n}
  {x : M}

theorem change_symm (h : U.AgreesAt U' (ConeManifold.change C C') x) :
    U'.AgreesAt U (ConeManifold.change C' C) x := h.symm

theorem change_trans (h : U.AgreesAt U' (ConeManifold.change C C') x)
    (h' : U'.AgreesAt U'' (ConeManifold.change C' C'') x) :
    U.AgreesAt U'' (ConeManifold.change C C'') x :=
  comp (T'' := U) (a := ConeManifold.change C C') h' h

theorem change_cylinder_trans {D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)}
    {R : MetricFrame 𝓘(ℝ, ℝ × F) (ConeManifold D) (n + 1)} {p : ℝ × M}
    (h : U.AgreesAt U' (ConeManifold.change C C') p.2)
    (h' : U'.cylinder.AgreesAt R (ConeManifold.cylinderChange C' D) p) :
    U.cylinder.AgreesAt R (ConeManifold.cylinderChange C D) p :=
  comp (T'' := U.cylinder) (a := Prod.map id (ConeManifold.change C C')) h' (h.prodMap p.1)

end AgreesAt

/-- Maps over the manifold keep the orientation. -/
theorem IsPositiveOver.isPositive_part (hT : T.IsPositiveOver S) {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {q : X' ≃ₜ M}
    (hT' : ∀ y ∈ (regular : Set (Cover I' X')), 0 < (T'.cover.derivMatrix S (q ∘ proj) y).det)
    {A : Set M} (hA : IsOpen A) (h : ∀ x, q x ∈ A →
      OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I' 𝓘(ℝ, F) q x) :
    T'.IsPositive T (D.part q hA) := by
  refine isPositive_of_over (S := S) (r := (Homeomorph.refl M : ConeManifold D ≃ₜ M)) (r' := q)
    (fun _ _ => rfl) (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hT hT'
      fun x hx => ?_
  obtain ⟨j, e, he, hj⟩ := h x hx.2
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hj ((D.part q hA).open_source.mem_nhds hx))
  exact ⟨_, (he.restrOpen hWo hxW).of_eqOn (fun y hy => (hW hy.2).2) fun y hy => (hW hy.2).1.symm⟩

/-- Frames of the same orientation are positive as well. -/
theorem IsPositiveOver.of_isPositive (hT : T.IsPositiveOver S)
    {T₁ : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n} (h : T₁.IsPositive T (.refl _)) :
    T₁.IsPositiveOver S := fun y hy => by
  let q : ConeManifold D ≃ₜ M := Homeomorph.refl M
  have hq (z : Cover 𝓘(ℝ, F) (ConeManifold D)) : MDifferentiableAt 𝓘(ℝ, F) J (q ∘ proj) z :=
    (ConeManifold.contMDiff_proj z).mdifferentiableAt (by simp)
  have h0 := T₁.derivMatrix_move S (isMatched_base y) (hq _)
  rw [move_base] at h0
  obtain ⟨e, he, h1⟩ := h (proj y) (mem_univ _)
  have h2 := he.lift_mem_source
  have h3 : q ∘ proj =ᶠ[𝓝 (lift (proj y))] (q ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds h2] with z hz using congrArg q (he.proj_apply hz).symm
  have h4 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S) (T'' := T₁.cover) (T' := T.cover)
    (hq _) ((he.contMDiffAt h2).mdifferentiableAt (by simp))
  have h5 : 0 < (T.cover.derivMatrix S (q ∘ proj) (e (lift (proj y)))).det :=
    hT _ ((he.mem_regular_iff h2).2 (lift_mem_regular_iff.2 hy))
  show 0 < (T₁.cover.derivMatrix S (q ∘ proj) y).det
  rw [h0, InstantonKnot.MetricFrame.derivMatrix_congr h3, h4, Matrix.det_mul]
  exact mul_pos (h.det_pos he h2) h5

/-- The cylinder over positive frames is positive. -/
theorem IsPositiveOver.det_cylinder_pos (hT : T.IsPositiveOver S)
    {y : Cover (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (ℝ × ConeManifold D)} (hy : y ∈ regular) :
    0 < (T.cylinder.cover.derivMatrix S.cylinder
      ((Homeomorph.refl (ℝ × M) : ℝ × ConeManifold D ≃ₜ ℝ × M) ∘ proj) y).det := by
  have h1 := InstantonKnot.MetricFrame.derivMatrix_prodMap T.cover S (p := y)
    (r := (proj : _ → ConeManifold D))
    ((ConeManifold.contMDiff_proj y.2).mdifferentiableAt (by simp))
  refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
  rw [InstantonKnot.det_cylinderTurn]
  exact hT _ hy.2

/-- **Prescribed metrics** on open parts of the orbifold.  The metric is kept where it is already
the prescribed one. -/
theorem IsPositiveOver.exists_agreesAt (hT : T.IsPositiveOver S) {κ : Type*} [Finite κ]
    {X' : κ → Type*} [∀ k, TopologicalSpace (X' k)] [∀ k, OrbifoldSpace I' (X' k)]
    {T' : ∀ k, MetricFrame I' (X' k) n} {q : ∀ k, X' k ≃ₜ M}
    (hT' : ∀ k, ∀ y ∈ (regular : Set (Cover I' (X' k))),
      0 < ((T' k).cover.derivMatrix S (q k ∘ proj) y).det)
    {A : κ → Set M} (hA : ∀ k, IsOpen (A k)) (hd : Pairwise (Function.onFun Disjoint A))
    (h : ∀ k x, q k x ∈ A k →
      OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I' 𝓘(ℝ, F) (q k) x)
    {C : κ → Set M} (hC : ∀ k, IsClosed (C k)) (hCA : ∀ k, C k ⊆ A k) {O : Set M} (hO : IsOpen O)
    (hAO : ∀ k x, q k x ∈ A k → q k x ∈ O → (T' k).AgreesAt T (q k) x) :
    ∃ T₁ : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n, T₁.IsPositiveOver S ∧
      (∀ x ∈ O, T.AgreesAt T₁ id x) ∧ ∀ k x, q k x ∈ C k → (T' k).AgreesAt T₁ (q k) x := by
  have ht (k) : (D.part (q k) (hA k)).target = A k :=
    Set.ext fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, mem_univ _⟩⟩
  obtain ⟨T₁, h1, h2, h3⟩ := exists_forall_isIdentification (D := O) (T := T) (T' := T') (C := C)
    (j := fun k => D.part (q k) (hA k)) (fun k => hT.isPositive_part (hT' k) (hA k) (h k))
    (fun i k hik => by
      simp only [Function.onFun, ht]
      exact hd hik) hC (fun k => (hCA k).trans (ht k).ge) hO
    fun k => .of_forall fun x hx => hAO k x hx.1.2 hx.2
  refine ⟨T₁, hT.of_isPositive h1, fun x hx => h2.agreesAt hx, fun k x hx => ?_⟩
  obtain ⟨W, hW, hCW, h4⟩ := h3 k
  exact h4.agreesAt ⟨⟨mem_univ _, hCA k hx⟩, hCW hx⟩

end MetricFrame

end FurtherProofs.Orbifold
