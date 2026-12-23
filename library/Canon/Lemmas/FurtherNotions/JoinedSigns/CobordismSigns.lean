/-
The signs of solutions over a cobordism of links with an arc, for each of its two orientations.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits
import Canon.Lemmas.FurtherProofs.SingularSigns.SolvedSigns

/-!
# Signs of solutions over a cobordism of links

An isolated solution over a cobordism of links with an arc has one sign for each I-orientation of
the cobordism and for orientations of its limits.  An almost complex structure on the cobordism
gives the same sign by transport to complex linear operators.

## Main definition

* `SingularInstanton.CobordismData.IsReadOver`: a cobordism over an orbifold.

## Main results

* `SingularInstanton.CobordismData.IsReadOver.exists_isField_solution`: an isolated solution over
  the orbifold.
* `SingularInstanton.CobordismData.IsReadOver.joinedSigns`: **the sign of an isolated solution.**
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

/-- There is one border without unknowns and equations. -/
theorem FurtherProofs.Orbifold.setOf_level_zero {U T : Type*} :
    {b : Border U T | b.m = 0 ∧ b.n = 0} = {⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩} := by
  ext ⟨m, n, ψ, Q, M⟩
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · change m = 0 at h
    change n = 0 at h'
    subst h h'
    obtain rfl : ψ = Fin.elim0 := funext fun j => j.elim0
    obtain rfl : Q = fun _ => Fin.elim0 := funext fun u => funext fun i => i.elim0
    obtain rfl : M = 0 := Matrix.ext fun i => i.elim0
    rfl
  · rw [mem_singleton_iff.1 h]
    exact ⟨rfl, rfl⟩

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (ImaginaryForm readPath)
open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}
  {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric} {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}
  {Q : Family F Unit}

/-- **An invertible operator** is invertible with the border without unknowns and equations. -/
theorem exists_isExtension_level_zero {V : ℝ → Set ℍ[ℝ]} {G : Gram4}
    {r : ConeManifold D → ℝ × ℍ[ℝ]} (𝒮 : BordismSpaces F V G R r)
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : L.IsInvertible) :
    ∃ S, (𝒮.realisation 0).IsExtension L
      (classBorder (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border PairPath PairPath)) S ∧
        S.IsInvertible := by
  obtain ⟨S, hS⟩ := FloerAnalysis.Orientation.Realisation.exists_isExtension
    (R := 𝒮.realisation 0) (b := classBorder ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    (fun j => j.elim0) (fun i => i.elim0) L
  exact ⟨S, hS, isInvertible_of_corner (hS.corner_eq.symm ▸ hL)⟩

/-- The cobordism with the data `c` is read over the orbifold of `D`, with the slices `N₁` and `N₀`
of the two ends, and its linearised operators as those of `Q`. -/
structure IsReadOver (c : CobordismData Z a₁ a₀) (J₁ : TangentField Γ₁.link)
    (J₀ : TangentField Γ₀.link) (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀)
    (R : Gram4) (R₁ R₀ : Gram) (r₁ : N₁.Slice → ℍ[ℝ]) (r₀ : N₀.Slice → ℍ[ℝ]) (v₁ : N₁.UnitForm)
    (v₀ : N₀.UnitForm) (𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric)
    (𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric) (Q : Family F Unit) : Prop where
  isStructureOf : IsStructureOf D Z c.metric
  isCobordism : IsCobordism c.complement c.metric c.model R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)
  incoming : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁
  outgoing : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀
  isReadAt_incoming : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₁.complement R₁ r₁ 0
  isReadAt_outgoing : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₀.complement R₀ r₀ 1
  metric_eq : Q.metric () = 1
  isCylindrical : Q.IsCylindrical W
  isPathTermOf : IsPathTermOf F c.complement R c.model
    (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ())
  term_eq ⦃A A' : ConeManifold D → FormSpace⦄ : F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
    (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x

namespace IsReadOver

variable (h : c.IsReadOver J₁ J₀ W R R₁ R₀ r₁ r₀ v₁ v₀ 𝒮₁ 𝒮₀ Q)
include h

/-- The linearised operators over the orbifold are those of the cobordism. -/
theorem isReadAs_operator {A : PairPath} {a : ConeManifold D → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) :
    IsReadAs F c.complement c.metric R (fun q : ConeManifold D => (q.1, toQuaternion q.2))
      (cobordismOperator c.complement c.metric c.perturbation A) (Q.operator () a) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  exact h.isCobordism.isReadAs_operator hC h.metric_eq h.isPathTermOf ha hA

/-- The linearised operators are Dirac operators with terms over the slices. -/
theorem isDiracOver_operator {a : ConeManifold D → FormSpace} (ha : F.theory.IsField a) :
    F.IsDiracOver (fun q : ConeManifold D => q.1) (Q.operator () a) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  exact Family.exists_operator_eq_diracOperator hC h.metric_eq h.term_eq ha

variable [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]

/-- **The connection between the base points** over the orbifold. -/
theorem exists_isField_baseConnection : ∃ a, F.theory.IsField a ∧
    (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 → a q = readPath R
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (c.baseConnection - c.model) q) ∧
    QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (a₁.basepoint - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (a₀.basepoint - M₀))) a := by
  obtain ⟨a, ha, hAa, ha₁, ha₀⟩ := h.isCobordism.exists_isConnection_reference h.incoming.isSphere
    h.outgoing.isSphere h.isReadAt_incoming h.isReadAt_outgoing a₁.isAdmissible.2.2.2.2.2.2
    a₀.isAdmissible.2.2.2.2.2.2
  refine ⟨a, ha, hAa, a, 1, ha.1, .refl T a, fun k t y hk => ?_⟩
  rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
  · exact ha₁ t (by simpa [lt_neg] using hk) y
  · exact ha₀ t (by simpa using hk) y

/-- The critical points of the two ends are non-degenerate. -/
theorem isRegular_term : N₁.term.IsRegular ∧ N₀.term.IsRegular :=
  ⟨h.incoming.isSphere.isRegular h.incoming.isTermOf fun β hβ => (a₁.isAdmissible.1 β hβ).1,
    h.outgoing.isSphere.isRegular h.outgoing.isTermOf fun β hβ => (a₀.isAdmissible.1 β hβ).1⟩

/-- The terms of critical points of the two ends are invertible. -/
theorem isInvertible_limitTerm {β₁ β₀ : Form}
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    (N₁.line (.const ℝ (N₁.term.limitTerm
      (h.incoming.isSphere.isConnection_toForm hβ₁.1)))).IsInvertible ∧
    (N₀.line (.const ℝ (N₀.term.limitTerm
      (h.outgoing.isSphere.isConnection_toForm hβ₀.1)))).IsInvertible :=
  ⟨SliceDatum.isInvertible_limitLine h.isRegular_term.1
    ⟨_, (h.incoming.isSphere.isCritical_toForm_iff h.incoming.isTermOf hβ₁.1).2 hβ₁.2⟩,
    SliceDatum.isInvertible_limitLine h.isRegular_term.2
      ⟨_, (h.outgoing.isSphere.isCritical_toForm_iff h.outgoing.isTermOf hβ₀.1).2 hβ₀.2⟩⟩

variable {β₁ β₀ : Form} {A : PairPath}
  (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (hA : c.IsInstanton β₁ β₀ A)
  (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A)
include hβ₁ hβ₀ hA hA'

/-- **An isolated solution** over the orbifold. -/
theorem exists_isField_solution : ∃ a, F.theory.IsField a ∧
    (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) ∧
    QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a ∧ (Q.operator () a).IsInvertible := by
  obtain ⟨a, ha, hAa, -, X₁, X₀, hX₁, hX₀, hl⟩ := hA.exists_isSolution h.isStructureOf h.isCobordism
    h.incoming.isSphere h.outgoing.isSphere h.isReadAt_incoming h.isReadAt_outgoing
    h.incoming.isTermOf h.outgoing.isTermOf hβ₁ hβ₀
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  refine ⟨a, ha, hAa, (congrArg (fun B => QuaternionBundle.Ends.HasLimits W B a)
    (funext fun k => ?_)).mp hl, (Family.isRegular_iff ha hC).1 ((IsCobordism.bijOn_iff_isRegular
      h.isCobordism (h.isCobordism.isClock h.isReadAt_incoming h.isReadAt_outgoing) (fun k => ?_)
      h.metric_eq h.isCylindrical h.isPathTermOf h.term_eq ha hAa
      (QuaternionBundle.Ends.near_subset W _ hl)).1 hA'.2)⟩
  · rcases k with k | k
    exacts [hX₁, hX₀]
  · rcases k with k | k
    exacts [h.isRegular_term.1, h.isRegular_term.2]

variable {μ : Set (Border PairPath PairPath)}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  (hμ : μ ∈ c.orientations)
  (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
  (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
include hμ ho₁ ho₀

/-- **The sign of an isolated solution** exists and is unique, and for an almost complex structure
it is the product of those of the solution and of the connection between the base points. -/
theorem joinedSigns :
    (∃! σ, ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign c.complement c.metric c.perturbation a₁.basepoint a₀.basepoint β₁ β₀ A
        c.baseConnection {b | b.m = 0 ∧ b.n = 0} κ₁ κ₀ μ σ) ∧
    ∀ {w : F.TwoForm} {J : Gram4}, w.IsOf c.complement c.metric R
        (fun q : ConeManifold D => (q.1, toQuaternion q.2)) J →
      QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w → ∀ {σ : ℤ},
        (∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
          HasJoinedSign c.complement c.metric c.perturbation a₁.basepoint a₀.basepoint β₁ β₀ A
            c.baseConnection {b | b.m = 0 ∧ b.n = 0} κ₁ κ₀ μ σ) ↔
        ∃ s s', σ = s * s' ∧ SingularInstanton.HasProductSign c.complement c.metric c.perturbation J
            A {b | b.m = 0 ∧ b.n = 0} o₁.2 o₀.2 s ∧
          SingularInstanton.HasProductSign c.complement c.metric c.perturbation J c.baseConnection μ
            o₁.1 o₀.1 s' := by
  obtain ⟨a, ha, hAa, hl₁, hi⟩ := h.exists_isField_solution hβ₁ hβ₀ hA hA'
  obtain ⟨a', ha', hAa', hl₀⟩ := h.exists_isField_baseConnection
  obtain ⟨i₁, i₀⟩ := h.isInvertible_limitTerm hβ₁ hβ₀
  obtain ⟨𝒮⟩ := h.isCobordism.nonempty_bordismSpaces
  obtain ⟨L, hL, i⟩ := exists_isExtension_level_zero 𝒮 hi
  have hr := h.isCobordism.isClock h.isReadAt_incoming h.isReadAt_outgoing
  have hb : (cobordismSpaces c.complement c.metric).IsWeightedBorder
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ := ⟨fun j => j.elim0, fun i => i.elim0⟩
  rw [setOf_level_zero]
  exact ⟨existsUnique_hasJoinedSign hr zero_le_one h.isCobordism h.incoming h.outgoing
    h.isReadAt_incoming h.isReadAt_outgoing h.isCylindrical h.metric_eq h.isReadAs_operator
    h.isDiracOver_operator hβ₁.1 hβ₀.1 ha ha' hAa hAa' hl₁ hl₀ i₁ i₀ hb hL i ho₁ ho₀ hμ,
    fun hw hwv => hasJoinedSign_iff_hasProductSign hr zero_le_one h.isCobordism h.incoming
      h.outgoing h.isReadAt_incoming h.isReadAt_outgoing h.isCylindrical h.metric_eq
      h.isReadAs_operator h.isDiracOver_operator hβ₁.1 hβ₀.1 ha ha' hAa hAa' hl₁ hl₀ i₁ i₀ hb hL i
      ho₁ ho₀ hμ hw hwv⟩

end IsReadOver

end SingularInstanton.CobordismData
