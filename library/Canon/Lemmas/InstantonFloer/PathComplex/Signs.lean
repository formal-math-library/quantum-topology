/-
The signs of the orientations of the paths between two singular connections.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Reference
import Canon.Lemmas.InstantonFloer.PathComplex.Segments

/-!
# The signs of the orientations of paths

For coherent signs of the operators over the cylinder with given limits, an element of `Λ(α, β)`
consists of the framings of one sign for every path from `α` to `β`.  So `Λ(α, β)` has two elements.

## Main definition

* `SingularInstanton.AuxData.IsReadOver.pathTerm`: the terms along a path.

## Main results

* `SingularInstanton.AuxData.IsReadOver.areSigns`: the signs of the framings of a path.
* `SingularInstanton.AuxData.IsReadOver.exists_orientation_eq`: **an element of `Λ(α, β)`** has one
  sign.
* `SingularInstanton.AuxData.IsReadOver.exists_pathOrientation`: both signs occur.
* `SingularInstanton.AuxData.IsReadOver.card_pathOrientation`: `Λ(α, β)` has two elements.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.AuxData.IsReadOver

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} {α β : Form}

variable (h : a.IsReadOver J N R r v 𝒮) (hα : α ∈ configurationSpace Γ.complement a.metric M)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M)
include h hα hβ

/-- A path of singular connections over the orbifold. -/
theorem isPathOver (A : a.paths α β) : a.IsPathOver N R r A
    fun p => toForm Γ.complement R r N.bundle (extendedPath α β A p - M) :=
  ⟨A.2.2.1, h.isSphere.isEndedPath_toForm hα hβ A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2, fun _ => rfl⟩

/-- The terms along a path of singular connections. -/
def pathTerm (A : a.paths α β) : ℝ →ᵇ N.ZeroTerm :=
  finiteTimes (N.term.pathTerm (h.isPathOver hα hβ A).isEndedPath)

/-- The limits of the terms. -/
theorem tendsto_pathTerm (A : a.paths α β) : Tendsto (h.pathTerm hα hβ A) atBot
      (𝓝 (N.term.limitTerm (h.isSphere.isConnection_toForm hα))) ∧
    Tendsto (h.pathTerm hα hβ A) atTop
      (𝓝 (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))) :=
  ⟨tendsto_finiteTimes_atBot _, tendsto_finiteTimes_atTop _⟩

variable {σ : N.WeightSigns} (hσ : N.AreSmallSigns
  (N.term.limitTerm (h.isSphere.isConnection_toForm hα))
    (N.term.limitTerm (h.isSphere.isConnection_toForm hβ)) σ)
include hσ

/-- **The signs of the framings of a path.** -/
theorem areSigns (A : a.paths α β) : (cylinderData Γ.complement a.metric).AreSigns
    (linearizedOperator Γ.complement a.metric a.perturbation A)
      (𝒮.HasSign (h.pathTerm hα hβ A) σ) :=
  (h.isLine_linearizedOperator (h.isPathOver hα hβ A)).areSigns hσ (h.tendsto_pathTerm hα hβ A).1
    (h.tendsto_pathTerm hα hβ A).2

/-- Transport along the segment between two paths. -/
private theorem isTransportSign_iff (A B : a.paths α β) {b c : Border PairPath PairPath}
    {s s' τ : ℤ} (hb : (cylinderData Γ.complement a.metric).IsTestBorder b)
    (hc : (cylinderData Γ.complement a.metric).IsTestBorder c)
    (hs : 𝒮.HasSign (h.pathTerm hα hβ A) σ b s) (hs' : 𝒮.HasSign (h.pathTerm hα hβ B) σ c s') :
    (cylinderData Γ.complement a.metric).IsTransportSign (fun _ ρ => linearizedOperator
      Γ.complement a.metric a.perturbation ((1 - ρ) • A.1 + ρ • B.1)) (fun _ => b) (fun _ => c) τ ↔
        τ = s * s' :=
  h.isTransportSign_segment_iff (h.isSphere.isConnection_toForm hα)
    (h.isSphere.isConnection_toForm hβ) hσ (fun _ => h.isPathOver hα hβ A)
    (fun _ => h.isPathOver hα hβ B) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ => hb.2)
    (fun _ => hc.2) hs.hasLateSign hs'.hasLateSign

/-- **An element of `Λ(α, β)`** consists of the framings of one sign for all paths. -/
theorem exists_orientation_eq (κ : a.PathOrientation α β) : ∃ s, IsUnit s ∧ ∀ A,
    κ.orientation A = (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hα hβ A) σ) s := by
  have h1 (A : a.paths α β) := (h.areSigns hα hβ hσ A).mem_orientations_iff.1 (κ.orientation_mem A)
  choose s hs e using h1
  have h2 (A B : a.paths α β) : s A = s B := by
    obtain ⟨b, hb⟩ := (h.areSigns hα hβ hσ A).exists_isFraming (hs A)
    obtain ⟨c, hc⟩ := (h.areSigns hα hβ hσ B).exists_isFraming (hs B)
    have h3 := (h.isTransportSign_iff hα hβ hσ A B hb.1.1 hc.1.1 hb.2 hc.2).1
      (κ.isTransportSign A B b (e A ▸ hb) c (e B ▸ hc))
    linear_combination (-s B) * h3 - s A * Int.isUnit_mul_self (hs B)
  exact ⟨s ⟨_, a.endPath_mem_paths hα hβ⟩, hs _, fun B => h2 B _ ▸ e B⟩

/-- Both signs occur. -/
theorem exists_pathOrientation {s : ℤ} (hs : IsUnit s) : ∃ κ : a.PathOrientation α β, ∀ A,
    κ.orientation A = (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hα hβ A) σ) s :=
  ⟨⟨fun A => (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hα hβ A) σ) s,
    fun A => (h.areSigns hα hβ hσ A).signClass_mem hs, fun A B _ hb _ hc =>
      (h.isTransportSign_iff hα hβ hσ A B hb.1.1 hc.1.1 hb.2 hc.2).2
        (Int.isUnit_mul_self hs).symm⟩, fun _ => rfl⟩

/-- **A framing of a path** belongs to an element of `Λ(α, β)`. -/
theorem exists_mem_orientation {A : a.paths α β} {b : Border PairPath PairPath}
    (hb : (cylinderData Γ.complement a.metric).IsFraming
      (linearizedOperator Γ.complement a.metric a.perturbation A) b) :
    ∃ κ : a.PathOrientation α β, b ∈ κ.orientation A := by
  obtain ⟨s, hs, h1⟩ := (h.areSigns hα hβ hσ A).exists_sign hb
  obtain ⟨κ, hκ⟩ := h.exists_pathOrientation hα hβ hσ hs
  exact ⟨κ, hκ A ▸ ⟨hb, h1⟩⟩

/-- **An orientation of the operator of a path** belongs to exactly one element of `Λ(α, β)`. -/
theorem bijOn_orientation (A : a.paths α β) :
    BijOn (fun κ : a.PathOrientation α β => κ.orientation A) univ
      ((cylinderData Γ.complement a.metric).orientations
        (linearizedOperator Γ.complement a.metric a.perturbation A)) := by
  have hA := h.areSigns hα hβ hσ A
  refine ⟨fun κ _ => κ.orientation_mem A, fun κ _ κ' _ e => ?_, fun o ho => ?_⟩
  · obtain ⟨s, hs, h1⟩ := h.exists_orientation_eq hα hβ hσ κ
    obtain ⟨s', -, h2⟩ := h.exists_orientation_eq hα hβ hσ κ'
    obtain rfl : s = s' := (hA.signClass_eq_iff hs).1 ((h1 A).symm.trans (e.trans (h2 A)))
    have h3 : κ.orientation = κ'.orientation := funext fun B => (h1 B).trans (h2 B).symm
    cases κ
    cases κ'
    congr
  · obtain ⟨s, hs, rfl⟩ := hA.mem_orientations_iff.1 ho
    exact (h.exists_pathOrientation hα hβ hσ hs).imp fun κ hκ => ⟨trivial, hκ A⟩

/-- **The set `Λ(α, β)` has two elements.** -/
theorem card_pathOrientation : Nat.card (a.PathOrientation α β) = 2 := by
  let A : a.paths α β := ⟨_, a.endPath_mem_paths hα hβ⟩
  choose s hs hs' using fun κ => h.exists_orientation_eq hα hβ hσ κ
  have h1 {κ κ' : a.PathOrientation α β} (e : s κ = s κ') : κ = κ' := by
    have h2 : κ.orientation = κ'.orientation :=
      funext fun B => (hs' κ B).trans (e ▸ (hs' κ' B).symm)
    cases κ
    cases κ'
    congr
  have h3 {t : ℤ} (ht : IsUnit t) : ∃ κ, s κ = t := by
    obtain ⟨κ, hκ⟩ := h.exists_pathOrientation hα hβ hσ ht
    exact ⟨κ, ((h.areSigns hα hβ hσ A).signClass_eq_iff (hs κ)).1 ((hs' κ A).symm.trans (hκ A))⟩
  let e : a.PathOrientation α β ≃ ℤˣ := .ofBijective (fun κ => (hs κ).unit)
    ⟨fun κ κ' e => h1 (congrArg Units.val e), fun u =>
      (h3 u.isUnit).imp fun _ h4 => Units.ext h4⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

end SingularInstanton.AuxData.IsReadOver
