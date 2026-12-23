/-
The faces that give nothing.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceValue
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.Invariance.OneLegComponent

/-!
# The faces that give nothing

Among the faces of a diagram with a leg in every component only three kinds can have a value: a
component with at least two legs, two trivalent vertices joined by one edge, and a pair of a leg
and a vertex at its edge or of two legs.

## Main results

* `Jacobi.Invariance.faceValue_eq_zero_of_three_le`
* `Jacobi.Invariance.faceValue_eq_zero_of_vertices`
* `Jacobi.Invariance.faceValue_eq_zero_of_leg_vertex`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)

section Components

variable {V L : Type*} {D : Diagram V L} {S : Finset (V ⊕ L)}

/-- A set closed under the edges contains what is linked to it. -/
theorem mem_of_linked_of_closed
    (h : ∀ x, Diagram.vertexOf x ∈ S → Diagram.vertexOf (D.pair x) ∈ S) {a b : V ⊕ L}
    (ha : a ∈ S) (hab : D.Linked a b) : b ∈ S := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨x, hx, rfl⟩ := hbc
    exact h x (hx.symm ▸ ih)

/-- A component of a diagram with a leg in every component has a leg. -/
theorem IsComponent.exists_leg (hS : IsComponent D S) (hl : D.IsLegLinked) :
    ∃ l, Sum.inr l ∈ S := by
  obtain ⟨v | l, hv⟩ := hS.2.1
  · obtain ⟨l, hl⟩ := hl v
    exact ⟨l, mem_of_linked_of_closed hS.1 hv hl⟩
  · exact ⟨l, hv⟩

/-- A component with all the legs of a diagram with a leg in every component is the diagram. -/
theorem IsComponent.eq_univ [Fintype V] [Fintype L] (hS : IsComponent D S) (hl : D.IsLegLinked)
    (hall : ∀ l, Sum.inr l ∈ S) : S = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 ?_
  rintro (v | l)
  · obtain ⟨l, hl⟩ := hl v
    exact mem_of_linked_of_closed hS.1 (hall l) hl.symm
  · exact hall l

end Components

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
  {q : (Fin s → ℝ) → ℝ} (hD : D.IsLoopFree) (hq : IsSectorWeight Γ u₀ t s q)
  (hw : ∀ F : Face t s, ∃ qA, F.HasWeight (Γ.curve u₀) q qA ∧
    ∀ c c' : Config t s, c.1 = c'.1 → qA c = qA c')
include hD hq hw

/-- The value is zero if the form is. -/
theorem faceValue_eq_zero_of_density {A : Finset (Fin t ⊕ Fin s)} (hA : 2 ≤ A.card)
    (h : ∀ F : Face t s, F.A = A → ∀ ρ, F.IsGauge (Γ.curve u₀) ρ →
      ∀ c ∈ F.domain (Γ.curve u₀), F.density V D (isEdgeDirection_edgeTails D) ρ c = 0) :
    faceValue V D q A = 0 := by
  obtain ⟨F, ρ, rfl, hρ⟩ := exists_gauged_face Γ u₀ hA
  obtain ⟨qA, hqA, -⟩ := hw F
  exact faceValue_eq_zero V hD hq F hρ hqA fun c hc => Or.inr (h F rfl ρ hρ c hc)

/-- **Only components with two legs have values among the sets of three and more vertices.** -/
theorem faceValue_eq_zero_of_three_le (hl : D.IsLegLinked) {A : Finset (Fin t ⊕ Fin s)}
    (h3 : 3 ≤ A.card)
    (hA : ¬(IsComponent D A ∧ ∃ l l', l ≠ l' ∧ Sum.inr l ∈ A ∧ Sum.inr l' ∈ A)) :
    faceValue V D q A = 0 := by
  have h2 : 2 ≤ A.card := by omega
  have hclosed : ∀ C ⊆ A, C.Nonempty → C ≠ A →
      (∀ h, Diagram.vertexOf h ∈ C → Diagram.vertexOf (D.pair h) ∈ A →
        Diagram.vertexOf (D.pair h) ∈ C) → faceValue V D q A = 0 := fun C hC hne hproper hcl =>
    faceValue_eq_zero_of_density V hD hq hw h2 fun F hF ρ hρ c hc =>
      Face.density_eq_zero_of_closed V D _ hρ hc (hF ▸ hC) hne (hF ▸ hproper) (hF ▸ hcl)
        (Or.inl (hF ▸ h3))
  set out : Fin t → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun j : Fin 3 => Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ A with hout
  by_cases htwo : ∃ i, Sum.inl i ∈ A ∧ 2 ≤ (out i).card
  · obtain ⟨i, hi, hout2⟩ := htwo
    exact faceValue_eq_zero_of_density V hD hq hw h2 fun F hF ρ hρ c hc =>
      Face.density_eq_zero_of_two_outer V D _ hρ hc (hF ▸ h3) (hF ▸ hi) (hF ▸ hout2)
  by_cases hone : ∃ i, Sum.inl i ∈ A ∧ (out i).card = 1
  · obtain ⟨i, hi, hout1⟩ := hone
    obtain ⟨F, rfl, ρ, hρ, hint⟩ :=
      exists_face_integral_eq_zero V (isEdgeDirection_edgeTails D) hD h3 hi hout1
    obtain ⟨qA, hqA, hqc⟩ := hw F
    rw [faceValue_eq V hD hq F hρ hqA (isEdgeDirection_edgeTails D), hint qA hqc]
  have hfull : ∀ i, Sum.inl i ∈ A → ∀ j : Fin 3,
      Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∈ A := fun i hi j => by
    by_contra hj
    have : 0 < (out i).card := Finset.card_pos.2 ⟨j, by simp [hout, hj]⟩
    have : ¬2 ≤ (out i).card := fun h => htwo ⟨i, hi, h⟩
    have : (out i).card ≠ 1 := fun h => hone ⟨i, hi, h⟩
    omega
  by_cases hleg : ∃ l, Sum.inr l ∈ A ∧ Diagram.vertexOf (D.pair (Sum.inr l)) ∉ A
  · obtain ⟨l, hlA, hlout⟩ := hleg
    refine hclosed {Sum.inr l} (by simpa using hlA) ⟨_, Finset.mem_singleton_self _⟩
      (fun e => by simp [← e] at h3) ?_
    rintro (⟨i, j⟩ | l') h hin <;> simp [Diagram.vertexOf] at h
    subst h
    exact absurd hin hlout
  push Not at hleg
  have hA1 : ∀ h, Diagram.vertexOf h ∈ A → Diagram.vertexOf (D.pair h) ∈ A := by
    rintro (⟨i, j⟩ | l) h
    · exact hfull i h j
    · exact hleg l h
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hcon : ∀ a ∈ A, ∀ b ∈ A, D.Linked a b
  · have hcomp : IsComponent D A := ⟨hA1, hne, hcon⟩
    obtain ⟨l, hlA⟩ := hcomp.exists_leg hl
    have honly : ∀ l', Sum.inr l' ∈ A → l' = l := fun l' hl' => by
      by_contra hne
      exact hA ⟨hcomp, l', l, hne, hl', hlA⟩
    refine faceValue_eq_zero_of_density V hD hq hw h2 fun F hF ρ hρ c hc => ?_
    obtain ⟨l', hl'⟩ := F.anchor_leg l (hF ▸ hlA)
    obtain rfl : l' = l := honly l' (hF ▸ hl' ▸ F.a_mem)
    exact Face.density_eq_zero_of_oneLeg V D _ hρ hc hl' (hF ▸ honly) (hF ▸ hA1)
  · push Not at hcon
    obtain ⟨a, ha, b, hb, hab⟩ := hcon
    refine hclosed (A.filter fun x => D.Linked a x) (Finset.filter_subset _ _)
      ⟨a, Finset.mem_filter.2 ⟨ha, Diagram.Linked.refl D a⟩⟩
      (fun e => hab (Finset.mem_filter.1 (e.symm ▸ hb : b ∈ A.filter fun x => D.Linked a x)).2) ?_
    exact fun h h1 h2 => Finset.mem_filter.2
      ⟨h2, (Finset.mem_filter.1 h1).2.trans (D.linked_pair h)⟩

/-- **Two trivalent vertices have no value unless one edge joins them.** -/
theorem faceValue_eq_zero_of_vertices {v w : Fin t} (hvw : v ≠ w)
    (h : ¬∃! i, Diagram.vertexOf (D.pair (Sum.inl (v, i))) = Sum.inl w) :
    faceValue V D q {Sum.inl v, Sum.inl w} = 0 := by
  have h2 : 2 ≤ ({Sum.inl v, Sum.inl w} : Finset (Fin t ⊕ Fin s)).card := by
    rw [Finset.card_pair (by simp [hvw])]
  refine faceValue_eq_zero_of_density V hD hq hw h2 fun F hF ρ hρ c hc => ?_
  by_cases hex : ∃ i, Diagram.vertexOf (D.pair (Sum.inl (v, i))) = Sum.inl w
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hj, hji⟩ : ∃ j, Diagram.vertexOf (D.pair (Sum.inl (v, j))) = Sum.inl w ∧ j ≠ i := by
      by_contra hn
      push Not at hn
      exact h ⟨i, hi, hn⟩
    exact Face.density_eq_zero_of_double V D _ hD (h₀ := Sum.inl (v, i)) (h₁ := Sum.inl (v, j))
      (fun e => hji (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm) rfl (hi.trans hj.symm)
  · push Not at hex
    refine Face.density_eq_zero_of_closed V D _ hρ hc (C := {Sum.inl v}) (by simp [hF])
      ⟨_, Finset.mem_singleton_self _⟩ ?_ ?_ (Or.inr ⟨v, by simp [hF]⟩)
    · intro e
      have := congrArg (Sum.inl w ∈ ·) e
      simp [hF, Ne.symm hvw] at this
    · rintro (⟨i, j⟩ | l) h1 hin <;> simp [Diagram.vertexOf] at h1
      subst h1
      rw [hF, Finset.mem_insert, Finset.mem_singleton] at hin
      exact Finset.mem_singleton.2 (hin.resolve_right (hex j))

/-- **A leg and a vertex have no value unless an edge joins them.** -/
theorem faceValue_eq_zero_of_leg_vertex {v : Fin t} {l : Fin s}
    (h : Diagram.vertexOf (D.pair (Sum.inr l)) ≠ Sum.inl v) :
    faceValue V D q {Sum.inr l, Sum.inl v} = 0 := by
  have h2 : 2 ≤ ({Sum.inr l, Sum.inl v} : Finset (Fin t ⊕ Fin s)).card := by
    rw [Finset.card_pair (by simp)]
  refine faceValue_eq_zero_of_density V hD hq hw h2 fun F hF ρ hρ c hc => ?_
  refine Face.density_eq_zero_of_closed V D _ hρ hc (C := {Sum.inr l}) (by simp [hF])
    ⟨_, Finset.mem_singleton_self _⟩ ?_ ?_ (Or.inr ⟨v, by simp [hF]⟩)
  · intro e
    have := congrArg (Sum.inl v ∈ ·) e
    simp [hF] at this
  · rintro (⟨i, j⟩ | l') h1 hin <;> simp [Diagram.vertexOf] at h1
    subst h1
    rw [hF, Finset.mem_insert, Finset.mem_singleton] at hin
    exact Finset.mem_singleton.2 (hin.resolve_right h)

end Jacobi.Invariance
