/-
Isotopies of the base of a quotient covering and their lifts.
-/
import Canon.Topology.IsotopyClasses
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of isotopies

An isotopy of the base of a quotient covering lifts to an isotopy of the covering through
homeomorphisms that commute with the group, from a given lift of its start.

## Main definition

* `FurtherTheorems.FibredClass.equivariantHomeo Γ E`: the homeomorphisms of `E` that commute with `Γ`.

## Main results

* `FurtherTheorems.FibredClass.exists_lift_isotopy`: the lift of an isotopy.
* `FurtherTheorems.FibredClass.exists_isotopicThrough_lift`: the same for isotopic homeomorphisms.
-/

open Set Function
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

/-- The group of the homeomorphisms of `E` that commute with the action of `Γ`. -/
def equivariantHomeo (Γ E : Type*) [TopologicalSpace E] [Group Γ] [MulAction Γ E] :
    Subgroup (E ≃ₜ E) where
  carrier := {P | ∀ (γ : Γ) x, P (γ • x) = γ • P x}
  one_mem' _ _ := rfl
  mul_mem' {P Q} hP hQ γ x := (congrArg P (hQ γ x)).trans (hP γ (Q x))
  inv_mem' {P} hP γ x := P.injective <| by
    rw [hP]
    exact (P.apply_symm_apply _).trans (congrArg _ (P.apply_symm_apply x).symm)

variable {S E Γ : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {q : E → S}

/-- An equivariant lift of a homeomorphism to a quotient covering is a homeomorphism. -/
theorem exists_homeomorph_of_lift (hq : IsQuotientCoveringMap q Γ) (p : S ≃ₜ S) {P : E → E}
    (hP : Continuous P) (hPq : ∀ x, q (P x) = p (q x)) (hPΓ : ∀ (γ : Γ) x, P (γ • x) = γ • P x) :
    ∃ P' : E ≃ₜ E, ⇑P' = P := by
  have hloc : IsLocalHomeomorph P := by
    refine .of_comp ?_ hq.isCoveringMap.isLocalHomeomorph hP
    rw [show q ∘ P = p ∘ q from funext hPq]
    exact p.isLocalHomeomorph.comp hq.isCoveringMap.isLocalHomeomorph
  have hbij : Bijective P := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨γ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1
        (p.injective (by rw [← hPq, ← hPq, hxy]) : q x = q y)
      obtain ⟨U, hU, h⟩ := hq.disjoint (P y)
      obtain rfl := h γ ⟨P y, ⟨P y, mem_of_mem_nhds hU, (hPΓ γ y).symm.trans hxy⟩,
        mem_of_mem_nhds hU⟩
      exact one_smul Γ y
    · obtain ⟨x, hx⟩ := hq.surjective (p.symm (q y))
      obtain ⟨γ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1
        (show q y = q (P x) by rw [hPq, hx, p.apply_symm_apply])
      exact ⟨γ • x, hPΓ γ x⟩
  exact ⟨(Equiv.ofBijective P hbij).toHomeomorphOfContinuousOpen hP hloc.isOpenMap, rfl⟩

/-- **Lifts of isotopies.**  An isotopy of the base of a quotient covering lifts to an isotopy that
commutes with the group, from every equivariant lift of its start. -/
theorem exists_lift_isotopy (hq : IsQuotientCoveringMap q Γ) {G : unitInterval → S ≃ₜ S}
    (hG : Continuous fun z : unitInterval × S => G z.1 z.2) {P : E ≃ₜ E}
    (hP : P ∈ equivariantHomeo Γ E) (hPq : ∀ x, q (P x) = G 0 (q x)) :
    ∃ F : unitInterval → E ≃ₜ E, Continuous (fun z : unitInterval × E => F z.1 z.2) ∧ F 0 = P ∧
      (∀ t, F t ∈ equivariantHomeo Γ E) ∧ ∀ t x, q (F t x) = G t (q x) := by
  have := hq.toContinuousConstSMul
  have hcov := hq.isCoveringMap
  let F : C(unitInterval × E, E) := hcov.liftHomotopy
    ⟨fun z => G z.1 (q z.2), hG.comp (continuous_fst.prodMk (hcov.continuous.comp continuous_snd))⟩
    P fun x => (hPq x).symm
  have hF0 : ∀ x, F (0, x) = P x := hcov.liftHomotopy_zero _ _ _
  have hFq : ∀ t x, q (F (t, x)) = G t (q x) := fun t x =>
    congrFun (hcov.liftHomotopy_lifts _ _ _) (t, x)
  have hFΓ : ∀ t (γ : Γ) x, F (t, γ • x) = γ • F (t, x) := fun t γ x =>
    congrFun (hcov.eq_of_comp_eq (g₁ := fun t => F (t, γ • x)) (g₂ := fun t => γ • F (t, x))
      (by fun_prop) (by fun_prop) (funext fun t => by
        simp only [comp_apply]
        rw [hFq, hq.map_smul, hq.map_smul, hFq]) 0 (by rw [hF0, hF0, hP])) t
  choose F' hF' using fun t => exists_homeomorph_of_lift hq (G t) (P := fun x => F (t, x))
    (by fun_prop) (hFq t) (hFΓ t)
  have h : ∀ t x, F' t x = F (t, x) := fun t x => congrFun (hF' t) x
  exact ⟨F', F.continuous.congr fun z => (h z.1 z.2).symm, Homeomorph.ext fun x =>
    (h 0 x).trans (hF0 x), fun t γ x => by rw [h, h, hFΓ], fun t x => by rw [h, hFq]⟩

/-- A homeomorphism isotopic to `p` has a lift that is isotopic to a given lift of `p`. -/
theorem exists_isotopicThrough_lift (hq : IsQuotientCoveringMap q Γ) {p p' : S ≃ₜ S}
    (h : IsotopicThrough ⊤ p p') {P : E ≃ₜ E} (hP : P ∈ equivariantHomeo Γ E)
    (hPq : ∀ x, q (P x) = p (q x)) :
    ∃ P' : E ≃ₜ E, IsotopicThrough (equivariantHomeo Γ E) P P' ∧ ∀ x, q (P' x) = p' (q x) := by
  obtain ⟨G, hG0, hG1, hG⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose g _ hg using hG
  obtain ⟨F, hF, hF0, hFΓ, hFq⟩ := exists_lift_isotopy hq (G := g)
    (G.continuous.congr fun z => (hg z.1 z.2).symm) hP fun x => by rw [hPq, hg, hG0]
  exact ⟨F 1, Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hF⟩, fun x => by simp [hF0], fun x => rfl,
    fun t => ⟨F t, hFΓ t, fun x => rfl⟩⟩, fun x => by rw [hFq, hg, hG1]⟩

end FurtherTheorems.FibredClass
