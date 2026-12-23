/-
The class of a link over a region in the skein of the diagrams in the region.
-/
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.PlaneMoveWrithe
import Canon.Lemmas.Homfly.DiagramSkein.JoinedLinks
import Canon.Lemmas.Homfly.DiagramSkein.RegionReidemeister

/-!
# The class of a link in the skein of diagrams

A diagram in `U`, divided by `x v⁻¹` to the power of its writhe, has a class in the skein of the
diagrams in `U` that depends only on the link over `U` that it shows, without regard to framings.

## Main definitions and results

* `Homfly.DiagramSkein.mk_eq_of_isotopicIn`, `Homfly.DiagramSkein.mk_eq_of_isReidemeisterMove`: the
  relations for isotopies and moves.
* `Homfly.DiagramSkein.mk_eq_of_joinedOver`: diagrams of joined links.
* `Homfly.DiagramSkein.IsClassOf`, `Homfly.DiagramSkein.IsClassOf.eq`: the class of a link over `U`.
-/

open Diagram Set
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {U : Set R2} {n : ℕ} {D D' : PlaneDiagram n}

/-- An isotopy in `U` is an isotopy of the plane. -/
theorem IsotopicIn.planeIsotopic (h : IsotopicIn U D D') : D.PlaneIsotopic D' := by
  obtain ⟨ψ, σ, φ, hψ, hψ0, -, hφ, h⟩ := h
  refine ⟨σ, φ, hφ, ⟨inferInstance, inferInstance, ψ, ?_, Diffeomorph.ext hψ0,
    funext fun x => (h x.1 x.2).1⟩, fun i t => (h i t).2.symm⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hψ.contMDiff

/-- Differing in a disc is symmetric. -/
theorem DifferInDisc.symm (h : DifferInDisc U D D') : DifferInDisc U D' D := by
  obtain ⟨c, r, hc, h⟩ := h
  exact ⟨c, r, hc, fun i t => (h i t).imp Eq.symm And.symm⟩

namespace DiagramSkein

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- The projection of the combinations of diagrams onto the skein. -/
def proj (U : Set R2) (x v : Rˣ) (z : R) : (DiagramIn U →₀ R) →ₗ[R] DiagramSkein U x v z :=
  Submodule.mkQ _

/-- The class of a multiple of a diagram. -/
theorem proj_single (D : DiagramIn U) (c : R) :
    proj U x v z (Finsupp.single D c) = c • mk x v z D := by
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
  rfl

/-- The relations hold in the skein. -/
theorem proj_relator {w : DiagramIn U →₀ R} (h : w ∈ diagramRelators U x v z) :
    proj U x v z w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

/-- Diagrams that are isotopic in `U` have one class. -/
theorem mk_eq_of_isotopicIn (hD : ∀ i t, D i t ∈ U) (hD' : ∀ i t, D' i t ∈ U)
    (h : IsotopicIn U D D') : mk x v z ⟨⟨n, D⟩, hD⟩ = mk x v z ⟨⟨n, D'⟩, hD'⟩ := by
  have key := proj_relator (x := x) (v := v) (z := z)
    (Or.inl (Or.inl ⟨n, D, D', hD, hD', Or.inl h, rfl⟩))
  rwa [map_sub, sub_eq_zero, proj_single, proj_single, one_smul, one_smul] at key

/-- A move in a round disc in `U` gives the factor `x v⁻¹`, to the power of the change of the
writhe. -/
theorem mk_eq_of_isReidemeisterMove (hD : ∀ i t, D i t ∈ U) (hD' : ∀ i t, D' i t ∈ U)
    (h : D.IsReidemeisterMove D') (hU : DifferInDisc U D D') :
    mk x v z ⟨⟨n, D'⟩, hD'⟩ = (x * v⁻¹) ^ (D'.writhe - D.writhe) • mk x v z ⟨⟨n, D⟩, hD⟩ := by
  have hkink : ∀ {D D' : PlaneDiagram n} (hD : ∀ i t, D i t ∈ U) (hD' : ∀ i t, D' i t ∈ U) {c r i}
      {a b s t : ℝ}, D.AddsKink D' c r i a b s t → DifferInDisc U D D' →
      mk x v z ⟨⟨n, D'⟩, hD'⟩ = (x * v⁻¹) ^ (D'.writhe - D.writhe) • mk x v z ⟨⟨n, D⟩, hD⟩ :=
    fun {D D'} hD hD' {c r i a b s t} h hU => by
      have key := proj_relator (x := x) (v := v) (z := z)
        (Or.inl (Or.inr ⟨n, D, D', hD, hD', c, r, i, a, b, s, t, h, hU, rfl⟩))
      rw [map_sub, sub_eq_zero, proj_single, proj_single, one_smul] at key
      rw [h.writhe_eq, add_sub_cancel_left]
      exact key
  have hmove : D.IsOmega2 D' ∨ D.IsOmega3 D' → D'.writhe = D.writhe →
      mk x v z ⟨⟨n, D'⟩, hD'⟩ = (x * v⁻¹) ^ (D'.writhe - D.writhe) • mk x v z ⟨⟨n, D⟩, hD⟩ :=
    fun h hw => by
      have key := proj_relator (x := x) (v := v) (z := z)
        (Or.inl (Or.inl ⟨n, D, D', hD, hD', Or.inr ⟨h, hU⟩, rfl⟩))
      rw [map_sub, sub_eq_zero, proj_single, proj_single, one_smul, one_smul] at key
      rw [hw, sub_self, zpow_zero, one_smul]
      exact key.symm
  obtain (⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩) | h | h := h
  · exact hkink hD hD' h hU
  · rw [hkink hD' hD h hU.symm, smul_smul, ← zpow_add, sub_add_sub_cancel, sub_self, zpow_zero,
      one_smul]
  · exact hmove (Or.inl h) h.writhe_eq
  · exact hmove (Or.inr h) h.writhe_eq

/-- **Diagrams of joined links** have classes that differ by the factor `x v⁻¹`, to the power of the
difference of the writhes. -/
theorem mk_eq_of_joinedOver (hUo : IsOpen U) (hD : ∀ i t, D i t ∈ U) (hD' : ∀ i t, D' i t ∈ U)
    {K K' : Knot.Link (𝓡 3) R3 n} (h : D.IsProjectionOf K) (h' : D'.IsProjectionOf K')
    (hK : JoinedOver U K K') :
    mk x v z ⟨⟨n, D'⟩, hD'⟩ = (x * v⁻¹) ^ (D'.writhe - D.writhe) • mk x v z ⟨⟨n, D⟩, hD⟩ := by
  obtain ⟨G, hG, hin, rfl, rfl⟩ := hK
  have key := eq_of_linkFamily (φ := fun E : {D : PlaneDiagram n // ∀ i t, D i t ∈ U} =>
    (x * v⁻¹) ^ (-E.1.writhe) • mk x v z ⟨⟨n, E.1⟩, E.2⟩) hUo (fun E E' hE => ?_)
    (fun E E' hE hE' => ?_) hG (fun u _ => hin u) (D := ⟨D, hD⟩) (D' := ⟨D', hD'⟩) h h'
  · rw [zpow_neg, zpow_neg] at key
    rw [eq_comm, inv_smul_eq_iff, smul_smul, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg] at key
    exact key
  · rw [hE.planeIsotopic.writhe_eq, mk_eq_of_isotopicIn E.2 E'.2 hE]
  · rw [mk_eq_of_isReidemeisterMove E.2 E'.2 hE hE', smul_smul, ← zpow_add]
    congr 2
    ring

/-- The element `a` of the skein of diagrams is the class of the link `K` over `U`: it is a diagram
that `K` can be given over `U`, divided by `x v⁻¹` to the power of the writhe of the diagram. -/
def IsClassOf (a : DiagramSkein U x v z) (K : Knot.Link (𝓡 3) R3 n) : Prop :=
  ∃ (D : PlaneDiagram n) (hD : ∀ i t, D i t ∈ U) (K' : Knot.Link (𝓡 3) R3 n),
    D.IsProjectionOf K' ∧ JoinedOver U K K' ∧ a = (x * v⁻¹) ^ (-D.writhe) • mk x v z ⟨⟨n, D⟩, hD⟩

/-- **Joined links have one class.** -/
theorem IsClassOf.eq (hUo : IsOpen U) {a a' : DiagramSkein U x v z} {K K' : Knot.Link (𝓡 3) R3 n}
    (h : IsClassOf a K) (h' : IsClassOf a' K') (hK : JoinedOver U K K') : a = a' := by
  obtain ⟨D, hD, C, hC, hj, rfl⟩ := h
  obtain ⟨D', hD', C', hC', hj', rfl⟩ := h'
  rw [mk_eq_of_joinedOver hUo hD hD' hC hC' (hj.symm.trans (hK.trans hj')), smul_smul, ← zpow_add]
  congr 2
  ring

/-- Renumbering the curves of a link does not change the class. -/
theorem IsClassOf.reindex {a : DiagramSkein U x v z} {K : Knot.Link (𝓡 3) R3 n}
    (h : IsClassOf a K) (σ : Equiv.Perm (Fin n)) : IsClassOf a (K.reindex σ) := by
  obtain ⟨D, hD, C, hC, hj, rfl⟩ := h
  have hi : IsotopicIn U D (D.reindex σ) :=
    ⟨fun _ => Diffeomorph.refl _ _ _, σ, fun _ => id, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ => isCircleReparam_id, fun _ _ => ⟨rfl, Iff.rfl⟩⟩
  refine ⟨D.reindex σ, fun i => hD (σ i), C.reindex σ, ⟨fun i => hC.1 (σ i),
    fun i j s t e hne => hC.2 (σ i) (σ j) s t e fun h => hne ⟨σ.injective h.1, h.2⟩⟩,
    hj.reindex σ, ?_⟩
  rw [hi.planeIsotopic.writhe_eq, mk_eq_of_isotopicIn hD (fun i => hD (σ i)) hi]

end DiagramSkein

end Homfly
