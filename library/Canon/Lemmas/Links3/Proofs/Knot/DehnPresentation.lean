import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Knot.Menasco.DehnGroup
import Canon.Published3.Knot.DehnPresentation

/-!
# Dehn's presentation by corners and by regions

The proofs present the group of a diagram by its corners, with relations that identify the corners
of one region. The official presentation has the regions themselves as generators. So the relations
of the proofs are the official ones between the regions with corners, and for a connected diagram
with a crossing, in which all regions have corners, the two groups are the same, with the same
generators and meridians.

## Main results

* `Published3.Links.DehnPresentation.normalClosure_dehnRels`
* `Published3.Links.DehnPresentation.exists_mulEquiv`
-/

open Diagram

namespace Published3.Links.DehnPresentation

open LinkDiagram (Region regionAt)

variable {D : PD} (d₀ : D.Dart)

/-- The corners of one region have one generator. -/
theorem of_eq_of_sameCycle {d d' : D.Dart} (h : (D.rotPerm * D.edgePerm).SameCycle d d') :
    Knot.DehnGroup.of D d₀ d = Knot.DehnGroup.of D d₀ d' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih ⟨n, rfl⟩).trans (Knot.DehnGroup.of_nextCorner D d₀ _).symm

/-- The element of the group of the proofs at a region. A region without corners gets `1`. -/
def regionElement : Region D → Knot.DehnGroup D d₀ :=
  Sum.elim (Quotient.lift (Knot.DehnGroup.of D d₀) fun _ _ => of_eq_of_sameCycle d₀) 1

/-- These elements satisfy the official relations. -/
theorem lift_regionElement {w : FreeGroup (Region D)}
    (hw : w ∈ Dehn.relators D (regionAt D d₀)) : FreeGroup.lift (regionElement d₀) w = 1 := by
  rcases hw with rfl | ⟨d, hd, rfl⟩
  · rw [FreeGroup.lift_apply_of]
    exact Knot.DehnGroup.of_base D d₀
  · have h := Knot.DehnGroup.of_crossing D d₀ hd
    rw [D.rot_rot, Knot.DehnGroup.meridian, Knot.DehnGroup.meridian, ← mul_assoc] at h
    simp only [Dehn.relator, map_mul, map_inv, FreeGroup.lift_apply_of]
    exact h

/-- The relations of the proofs hold in the official group. -/
theorem map_mem_normalClosure {w : FreeGroup D.Dart} (hw : w ∈ Knot.dehnRels D d₀) :
    FreeGroup.map (regionAt D) w ∈ Subgroup.normalClosure (Dehn.relators D (regionAt D d₀)) := by
  rcases hw with (⟨d, rfl⟩ | rfl) | ⟨d, hd, rfl⟩
  · have h : regionAt D (D.nextCorner d) = regionAt D d :=
      congrArg Sum.inl (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩))
    simp only [map_mul, map_inv, FreeGroup.map.of, h, mul_inv_cancel]
    exact one_mem _
  · exact Subgroup.subset_normalClosure (Or.inl FreeGroup.map.of)
  · refine Subgroup.subset_normalClosure (Or.inr ⟨d, hd, ?_⟩)
    simp only [map_mul, map_inv, FreeGroup.map.of, D.rot_rot]
    rfl

/-- **The relations** of the proofs are the official ones, between the regions that have corners. -/
theorem normalClosure_dehnRels : Subgroup.normalClosure (Knot.dehnRels D d₀) =
    (Subgroup.normalClosure (Dehn.relators D (regionAt D d₀))).comap
      (FreeGroup.map (regionAt D)) := by
  refine le_antisymm (Subgroup.normalClosure_le_normal fun w => map_mem_normalClosure d₀)
    fun w hw => ?_
  have h : Subgroup.normalClosure (Dehn.relators D (regionAt D d₀)) ≤
      (FreeGroup.lift (regionElement d₀)).ker :=
    Subgroup.normalClosure_le_normal fun w => lift_regionElement d₀
  have h' : (FreeGroup.lift (regionElement d₀)).comp (FreeGroup.map (regionAt D)) =
      PresentedGroup.mk (Knot.dehnRels D d₀) := FreeGroup.ext_hom _ _ fun d => by
    rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  exact PresentedGroup.mk_eq_one_iff.1 ((DFunLike.congr_fun h' w).symm.trans (h hw))

/-- **The two groups agree**, with their generators and meridians, for every connected diagram with
a crossing. -/
theorem exists_mulEquiv (hD : D.IsConnected) :
    ∃ φ : Knot.DehnGroup D d₀ ≃* Dehn.KnotGroup hD (regionAt D d₀),
      (∀ d, φ (Knot.DehnGroup.of D d₀ d) = Dehn.generator hD (regionAt D d₀) (regionAt D d)) ∧
        ∀ d, φ (Knot.DehnGroup.meridian D d₀ d) = Dehn.meridian hD (regionAt D d₀) d := by
  have h : D.loops = 0 := (hD.resolve_left fun h => (Fin.cast h.1 d₀.1).elim0).1
  let f : Knot.DehnGroup D d₀ →* Dehn.KnotGroup hD (regionAt D d₀) :=
    QuotientGroup.map _ _ (FreeGroup.map (regionAt D)) (normalClosure_dehnRels d₀).le
  let g : Dehn.KnotGroup hD (regionAt D d₀) →* Knot.DehnGroup D d₀ :=
    PresentedGroup.toGroup (f := regionElement d₀) fun w => lift_regionElement d₀
  have hf : ∀ d, f (Knot.DehnGroup.of D d₀ d) =
      Dehn.generator hD (regionAt D d₀) (regionAt D d) := fun d => congrArg _ FreeGroup.map.of
  have hg : ∀ r, g (Dehn.generator hD (regionAt D d₀) r) = regionElement d₀ r :=
    fun d => PresentedGroup.toGroup.of _
  have hgf : g.comp f = MonoidHom.id _ :=
    PresentedGroup.ext fun d => (congrArg g (hf d)).trans (hg _)
  have hfg : f.comp g = MonoidHom.id _ :=
    PresentedGroup.ext fun r => (congrArg f (hg r)).trans <| by
      rcases r with q | ⟨l, -⟩
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        exact hf d
      · exact (Fin.cast h l).elim0
  refine ⟨f.toMulEquiv g hgf hfg, hf, fun d => ?_⟩
  exact (map_mul f _ _).trans (congrArg₂ (· * ·) (hf d) ((map_inv f _).trans (congrArg _ (hf _))))

end Published3.Links.DehnPresentation
