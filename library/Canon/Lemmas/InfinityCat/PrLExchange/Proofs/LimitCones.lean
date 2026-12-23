import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# Orthogonality and cones

If a map of diagrams is orthogonal to the fat slices of the opposite, families of cones with a given
apex extend along it.

## Main results

* `InfinityCat.IsOrth.exists_cone_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A C M N R W X : SSet.{u}}

/-- Families of lifts extend along a monomorphism of parameters. -/
theorem IsOrth.exists_extension_of_mono {π : R ⟶ C} {p : W ⟶ C} {i : A ⟶ W} (h : IsOrth π p i)
    (j : M ⟶ N) [Mono j] (g₁ : N ⊗ A ⟶ R) (g₂ : M ⊗ W ⟶ R) (h₁ : g₁ ≫ π = snd _ _ ≫ i ≫ p)
    (h₂ : g₂ ≫ π = snd _ _ ≫ p) (hg : j ▷ A ≫ g₁ = M ◁ i ≫ g₂) :
    ∃ g : N ⊗ W ⟶ R, N ◁ i ≫ g = g₁ ∧ j ▷ W ≫ g = g₂ ∧ g ≫ π = snd _ _ ≫ p := by
  let e := Subcomplex.toRange j
  have he : e ≫ (Subcomplex.range j).ι = j := Subcomplex.toRange_ι j
  obtain ⟨g, hg₁, hg₂, hgπ⟩ := h (Subcomplex.range j) g₁ (inv e ▷ W ≫ g₂) h₁
    (by rw [Category.assoc, h₂, whiskerRight_snd_assoc])
    ((cancel_epi (e ▷ A)).1 (by
      rw [← comp_whiskerRight_assoc, he, hg, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
        IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]))
  refine ⟨g, hg₁, ?_, hgπ⟩
  rw [← he, comp_whiskerRight_assoc, hg₂, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

/-- **Families of cones with a given apex extend along a map that is orthogonal in the
opposite.** -/
theorem IsOrth.exists_cone_extension {x : X _⦋0⦌} {i : A ⟶ W} {p : W ⟶ X}
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (opObjEquiv.symm x) : Δ[0] ⟶ X.op))
      (opFunctor.map p) (opFunctor.map i)) (j : M ⟶ N) [Mono j]
    (H₁ : (N ⊗ A) ⊗ Δ[1] ⟶ X) (H₂ : (M ⊗ W) ⊗ Δ[1] ⟶ X)
    (h₁ : ι₀ ≫ H₁ = SSet.const x) (h₁' : ι₁ ≫ H₁ = snd _ _ ≫ i ≫ p)
    (h₂ : ι₀ ≫ H₂ = SSet.const x) (h₂' : ι₁ ≫ H₂ = snd _ _ ≫ p)
    (hH : (j ▷ A) ▷ Δ[1] ≫ H₁ = (M ◁ i) ▷ Δ[1] ≫ H₂) :
    ∃ H : (N ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ H = SSet.const x ∧ ι₁ ≫ H = snd _ _ ≫ p ∧
      (N ◁ i) ▷ Δ[1] ≫ H = H₁ ∧ (j ▷ W) ▷ Δ[1] ≫ H = H₂ := by
  have key : ∀ {N W : SSet.{u}} (q : W ⟶ X) (H : (N ⊗ W) ⊗ Δ[1] ⟶ X), ι₀ ≫ H = SSet.const x →
      ι₁ ≫ H = snd _ _ ≫ q → ∃ f : N.op ⊗ W.op ⟶
        altSliceOver (SSet.yonedaEquiv.symm (opObjEquiv.symm x) : Δ[0] ⟶ X.op),
        f ▷ Δ[1] ≫ altSliceOver.cocone (opObjEquiv.symm x) =
          opTensor N W ▷ Δ[1] ≫ opCylinder (N ⊗ W) ≫ opFunctor.map H ∧
        f ≫ altSliceOver.forget _ = snd _ _ ≫ opFunctor.map q := fun {N W} q H h₀ h₁ =>
    exists_lift_of_cocone _ _
      (by
        rw [ι₀_comp_assoc, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
        rfl)
      (by
        rw [ι₁_comp_assoc, reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀, opFunctor_map_const,
          comp_const])
  obtain ⟨g₁, hg₁, hg₁'⟩ := key (i ≫ p) H₁ h₁ h₁'
  obtain ⟨g₂, hg₂, hg₂'⟩ := key p H₂ h₂ h₂'
  have : Mono (opFunctor.map j) := opEquivalence.functor.map_mono j
  obtain ⟨g, hgA, hgM, hgp⟩ := h.exists_extension_of_mono (opFunctor.map j) g₁ g₂
    (by rw [hg₁', Functor.map_comp]) hg₂' (altSliceOver.hom_ext_cocone (by
      rw [comp_whiskerRight_assoc, hg₁, comp_whiskerRight_assoc, hg₂]
      exact congrArg (fun f => opTensor M A ▷ Δ[1] ≫ opCylinder (M ⊗ A) ≫ f)
        (((Functor.map_comp _ _ _).symm.trans (congrArg opFunctor.map hH)).trans
          (Functor.map_comp _ _ _))))
  let H : (N ⊗ W) ⊗ Δ[1] ⟶ X :=
    unopCylinder (inv (opTensor N W) ▷ Δ[1] ≫ g ▷ Δ[1] ≫ altSliceOver.cocone (opObjEquiv.symm x))
  have hH' : opTensor N W ▷ Δ[1] ≫ opCylinder (N ⊗ W) ≫ opFunctor.map H =
      g ▷ Δ[1] ≫ altSliceOver.cocone (opObjEquiv.symm x) := by
    rw [opCylinder_map_unopCylinder, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have ext : ∀ {N W : SSet.{u}} {H H' : (N ⊗ W) ⊗ Δ[1] ⟶ X},
      opTensor N W ▷ Δ[1] ≫ opCylinder (N ⊗ W) ≫ opFunctor.map H =
        opTensor N W ▷ Δ[1] ≫ opCylinder (N ⊗ W) ≫ opFunctor.map H' → H = H' := fun e =>
    unopCylinder_injective ((cancel_epi _).1 e)
  refine ⟨H, opEquivalence.functor.map_injective ?_, opEquivalence.functor.map_injective ?_,
    ext ?_, ext ?_⟩
  · refine (map_ι₀_unopCylinder _).trans ?_
    rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const]
    exact (opFunctor_map_const x).symm
  · refine (map_ι₁_unopCylinder _).trans ?_
    rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hgp]
    exact (IsIso.inv_comp_eq _).2 rfl
  · refine Eq.trans ?_ hg₁
    rw [← hgA, comp_whiskerRight_assoc, ← hH', Functor.map_comp]
    rfl
  · refine Eq.trans ?_ hg₂
    rw [← hgM, comp_whiskerRight_assoc, ← hH', Functor.map_comp]
    rfl

end InfinityCat

end
