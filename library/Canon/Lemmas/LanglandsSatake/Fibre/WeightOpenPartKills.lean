/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutPullback
import Canon.Lemmas.LanglandsSatake.Fibre.WeightDescent

/-!
# Fibres of a family supported on its open part

A class of a family over an open part `D` which there is, followed by an iso of the module, a sum
of Gysin images of classes supported off `W` restricts to a slice as classes that die on every
closed subset of the slice whose points in the zeros of the slice lie off the images of the
complement of `W`. The points of `D` off these images form an open.

## Main results

* `LanglandsSatake.isZero_stalkAb_sliceImage_of_mem_basicOpen`: a slice has its zeros as support.
* `LanglandsSatake.gradedComp_mem_classesOutside`: sums of Gysin images of supported classes.
* `LanglandsSatake.comp_comp_eq_zero_of_openPart`: the restriction to a slice.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard sectionsAlgebra
  stalkFunctionModule

/-- **Sums of Gysin images of classes outside `W` are outside the opens `G` moves it to.** -/
theorem gradedComp_mem_classesOutside {X Y : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {W : Opens X} {U : Opens Y}
    (hG : ∀ M, (∀ x ∈ W, IsZero ((SheafOfModules.stalkAb R x).obj M)) →
      ∀ y ∈ U, IsZero ((SheafOfModules.stalkAb S y).obj (G.obj M)))
    {O : SheafOfModules.{u} S} {O₁ M : SheafOfModules.{u} R}
    (γ : ∀ d, Ext O (G.obj O₁) d) (z : ∀ i, Ext O₁ M i)
    (hz : ∀ i, z i ∈ classesOutside W O₁ M i) (n : ℕ) :
    gradedComp γ (gradedMap G z) n ∈ classesOutside U O (G.obj M) n := by
  rw [gradedComp_eq]
  refine AddSubgroup.sum_mem _ fun p hp => ?_
  have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [compIn, dif_pos hpn]
  have hγ : γ p.1 ∈ classesOutside (⊥ : Opens Y) O (G.obj O₁) p.1 :=
    ⟨_, (γ p.1).hom, 𝟙 _, supportOutside_of_isZero_stalkAb_homology (R := S) (U := ⊥)
      fun _ _ hy => hy.elim, Category.comp_id _⟩
  exact factorsOutside_comp hpn hγ (factorsOutside_mapExactFunctor G hG (hz p.2)) le_sup_right

variable {k : Type u} [Field k] [CharZero k]

section Support

variable {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] (p : Z ⟶ X)
  (s : Γ(Z.left, ⊤))

omit [Smooth X.hom] in
/-- **A slice has no stalks where its function is invertible.** -/
theorem isZero_stalkAb_sliceImage_of_mem_basicOpen
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) {y : Z.left}
    (hy : y ∈ Z.left.basicOpen s) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) := by
  let η := (SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).map (localFunctionsUnit s)
  have : IsIso η := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_stalkAb_map_localFunctionsUnit s hy)
  have hc : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      (localQuotient s)) :=
    IsZero.of_iso (isZero_cokernel_of_epi η)
      (PreservesCokernel.iso (SheafOfModules.stalkAb (differentialOperatorSheaf Z) y)
        (localFunctionsUnit s))
  have : Subsingleton (StalkModule Z (localQuotient s) y) :=
    AddCommGrpCat.subsingleton_of_isZero hc
  have : Subsingleton (TensorProduct (Z.left.presheaf.stalk y)
      (StalkModule Z ((modulePullback p).obj N) y)
      (StalkModule Z (localQuotient s) y)) :=
    subsingleton_of_forall_eq 0 fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  have : Subsingleton ↑((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) :=
    (tensorStalkEquiv ((modulePullback p).obj N) (localQuotient s) y
      ).toEquiv.symm.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Support

section Fibre

variable {T V X : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth V.hom] [Smooth X.hom]
  {D : T.left.Opens} (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W)) (j : V ⟶ T)
  [IsOpenImmersion j.left] (hj : j.left.opensRange = D) (p : T ⟶ X) (s : Γ(T.left, ⊤))
  [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  {L K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] (c : Ext L K 1)
  {L' : SheafOfModules.{u} (differentialOperatorSheaf V)} (φ : (restrictDModules j).obj L ≅ L')

include hD hj hK in
/-- **A class which on `D` is supported off `U'` restricts to the slice as a class dying on the
closed subsets whose points in the zeros of the slice are in an open `Ω` of which the part in
`D` is in `U'`.** -/
theorem comp_comp_eq_zero_of_openPart {U' : V.left.Opens} {Ω : T.left.Opens}
    (hΩ' : ∀ y, j.left y ∈ Ω → y ∈ U') {O : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {O₀ A N : SheafOfModules.{u} (differentialOperatorSheaf X)} (ε : K ⟶ (sliceImage p s).obj A)
    (γ : Ext O ((sliceImage p s).obj O₀) 1) {Z₀ : Set X.left} (hZ₀ : IsClosed Z₀)
    (hΩ : ∀ y, p.left y ∈ Z₀ → y ∉ T.left.basicOpen s → y ∈ Ω) {m i r : ℕ} (hi : m + i = r)
    (hγ : Function.Injective (gysinClass (sliceImage p s) γ (N := N) (rfl : 1 + r = 1 + r)))
    (z : Ext O₀ A m) (ξ : Ext O L m)
    (hξ : (ξ.mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero m) ∈
      classesOutside U' ((restrictDModules j).obj O) L' m)
    (hz : gysinClass (sliceImage p s) γ (add_comm 1 m) z =
      ξ.comp (c.comp (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj A) N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A hZ₀)).comp ψ (zero_add i)) hi = 0 := by
  have hsupp : FactorsOutside (Ω ⊓ D) (ξ.comp c rfl).hom := by
    refine factorsOutside_of_restrict_local j hD hj hK inf_le_right (fun y hy => hΩ' y hy.1) _ ?_
    have hb : FactorsOutside (⊥ : V.left.Opens)
        ((Ext.mk₀ φ.inv).comp (c.mapExactFunctor (restrictDModules j)) (zero_add 1)).hom :=
      ⟨_, Ext.hom _, 𝟙 _, supportOutside_of_isZero_stalkAb_homology
        (R := differentialOperatorSheaf V) (U := ⊥) fun _ _ hy => hy.elim, Category.comp_id _⟩
    have h0 := factorsOutside_comp (U := U') (rfl : m + 1 = m + 1) hξ hb le_sup_left
    rwa [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, φ.hom_inv_id,
      Ext.mk₀_id_comp, ← Ext.mapExactFunctor_comp] at h0
  have hZ : IsClosed (p.left ⁻¹' Z₀ ∩ (T.left.basicOpen s : Set T.left)ᶜ) :=
    (hZ₀.preimage p.left.continuous).inter (T.left.basicOpen s).isOpen.isClosed_compl
  refine comp_comp_eq_zero_of_gysinClass (sliceImage p s) hZ hZ₀ (fun y hy => ?_) γ
    (add_comm 1 m) hi rfl hγ z ?_ ψ
  · by_cases hs : y ∈ T.left.basicOpen s
    · exact isZero_stalkAb_sliceImage_of_mem_basicOpen p s _ hs
    · exact isZero_stalkAb_sliceImage p s
        (isZero_stalkAb_extendByZero hZ₀.isLocallyClosed A fun h => hy ⟨h, hs⟩)
  · rw [hz]
    exact comp_comp_restrictToClosed_eq_zero_of_local hD hK le_rfl hZ
      (fun y hy => hΩ y hy.1 hy.2) ξ c rfl hsupp ε

omit [Smooth T.hom] [Smooth V.hom] [CharZero k] in
/-- The points of the open part off the image of a closed subset form an open of the family. -/
theorem exists_openPart_compl {P : Over (Spec (CommRingCat.of k))} (σ : P ⟶ V)
    [IsClosedImmersion σ.left] {C : Set P.left} (hC : IsClosed C) :
    ∃ (Ω : T.left.Opens) (U : V.left.Opens), (∀ y, j.left y ∈ Ω → y ∈ U) ∧
      (∀ u, σ.left u ∈ U ↔ u ∉ C) ∧
      ∀ y, j.left y ∈ Ω ↔ ∀ u ∈ C, σ.left u ≠ y := by
  let U : V.left.Opens :=
    ⟨(σ.left '' C)ᶜ, (σ.left.isClosedEmbedding.isClosedMap C hC).isOpen_compl⟩
  have hinj : Function.Injective σ.left := σ.left.isClosedEmbedding.injective
  have hjinj : Function.Injective j.left := j.left.isOpenEmbedding.injective
  have hmem : ∀ y, j.left y ∈ j.left ''ᵁ U ↔ y ∈ U := fun y =>
    ⟨fun ⟨y', hy', e⟩ => hjinj e ▸ hy', fun h => ⟨y, h, rfl⟩⟩
  refine ⟨j.left ''ᵁ U, U, fun y hy => (hmem y).1 hy, fun u => ?_, fun y => ?_⟩
  · exact not_congr ⟨fun ⟨u', hu', e⟩ => hinj e ▸ hu', fun h => ⟨u, h, rfl⟩⟩
  · exact (hmem y).trans ⟨fun h u hu e => h ⟨u, hu, e⟩, fun h ⟨u, hu, e⟩ => h u hu e⟩

end Fibre

end LanglandsSatake

end
