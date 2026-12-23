/-
The compact objects of composites of bimodule categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.CompactRelativeProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentered

/-!
# Compact objects of composites

* `HigherFusion.compactBimodComposite`: the compact objects of a composite of bimodule categories
  are the composite of the compact objects.
* `HigherFusion.compactCenteredComposite`: the same for centered bimodule categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory SharedLemmasB.IndCompletions

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

variable {k : Type u} [Field k]

/-- The compact objects of a composite of bimodule categories are the composite of the compact
objects. -/
noncomputable def compactBimodComposite {C D E : TensCat k} (hC : IsTensor C) (hD : IsTensor D)
    (hE : IsTensor E) {M : BimodCatB C D} {N : BimodCatB D E} {Q : BimodCatB C E}
    (hM : IsCompactBimod M) (hN : IsCompactBimod N) (hQ : IsCompactBimod Q)
    (c : BimodCatB.Composite M N Q) :
    BimodCatC.Composite (compactBimod hD hE N hN) (compactBimod hC hD M hM)
      (compactBimod hC hE Q hQ) :=
  haveI := hC.1
  haveI := hD.1
  haveI := hE.1
  haveI := hM.isLocallyFinitelyPresentable
  haveI := hN.isLocallyFinitelyPresentable
  haveI := hQ.isLocallyFinitelyPresentable
  haveI := isMonoidal_isFinitelyPresentable hC
  haveI := isMonoidal_isFinitelyPresentable hD
  haveI := isMonoidal_isFinitelyPresentable hE
  haveI : IsCompactRightAction D.carrier M.carrier := ⟨hM.right⟩
  haveI : IsCompactLeftAction D.carrier N.carrier := ⟨hN.left⟩
  haveI := fun d : D.carrier => (M.rightAction_bilinear.1 d).2.2
  haveI := fun m : M.carrier => (M.rightAction_bilinear.2 m).2.2
  haveI := fun d : D.carrier => (N.leftAction_bilinear.1 d).2.2
  haveI := fun n : N.carrier => (N.leftAction_bilinear.2 n).2.2
  haveI := fun d : D.carrier => (D.isPrTensor.isCocontinuousBilinear_curriedTensor.1 d).2.2
  haveI := fun d : D.carrier => (D.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d).2.2
  { functor := compactBalanced c.functor c.isRelativeDeligneKellyProduct.isCocontinuousBilinear
      ((isRelativeDeligneKellyProduct_iff_compact
        c.isRelativeDeligneKellyProduct.isCocontinuousBilinear).1
          c.isRelativeDeligneKellyProduct).choose
    isRelativeDeligneKellyProduct := ((isRelativeDeligneKellyProduct_iff_compact
        c.isRelativeDeligneKellyProduct.isCocontinuousBilinear).1
          c.isRelativeDeligneKellyProduct).choose_spec
    leftLinear := fun n =>
      letI := compactLeftAction hM.left
      letI := compactLeftAction hQ.left
      let G := c.functor.functor.flip.obj n.obj
      { μₗ := fun a m => ObjectProperty.homMk (μₗ G a.obj m.obj)
        δₗ := fun a m => ObjectProperty.homMk (δₗ G a.obj m.obj)
        μₗ_naturality_left := fun f m => by ext; exact μₗ_naturality_left G f.hom m.obj
        μₗ_naturality_right := fun a _ _ f => by ext; exact μₗ_naturality_right G a.obj f.hom
        μₗ_associativity := fun a b m => by ext; exact μₗ_associativity G a.obj b.obj m.obj
        μₗ_unitality := fun m => by ext; exact μₗ_unitality G m.obj
        δₗ_naturality_left := fun f m => by ext; exact δₗ_naturality_left G f.hom m.obj
        δₗ_naturality_right := fun a _ _ f => by ext; exact δₗ_naturality_right G a.obj f.hom
        δₗ_associativity := fun a b m => by ext; exact δₗ_associativity G a.obj b.obj m.obj
        δₗ_unitality_inv := fun m => by ext; exact δₗ_unitality_inv G m.obj
        μₗ_comp_δₗ := fun a m => by ext; exact Functor.LeftLinear.μₗ_comp_δₗ G a.obj m.obj
        δₗ_comp_μₗ := fun a m => by ext; exact Functor.LeftLinear.δₗ_comp_μₗ G a.obj m.obj }
    rightLinear := fun m =>
      letI := compactRightAction hN.right
      letI := compactRightAction hQ.right
      let G := c.functor.functor.obj m.obj
      { μᵣ := fun n b => ObjectProperty.homMk (μᵣ G n.obj b.obj)
        δᵣ := fun n b => ObjectProperty.homMk (δᵣ G n.obj b.obj)
        μᵣ_naturality_left := fun f b => by ext; exact μᵣ_naturality_left G f.hom b.obj
        μᵣ_naturality_right := fun n _ _ f => by ext; exact μᵣ_naturality_right G n.obj f.hom
        μᵣ_associativity := fun n a b => by ext; exact μᵣ_associativity G n.obj a.obj b.obj
        μᵣ_unitality := fun n => by ext; exact μᵣ_unitality G n.obj
        δᵣ_naturality_left := fun f b => by ext; exact δᵣ_naturality_left G f.hom b.obj
        δᵣ_naturality_right := fun n _ _ f => by ext; exact δᵣ_naturality_right G n.obj f.hom
        δᵣ_associativity := fun n a b => by ext; exact δᵣ_associativity G n.obj a.obj b.obj
        δᵣ_unitality_inv := fun n => by ext; exact δᵣ_unitality_inv G n.obj
        μᵣ_comp_δᵣ := fun n b => by ext; exact Functor.RightLinear.μᵣ_comp_δᵣ G n.obj b.obj
        δᵣ_comp_μᵣ := fun n b => by ext; exact Functor.RightLinear.δᵣ_comp_μᵣ G n.obj b.obj }
    isBimoduleBalanced := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.bimoduleStructure.2
      exact ⟨fun a m _ _ g => ObjectProperty.hom_ext _ (h₁ a.obj m.obj g.hom),
        fun f n b => ObjectProperty.hom_ext _ (h₂ f.hom n.obj b.obj),
        fun a m n b => ObjectProperty.hom_ext _ (h₃ a.obj m.obj n.obj b.obj),
        fun a m d n => ObjectProperty.hom_ext _ (h₄ a.obj m.obj d.obj n.obj),
        fun m d n b => ObjectProperty.hom_ext _ (h₅ m.obj d.obj n.obj b.obj)⟩ }

/-- The compact objects of a composite of centered bimodule categories are the composite of the
compact objects. -/
noncomputable def compactCenteredComposite {X Y : BrTensCat k} (hX : IsObj X) (hY : IsObj Y)
    {C D E : CentralAlg X Y} (hC : IsOne C) (hD : IsOne D) (hE : IsOne E) {M : CenteredBimod C D}
    {N : CenteredBimod D E} {Q : CenteredBimod C E} (hM : IsTwo M) (hN : IsTwo N) (hQ : IsTwo Q)
    (c : CenteredBimod.Composite M N Q) :
    CenteredBimodC.Composite (compactCentered hX hY hC hD M hM) (compactCentered hX hY hD hE N hN)
      (compactCentered hX hY hC hE Q hQ) where
  toComposite := compactBimodComposite hC.1 hD.1 hE.1 ⟨hM.1, hM.2.1, hM.2.2⟩
    ⟨hN.1, hN.2.1, hN.2.2⟩ ⟨hQ.1, hQ.2.1, hQ.2.2⟩ c.toComposite
  centering_eq p m n := by
    ext
    exact c.centering_eq (p.1.obj, p.2.obj) m.obj n.obj

end HigherFusion
