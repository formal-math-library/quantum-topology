import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BalancedReading
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone

/-!
# Balanced multiplications at families of planes

The proofs read an algebra over oriented disks at families of planes, with coordinates in a braided
category, and call a multiplication there balanced if the standard motions of the planes act as the
associator, the unitors, the braiding and the twist of the category. Officially the algebra itself
belongs to a braided category with a twist. The two notions agree: in the reading of such an algebra
there is a multiplication that is balanced exactly for the twist of the algebra.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  _root_.FactorizationHomology _root_.FactorizationHomology.Disk2Op
  _root_.FactorizationHomology.Bridge _root_.FactorizationHomology.Bridge.DiskFunctor

noncomputable section

namespace Published2.Links.FactorizationHomology

section Unique

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  [BraidedCategory A] {K : PlaneCoordinates F A} {O : PlaneMultiplication K}

/-- The full turn of one plane, in coordinates. -/
theorem move_fullTurn_πTo [BalancedBraided A] (h : O.IsBalanced) (a : A) :
    Elements.move (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))
        (motionBack (Z := configHom.{w}) (DiscMotion.fullTurn 0)
          (PlaneMultiplication.id_base_fullTurn (K := K) _)) ≫
        K.πTo (Fin.cons a Fin.elim0) 0 rfl =
      K.πTo (Fin.cons a Fin.elim0) 0 rfl ≫
        Elements.lift (K.one.map (BalancedBraided.twist a).hom) := by
  rw [h.twist a _ _ fun t => motionBack_apply _ _ t]
  exact K.lift_consIso_πTo_zero _ _

/-- If the first coordinate is faithful, a multiplication is balanced for at most one twist. -/
theorem balancedBraided_unique [K.one.Faithful] {b b' : BalancedBraided A}
    (h : @PlaneMultiplication.IsBalanced _ _ _ _ _ _ _ O _ b)
    (h' : @PlaneMultiplication.IsBalanced _ _ _ _ _ _ _ O _ b') : b = b' := by
  have key : ∀ a, b.twist a = b'.twist a := fun a => by
    have e := (@move_fullTurn_πTo _ _ _ _ _ _ _ _ O b h a).symm.trans
      (@move_fullTurn_πTo _ _ _ _ _ _ _ _ O b' h' a)
    rw [Elements.comp_lift, Elements.comp_lift] at e
    have hi : IsIso (Elements.Hom.fibre (K.πTo (Fin.cons a (Fin.elim0 : Fin 0 → A)) 0 rfl)) :=
      inferInstance
    exact Iso.ext (K.one.map_injective
      ((@cancel_epi _ _ _ _ _ _ hi.epi_of_iso _ _).1 (eq_of_heq (Elements.Hom.mk.inj e).2)))
  obtain ⟨t, _, _⟩ := b
  obtain ⟨t', _, _⟩ := b'
  obtain rfl : t = t' := funext key
  rfl

end Unique

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **Balanced multiplications.** Let `𝔸` be, officially, the algebra over oriented disks of a
braided category with a twist `θ`. Its reading at families of planes has coordinates in this
category, the first of which is an equivalence, and a multiplication which is balanced, in the sense
of the proofs, for exactly one twist: the twist `θ` of the algebra. -/
theorem exists_isBalanced_iff (hA : IsDiskAlgebraOf 𝔸 A θ) :
    ∃ (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier)
      (eB : readObj (diskData 𝔸) ⟨Disk2Op.planes 1, K.mem 1⟩ = PrTensor.PrOp.Fam.single A)
      (O : PlaneMultiplication K), (K.one ⋙ oneEval eB).IsEquivalence ∧
        ∀ b : BalancedBraided A.carrier, @PlaneMultiplication.IsBalanced _ _ _ _ _ _ _ O _ b ↔
          ∀ x, θ.hom.app x = (b.twist x).hom := by
  let b₀ : BalancedBraided A.carrier := HalfPlane.balancedOfTwist θ hA.2.1
  obtain ⟨K, eB, O, hO, he, -⟩ := exists_isBalanced_readFunctor hA fun _ => rfl
  have : K.one.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ K.one (oneEval eB)
      (isEquivalence_oneEval eB) he
  refine ⟨K, eB, O, he, fun b => ⟨fun h x => ?_, fun h => ?_⟩⟩
  · rw [balancedBraided_unique h hO]
    rfl
  · obtain rfl : b = b₀ := by
      obtain ⟨t, _, _⟩ := b
      obtain rfl : t = b₀.twist := funext fun x => Iso.ext (h x).symm
      rfl
    exact hO

end Published2.Links.FactorizationHomology
