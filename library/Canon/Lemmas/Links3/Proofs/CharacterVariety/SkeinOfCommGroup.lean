import Canon.Lemmas.CharacterVariety.SkeinAbelian
import Canon.Published3.CharacterVariety.SkeinCharRing

/-!
# The skein algebra of a commutative group and its character ring

Some proofs use the isomorphism between the skein algebra and the universal `SL₂` character ring
only for commutative groups. It is the official isomorphism of Przytycki and Sikora, taken at a
commutative group.
-/

namespace Published3.Links

open CharacterVariety

/-- **The isomorphism of the skein algebra with the character ring.** At a commutative group the
official isomorphism is the isomorphism for commutative groups. -/
theorem equivCharRingOfComm_agreement (k : Type*) [Field k] [CharZero k] (Γ : Type*)
    [CommGroup Γ] :
    GroupSkeinAlgebra.equivCharRingOfComm k Γ = GroupSkein.equivCharRing k Γ := by
  refine AlgEquiv.coe_toAlgHom_injective (GroupSkeinAlgebra.algHom_ext fun γ => ?_)
  exact (GroupSkeinAlgebra.equivCharRingOfComm_of k Γ γ).trans
    (GroupSkeinAlgebra.lift_of (fun γ => CharRing.tr k Γ γ) (CharRing.tr_one k)
      (fun _ _ => mul_comm _ _) (CharRing.tr_mul_tr k) γ).symm

end Published3.Links
