import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Invariant
import Canon.Lemmas.Links2.Proofs.Triangulation.CombinatorialFour
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterOrder
import Canon.Other.Proofs.QuantumInvariant.StateSum.DouglasReutter.Proofs

/-!
# The state sum of Douglas and Reutter of a ribbon category

`Canon.ribbonDouglasReutterStateSum`, the state sum of a ribbon fusion category on an ordered
oriented combinatorial 4-manifold, is a special case of `DouglasReutter.stateSum`, the state sum
of a spherical prefusion 2-category on an oriented triangulation: it is the state sum of every
delooping of the ribbon category, on the triangulation that numbers the vertices in their order.

## Main results

* `Published2.Links.DouglasReutter.ribbonDouglasReutterStateSum_eq_stateSum`: the state sum of a
  ribbon category is that of its deloopings.
* `Published2.Links.DouglasReutter.stateSum_eq_ribbonDouglasReutterStateSum`: the state sum of a
  delooping on a triangulated combinatorial 4-manifold.
-/

universe w v u w' v' u' t t' i

open CategoryTheory MonoidalCategory Module Canon Canon.StateSum

namespace Published2.Links.DouglasReutter

section Relabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}
  {W : Type t'} [DecidableEq W] [Fintype W] {N : OrientedCombinatorialFourManifold W}
  {g : W → V} {E : ∀ n, N.Simplex n ≃ M.Simplex n}

/-- A renaming of the vertices that keeps the simplices and their signs does not change the action
of a state. -/
theorem tenJAction_comp_equiv (hE : ∀ n (s : N.Simplex n) i, (E n s).1 i = g (s.1 i))
    (hsign : ∀ s, M.sign (E 4 s) = N.sign s) (f : M.Simplex 2 → ι) :
    tenJAction k J N (fun σ => f (E 2 σ)) = tenJAction k J M f := by
  classical
  have ht : ∀ {n} (s : N.Simplex n) i j l h,
      E 2 (s.triangle i j l h) = (E n s).triangle i j l h := fun s i j l h =>
    Subtype.ext (funext fun a => (hE _ _ _).trans (by fin_cases a <;> exact (hE _ s _).symm))
  let b := fun τ => Module.finBasis k (UpSpace J f τ)
  choose b' hb' using fun τ' : N.Simplex 3 => exists_same_basis (k := k)
    (congrArg₂ (fun p q => J (f p) ⊗ J (f q)) (ht τ' 0 2 3 (by decide)) (ht τ' 0 1 2 (by decide)))
    (congrArg₂ (fun p q => J (f p) ⊗ J (f q)) (ht τ' 1 2 3 (by decide)) (ht τ' 0 1 3 (by decide)))
    (b (E 3 τ'))
  rw [tenJAction_eq_sum_networkValue _ b', tenJAction_eq_sum_networkValue _ b]
  symm
  refine Fintype.sum_bijective (fun j τ' => j (E 3 τ'))
    (Equiv.piCongrLeft (fun τ : M.Simplex 3 =>
      Fin (finrank k (UpSpace J f τ))) (E 3)).symm.bijective _ _ fun j => ?_
  symm
  refine Fintype.prod_equiv (E 4) _ _ fun ξ => ?_
  have L := fun i j l h => congrArg f (ht ξ i j l h)
  have K : ∀ i (τ : M.Simplex 3), τ = (E 4 ξ).face i →
      HEq (b' (ξ.face i) (j (E 3 (ξ.face i)))) (b τ (j τ)) ∧
      HEq (pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
        (b' (ξ.face i)) (j (E 3 (ξ.face i))))
        (pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
        (b τ) (j τ)) := by
    intro i τ h
    obtain rfl : E 3 (ξ.face i) = τ := h ▸ Subtype.ext (funext fun a =>
      (hE _ _ _).trans (hE _ ξ _).symm)
    exact hb' _ _
  unfold networkValue
  rw [hsign]
  split_ifs
  · exact fifteenJPos_heq (L 0 1 2 (by decide)) (L 0 1 3 (by decide)) (L 0 1 4 (by decide))
      (L 0 2 3 (by decide)) (L 0 2 4 (by decide)) (L 0 3 4 (by decide))
      (L 1 2 3 (by decide)) (L 1 2 4 (by decide)) (L 1 3 4 (by decide)) (L 2 3 4 (by decide))
      (K 4 _ rfl).1 (K 2 _ rfl).1 (K 0 _ rfl).1 (K 3 _ rfl).2 (K 1 _ rfl).2
  · exact fifteenJNeg_heq (L 0 1 2 (by decide)) (L 0 1 3 (by decide)) (L 0 1 4 (by decide))
      (L 0 2 3 (by decide)) (L 0 2 4 (by decide)) (L 0 3 4 (by decide))
      (L 1 2 3 (by decide)) (L 1 2 4 (by decide)) (L 1 3 4 (by decide)) (L 2 3 4 (by decide))
      (K 1 _ rfl).1 (K 3 _ rfl).1 (K 0 _ rfl).2 (K 2 _ rfl).2 (K 4 _ rfl).2

variable [Fintype ι]

/-- A renaming of the vertices that keeps the simplices and their signs does not change the state
sum. -/
theorem douglasReutterSum_eq_of_equiv (hE : ∀ n (s : N.Simplex n) i, (E n s).1 i = g (s.1 i))
    (hsign : ∀ s, M.sign (E 4 s) = N.sign s) :
    douglasReutterSum k J N = douglasReutterSum k J M := by
  classical
  symm
  refine Fintype.sum_equiv ((E 1).arrowCongr (Equiv.refl _)).symm _ _ fun e => ?_
  refine Fintype.sum_equiv ((E 2).arrowCongr (Equiv.refl _)).symm _ _ fun f => ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (tenJAction_comp_equiv hE hsign f).symm
  · exact (Fintype.prod_equiv (E 0) _ _ fun _ => rfl).symm
  · exact (Fintype.prod_equiv (E 1) _ _ fun _ => rfl).symm
  · exact (Fintype.prod_equiv (E 2) _ _ fun _ => rfl).symm

end Relabelling

section Delooping

open Bicategory SemistrictMonoidal _root_.DouglasReutter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  {B : Type u'} [Bicategory.{w', v'} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {D : SemistrictMonoidal B} (h : D.IsPrefusion k)
  {P : D.PlanarPivotal} {S : Pivotal P}
  (hd : IsRibbonDelooping k (TensorCat.otherTwist C) S) (hS : S.IsSpherical) (Ω : Skeleton D)
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} (hJ : IsCompleteSimpleFamily k J)

include hd in
/-- On every oriented triangulation that is a combinatorial 4-manifold the state sum
`DouglasReutter.stateSum` of a delooping of a ribbon fusion category is
`Canon.ribbonDouglasReutterStateSum` of the ribbon category. -/
theorem stateSum_eq_ribbonDouglasReutterStateSum {X : Type t} [TopologicalSpace X]
    {T : TriangulationB X} (hT : SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (o : T.Orientation 4) :
    stateSum h S hS (Triangulation.natCard_cofaces_le_two hT) Ω o =
      ribbonDouglasReutterStateSum k J hJ
        (CraneYetter.Bridge.combinatorialFourManifold T hT o) := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have := TensorCat.IsFusion.of_otherFusionCategory k C
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : ∀ s : SimpleClass C, HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := Fintype.ofFinite (SimpleClass C)
  obtain ⟨e, he⟩ := hJ.exists_equiv (isCompleteSimpleFamily_rep k)
  have hdim : familyDimension k J = TensorCat.premodularDimAux k (TensorCat.otherTwist C) := by
    rw [hJ.familyDimension_eq (isCompleteSimpleFamily_rep k), TensorCat.premodularDimAux,
      ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [CraneYetter.Bridge.qdim_eq_ribbonScalarDim (θ := TensorCat.otherTwist C) fun _ => rfl]
    rfl
  obtain ⟨hr, _, hi, he', hC, hD, -, F, hF, _, -, hadd, hsmul, hτ⟩ := hd
  refine Delooping.stateSum_eq_douglasReutterSum (fun _ => rfl) h S hi he' hC hD hadd hsmul hτ hT o
    J hr (fun a => Simple.of_iso (he a).some) (fun a b hab => ?_) (fun W _ => ?_) hdim hS _ Ω
  · by_contra hne
    exact (hJ.not_iso a b hne).false hab.some
  · exact ⟨e.symm (SimpleClass.mk W), ⟨(SimpleClass.rep_mk W).some.symm ≪≫
      eqToIso (by rw [e.apply_symm_apply]) ≪≫ (he _).some.symm⟩⟩

include hd in
/-- On every ordered oriented combinatorial 4-manifold the state sum
`Canon.ribbonDouglasReutterStateSum` of a ribbon fusion category is `DouglasReutter.stateSum` of
any of its deloopings, which exist by `DouglasReutter.exists_isRibbonDelooping`, on the
triangulation that numbers the vertices in their order. -/
theorem ribbonDouglasReutterStateSum_eq_stateSum {V : Type t} [DecidableEq V] [Fintype V]
    (N : OrientedCombinatorialFourManifold V) :
    ribbonDouglasReutterStateSum k J hJ N =
      stateSum h S hS (Triangulation.natCard_cofaces_le_two
        (Triangulation.isCombinatorialFourManifold_triangulation N)) Ω
        (Triangulation.signOrientation N) := by
  rw [stateSum_eq_ribbonDouglasReutterStateSum k h hd hS Ω hJ
    (Triangulation.isCombinatorialFourManifold_triangulation N)]
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  exact (douglasReutterSum_eq_of_equiv (g := (Triangulation.numbering N).symm)
    (E := fun n => (CraneYetter.Bridge.simplexEquiv _ n).trans (Triangulation.tupleEquiv N n))
    (fun _ s i => congrArg (Triangulation.numbering N).symm
      (CraneYetter.Bridge.vertex_simplexEquiv s i)) fun _ => rfl).symm

end Delooping

end Published2.Links.DouglasReutter
