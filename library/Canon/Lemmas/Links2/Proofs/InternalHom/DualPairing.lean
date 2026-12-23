/-
The dual pairing of a finite bimodule category with its dual, and the official adjunction.
-/
import Canon.Lemmas.Links2.Proofs.InternalHom.Finite
import Canon.Lemmas.TensorCat.CommModules.Adjunction
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Mathlib.Algebra.DualNumber

/-!
# The adjunction between a finite bimodule category and its dual

The proof pairs a finite bimodule category `M` with its dual in two ways, by internal Homs and by
internal co-Homs. When the category that acts from the right is semisimple, the two pairings present
an official adjunction of 1-morphisms: they are its counit and the left adjoint of its unit.

Not every official adjunction arises in this way, even if the categories that act are semisimple:
the pairing by internal Homs is left exact in both arguments, and the counit of an official
adjunction need not be. The modules over the dual numbers are an example.

## Main results

* `Published2.Links.InternalHom.exists_adjunction_of_dualPairing`: every dual pairing presents an
  official adjunction.
* `Published2.Links.InternalHom.exists_adjunction_dualOpDualPairing`: the counit of the adjunction
  of `M` and its dual is given by the official internal Hom.
* `Published2.Links.InternalHom.isEmpty_counit_iso_hom`: an official adjunction whose counit belongs
  to no dual pairing.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat.FinBimodCat

open TensorCat (FinTensorCat FinBimodCat IsSemisimple)

namespace Published2.Links.InternalHom

variable {k : Type u} [Field k] {A B C : FinTensorCat.{u, u, u + 1} k}

/-- A bimodule functor that factors a balanced functor `R` through another one gives `R` up to an
isomorphism of balanced functors. -/
theorem nonempty_postcomp_iso {M : FinBimodCat k A B} {N : FinBimodCat k B C}
    {P Q : FinBimodCat k A C}
    (b : TensorCat.BalancedFunctor k B.carrier M.carrier N.carrier P.carrier)
    (R : TensorCat.BalancedFunctor k B.carrier M.carrier N.carrier Q.carrier) (H : P ⟶ Q)
    {e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n}
    (he : PrTensorLemmas.IsBalancedComparison b R H.toFunctor e) :
    Nonempty (b.postcomp H.toFunctor H.isRightExactLinear ≅ R) :=
  ⟨TensorCat.BalancedFunctor.isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents (e m) fun g => he.2.1 m g)
      fun f => NatTrans.ext (funext fun n => he.1 f n)) he.2.2⟩

/-- **A dual pairing presents an official adjunction**: for semisimple `B`, every dual pairing of
`M` and `N` (`TensorCat.FinBimodCat.DualPairing`) gives an adjunction `N ⊣ M` of 1-morphisms
(`TensorCat.FinBimodCat.Adjunction`). Its counit is the functor on the composite `M ⊠ N` that
corresponds to the pairing `hom`, and its unit is a right adjoint of the functor on `N ⊠ M` that
corresponds to the pairing `cohom`. -/
theorem exists_adjunction_of_dualPairing {M : FinBimodCat k A B} {N : FinBimodCat k B A}
    (D : DualPairing M N) [IsSemisimple B.carrier] :
    ∃ (adj : FinBimodCat.Adjunction N M) (π : adj.GF ⟶ regular B),
      Nonempty (adj.compFG.functor.postcomp adj.counit.toFunctor adj.counit.isRightExactLinear ≅
        D.hom) ∧
      Nonempty (adj.compGF.functor.postcomp π.toFunctor π.isRightExactLinear ≅ D.cohom) ∧
      Nonempty (Bicategory.Adjunction π adj.unit) := by
  obtain ⟨GF, ⟨cGF⟩⟩ := FinBimodCat.exists_composite N M
  obtain ⟨FG, ⟨cFG⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨ε, eε, hε, hεl, hεr⟩ :=
    cFG.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.hom)
      (regular A).isFiniteAbelian.abelian cFG.isBimoduleBalanced D.hom_isBimoduleBalanced
      (fun a => FG.leftAction_bilinear.1 a) (fun c => FG.rightAction_bilinear.1 c)
      (fun a => (regular A).leftAction_bilinear.1 a)
      (fun c => (regular A).rightAction_bilinear.1 c)
  obtain ⟨π, eπ, hπ, hπl, hπr⟩ :=
    cGF.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.cohom)
      (regular B).isFiniteAbelian.abelian cGF.isBimoduleBalanced D.cohom_isBimoduleBalanced
      (fun a => GF.leftAction_bilinear.1 a) (fun c => GF.rightAction_bilinear.1 c)
      (fun a => (regular B).leftAction_bilinear.1 a)
      (fun c => (regular B).rightAction_bilinear.1 c)
  have : IsSemisimple (regular B).carrier := ‹IsSemisimple B.carrier›
  obtain ⟨η, ⟨adj⟩⟩ := exists_rightAdjoint_of_isSemisimple (π : GF ⟶ regular B)
  exact ⟨{ GF := GF
           compGF := cGF
           FG := FG
           compFG := cFG
           unit := η
           counit := ε
           left_zigzag := D.exists_left_zigzag cGF cFG hε hεl hεr hπ hπl hπr adj
           right_zigzag := D.exists_right_zigzag cGF cFG hε hεl hεr hπ hπl hπr adj },
    π, nonempty_postcomp_iso _ _ ε hε, nonempty_postcomp_iso _ _ π hπ, ⟨adj⟩⟩

attribute [local instance] FinTensorCat.rigidCategory TensorCat.opLinear

/-- **The dual pairing of the proof presents the official adjunction of a bimodule category and its
dual**: for semisimple `B`, the dual pairing of `M` and its dual
(`TensorCat.FinBimodCat.dualOpDualPairing`) gives an adjunction (`TensorCat.FinBimodCat.Adjunction`)
whose counit is the functor on the composite that corresponds to the official internal Hom
(`Published2.InternalHom.pairing`) and whose unit is a right adjoint of the functor that corresponds
to the internal co-Homs of the proof. -/
theorem exists_adjunction_dualOpDualPairing (M : FinBimodCat k A B) [M.HasExactInternalHom]
    [IsSemisimple B.carrier] :
    ∃ (h : TensorCat.IsRightExactBilinear k (internalHomBifunctor A.carrier M.carrier).flip)
      (adj : FinBimodCat.Adjunction M.dualOp M) (π : adj.GF ⟶ regular B),
      Nonempty (adj.compFG.functor.postcomp adj.counit.toFunctor adj.counit.isRightExactLinear ≅
        Published2.InternalHom.pairing k A.carrier B.carrier M.carrier h) ∧
      Nonempty (adj.compGF.functor.postcomp π.toFunctor π.isRightExactLinear ≅
        M.dualOpDualPairing.cohom) ∧
      Nonempty (Bicategory.Adjunction π adj.unit) := by
  have hM : M.HasExactInternalHom := inferInstance
  have h := hM.isRightExactBilinear.of_iso (functorIso M.dualOpInternalHom)
  obtain ⟨adj, π, ⟨e⟩, hπ, hadj⟩ := exists_adjunction_of_dualPairing M.dualOpDualPairing
  exact ⟨h, adj, π, ⟨e ≪≫ dualOpHomIso M h⟩, hπ, hadj⟩

section DualNumber

open TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule finite_relTensorRing

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k R]

/-- In the coinvariants of `M ⊗[k] N` for the two actions of `R`, the class of `a • m ⊗ n` vanishes
if `a • n = 0`. -/
theorem counitMk_tmul_eq_zero {M N : FGModuleCat.{u} R} {a : R} {m m' : M} {n : N}
    (hm : m = a • m') (hn : a • n = 0) :
    counitMk k k k R (relTensorObj k M N) (relTensorObj.tmul k m n) = 0 := by
  have h := counitMk_tmul_one_smul k k k R (relTensorObj k M N) a (relTensorObj.tmul k m' n)
  change counitMk k k k R _ (relTensorObj.tmul k (a • m') ((1 : R) • n)) =
    counitMk k k k R _ (relTensorObj.tmul k ((1 : R) • m') (a • n)) at h
  rw [one_smul, ← hm, hn] at h
  exact h.trans ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))

/-- A biadditive map on `M × N` that is balanced over `R` is defined on the coinvariants of
`M ⊗[k] N` for the two actions of `R`. -/
theorem exists_hom_counitMk_tmul {M N : FGModuleCat.{u} R} {P : Type u} [AddCommGroup P]
    (f : M →+ N →+ P) (hf : ∀ (a : R) m n, f (a • m) n = f m (a • n)) :
    ∃ φ : (counitFunctor k k k R).obj (relTensorObj k M N) →+ P,
      ∀ m n, φ (counitMk k k k R _ (relTensorObj.tmul k m n)) = f m n := by
  let φ : relTensorObj k M N →+ P :=
    TensorProduct.liftAddHom f fun c m n => hf (algebraMap k R c) m n
  refine ⟨TensorCat.FiniteModules.coinvDesc k _ (diagStructure k k k R) φ ?_, fun m n => rfl⟩
  rintro _ ⟨a, rfl⟩ z
  induction z using relTensorObj_induction with
  | zero => rw [smul_zero, map_zero]
  | add u u' hu hu' => rw [smul_add, map_add, hu, hu', add_zero]
  | tmul m n =>
    rw [sub_smul, map_sub, sub_eq_zero]
    change f (a • m) ((1 : R) • n) = f ((1 : R) • m) (a • n)
    rw [one_smul, one_smul, hf]

/-- The dual numbers over a field are a finite-dimensional algebra. -/
local instance : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- **An official adjunction without a dual pairing**: the modules over the dual numbers over `k`
are a 1-morphism from the vector spaces over `k` to themselves that is left adjoint to itself, and
the counit of this adjunction is not the pairing `hom` of a dual pairing. It sends two modules to
their tensor product over the dual numbers, which is not left exact. -/
theorem isEmpty_counit_iso_hom (D : DualPairing (commBimod k k k (DualNumber k))
    (commBimod k k k (DualNumber k))) :
    IsEmpty ((commAdjunction k k k (DualNumber k)).compFG.functor.postcomp
      (commAdjunction k k k (DualNumber k)).counit.toFunctor
      (commAdjunction k k k (DualNumber k)).counit.isRightExactLinear ≅ D.hom) := by
  refine ⟨fun e => ?_⟩
  let R := DualNumber k
  have hR : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  -- the inclusion of the maximal ideal
  let I : Ideal R := RingHom.ker (TrivSqZeroExt.fstHom k k k)
  let J : FGModuleCat.{u} R := FGModuleCat.of R I
  let i : J ⟶ FGModuleCat.of R R :=
    ObjectProperty.homMk (ModuleCat.ofHom (X := ModuleCat.of R I) (Y := ModuleCat.of R R)
      I.subtype)
  have hi : Mono i := TensorCat.FiniteModules.mono_of_injective i Subtype.val_injective
  let F : FGModuleCat.{u} R ⥤ FGModuleCat.{u} k :=
    (relTensorFunctor k).flip.obj J ⋙ counitFunctor k k k R
  have hF : F.PreservesMonomorphisms := by
    have h : (D.hom.functor.flip.obj J).PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_adjunction (D.homAdj J)
    let e' : D.hom.functor.flip.obj J ≅ _ :=
      (((flipFunctor _ _ _).mapIso (TensorCat.BalancedFunctor.functorIso e)).app J).symm
    have h' := Functor.PreservesMonomorphisms.of_iso e'
    exact h'
  -- its tensor product with the maximal ideal is not injective
  let x : I := ⟨DualNumber.eps, TrivSqZeroExt.fst_inr k (1 : k)⟩
  have hx : (DualNumber.eps : R) • x = 0 := Subtype.ext DualNumber.eps_mul_eps
  let c : F.obj J := counitMk k k k R (relTensorObj k J J) (relTensorObj.tmul k x x)
  have h1 : (F.map i).hom.hom c = 0 :=
    counitMk_tmul_eq_zero k R (M := FGModuleCat.of R R) (N := J) (m' := (1 : R))
      (mul_one (DualNumber.eps : R)).symm hx
  have h2 : c = 0 :=
    TensorCat.FiniteModules.injective_of_mono (F.map i) (h1.trans (map_zero _).symm)
  let s : I →+ k := (TrivSqZeroExt.sndHom k k).toAddMonoidHom.comp I.subtype.toAddMonoidHom
  have hs (a : R) (y : I) : s (a • y) = a.fst * s y := by
    have hy : y.1.fst = 0 := y.2
    change TrivSqZeroExt.snd (a * y.1) = a.fst * y.1.snd
    rw [TrivSqZeroExt.snd_mul, hy]
    simp
  obtain ⟨φ, hφ⟩ := exists_hom_counitMk_tmul k R (M := J) (N := J)
    ((AddMonoidHom.mul.comp s).compl₂ s) fun a y z => by
      change s (a • y) * s z = s y * s (a • z)
      rw [hs, hs, mul_left_comm, mul_assoc]
  have h3 := (hφ x x).symm.trans ((congrArg φ h2).trans (map_zero φ))
  exact one_ne_zero ((mul_one (1 : k)).symm.trans h3)

end DualNumber

end Published2.Links.InternalHom
