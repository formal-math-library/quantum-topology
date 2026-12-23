import Canon.FactorizationHomology.Models.ComponentsProductFold
import Canon.FactorizationHomology.Models.SurfaceMonoidValues
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components.Kan

/-!
# A commutative monoid as coefficients for a class of manifolds

A commutative monoid `A` is a disk algebra with values in sets with the cartesian product: `k` disks
go to `A^k`, and an embedding of `k` disks in one adds.  The functor `M ↦ (π₀ M →₀ A)` is its
factorization homology.  It satisfies ⊗-excision (`isExcisive_ofMonoid`), and it is a left Kan
extension from disks (`isLeftKanExtendedAt_ofMonoid`).

## Main results

* `FurtherTheory.GluedHomology.ofMonoid_app_edge_fold`: the multiplication of the disk algebra is
  the addition of `A`.
* `FurtherTheory.GluedHomology.exists_equiv_of_isLeftKanExtendedAt`: every factorization homology
  with coefficients in `A` has the value `π₀ M →₀ A` at `M`.
* `FurtherTheory.GluedHomology.ofMonoid_bool_app_pt_eq`,
  `FurtherTheory.GluedHomology.ι_comp_ofMonoid_bool_ne`: the two commutative monoid structures on
  the booleans have the same values and are different disk algebras.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Topology
open FactorizationHomology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{0} n} (A : Type) [AddCommMonoid A]

/-- **The multiplication of the disk algebra of a commutative monoid is the addition.**  A morphism
from `k` copies of a connected manifold to one of them, over the map that folds `⟨k⟩` onto `⟨1⟩`,
goes to the `k`-fold sum. -/
theorem ofMonoid_app_edge_fold (D : Mfld P) [PreconnectedSpace D] (k : ℕ)
    (f : OperadicNerve.Fam.ofFn (Mfld.forget P) Mfld.continuous_comp (fun _ : Fin k => D) ⟶
      OperadicNerve.Fam.singleObj _ _ D)
    (hf : OperadicNerve.Fam.Hom.index f = fun _ => some 0) :
    (ofMonoid P A).app (op ⦋1⦌) (OperadicNerve.edge f) =
      ComposableArrows.mk₁ (TypeProd.ofTotal (X := fun _ : Fin k => ConnectedComponents D →₀ A)
        (Y := fun _ : Fin 1 => ConnectedComponents D →₀ A) (fun _ => some 0)
        fun x _ => ∑ i, x i) := by
  let g : (⟨k, fun _ => ConnectedComponents D⟩ : TypeFam) ⟶ ⟨1, fun _ => ConnectedComponents D⟩ :=
    (OperadicNerve.Fam.typeFunctor (Mfld.components P)).map f
  have h1 : (ofMonoid P A).app (op ⦋1⦌) (OperadicNerve.edge f) =
      ComposableArrows.mk₁ ((TypeProd.free A).map g) :=
    (congrArg (fun e => (nerveMap (TypeProd.free A)).app (op ⦋1⦌) e)
      (OperadicNerve.toNerve_app_edge (isConstantOnEdges_components P) f)).trans
        (nerveMap_app_mk₁ _ _)
  have hidx : g.1.1 = fun _ => some 0 := hf
  exact h1.trans (congrArg ComposableArrows.mk₁
    (congrArg₂ (fun α M => TypeProd.ofTotal (X := fun _ : Fin k => ConnectedComponents D →₀ A)
      (Y := fun _ : Fin 1 => ConnectedComponents D →₀ A) α M) hidx
      (freeMap_eq_sum_of_subsingleton A g hidx)))

/-- Every left Kan extension from disks of the disk algebra of a commutative monoid `A` has at a
manifold `M` a value in bijection with `π₀ M →₀ A`. -/
theorem exists_equiv_of_isLeftKanExtendedAt {F : MfldOp P ⟶ nerve TypeProd}
    (hF : F ≫ TypeProd.proj = MfldOp.proj P)
    (hA : (DiskOp P).ι ≫ F = (DiskOp P).ι ≫ ofMonoid P A) (M : Mfld P)
    (hM : IsLeftKanExtendedAt TypeProd.proj (MfldOp.proj P) (DiskOp P) F (mfldVertex M)) :
    ∃ T : Type, F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ (ConnectedComponents M →₀ A)) := by
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone
    (mfldVertex M) ((preimage_ι_comp_underlyingMap F hF).trans (congrArg _ hA))
    (preimage_ι_comp_underlyingMap (ofMonoid P A) (ofMonoid_comp_proj P A))
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ F hF).2 hM)
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ _ (ofMonoid_comp_proj P A)).2
      (isLeftKanExtendedAt_ofMonoid A M))
  have he' := he.map (underlying TypeProd.proj).ι
  exact TypeProd.exists_eq_single_of_isInvertibleEdge
    (Edge.mk (e.map (underlying TypeProd.proj).ι).edge
      (e.map (underlying TypeProd.proj).ι).src_eq
      ((e.map (underlying TypeProd.proj).ι).tgt_eq.trans (ofMonoid_app_pt A M)))
    (isInvertibleEdge_of_edge_eq (f := e.map (underlying TypeProd.proj).ι) rfl he')

/-- The maps of the two commutative monoid structures on the booleans have the same value at every
manifold. -/
theorem ofMonoid_bool_app_pt_eq (M : Mfld P) :
    (@ofMonoid n P Bool boolXorMonoid).app _ (MfldOp.pt M) =
      (@ofMonoid n P Bool boolOrMonoid).app _ (MfldOp.pt M) :=
  (@ofMonoid_app_pt n P Bool boolXorMonoid M).trans (@ofMonoid_app_pt n P Bool boolOrMonoid M).symm

/-- The disk algebras of the two commutative monoid structures on the booleans are different in
positive dimension: `true + true` is false for the one and true for the other. -/
theorem ι_comp_ofMonoid_bool_ne [NeZero n] :
    (DiskOp P).ι ≫ @ofMonoid n P Bool boolXorMonoid ≠
      (DiskOp P).ι ≫ @ofMonoid n P Bool boolOrMonoid := fun h => by
  obtain ⟨g⟩ := Mfld.nonempty_hom_disks (P := P) 2
  let ε := (OperadicNerve.ofNerveUnderlying (U := Mfld.forget P) (hC := Mfld.continuous_comp)
    fun _ _ => Mfld.injective_forget_map).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have hpt : ∀ k, MfldOp.pt (Mfld.disks P k) ∈ {v | IsDiskVertex P v} := fun k _ =>
    Mfld.isDiskUnion_disks P k
  have hε : ε.1 ∈ (DiskOp P).obj (op ⦋1⦌) := edge_mem_fullSubcomplex _
    (Set.mem_of_eq_of_mem
      (congrArg Subtype.val (OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ _ g)) (hpt 2))
    (Set.mem_of_eq_of_mem
      (congrArg Subtype.val (OperadicNerve.δ_zero_ofNerveUnderlying_app_mk₁ _ g)) (hpt 1))
  have h0 : (@ofMonoid n P Bool boolXorMonoid).app _ ε.1 =
      (@ofMonoid n P Bool boolOrMonoid).app _ ε.1 :=
    congrArg (fun φ : (DiskOp P : SSet.{1}) ⟶ nerve TypeProd => φ.app (op ⦋1⦌) ⟨ε.1, hε⟩) h
  have h1 := ((@ofMonoid_app_edge n P Bool boolXorMonoid _ _ g).symm.trans h0).trans
    (@ofMonoid_app_edge n P Bool boolOrMonoid _ _ g)
  have h2 := TypeProd.eq_of_mk₁_single_map_eq _ _
    ((nerveMap_app_mk₁ _ _).symm.trans (h1.trans (nerveMap_app_mk₁ _ _)))
  have ha := Mfld.bijective_mk_disks (P := P) 2
  have hfin : Finite (ConnectedComponents (Mfld.disks P 2)) := Finite.of_surjective _ ha.2
  have : Subsingleton (ConnectedComponents (Mfld.disks P 1)) :=
    (Equiv.ofBijective _ (Mfld.bijective_mk_disks (P := P) 1)).symm.subsingleton
  let c : @Finsupp (ConnectedComponents (Mfld.disks P 2)) Bool boolXorMonoid.toZero :=
    (@Finsupp.equivFunOnFinite _ _ boolXorMonoid.toZero hfin).symm fun _ => true
  let f := g.1.continuous.connectedComponentsMap
  let t₀ : ConnectedComponents (Mfld.disks P 1) := ConnectedComponents.mk (0, 0)
  have e : @Finsupp.mapDomain _ _ Bool boolXorMonoid f c t₀ =
      @Finsupp.mapDomain _ _ Bool boolOrMonoid f c t₀ :=
    congrArg (fun u : @Finsupp (ConnectedComponents (Mfld.disks P 1)) Bool
      boolXorMonoid.toZero => u t₀) (congrArg (fun φ => (ConcreteCategory.hom φ) c) h2)
  have e1 := @mapDomain_two_apply _ _ Bool boolXorMonoid _ _ ha f c t₀
  have e2 := @mapDomain_two_apply _ _ Bool boolOrMonoid _ _ ha f c t₀
  exact Bool.noConfusion ((e1.symm.trans e).trans e2 : (false : Bool) = true)

end FurtherTheory.GluedHomology
