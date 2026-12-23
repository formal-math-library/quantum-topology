import Canon.InfinityCat.ModuleTransport
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# The map of modules of a map of algebras

A map of algebras gives a map of their regular modules over it, with the same underlying map.
Among presentable infinity-categories it factors through a restriction of the regular module of
the target, whose category is that of the target: the functor of a map of algebras is the functor
of a map of modules into the restricted algebra.

## Main results

* `FurtherTheory.exists_regularEdge`: the map of regular modules.
* `FurtherTheory.exists_moduleFunctor_restriction`: the factorisation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FurtherTheory

open InfinityCat.SemiInertOver

/-- An edge of algebras gives an edge of their regular modules over it, with the same underlying
edge. -/
theorem exists_regularEdge {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    {A B : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (φ : Edge A B) :
    ∃ e : Edge (X := commutativeModules q) (regularModule q A).1.1 (regularModule q B).1.1,
      (commutativeModules.toAlgebras q).app _ e.edge = φ.edge ∧
        (commutativeModules.toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
        (commutativeModules.forget q).app _ e.edge =
          ((InfinityCat.operadAlgebras (𝟙 NFin.{u}) q).ι ≫
            evalVertex C (NFin.pt.{u} 1)).app _ φ.edge := by
  let σ : ComposableArrows FinPtd.{u} 1 := NFin.{u}.σ 0 (NFin.pt 1)
  let a := SSet.yonedaEquiv.symm φ.edge
  let x : CommutativeModuleSimplex q ⦋1⦌ := CommutativeModuleSimplex.ofNerve (σ := σ) a
    (algebraPart a) ⟨by
      unfold algebraPart
      rw [Category.assoc, algebraEval_comp, lift_snd],
      fun _ _ g hab hg => commutativeModules.isCoCartesianEdge_algebraPart a g hab hg⟩
    fun _ _ _ => rfl
  have hend : ∀ (i : Fin 2) (v : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌),
      (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ i φ.edge = v →
        (commutativeModules q).δ i x = (regularModule q v).1.1 := by
    intro i v hv
    have key : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a = SSet.const v :=
      SSet.yonedaEquiv.injective (((yonedaEquiv_naturality (SimplexCategory.δ i) a).symm.trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hv)).trans (yonedaEquiv_const v).symm)
    refine CommutativeModuleSimplex.ext ?_ key fun Δ p p' e => ?_
    · refine SSet.yonedaEquiv.injective
        (((SSet.δ_naturality_apply (commutativeModules.toFinPointed q) i x).trans ?_).trans
          (yonedaEquiv_const _).symm)
      exact (congrArg (NFin.{u}.δ i) (SSet.yonedaEquiv.apply_symm_apply σ)).trans (by
        fin_cases i
        exacts [δ_comp_σ_self_apply 0 (NFin.pt.{u} 1), δ_comp_σ_succ_apply 0 (NFin.pt.{u} 1)])
    · change (algebraEval q).app Δ ((SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a).app Δ p.1.1,
        semiInertArrows.target.app Δ p.1.2) = _
      rw [key, e]
      rfl
  refine ⟨Edge.mk x (hend 1 A φ.src_eq) (hend 0 B φ.tgt_eq), Equiv.apply_symm_apply _ _,
    Equiv.apply_symm_apply _ _, ?_⟩
  change ((ihom.ev NFin.{u}).app C).app (op ⦋1⦌)
      (semiInertArrows.target.app (op ⦋1⦌) (semiInertArrows.diagonal.app (op ⦋1⦌)
          (SSet.yonedaEquiv x.chain)),
        ((a.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).1) =
    ((ihom.ev NFin.{u}).app C).app (op ⦋1⦌) ((SSet.const (NFin.pt 1) :
      (ihom NFin.{u}).obj C ⟶ NFin.{u}).app (op ⦋1⦌) φ.edge.1, φ.edge.1)
  refine congrArg (fun p => ((ihom.ev NFin.{u}).app C).app (op ⦋1⦌) p) (Prod.ext ?_ ?_)
  · have hd : ∀ z : NFin.{u} _⦋1⦌,
        semiInertArrows.target.app (op ⦋1⦌) (semiInertArrows.diagonal.app (op ⦋1⦌) z) = z :=
      fun z => ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (hd _).trans ?_
    change SSet.yonedaEquiv (X := NFin.{u}) (SSet.yonedaEquiv.symm (NFin.{u}.σ 0 (NFin.pt 1))) = _
    refine (SSet.yonedaEquiv.apply_symm_apply (NFin.{u}.σ 0 (NFin.pt 1))).trans ?_
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map g.op (NFin.pt 1)) (Subsingleton.elim _ _)
  · exact congrArg Subtype.val (Equiv.apply_symm_apply SSet.yonedaEquiv φ.edge)

/-- Functors of edges with one underlying simplex agree. -/
theorem functor_hom_of_edge_eq {x y x' y' : CatInfty.{u} _⦋0⦌} (a : Edge x y) (b : Edge x' y')
    (h : a.edge = b.edge) (hx : (CatInfty.obj x').obj = (CatInfty.obj x).obj)
    (hy : (CatInfty.obj y).obj = (CatInfty.obj y').obj) :
    eqToHom hx ≫ (CatInfty.functor a).hom ≫ eqToHom hy = (CatInfty.functor b).hom := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ h).trans b.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ h).trans b.tgt_eq)
  obtain rfl : a = b := Edge.ext h
  exact (Category.id_comp _).trans (Category.comp_id _)

open PrLTensor in
/-- **The functor of a map of algebras is that of a map of modules into the restricted target.** -/
theorem exists_moduleFunctor_restriction [IsSymmetricMonoidal proj.{w, u}]
    {A A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    (h : Edge A A')
    {R : (underlying (commutativeModulesOver.proj proj.{w, u} A') : SSet.{u + 1}) ⟶
      underlying (commutativeModulesOver.proj proj.{w, u} A)}
    (hR : IsModuleRestriction proj.{w, u} h R) :
    ∃ (f : Edge (regularModule proj.{w, u} A) (R.app _ (regularModule proj.{w, u} A')))
      (G : moduleCategory A (R.app _ (regularModule proj.{w, u} A')) ⟶
        moduleCategory A' (regularModule proj.{w, u} A')),
      InfinityCat.IsEquivalence G ∧
        AreNaturallyEquivalent (algebraFunctor h) (moduleFunctor f ≫ G) := by
  let q : PrLTensor.{w, u} ⟶ NFin.{u + 1} := proj.{w, u}
  obtain ⟨e, hea, hep, hef⟩ := exists_regularEdge h
  let M := regularModule proj.{w, u} A'
  obtain ⟨ν, hνa, hνp, hνi⟩ := hR.exists_edge M
  let E := (InfinityCat.fibre (commutativeModules.toFinPointed proj.{w, u}) (NFin.pt 1) :
    SSet.{u + 1})
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := IsCartesianEdge.exists_two_simplex
    (commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget proj.{w, u}
      (⟨ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hνp⟩ : E _⦋1⦌)
      (isInvertibleEdge_of_edge_eq (f := ν.map (commutativeModules.forget proj.{w, u})) rfl hνi))
    ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hep⟩
    (Subtype.ext (e.tgt_eq.trans ν.tgt_eq.symm))
    ((Edge.CompStruct.idComp h).simplex)
    ((Edge.CompStruct.idComp h).d₀.trans hνa.symm) ((Edge.CompStruct.idComp h).d₁.trans hea.symm)
  have hfa : (commutativeModules.toAlgebras proj.{w, u}).app _ (E.δ 2 τ).1 =
      (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}).σ 0 A := by
    change (commutativeModules.pointToAlgebras proj.{w, u}).app _ (E.δ 2 τ) = _
    rw [SSet.δ_naturality_apply, hτ, (Edge.CompStruct.idComp h).d₂]
    rfl
  let f : Edge (regularModule proj.{w, u} A) (R.app _ M) :=
    Edge.mk ⟨⟨(E.δ 2 τ).1, mem_fibre_of_app_eq (SimplexCategory.σ 0) hfa⟩,
      mem_fibre_of_app_eq (SimplexCategory.σ 0)
        (congrArg (fun w => w.app _ (E.δ 2 τ)) (fibre_ι_comp _ _))⟩
      (Subtype.ext (Subtype.ext ((congrArg Subtype.val ((δ_comp_δ_apply (S := E)
        (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl τ).trans (congrArg (E.δ 1) hτ₁))).trans
          e.src_eq)))
      (Subtype.ext (Subtype.ext ((congrArg Subtype.val ((δ_comp_δ_apply (S := E)
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) τ).trans
          (congrArg (E.δ 1) hτ₀))).trans ν.src_eq)))
  let under : commutativeModules proj.{w, u} ⟶ CatInfty.{u} :=
    commutativeModules.forget proj.{w, u} ≫ inclusion ≫ CatInftyTimes.product
  let f₀ : Edge (regularModule proj.{w, u} A).1.1 (R.app _ M).1.1 :=
    Edge.mk (E.δ 2 τ).1 (congrArg (fun z => z.1.1) f.src_eq) (congrArg (fun z => z.1.1) f.tgt_eq)
  have c : Edge.CompStruct f₀ ν e := Edge.CompStruct.mk τ.1 rfl (congrArg Subtype.val hτ₀)
    (congrArg Subtype.val hτ₁)
  refine ⟨f, (CatInfty.functor (ν.map under)).hom, CatTransfer.isEquivalence_functor
    (hνi.map (inclusion ≫ CatInftyTimes.product)), ?_⟩
  have hedge : (h.map forgetAlgebra).edge = (e.map under).edge :=
    congrArg (fun z => CatInftyTimes.product.app (op ⦋1⦌) (inclusion.app (op ⦋1⦌) z)) hef.symm
  have hA : algebraFunctor h = (CatInfty.functor (e.map under)).hom :=
    functor_hom_of_edge_eq (h.map forgetAlgebra) (e.map under) hedge _ _
  rw [hA]
  exact CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map under)

end FurtherTheory
