import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.ChainFactorization.SelfCentre
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# The actions of the unit in a join-semilattice

The unit acts on every algebra over the little cubes, functorially in the algebra.

## Main results

* `FurtherTheory.unitMap_eq_cubesProduct`: the algebra part of the action of the unit is the
  algebra of the least element.
* `FurtherTheory.exists_unitActions`: the actions of the unit as a map out of the algebras.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {d : ℕ}

open Classical in
/-- On products of unions of intervals and of cubes the action of the unit is the algebra of the
least element. -/
theorem unitMap_eq_cubesProduct
    (B : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    (intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
        weightedMap B isSelection_marked =
      cubesProduct (Nat.add_comm 1 d) ≫ cubeAlgebraMap (d + 1) (⊥ : L) := by
  have hproj : ((intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
        weightedMap B isSelection_marked) ≫ JoinFam.proj L =
      (cubesProduct (Nat.add_comm 1 d) ≫ cubeAlgebraMap (d + 1) (⊥ : L)) ≫
        JoinFam.proj L := by
    rw [Category.assoc, weightedMap_comp_proj, Category.assoc,
      (isSymMonFunctor_cubeAlgebraMap (⊥ : L)).1, cubesProduct_comp_proj,
      ← intervalModules_comp_moduleEnvelope]
    rfl
  refine JoinFam.hom_ext hproj ?_
  rintro ⟨x, s⟩
  obtain ⟨p, c, rfl⟩ := exists_eq_cubesVertex x
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex s
  have hm : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = m :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _)
  let X : ModuleFamily.{u} :=
    ⟨p, leftModuleOperad.Pair.mk (∑ i, c i) ∅, fun a => (finSigmaFinEquiv.symm a).1⟩
  let z : Fin (p * m) → ℕ := fun z => c (finProdFinEquiv.symm z).1 * k (finProdFinEquiv.symm z).2
  let v : ((cubeFamilies.{u} 1 : SSet.{u}) ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋0⦌ :=
    (cubesVertex c, cubesVertex k)
  have hl : JoinFam.vertexFam ((((intervalModules ▷
      (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_marked)).app _ v) =
      JoinFam.vertexFam ((actionMap (unitAction B)).app _
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), cubesVertex k)) := by
    rw [show actionMap (unitAction B) = weightedMap B isSelection_marked from
      (homVertexEquiv _ _).symm_apply_apply _,
      ← intervalModules_app_cubesVertex c]
    rfl
  have hr : JoinFam.vertexFam ((cubesProduct (Nat.add_comm 1 d) ≫
      cubeAlgebraMap (d + 1) (⊥ : L)).app _ v) =
      JoinFam.vertexFam ((algebraFunctor (cubeAlgebra (d + 1) (⊥ : L))).app _ (cubesVertex z)) := by
    rw [algebraFunctor_cubeAlgebra,
      ← cubesProduct_app_cubesVertex (Nat.add_comm 1 d) c k]
    rfl
  have hcr : (JoinFam.vertexFam ((cubesProduct (Nat.add_comm 1 d) ≫
      cubeAlgebraMap (d + 1) (⊥ : L)).app _ v)).card = p * m := by
    rw [hr]
    exact (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (cubesVertex z))
        (isSymMonFunctor_algebraFunctor (cubeAlgebra (d + 1) (⊥ : L))).1)).trans
      (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _))
  have hcl : (JoinFam.vertexFam ((((intervalModules ▷
      (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_marked)).app _ v)).card = p *
          m :=
    (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) v) hproj)).trans hcr
  refine ComposableArrows.ext₀ (JoinFam.ext_memOr hcl hcr ⊥ fun j => ?_)
  change JoinFam.memOr (JoinFam.vertexFam _) ⊥ j = JoinFam.memOr (JoinFam.vertexFam _) ⊥ j
  rw [hl, hr]
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine Eq.trans ?_ (cubeValue_eq (cubeAlgebra (d + 1) (⊥ : L)) z _).symm
  rw [oneCubeValue_cubeAlgebra, ite_self]
  have gen : ∀ (n : ℕ) (hn : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = n)
      (a : Fin n), JoinFam.memOr (JoinFam.vertexFam ((actionMap (unitAction B)).app _
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌),
          cubesVertex k))) ⊥ (finProdFinEquiv (i, a)) =
        if hasPoint (fun X : ModuleFamily.{u} => X.points.2) X i then
          algebraValue B (cubesVertex k) a else ⊥ := by
    rintro n rfl a
    exact actionValue_weightedAction (cubesVertex k) isSelection_marked X i a
  exact (gen m hm a).trans (if_neg fun ⟨j, hj, _⟩ => hj.elim)

/-- The functors of two variables of the unit acting on the algebras of a family. -/
theorem exists_unitActions {K : SSet.{u}}
    (k : K ⟶ (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u})) :
    ∃ S : K ⟶ (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))).obj
        (nerve (JoinFam L)),
      Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) (JoinFam.proj L) ∧
        S ≫ (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{u} d : SSet.{u}))).app _ =
          k ≫ (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L)).ι ∧
        MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre
            (intervalModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app _) =
          fst _ K ≫ cubesProduct (Nat.add_comm 1 d) ≫ cubeAlgebraMap (d + 1) (⊥ : L) := by
  let E : SSet.{u} := (cubeFamilies.{u} d : SSet.{u})
  let T := FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L)
  let ev : E ⊗ K ⟶ nerve (JoinFam L) := MonoidalClosed.uncurry (k ≫ T.ι)
  have hev : ev ≫ JoinFam.proj L = fst _ _ ≫ cubeFamilies.proj d :=
    uncurry_sections_comp (k ≫ Subcomplex.homOfLE (inf_le_left : T ≤ _))
  let W : nerve ModuleFamily.{u} ⊗ nerve (JoinFam L) ⟶ nerve (JoinFam L) :=
    { app := fun _ => ↾fun y => Functor.prod' y.1 y.2 ⋙ weightTensor (hasPoint _)
        (hasPoint_map isSelection_marked)
      naturality := fun _ _ _ => rfl }
  let G : (nerve ModuleFamily.{u} ⊗ E) ⊗ K ⟶ nerve (JoinFam L) :=
    (α_ _ _ _).hom ≫ nerve ModuleFamily.{u} ◁ ev ≫ W
  have hG : G ≫ JoinFam.proj L = fst _ _ ≫ smashProj moduleEnvelope (cubeFamilies.proj.{u} d) := by
    have h : G ≫ JoinFam.proj L = lift (fst _ _ ≫ fst _ _ ≫ moduleEnvelope)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ ev ≫ JoinFam.proj L) ≫ smashNFin := rfl
    rw [h, hev, lift_fst_assoc]
    rfl
  have hv : ∀ {A : SSet.{u}} (H : A ⊗ K ⟶ nerve (JoinFam L)) (a : A _⦋0⦌) (B : K _⦋0⦌),
      H.app _ (a, B) = (lift (𝟙 A) (SSet.const B) ≫ H).app _ a := fun H a B =>
    congrArg (fun b => H.app _ (a, b)) (SSet.const_app_vertex B a).symm
  have hevB : ∀ B : K _⦋0⦌, lift (𝟙 E) (SSet.const B) ≫ ev = algebraFunctor (k.app _ B) :=
    fun B => (homVertexEquiv_symm_app_eq_lift_comp_uncurry (k ≫ T.ι) B).symm
  have hB : ∀ B : K _⦋0⦌, lift (𝟙 _) (SSet.const B) ≫ G =
      weightedMap (k.app _ B) isSelection_marked := fun B => by
    rw [weightedMap, ← hevB]
    rfl
  have hr : ∀ {A A' : SSet.{u}} (f : A ⟶ A') (B : K _⦋0⦌) (H : A' ⊗ K ⟶ nerve (JoinFam L)),
      lift (𝟙 A) (SSet.const B) ≫ f ▷ K ≫ H = f ≫ lift (𝟙 A') (SSet.const B) ≫ H :=
    fun _ _ _ => rfl
  obtain ⟨g, hg⟩ := exists_hom_sections G hG
  refine ⟨g ≫ (sections _ _).ι, le_inf ?_ (range_le_fullSubcomplex _ fun B => ?_), ?_, ?_⟩
  · rintro Δ _ ⟨x, rfl⟩
    exact (g.app Δ x).2
  · intro e e' he he'
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, hg, hB]
    exact isCoCartesianEdge_weightedMap _ _ e e' he he'
  · refine MonoidalClosed.uncurry_injective ?_
    rw [SectionKan.uncurry_pre, hg]
    refine JoinFam.hom_ext ?_ ?_
    · rw [Category.assoc, hG, whiskerRight_fst_assoc, moduleInclusion_comp_smashProj]
      exact hev.symm
    · rintro ⟨x, B⟩
      rw [hv, hv, hr, hB, moduleInclusion_comp_weightedMap]
      exact congrArg (fun φ => φ.app _ x) (hevB B).symm
  · rw [SectionKan.uncurry_pre, hg]
    refine JoinFam.hom_ext ?_ ?_
    · rw [Category.assoc, hG, whiskerRight_fst_assoc, Category.assoc, Category.assoc,
        (isSymMonFunctor_cubeAlgebraMap (⊥ : L)).1, cubesProduct_comp_proj,
        ← intervalModules_comp_moduleEnvelope]
      rfl
    · rintro ⟨x, B⟩
      rw [hv, hv, hr, hB, unitMap_eq_cubesProduct, lift_fst_assoc, Category.id_comp]

end FurtherTheory
