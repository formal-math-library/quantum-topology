import Canon.LanglandsStatement.GlobalAutomorphicFamily

/-!
# The loops where the half twist on the curve is asked

The parts of an object of the family of sheaves on the global spaces have identity operations, so
over the module a point has a single cut and a single root.  Every dg point of such a part is the
start of a loop that changes the sign of this root, and there the half twist on the curve is asked.

## Main results

* `LanglandsTheory.subsingleton_globalCut_of_hom_eq_id`
* `LanglandsTheory.exists_isGlobalNegationLoop_part`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

/-- An operation with an identity as morphism has one cut. -/
theorem subsingleton_globalCut_of_hom_eq_id (Y : HeckeActionOperad.{w}) :
    Subsingleton (GlobalCut (⟨Y, Y, 𝟙 Y⟩ : ModuleOperation.{w})) := by
  refine ⟨fun c c' => Subtype.ext (GlobalNode.ext ?_ (c.2.trans c'.2.symm))⟩
  have key : ∀ n : GlobalNode (⟨Y, Y, 𝟙 Y⟩ : ModuleOperation.{w}), n.inputs = ∅ := fun n =>
    Set.eq_empty_of_forall_notMem fun a ha => Bool.false_ne_true (n.inputs_subset ha).1
  rw [key c.1, key c'.1]

/-- The output of an operation with a colour as output comes before the position of the
module. -/
theorem toFun_algebraEmbedding_ne (Y : HeckeActionOperad.{w})
    (b : Fin Y.points.index.card) :
    algebraEmbedding.toFun Y b ≠ ModuleOperation.modulePosition Y := fun h => by
  have h' : (b : ℕ) = Y.points.index.card + Y.scalars.card := congrArg Fin.val h
  omega

/-- So does a scalar output. -/
theorem toFun_scalarEmbedding_ne (Y : HeckeActionOperad.{w})
    (b : Fin Y.scalars.card) :
    scalarEmbedding.toFun Y b ≠ ModuleOperation.modulePosition Y := fun h =>
  Fin.castSucc_ne_last b (Fin.natAdd_injective _ _ h)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

omit [Algebra.FiniteType k H] in
/-- Every chain with roots on the curve has the automorphism that changes the signs of the
roots. -/
theorem exists_isNegation_onCurve (A : RootedGlobalChain.{u, u + 1} L) :
    ∃ f : A ⟶ A, RootedGlobalChain.IsNegation f := by
  refine ⟨⟨GlobalChain.Hom.id A.chain, fun {D c} h => (gerbeNeg L).hom.app (A.rootPoint D) ≫
    RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h), fun {D c} h => ?_⟩, rfl,
    fun {D c} h e x => ?_⟩
  · refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [RootedGlobalChain.castPoint_point (RootedGlobalChain.eq_of_eq_lift_id h)
      (congrArg Subtype.val h).le]
    exact Category.id_comp _
  · exact (SquareRootPoint.comp_root _ _ x).trans
      ((SquareRootPoint.Hom.root (RootedGlobalChain.castPoint e)).map_neg x)

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- A chain over an operation whose output is the module is a chain on the curve. -/
theorem exists_eq_left (c : HeckeChain χ hχ)
    (hc : ((HeckeChain.toBase χ hχ).obj c).1.root =
      ModuleOperation.modulePosition ((HeckeChain.toBase χ hχ).obj c).1.tgt) :
    ∃ A : RootedGlobalChain.{u, u + 1} L, c = Collage.left A := by
  rcases c with A | B | B
  · exact ⟨A, rfl⟩
  · exact absurd hc (toFun_algebraEmbedding_ne _ _)
  · exact absurd hc (toFun_scalarEmbedding_ne _ _)

/-- An element of a pullback from compatible elements. -/
private theorem exists_lift {A B C : SSet.{u + 1}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} (a : A _⦋n⦌)
    (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    ∃ w : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ w = a ∧ (pullback.snd f g).app _ w = b := by
  have e : SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ g :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ e),
    (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ a),
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ b)⟩

/-- Elements of a pullback agree when their projections do. -/
private theorem pullback_ext {A B C : SSet.{u + 1}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    {v w : (pullback f g) _⦋n⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₁).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm)))

/-- At a point whose chain is on the curve there is a loop changing the signs of the roots,
constant on the operations. -/
theorem exists_isGlobalNegationLoop
    (v : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋0⦌)
    (A : RootedGlobalChain.{u, u + 1} L)
    (hA : (globalAutomorphicPoints.toChains χ hχ).app _
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ v) =
        ComposableArrows.mk₀ (Collage.left A : HeckeChain χ hχ)) :
    ∃ e, IsGlobalNegationLoop χ hχ e ∧
      (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)).δ 1 e = v ∧
      (globalOperations χ hχ).app _ e =
        (nerve HeckeOperation.{u}).σ 0 ((globalOperations χ hχ).app _ v) := by
  obtain ⟨f, hf⟩ := exists_isNegation_onCurve A
  let S := nerve HeckeOperation.{u} ⊗ animatedAlgebras k
  let z₀ := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ v
  let R := (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ v
  let s₀ : S _⦋0⦌ := (globalAutomorphicPoints χ hχ).hom.app _ z₀
  let c : HeckeChain χ hχ := Collage.left A
  let g : c ⟶ c := (Collage.inclLeft (P := partMaps χ hχ)).map f
  have h₀ : (reducedHeckeChains (k := k)).app _ s₀ =
      (nerveMap (HeckeChain.toBase χ hχ)).app (op ⦋0⦌) (ComposableArrows.mk₀ c) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋0⦌))
        z₀).trans (congrArg ((nerveMap (HeckeChain.toBase χ hχ)).app (op ⦋0⦌)) hA)
  have hg : (HeckeChain.toBase χ hχ).map g = 𝟙 _ := by
    have h : (HeckeChain.toBase χ hχ).map g =
        ((GlobalChain.toOperation ⋙ ModuleOperation.toOperation).prod' GlobalChain.toAlgebra).map
          ((RootedGlobalChain.toChain L).map f) := rfl
    rw [h, show (RootedGlobalChain.toChain L).map f = 𝟙 A.chain from hf.1]
    exact CategoryTheory.Functor.map_id _ _
  have h₁ : (reducedHeckeChains (k := k)).app (op ⦋1⦌) (S.σ 0 s₀) =
      (nerveMap (HeckeChain.toBase χ hχ)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
    rw [SSet.σ_naturality_apply, h₀]
    exact (congrArg ((nerve (HeckeOperationWithAlgebra k)).σ 0)
      (ComposableArrows.ext₀ rfl :
        _ = ComposableArrows.mk₀ ((HeckeChain.toBase χ hχ).obj c))).trans
          ((nerve.σ₀_mk₀_eq _).trans (ComposableArrows.ext₁ rfl rfl
            (hg.symm.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))))
  obtain ⟨z, hz, hc⟩ := exists_lift _ _ _ _ h₁
  have hzδ : (globalAutomorphicPoints χ hχ).left.δ 1 z = z₀ := by
    refine pullback_ext _ _ ?_ ?_
    · refine (SSet.δ_naturality_apply (pullback.fst _ _) 1 z).trans ?_
      exact (congrArg (S.δ 1) hz).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s₀)
    · refine (SSet.δ_naturality_apply (pullback.snd _ _) 1 z).trans ?_
      refine (congrArg ((nerve (HeckeChain χ hχ)).δ 1) hc).trans ?_
      exact (ComposableArrows.ext₀ rfl :
        (nerve (HeckeChain χ hχ)).δ 1 (ComposableArrows.mk₁ g) = ComposableArrows.mk₀ c).trans
          hA.symm
  have hv : (globalAutomorphicPoints.toAlgebras χ hχ).app _ z₀ = (toAnimated k).app _ R :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) (op ⦋0⦌)) v
  obtain ⟨e, he, hR⟩ := exists_lift (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) z
    ((DGAlgebra k).σ 0 R) ((congrArg Prod.snd hz).trans
      ((congrArg ((animatedAlgebras k).σ 0) hv).trans
        (SSet.σ_naturality_apply (toAnimated k) 0 R).symm))
  refine ⟨e, ⟨?_, ?_, A, f, hf, ?_⟩, ?_, ?_⟩
  · rw [he]
    exact hz.trans (congrArg (S.σ 0)
      ((congrArg (S.δ 1) hz).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s₀)).symm)
  · rw [hR]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R).symm
  · rw [he]
    exact hc
  · refine pullback_ext _ _ ?_ ?_
    · exact (SSet.δ_naturality_apply (pullback.fst _ _) 1 e).trans ((congrArg _ he).trans hzδ)
    · exact (SSet.δ_naturality_apply (pullback.snd _ _) 1 e).trans
        ((congrArg _ hR).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))
  · exact (congrArg (fun t => (globalAutomorphicPoints.toOperation χ hχ).app _ t) he).trans
      (congrArg Prod.fst hz)

/-- **At every dg point of the part of an object at the module the half twist on the curve is
asked**: a loop constant on the parts starts there and changes the sign of the root. -/
theorem exists_isGlobalNegationLoop_part (x : (globalHeckeSheaves χ hχ) _⦋0⦌)
    (v : (partPoints (globalOperations χ hχ) x.1) _⦋0⦌)
    (hv : let ρ : HeckeOperation.{u} := ((globalOperations χ hχ).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation x.1)) (globalOperations χ hχ)).app _ v) :
        ComposableArrows _ 0).left
      ρ.root = ModuleOperation.modulePosition ρ.tgt) :
    ∃ e : (partPoints (globalOperations χ hχ) x.1) _⦋1⦌,
      (partPoints (globalOperations χ hχ) x.1).δ 1 e = v ∧
      (pullback.fst (nerveMap (SubOperation.toOperation x.1)) (globalOperations χ hχ)).app _ e =
        (nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).σ 0
          ((nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).δ 1
            ((pullback.fst (nerveMap (SubOperation.toOperation x.1))
              (globalOperations χ hχ)).app _ e)) ∧
      IsGlobalNegationLoop χ hχ
        ((pullback.snd (nerveMap (SubOperation.toOperation x.1)) (globalOperations χ hχ)).app _
          e) := by
  let ω := globalOperations χ hχ
  let N := nerve (SubOperation HeckeActionOperad.toFinPtd x.1)
  let r₀ := (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ v
  let q₀ : N _⦋0⦌ := (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ v
  let z₀ := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ r₀
  have hbase := congrArg
    (fun φ => (φ.app _ z₀ : ComposableArrows (HeckeOperationWithAlgebra k) 0).left.1)
    (pullback.condition (f := reducedHeckeChains (k := k))
      (g := nerveMap (HeckeChain.toBase χ hχ)))
  let c : ComposableArrows (HeckeChain χ hχ) 0 :=
    (globalAutomorphicPoints.toChains χ hχ).app _ z₀
  obtain ⟨A, hA⟩ := exists_eq_left χ hχ c.left
    ((congrArg (fun o : HeckeOperation.{u} => o.root = ModuleOperation.modulePosition o.tgt)
      hbase).mp hv)
  obtain ⟨e', he', hδ, hω⟩ :=
    exists_isGlobalNegationLoop χ hχ r₀ A (ComposableArrows.ext₀ hA)
  have hq : (nerveMap (SubOperation.toOperation x.1)).app _ (N.σ 0 q₀) = ω.app _ e' :=
    (SSet.σ_naturality_apply _ 0 q₀).trans ((congrArg ((nerve HeckeOperation.{u}).σ 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation x.1)) (g := ω)) (op ⦋0⦌)) v)).trans hω.symm)
  obtain ⟨e, hq', hr⟩ := exists_lift (nerveMap (SubOperation.toOperation x.1)) ω _ _ hq
  have hqδ : N.δ 1 (N.σ 0 q₀) = q₀ := SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) q₀
  refine ⟨e, pullback_ext _ _ ?_ ?_, ?_, hr.symm ▸ he'⟩
  · exact (SSet.δ_naturality_apply (pullback.fst _ _) 1 e).trans ((congrArg _ hq').trans hqδ)
  · exact (SSet.δ_naturality_apply (pullback.snd _ _) 1 e).trans ((congrArg _ hr).trans hδ)
  · exact hq'.trans (congrArg (N.σ 0) ((congrArg (N.δ 1) hq').trans hqδ).symm)

end LanglandsTheory

end
