import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianChains
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianCylinder

/-!
# The global spaces lift backwards along operations that forget colours

A family of arrows of operations, each an identity or a node bijective map, lifts to the global
spaces from its end, over constant algebras and relative to a part where it is constant.  So it is
for the maps between parts of an operation that forgets colours.  The change of the signs of all
roots commutes with every map of chains on the curve.

See more: Gaitsgory's outline for GL(2), the spaces of Hecke actions.

## Main results

* `LanglandsTheory.exists_globalPoints_lift`: the lifts.
* `LanglandsTheory.liftsAlongParts_forgetting`: those along the parts of an operation that forgets
  colours.
* `LanglandsTheory.negation_comp`: the negations are natural.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The arrows of a cylinder of chains of operations over constant algebras. -/
theorem arrow_reducedHeckeChains {C : SSet.{u + 1}} (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (α : C ⟶ animatedAlgebras k) (c : C _⦋0⦌) :
    ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge
        (lift (nerveArrowCylinder θ) (fst _ _ ≫ α) ≫ reducedHeckeChains (k := k)) c)) =
      ComposableArrows.mk₁
        (((nerveEquiv (θ.app (op ⦋0⦌) c)).hom,
          𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
          ((((nerveEquiv (θ.app (op ⦋0⦌) c)).left,
            nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
              HeckeOperationWithAlgebra k) ⟶ ((nerveEquiv (θ.app (op ⦋0⦌) c)).right, _)) := by
  refine ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans ?_
  have h₁ := arrowCylinder_component θ c
  have h₂ : (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) (C.σ 0 c) =
      ComposableArrows.mk₁
        (𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) := by
    rw [σ_naturality_apply, show (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c =
      ComposableArrows.mk₀ (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))
      from ComposableArrows.ext₀ rfl, nerve.σ₀_mk₀_eq]
    rfl
  refine (congrArg₂ (fun (a : ComposableArrows HeckeOperation.{u} 1)
    (b : ComposableArrows (CommAlgCat.{u} k) 1) => Functor.prod' a b) h₁ h₂).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chains and the algebra of a point lie over one pair of an operation and an algebra. -/
theorem toChains_toBase :
    globalAutomorphicPoints.toChains χ hχ ≫ nerveMap (HeckeChain.toBase χ hχ) =
      (globalAutomorphicPoints χ hχ).hom ≫ reducedHeckeChains (k := k) :=
  pullback.condition.symm

/-- **The global spaces lift backwards along arrows that keep the nodes**, from the end of a
family of arrows, relative to a part where it is constant and over constant algebras. -/
theorem exists_globalPoints_lift [CharZero k] {C : SSet.{u + 1}}
    (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (hθ : ∀ c : C _⦋0⦌, KeepsNodes (nerveEquiv (θ.app _ c))) (A : C.Subcomplex)
    (w : C ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ))
    (hw : w ≫ globalOperations χ hχ = θ ≫ nerveMap Arrow.rightFunc)
    (hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ globalOperations χ hχ) :
    ∃ l : C ⊗ Δ[1] ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ),
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ globalOperations χ hχ = nerveArrowCylinder θ ∧
      l ≫ pullback.snd _ _ = fst _ _ ≫ w ≫ pullback.snd _ _ := by
  let γ : C ⟶ (globalAutomorphicPoints χ hχ).left := w ≫ pullback.fst _ _
  let φ : C ⟶ nerve (HeckeChain χ hχ) := γ ≫ globalAutomorphicPoints.toChains χ hχ
  let α : C ⟶ animatedAlgebras k := γ ≫ globalAutomorphicPoints.toAlgebras χ hχ
  let h : C ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
    lift (nerveArrowCylinder θ) (fst _ _ ≫ α)
  have hγ₁ : γ ≫ (globalAutomorphicPoints χ hχ).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc :=
    (Category.assoc _ _ _).trans hw
  have hι₁ : ι₁ ≫ h = γ ≫ (globalAutomorphicPoints χ hχ).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_nerveArrowCylinder, ← hγ₁]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc]
  have hAh : A.ι ▷ Δ[1] ≫ h = fst _ _ ≫ A.ι ≫ γ ≫ (globalAutomorphicPoints χ hχ).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [h, Category.assoc, lift_fst]
      exact hA.trans (congrArg (fun t => fst _ _ ≫ A.ι ≫ t) (Category.assoc _ _ _).symm)
    · simp only [h, α, Category.assoc, lift_snd, whiskerRight_fst_assoc]
  have hφ : φ ≫ nerveMap (HeckeChain.toBase χ hχ) =
      γ ≫ (globalAutomorphicPoints χ hχ).hom ≫ reducedHeckeChains (k := k) :=
    (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) (toChains_toBase χ hχ))
  obtain ⟨G, hG₁, hG, hGA⟩ := exists_cartesian_cylinder (HeckeChain.toBase χ hχ) φ
    (h ≫ reducedHeckeChains) (by rw [reassoc_of% hι₁, hφ]) A
    (by rw [reassoc_of% hAh, hφ]) fun c => by
      have hy : nerveEquiv ((φ ≫ nerveMap (HeckeChain.toBase χ hχ)).app (op ⦋0⦌) c) =
          ((nerveEquiv ((γ ≫ (globalAutomorphicPoints χ hχ).hom ≫ fst _ _).app (op ⦋0⦌) c),
            nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c)) :
              HeckeOperationWithAlgebra k) := by
        rw [hφ]
        rfl
      have hy₁ : ((HeckeChain.toBase χ hχ).obj (nerveEquiv (φ.app (op ⦋0⦌) c))).1 =
          (nerveEquiv (θ.app (op ⦋0⦌) c)).right := by
        refine (congrArg Prod.fst hy).trans ?_
        rw [hγ₁]
        rfl
      obtain ⟨x, m, hm⟩ := exists_isStronglyCartesian_of_keepsNodes χ hχ
        (nerveEquiv (φ.app (op ⦋0⦌) c)) (nerveEquiv (θ.app (op ⦋0⦌) c)) (hθ c) hy₁
      refine ⟨x, m, isStronglyCartesian_of_mk_eq _ ?_ hm⟩
      have hy₂ : ((HeckeChain.toBase χ hχ).obj (nerveEquiv (φ.app (op ⦋0⦌) c))).2 =
          nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c) :=
        (congrArg Prod.snd hy).trans rfl
      rw [hy₂]
      exact (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) 1 => Arrow.mk z.hom)
        (arrow_reducedHeckeChains θ α c)).symm
  have hl : h ≫ reducedHeckeChains = G ≫ nerveMap (HeckeChain.toBase χ hχ) := hG.symm
  let p : C ⊗ Δ[1] ⟶ (globalAutomorphicPoints χ hχ).left := pullback.lift h G hl
  have hp : p ≫ (globalAutomorphicPoints χ hχ).hom = h := pullback.lift_fst _ _ _
  refine ⟨pullback.lift p (fst _ _ ≫ w ≫ pullback.snd _ _) ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc p, hp, lift_snd]
    simp only [α, γ, Category.assoc, pullback.condition]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hp).trans hι₁)
      · exact (Category.assoc _ _ _).trans
          ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans hG₁)
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc]
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (A.ι ▷ _ ≫ ·) hp).trans ?_)
        exact hAh.trans (by simp only [γ, Category.assoc]; rfl)
      · refine (Category.assoc _ _ _).trans ((congrArg (A.ι ▷ _ ≫ ·)
          (pullback.lift_snd _ _ _)).trans ?_)
        have e : ∀ {P Q R S T U : SSet.{u + 1}} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ T)
            (g : T ⟶ U), a ≫ b ≫ (c ≫ d) ≫ g = (a ≫ b ≫ c ≫ d) ≫ g := by intros; simp
        exact hGA.trans (e _ _ _ _ _)
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
  · rw [pullback.lift_fst_assoc, reassoc_of% hp, lift_fst]
  · rw [pullback.lift_snd]

/-- The same, as backward lifts along the arrows that keep the nodes. -/
theorem liftsBackwardsAlong_keepsNodes [CharZero k] :
    LiftsBackwardsAlong (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) KeepsNodes :=
  fun _ θ hθ A w hw hA => exists_globalPoints_lift χ hχ θ hθ A w hw hA

/-- **The global spaces lift backwards along the parts of an operation that forgets colours** and
keeps the labels of the module. -/
theorem liftsAlongParts_forgetting [CharZero k] {Y : HeckeActionOperad.{u + 1}} {t : ℕ}
    (f : Y ⟶ HeckeActionOperad.moduleObject t) (hact : ∀ a, f.act a = none)
    (hscalars : ∀ i, f.scalars i ≠ MarkedPos.marked ()) (hlabel : Function.Bijective f.label) :
    LiftsAlongParts (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (ComposableArrows.mk₁ f) :=
  (liftsBackwardsAlong_keepsNodes χ hχ).mono fun _ ⟨_, _, g, e⟩ =>
    e ▸ keepsNodes_subOperation f hact hscalars hlabel g

omit [Algebra.FiniteType k H] in
/-- **The negations are natural**: changing the signs of all roots commutes with every map of
chains on the curve. -/
theorem negation_comp {A B : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ B) {a : A ⟶ A} {b : B ⟶ B}
    (ha : RootedGlobalChain.IsNegation a) (hb : RootedGlobalChain.IsNegation b) :
    a ≫ f = f ≫ b := by
  have hc : (a ≫ f).chain = (f ≫ b).chain := by
    change GlobalChain.Hom.comp a.chain f.chain = GlobalChain.Hom.comp f.chain b.chain
    rw [ha.1, hb.1, GlobalChain.Hom.id_comp, GlobalChain.Hom.comp_id]
  refine RootedGlobalChain.Hom.ext' hc fun {D c} h h' => ?_
  have ea : D = (c.lift f.chain.operation).lift a.chain.operation :=
    h.trans (Subtype.ext (c.1.lift_comp _ _))
  have eb : D = (c.lift b.chain.operation).lift f.chain.operation :=
    h'.trans (Subtype.ext (c.1.lift_comp _ _))
  have eD : D = c.lift f.chain.operation :=
    RootedGlobalChain.eq_of_eq_lift_id (ha.1 ▸ ea)
  have ec : c.lift b.chain.operation = c :=
    (congrArg (fun g : GlobalChain.Hom B.chain B.chain => c.lift g.operation) hb.1).trans
      (Subtype.ext c.1.lift_id)
  rw [show (a ≫ f).root h = _ from RootedGlobalChain.Hom.comp_root a f h ea rfl,
    show (f ≫ b).root h' = _ from RootedGlobalChain.Hom.comp_root f b h' eb rfl]
  refine AddMonoidHom.ext fun x => ?_
  rw [SquareRootPoint.comp_root, SquareRootPoint.comp_root, ha.2 ea eD x, hb.2 rfl ec, map_neg]
  refine congrArg Neg.neg ?_
  exact (congrArg _ (RootedGlobalChain.castPoint_root eD x)).trans
    ((RootedGlobalChain.Hom.rootMap_rootCast f eD ec eb rfl x).symm.trans
      (RootedGlobalChain.castPoint_root ec _).symm)

end LanglandsTheory

end
