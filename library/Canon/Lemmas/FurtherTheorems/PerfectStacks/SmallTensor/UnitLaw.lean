import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.SelfTensorProduct
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitFunctor
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.Quasicategory
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Restriction

/-!
# The unit law of the tensor product of small stable infinity-categories

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category that acts on `M` from the right.  If the two
underlying infinity-categories are small, stable and idempotent complete and the action is exact in
each variable, then the action exhibits `M` as the tensor product of `M` and `A` over `A`.

## Main results

* `FurtherTheorems.PerfectStacks.isEquivalence_of_isLocalization`: restriction along a localisation
  with a section, on classes of functors that correspond.
* `FurtherTheorems.PerfectStacks.exists_isSmallStableTensor_unit`: the unit law.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite InfinityCat FurtherTheory

namespace FurtherTheorems.PerfectStacks

/-- **Restriction along a localisation with a section.**  Let `f : X ⟶ T` be a localisation at `W`
with a section `σ`.  If restriction along `f` and `σ` carries a class `S` of functors on `T` and a
class `B` of functors on `X` that invert `W` to each other, then it is an equivalence. -/
theorem isEquivalence_of_isLocalization {X T E : SSet.{u}} [Quasicategory T] [Quasicategory E]
    {f : X ⟶ T} {W : Set (X _⦋1⦌)} (hf : IsLocalization f W) {σ : T ⟶ X}
    (hσ : AreNaturallyEquivalent (σ ≫ f) (𝟙 T)) {S : Set (((ihom T).obj E) _⦋0⦌)}
    {B : Set (((ihom X).obj E) _⦋0⦌)} (hB : ∀ x ∈ B, ((pre σ).app E).app _ x ∈ S ∧
      ∀ e ∈ W, InfinityCat.IsInvertibleEdge (Edge.mk' (((homVertexEquiv X E).symm x).app _ e)))
    {R : (InfinityCat.fullSubcomplex _ S : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ B}
    (hR : R ≫ (InfinityCat.fullSubcomplex _ B).ι =
      (InfinityCat.fullSubcomplex _ S).ι ≫ (pre f).app E) : InfinityCat.IsEquivalence R := by
  let β := (InfinityCat.fullSubcomplex _ B).ι
  let L : (InfinityCat.fullSubcomplex _ B : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ S :=
    Subcomplex.lift (β ≫ (pre σ).app E) (range_le_fullSubcomplex _ fun x =>
      (hB x.1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)).1)
  have hL : L ≫ (InfinityCat.fullSubcomplex _ S).ι = β ≫ (pre σ).app E := Subcomplex.lift_ι _ _
  have hσ' : AreNaturallyEquivalent ((pre f).app E ≫ (pre σ).app E) (𝟙 ((ihom T).obj E)) := by
    have h := hσ.pre (E := E)
    rwa [pre_id, NatTrans.id_app, pre_map, NatTrans.comp_app] at h
  refine ⟨inferInstance, inferInstance, L, areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · have h := hσ'.symm.comp_left (InfinityCat.fullSubcomplex _ S).ι
    rw [Category.comp_id, ← Category.assoc, ← hR, Category.assoc, ← hL, ← Category.assoc] at h
    exact h
  · obtain ⟨D, hD, _, _, G, -, hG⟩ := hf.2 E inferInstance
    let I := InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E)
    let j : (InfinityCat.fullSubcomplex _ B : SSet.{u}) ⟶ (I : SSet.{u}) :=
      Subcomplex.lift β (range_le_fullSubcomplex _ fun x =>
        (CatTransfer.mem_invertingFunctors_iff _ _).2
          (hB x.1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)).2)
    have hj : j ≫ I.ι = β := Subcomplex.lift_ι _ _
    have h₁ := (hσ'.comp_left G).symm.trans (by
      have := hG.comp_right (I.ι ≫ (pre σ).app E)
      rw [Category.id_comp, Category.assoc, reassoc_of% hD] at this
      exact this)
    rw [Category.comp_id] at h₁
    have h₂ := ((h₁.symm.comp_right D).trans hG).comp_left j |>.comp_right I.ι
    rw [Category.comp_id, hj, Category.assoc, Category.assoc, Category.assoc, hD,
      reassoc_of% hj] at h₂
    change AreNaturallyEquivalent ((L ≫ R) ≫ β) (𝟙 _ ≫ β)
    rw [Category.assoc, hR, reassoc_of% hL, Category.id_comp]
    exact h₂

/-- A functor of two variables that is exact in the first sends an exact functor and an essentially
constant one to an exact functor. -/
theorem isRightExact_lift_comp {K X Y Z : SSet.{u}} [Quasicategory K] [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z] {f : K ⟶ X} {g : K ⟶ Y} {H : X ⊗ Y ⟶ Z}
    (hH : ∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ H))
    (hf : SSet.IsRightExact f) (hg : StableRelativeTensor.IsEssentiallyConstant g) :
    SSet.IsRightExact (lift f g ≫ H) := by
  obtain ⟨b, hb⟩ := hg
  refine FoundationalLemmas.isRightExact_of_areNaturallyEquivalent
    ((InfinityCat.Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl f)
      hb).comp_right H) ?_
  have e : lift f (SSet.const b) ≫ H = f ≫ lift (𝟙 X) (SSet.const b) ≫ H := by
    rw [← Category.assoc f, comp_lift, Category.comp_id, comp_const]
  rw [e]
  exact isRightExact_comp hf (hH b)

open UnitBar in
/-- **The unit law.**  Let `A` act on `M` from the right, by a functor `T` that is exact in each
variable.  If the infinity-categories underlying `A` and `M` are objects of `st`, then the action
exhibits `M` as the tensor product of `M` and `A` over `A`. -/
theorem exists_isSmallStableTensor_unit {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (h : IsLeftTensored (reversedMonoidal p) r)
    (hA : IsSmallStable.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hM : IsSmallStable.{w} (tensoredUnderlying p r : SSet.{u}))
    {F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u})}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F)
    (hD : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D)
    (hT : AreNaturallyEquivalent D (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T))
    (h₁ : ∀ m, SSet.IsRightExact (lift (𝟙 _) (SSet.const m) ≫ T))
    (h₂ : ∀ a, SSet.IsRightExact (lift (SSet.const a) (𝟙 _) ≫ T)) :
    ∃ P : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶
        (tensoredUnderlying p r : SSet.{u}),
      IsSmallStableTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P ∧
      ∀ {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        (_ : S ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A)),
        AreNaturallyEquivalent ((fibre _ _).ι ≫ P)
          (barEnds p r _ ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T) := by
  have hp : IsDeltaMonoidal 1 p := by
    have := h.isDeltaMonoidal.reversedMonoidal
    rwa [RightTensored.reversedMonoidal_reversedMonoidal] at this
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp
    (⟨Category.id_comp p, fun _ he => he⟩ : IsMonoidalFunctor p p (𝟙 A))
  have := quasicategory_nDelta_one.{u}
  have := hl.isCoCartesianFibration.1
  have := hA.1.quasicategory
  have := hM.1.quasicategory
  have : Quasicategory (tensoredUnderlying p
    (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨P, σ, hloc, hσP, hσ₁, hσ₂, hP⟩ := exists_unitFunctor h
  obtain ⟨S, hS, hSe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hp (Category.id_comp p)
  have hb : IsBalancedExact p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P := by
    refine ⟨fun e he => isInvertibleEdge_of_isLocalization hloc he, _, fun y => ?_, fun x => ?_,
      hP hF hD hT hS⟩
    · have e : lift (𝟙 _) (SSet.const y) ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T =
          lift (SSet.const (S.app _ y)) (𝟙 _) ≫ T := by
        rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, const_comp]
      rw [e]
      exact h₂ _
    · have e : lift (SSet.const x) (𝟙 _) ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T =
          S ≫ lift (𝟙 _) (SSet.const x) ≫ T := by
        rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, ← Category.assoc S, comp_lift,
          Category.comp_id, Category.id_comp, comp_const]
      rw [e]
      exact isRightExact_comp hSe.isRightExact (h₁ x)
  obtain ⟨-, -, S', hS'⟩ := id hSe
  refine ⟨P, (isSmallStableTensor_iff hb).2 ⟨⟨hM, hA.of_isEquivalence (F := S')
    ⟨inferInstance, inferInstance, S, hS'.2.symm, hS'.1.symm⟩, hM⟩, fun E _ hE => ?_⟩,
    hP hF hD hT⟩
  refine isEquivalence_of_isLocalization hloc (σ := σ ≫ (fibre _ _).ι)
    (by rwa [Category.assoc]) (fun x hx => ?_) (exactRestriction_ι hb)
  obtain ⟨hinv, H, hH, -, hGH⟩ := hx
  refine ⟨?_, hinv⟩
  change SSet.IsRightExact (homOfVertex _)
  rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex, homVertexEquiv_symm_pre_app,
    Category.assoc]
  refine FoundationalLemmas.isRightExact_of_areNaturallyEquivalent (hGH.comp_left σ) ?_
  have e := isRightExact_lift_comp (f := σ ≫ barEnds p r _ ≫ fst _ _)
    (g := σ ≫ barEnds p r _ ≫ snd _ _) hH
    (FoundationalLemmas.isRightExact_of_areNaturallyEquivalent hσ₁
      (IsSmallStableTensor.isRightExact_id _)) hσ₂
  rwa [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc] at e

/-- An exact functor followed by an equivalence is exact only if the functor is. -/
theorem isRightExact_of_comp_isEquivalence {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z] {F : X ⟶ Y} {R : Y ⟶ Z}
    (hR : InfinityCat.IsEquivalence R) (h : SSet.IsRightExact (F ≫ R)) : SSet.IsRightExact F := by
  obtain ⟨-, -, R', h₁, h₂⟩ := id hR
  have hR' : InfinityCat.IsEquivalence R' := ⟨inferInstance, inferInstance, R, h₂.symm, h₁.symm⟩
  refine FoundationalLemmas.isRightExact_of_areNaturallyEquivalent ?_
    (isRightExact_comp h hR'.isRightExact)
  have e := h₁.comp_left F
  rwa [Category.comp_id, ← Category.assoc] at e

/-- The action `(a, m) ↦ m ⊗ f a` is exact in each variable if the tensor product and `f` are. -/
theorem isRightExact_action {A M B : SSet.{u}} [Quasicategory A] [Quasicategory M] [Quasicategory B]
    {T : A ⊗ M ⟶ M} {R : M ⟶ B} {f : A ⟶ B} {μ : B ⊗ B ⟶ B} (hR : InfinityCat.IsEquivalence R)
    (hf : SSet.IsRightExact f)
    (e : AreNaturallyEquivalent (T ≫ R) (lift (snd _ _ ≫ R) (fst _ _ ≫ f) ≫ μ))
    (h₁ : ∀ b, SSet.IsRightExact (lift (𝟙 _) (SSet.const b) ≫ μ))
    (h₂ : ∀ b, SSet.IsRightExact (lift (SSet.const b) (𝟙 _) ≫ μ)) :
    (∀ m, SSet.IsRightExact (lift (𝟙 _) (SSet.const m) ≫ T)) ∧
      ∀ a, SSet.IsRightExact (lift (SSet.const a) (𝟙 _) ≫ T) := by
  have key {K : SSet.{u}} [Quasicategory K] {a : K ⟶ A ⊗ M}
      (h : SSet.IsRightExact (lift (a ≫ snd _ _ ≫ R) (a ≫ fst _ _ ≫ f) ≫ μ)) :
      SSet.IsRightExact (a ≫ T) := by
    refine isRightExact_of_comp_isEquivalence hR
      (FoundationalLemmas.isRightExact_of_areNaturallyEquivalent ?_ h)
    have e' := e.comp_left a
    rwa [← Category.assoc, ← Category.assoc a (lift _ _), comp_lift] at e'
  refine ⟨fun m => key ?_, fun a => key ?_⟩
  · have e₁ := isRightExact_comp hf (h₂ (R.app _ m))
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id] at e₁
    rwa [lift_snd_assoc, lift_fst_assoc, const_comp, Category.id_comp]
  · have e₁ := isRightExact_comp hR.isRightExact (h₁ (f.app _ a))
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id] at e₁
    rwa [lift_snd_assoc, lift_fst_assoc, const_comp, Category.id_comp]

open UnitBar in
/-- **The unit law for a monoidal functor.**  Let `f : A ⟶ B` be a monoidal functor that is exact,
and let the tensor product of `B` be exact in each variable.  Then `B` is the tensor product of `B`
and `A` over `A`. -/
theorem exists_isSmallStableTensor_rightModuleOfFunctor {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B} (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (hA : IsSmallStable.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hB : IsSmallStable.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hfe : SSet.IsRightExact (fibreMap f hf.1 (NDelta.pt fun _ => ⦋1⦌)))
    {μ : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hμ : IsMonoidalProduct q μ)
    (h₁ : ∀ b, SSet.IsRightExact (lift (𝟙 _) (SSet.const b) ≫ μ))
    (h₂ : ∀ b, SSet.IsRightExact (lift (SSet.const b) (𝟙 _) ≫ μ)) :
    ∃ P, IsSmallStableTensor.{w} p (rightModuleOfFunctor.toAlgebra q f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) (T := deltaUnderlying 1 q) P := by
  have key : ∀ S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex,
      S = selfTensored (reversedMonoidal q) →
        ∃ P, IsSmallStableTensor.{w} p (pullback.fst f (S.ι ≫ arrowEnd B 1))
          (leftModuleOfFunctor.toAlgebra p (𝟙 A)) (T := deltaUnderlying 1 q) P := by
    rintro _ rfl
    have h : IsLeftTensored (reversedMonoidal p)
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) :=
      LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
        hq.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hf)
    obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_rightSource hp hq hf.1
    obtain ⟨F, D, T, hF, hD, hT, -⟩ := RightTensored.exists_action.{0} h
    have : Quasicategory (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) := hA.1.quasicategory
    have := hB.1.quasicategory
    have := hRe.1
    obtain ⟨-, -, R', hR'⟩ := id hRe
    have hM := hB.of_isEquivalence (F := R')
      ⟨inferInstance, inferInstance, R, hR'.2.symm, hR'.1.symm⟩
    have e := areNaturallyEquivalent_rightAction hp hf hF hD hT hR hμ
    obtain ⟨h₁', h₂'⟩ := isRightExact_action hRe hfe e h₁ h₂
    obtain ⟨P, hP, -⟩ := exists_isSmallStableTensor_unit h hA hM hF hD hT h₁' h₂'
    exact ⟨P ≫ R, hP.comp_isEquivalence hRe hB⟩
  exact key _ (ModuleReversal.rightSelfTensored_eq_selfTensored q)

end FurtherTheorems.PerfectStacks
