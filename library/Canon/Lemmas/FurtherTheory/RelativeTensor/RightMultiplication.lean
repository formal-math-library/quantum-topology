import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitAction
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# The right action along a monoidal functor

A monoidal functor `f : A ⟶ B` lets `A` act on `B` from the right by `(b, a) ↦ b ⊗ f a`.  This
action is the left action of the reverse of `A` on the reverse of `B`; here it is read over `A`
itself.

## Main results

* `FurtherTheory.UnitBar.areNaturallyEquivalent_rightAction`: the action is `b ⊗ f a`.
* `FurtherTheory.UnitBar.exists_isEquivalence_rightSource`: the infinity-category acted on is that
  of `B`.
* `FurtherTheory.UnitBar.areNaturallyEquivalent_transport`: maps that preserve coCartesian edges
  commute with transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.UnitBar

section Transport

variable {X Y S S' : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S'}

/-- A map that carries coCartesian edges to such edges over another base commutes with the
transport functors. -/
theorem areNaturallyEquivalent_transport (hq' : IsCoCartesianFibration q') {h : X ⟶ Y} {φ : S ⟶ S'}
    (hφ : h ≫ q' = q ≫ φ) (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (h.app _ e))
    {s t : S _⦋0⦌} {e : Edge s t} {s' t' : S' _⦋0⦌} {e' : Edge s' t'}
    (he : φ.app _ e.edge = e'.edge) {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q e F) {F' : (fibre q' s' : SSet.{u}) ⟶ fibre q' t'}
    (hF' : IsAssociatedFunctor q' e' F') {a : (fibre q s : SSet.{u}) ⟶ fibre q' s'}
    (ha : a ≫ (fibre q' s').ι = (fibre q s).ι ≫ h) {b : (fibre q t : SSet.{u}) ⟶ fibre q' t'}
    (hb : b ≫ (fibre q' t').ι = (fibre q t).ι ≫ h) :
    AreNaturallyEquivalent (a ≫ F') (F ≫ b) := by
  obtain ⟨η, ⟨hη, hηc⟩, η₀, η₁⟩ := hF
  refine areNaturallyEquivalent_end hq' hF' (G := η ≫ h) ⟨?_, fun k => ?_⟩ ?_ ?_
  · rw [Category.assoc, hφ, ← Category.assoc, hη, Category.assoc, SSet.yonedaEquiv_symm_comp, he]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hc _ (hηc k)
  · rw [← Category.assoc, η₀, ha]
  · rw [← Category.assoc, η₁, Category.assoc, Category.assoc, hb]

end Transport

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The marked source of the right action lies over the family with a further first entry. -/
theorem source_comp_reversed (hf : f ≫ q = p) :
    leftModuleOfFunctor.source (reversedMonoidal q) f ≫ q =
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p) ≫
        NDelta.reverse 1 ≫ NDelta.addMarked ≫ NDelta.reverse 1 := by
  rw [← cancel_mono (NDelta.reverse.{u} 1)]
  have h : leftModuleOfFunctor.source (reversedMonoidal q) f ≫ reversedMonoidal q =
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ reversedMonoidal p) ≫
        NDelta.addMarked := by
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, selfTensored.toBase,
      leftModuleOfFunctor.toAlgebra, show reversedMonoidal p = f ≫ reversedMonoidal q by
        rw [reversedMonoidal, ← hf, Category.assoc]; rfl]
    simp only [← Category.assoc]
    rw [pullback.condition]
  simp only [Category.assoc, NDelta.reverse_reverse, Category.comp_id]
  simpa only [reversedMonoidal, Category.assoc] using h

/-- The infinity-category underlying `B`, as right tensored over `A`, is that of `B`. -/
theorem exists_isEquivalence_rightSource (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : f ≫ q = p) :
    ∃ S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) :
        SSet.{u}) ⟶ (deltaUnderlying 1 q : SSet.{u}),
      S ≫ (deltaUnderlying 1 q).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal q) f ∧
        InfinityCat.IsEquivalence S := by
  obtain ⟨S, hS, hSe⟩ := exists_isEquivalence_tensoredUnderlying_source hp.reversedMonoidal
    hq.reversedMonoidal (f := f) (by rw [reversedMonoidal, ← Category.assoc, hf]; rfl)
  obtain ⟨e, -, he, -, -⟩ := RightTensored.exists_fibre_iso p
    (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) 0
  obtain ⟨b, hb⟩ : ∃ b : (deltaUnderlying 1 q : SSet.{u}) ≅
      (deltaUnderlying 1 (reversedMonoidal q) : SSet.{u}),
      b.hom ≫ (deltaUnderlying 1 (reversedMonoidal q)).ι = (deltaUnderlying 1 q).ι :=
    have ⟨_, b, _, hb, _⟩ := RightTensored.exists_fibre_iso q (𝟙 B) 1
    ⟨b, hb⟩
  refine ⟨e.hom ≫ S ≫ b.inv, ?_, hSe.iso_comp_iso e b.symm⟩
  have hb' : b.inv ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 (reversedMonoidal q)).ι :=
    (Iso.inv_comp_eq b).2 hb.symm
  rw [Category.assoc, Category.assoc, hb', hS, ← Category.assoc, he]

/-- Adding a first vertex turns the inclusion of the first vertex into the first cell. -/
theorem addFirst_app_const_zero :
    (NDelta.reverse.{u} 1 ≫ NDelta.addMarked ≫ NDelta.reverse 1).app _
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).edge =
        (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

/-- Adding a first vertex turns the inclusion of the last vertex into the outer edge. -/
theorem addFirst_app_const_one :
    (NDelta.reverse.{u} 1 ≫ NDelta.addMarked ≫ NDelta.reverse 1).app _
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).edge =
        (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

/-- Forgetting the marked first entry keeps the scalar. -/
theorem areNaturallyEquivalent_scalar (hq : IsCoCartesianFibration q) (hf : f ≫ q = p)
    {s : (fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋2⦌)}
    (hs : s ≫ (fibre q _).ι = (fibre _ _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal q) f)
    {F : (fibre q (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ deltaUnderlying 1 q}
    (hF : IsAssociatedFunctor q (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F) :
    AreNaturallyEquivalent (s ≫ F)
      (fibreMap (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) rfl _ ≫
        fibreMap f hf (NDelta.pt fun _ => ⦋1⦌)) := by
  let K : SSet.{u} := fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p)
    (NDelta.pt fun _ => ⦋1⦌)
  let k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
    (fibre _ _).ι ≫ leftModuleOfFunctor.arrow (reversedMonoidal q) f
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry k = k ≫ arrowEnd B j := fun j => by
    rw [comp_lift_assoc, lift_snd, lift_fst, InfinityCat.lift_const_uncurry]
  refine areNaturallyEquivalent_end hq hF
    (G := lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry k) ⟨?_, fun z => ?_⟩ ?_ ?_
  · have hb : k ≫ (ihom (Δ[1] : SSet.{u})).map (reversedMonoidal q) =
        SSet.const (NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋1⦌)) := by
      have hb' : (pullback.snd f (selfTensored.toOperad (reversedMonoidal q))) ≫
          selfTensored.toBase (reversedMonoidal q) =
            (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p) ≫ NDelta.reverse 1 := by
        rw [selfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc,
          reversedMonoidal, ← Category.assoc f, hf, Category.assoc]
        rfl
      rw [Category.assoc, leftModuleOfFunctor.arrow, Category.assoc, selfTensored.ι_map,
        ← Category.assoc (pullback.snd _ _), hb', Category.assoc, ← Category.assoc (fibre _ _).ι,
        fibre_ι_comp, const_comp, NatTrans.comp_app_apply, NDelta.reverse_app_pt]
    rw [← cancel_mono (NDelta.reverse.{u} 1), Category.assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) ((MonoidalClosed.uncurry_natural_right _ _).symm.trans
      (congrArg MonoidalClosed.uncurry hb))).trans ?_
    rw [uncurry_const, lift_fst_assoc, Category.assoc, SSet.yonedaEquiv_symm_comp,
      NDelta.reverse_app_cellEdge_two]
    refine congrArg (snd K Δ[1] ≫ SSet.yonedaEquiv.symm ·) ((ihomEdge_markedArrow _).trans ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  · rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
    exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff q _).1
      (selfTensored.isCoCartesianEdge_vertex
        ((pullback.snd f (selfTensored.toOperad (reversedMonoidal q))).app _ z.1))
  · rw [show (ι₀ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend, hs]
    rfl
  · rw [show (ι₁ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
    have h₁ : fibreMap (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) rfl
        (NDelta.pt fun _ => ⦋1⦌) ≫ (fibre p _).ι =
          (fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p) _).ι ≫
            leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f := Subcomplex.lift_ι _ _
    have h₂ : fibreMap f hf (NDelta.pt fun _ => ⦋1⦌) ≫ (fibre q _).ι = (fibre p _).ι ≫ f :=
      Subcomplex.lift_ι _ _
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (fibreMap _ rfl _ ≫ ·) h₂).symm
    rw [← Category.assoc, h₁, Category.assoc]
    exact congrArg ((fibre _ _).ι ≫ ·) pullback.condition.symm

/-- **The action from the right.**  Along a monoidal functor `f : A ⟶ B`, the right action of `A` on
`B` sends a scalar `a` and an object `b` to `b ⊗ f a`. -/
theorem areNaturallyEquivalent_rightAction (hp : IsDeltaMonoidal 1 p) (hf : IsMonoidalFunctor p q f)
    {F D : (fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
        tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f)}
    (hF : IsAssociatedFunctor _ (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F)
    (hD : IsAssociatedFunctor _ (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗
      (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) : SSet.{u}) ⟶
        tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f)}
    (hT : AreNaturallyEquivalent D (lift (fibreMap _ rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T))
    {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})}
    (hS : S ≫ (deltaUnderlying 1 q).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal q) f)
    {μ : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hμ : IsMonoidalProduct q μ) :
    AreNaturallyEquivalent (T ≫ S)
      (lift (snd _ _ ≫ S) (fst _ _ ≫ fibreMap f hf.1 (NDelta.pt fun _ => ⦋1⦌)) ≫ μ) := by
  obtain ⟨hq, F₀, F₁, D₂, G, hF₀, hF₁, hD₂, hunit, -, hGD⟩ := hμ
  have hqc := hq.isCoCartesianFibration
  have hr := ModuleReversal.isMonoidalFunctor_reversed hf
  have h : IsLeftTensored (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) :=
    LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal hq.reversedMonoidal
      hr
  have hM := RightTensored.isCoCartesianFibration h
  have := hM.1
  have := hqc.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre q _
  have hc : ∀ e, IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p) e →
      IsCoCartesianEdge q ((leftModuleOfFunctor.source (reversedMonoidal q) f).app _ e) :=
    fun e he => by
      have he' := (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff _ e).2 he
      rw [show reversedMonoidal (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p) =
        leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ reversedMonoidal p from
          Category.assoc _ _ _] at he'
      exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff q _).1
        ((hr.isCoCartesianEdge_module_iff hp.reversedMonoidal.isCoCartesianFibration
          hq.reversedMonoidal.isCoCartesianFibration e).1 he').2
  obtain ⟨s, hs⟩ : ∃ s : (fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋2⦌),
      s ≫ (fibre q _).ι = (fibre _ _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal q) f :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ (by
      rw [Category.assoc, source_comp_reversed hf.1, ← Category.assoc, fibre_ι_comp, const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))), Subcomplex.lift_ι _ _⟩
  have h₁ := areNaturallyEquivalent_transport hqc (source_comp_reversed hf.1) hc
    addFirst_app_const_zero hF hF₀ hs hS
  have h₂ := areNaturallyEquivalent_transport hqc (source_comp_reversed hf.1) hc
    addFirst_app_const_one hD hD₂ hs hS
  have h₃ := areNaturallyEquivalent_scalar hqc hf.1 hs hF₁
  obtain ⟨F', hF', hE⟩ := RightTensored.segal h 1
  refine (hE.of_areNaturallyEquivalent
    ((hF'.areNaturallyEquivalent hM rfl hF).lift (fibreMap _ rfl _))).cancel_left ?_
  have e₁ := (hT.symm.comp_right S).trans h₂.symm
  have e₂ := (hunit.comp_left s).comp_right D₂
  have e₃ := hGD.comp_left (s ≫ lift F₀ F₁)
  have e₄ := (InfinityCat.Operators.areNaturallyEquivalent_lift h₁ h₃).comp_right μ
  rw [Category.comp_id] at e₂
  rw [comp_lift] at e₃
  have key : ∀ {K X Y Z : SSet.{u}} (a : K ⟶ X) (m : K ⟶ Y) (S : Y ⟶ Z) (g : X ⟶ Z)
      (μ : Z ⊗ Z ⟶ Z), lift a m ≫ lift (snd X Y ≫ S) (fst X Y ≫ g) ≫ μ =
        lift (m ≫ S) (a ≫ g) ≫ μ := fun a m S g μ => by
    rw [comp_lift_assoc, lift_snd_assoc, lift_fst_assoc]
  refine (congrArg (AreNaturallyEquivalent _) (key _ F S _ μ)).mpr (e₁.trans (e₂.trans ?_))
  refine AreNaturallyEquivalent.trans ?_ (e₃.trans e₄)
  rw [← comp_lift]
  simp only [Category.assoc]
  exact areNaturallyEquivalent_refl _

end FurtherTheory.UnitBar
