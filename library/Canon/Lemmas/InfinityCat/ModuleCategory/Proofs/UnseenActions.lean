import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Lemmas.FurtherTheory.ProductTensor.InitialPieces
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Functors out of a pair of presentable infinity-categories that do not see an action

Let the objects of a presentable infinity-category act on one member of a pair.  If a functor out of
the pair does not distinguish the action from forgetting the acting object, it depends on the other
member only, because the initial object takes every object to the initial one.  So two functors out
of the pair that do not see the actions on the first and on the second member are equivalences of
the members as soon as together they are an equivalence of the pair.

## Main results

* `InfinityCat.IsEquivalence.of_retract`: a retract of an equivalence is an equivalence.
* `InfinityCat.PrLTensor.exists_factor_of_action`: a functor that does not see an action.
* `InfinityCat.PrLTensor.exists_isEquivalence_members`: two such functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

open FurtherTheory

noncomputable section

namespace InfinityCat

/-- A retract of an equivalence of infinity-categories is an equivalence. -/
theorem IsEquivalence.of_retract {X Y Q P : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {Φ : Q ⟶ P} (hΦ : IsEquivalence Φ) {t : X ⟶ Q} {s : Q ⟶ X}
    (hts : AreNaturallyEquivalent (t ≫ s) (𝟙 X)) {i : Y ⟶ P} {p : P ⟶ Y}
    (hip : AreNaturallyEquivalent (i ≫ p) (𝟙 Y)) {a : X ⟶ Y}
    (h₁ : AreNaturallyEquivalent (t ≫ Φ) (a ≫ i)) (h₂ : AreNaturallyEquivalent (Φ ≫ p) (s ≫ a)) :
    IsEquivalence a := by
  obtain ⟨_, _, Ψ, h, h'⟩ := hΦ
  refine ⟨inferInstance, inferInstance, i ≫ Ψ ≫ s, ?_, ?_⟩
  · have e₁ := h₁.comp_right (Ψ ≫ s)
    have e₂ := (h.comp_left t).comp_right s
    simp only [Category.assoc, Category.id_comp] at e₁ e₂
    exact hts.symm.trans (e₂.trans e₁)
  · have e₁ := h₂.comp_left (i ≫ Ψ)
    have e₂ := (h'.comp_left i).comp_right p
    simp only [Category.assoc, Category.comp_id] at e₁ e₂ ⊢
    exact e₁.symm.trans (e₂.trans hip)

/-- Two functors out of a product of two infinity-categories, of which each depends on one variable
only, are equivalences if their pair is one. -/
theorem isEquivalence_of_pair {X : Fin 2 → SSet.{u}} [∀ l, Quasicategory (X l)]
    (o : ∀ l, (X l) _⦋0⦌) {N M : SSet.{u}} [Quasicategory N] [Quasicategory M] {F : piSSet X ⟶ N}
    {G : piSSet X ⟶ M} (hFG : IsEquivalence (lift F G)) {f : X 0 ⟶ N} {g : X 1 ⟶ M}
    (hf : AreNaturallyEquivalent F (piSSetProj 0 ≫ f))
    (hg : AreNaturallyEquivalent G (piSSetProj 1 ≫ g)) : IsEquivalence f ∧ IsEquivalence g := by
  have other {i j : Fin 2} (hij : j ≠ i) {Z : SSet.{u}} {H : piSSet X ⟶ Z} {h : X j ⟶ Z}
      (hH : AreNaturallyEquivalent H (piSSetProj j ≫ h)) :
      AreNaturallyEquivalent (piSSetInsert i (fun l _ => o l) ≫ H)
        (SSet.const (h.app _ (o j))) := by
    have := hH.comp_left (piSSetInsert i fun l _ => o l)
    rwa [← Category.assoc, piSSetInsert_proj_of_ne i _ hij, SSet.const_comp] at this
  have self (i : Fin 2) {Z : SSet.{u}} {H : piSSet X ⟶ Z} {h : X i ⟶ Z}
      (hH : AreNaturallyEquivalent H (piSSetProj i ≫ h)) :
      AreNaturallyEquivalent (piSSetInsert i (fun l _ => o l) ≫ H) h := by
    have := hH.comp_left (piSSetInsert i fun l _ => o l)
    rwa [← Category.assoc, piSSetInsert_proj_self, Category.id_comp] at this
  have same (i : Fin 2) : AreNaturallyEquivalent
      (piSSetInsert i (fun l _ => o l) ≫ piSSetProj i) (𝟙 (X i)) := by
    rw [piSSetInsert_proj_self]
    exact areNaturallyEquivalent_refl _
  constructor
  · refine hFG.of_retract (same 0) (i := lift (𝟙 N) (SSet.const (g.app _ (o 1)))) (p := fst N M)
      ?_ ?_ ?_
    · rw [lift_fst]
      exact areNaturallyEquivalent_refl _
    · rw [comp_lift, comp_lift, Category.comp_id, SSet.comp_const]
      exact (self 0 hf).prod_lift (other (by decide) hg)
    · rwa [lift_fst]
  · refine hFG.of_retract (same 1) (i := lift (SSet.const (f.app _ (o 0))) (𝟙 M)) (p := snd N M)
      ?_ ?_ ?_
    · rw [lift_snd]
      exact areNaturallyEquivalent_refl _
    · rw [comp_lift, comp_lift, Category.comp_id, SSet.comp_const]
      exact (other (by decide) hf).prod_lift (self 1 hg)
    · rwa [lift_snd]

namespace PrLTensor

open PresentableFamily

/-- Let the edge `a` forget the first of three presentable infinity-categories and let `b` let it
act on the member `j` of the pair of the others.  A functor out of the pair that does not
distinguish `a` and `b` depends on the member `k` only. -/
theorem exists_factor_of_action (C : Fin 2 → PresentableObj.{w, u})
    (C' : Fin 3 → PresentableObj.{w, u}) {a b : Edge (object C') (object C)}
    {z : Fin 2 → PrLTensor.{w, u} _⦋0⦌}
    {r : ∀ i, Edge (object C) (z i)} {d : ∀ i, Edge (object C') (z i)}
    (hr : ∀ i, IsCoCartesianEdge proj.{w, u} (r i).edge)
    (hr' : ∀ i, proj.{w, u}.app _ (r i).edge = (NFin.rho.{u + 1} 2 i).edge)
    (hd : ∀ i, IsCoCartesianEdge proj.{w, u} (d i).edge)
    (hd' : ∀ i, proj.{w, u}.app _ (d i).edge = (NFin.rho.{u + 1} 3 i.succ).edge)
    (ha : ∀ i, Nonempty (Edge.CompStruct a (r i) (d i))) {j k : Fin 2} (hjk : j ≠ k)
    (hb : Nonempty (Edge.CompStruct b (r k) (d k)))
    {β : FinPtd.of.{u + 1} 3 ⟶ FinPtd.of 2}
    (hβ : proj.{w, u}.app _ b.edge = (nerve.edgeMk β).edge) (hβj : β (0 : Fin 3) = some j)
    {M : SSet.{u}} [Quasicategory M] {F : piSSet (fun l => (C l).carrier) ⟶ M}
    (hF : AreNaturallyEquivalent ((CatInfty.functor (a.map opValue)).hom ≫ F)
      ((CatInfty.functor (b.map opValue)).hom ≫ F)) :
    ∃ H, AreNaturallyEquivalent F (piSSetProj (X := fun l => (C l).carrier) k ≫ H) := by
  let X : Fin 2 → SSet.{u} := fun l => (C l).carrier
  let Y : Fin 3 → SSet.{u} := fun l => (C' l).carrier
  let A : piSSet Y ⟶ piSSet X := (CatInfty.functor (a.map opValue)).hom
  let B : piSSet Y ⟶ piSSet X := (CatInfty.functor (b.map opValue)).hom
  choose E hE hrE using fun i => exists_isEquivalence_functor C i (r i) (hr i) (hr' i)
  choose E' hE' hdE using fun i => exists_isEquivalence_functor C' i.succ (d i) (hd i) (hd' i)
  choose _ _ G hG hG' using hE'
  choose o ho using fun l => exists_isHomInitial_of_hasSmallColimits (C l).isPresentable.1
  obtain ⟨o', ho'⟩ := exists_isHomInitial_of_hasSmallColimits (C' 0).isPresentable.1
  let W : piSSet X ⟶ piSSet Y := piSSetLift (Fin.cases (SSet.const o')
    fun i => piSSetProj i ≫ E i ≫ G i)
  let Dr (i : Fin 2) := (CatInfty.functor ((r i).map opValue)).hom
  let Dd (i : Fin 2) := (CatInfty.functor ((d i).map opValue)).hom
  have : ∀ i, Quasicategory (CatInfty.obj (opValue.app _ (z i))).obj :=
    fun i => (CatInfty.obj _).property
  have : ∀ l, Quasicategory (X l) := fun l => inferInstance
  have cancel (i : Fin 2) {f g : piSSet X ⟶ piSSet X}
      (h : AreNaturallyEquivalent (f ≫ Dr i) (g ≫ Dr i)) :
      AreNaturallyEquivalent (f ≫ piSSetProj i) (g ≫ piSSetProj i) :=
    (hE i).cancel_right (((hrE i).comp_left f).symm.trans (h.trans ((hrE i).comp_left g)))
  have hW (i : Fin 2) : AreNaturallyEquivalent (W ≫ Dd i) (𝟙 _ ≫ Dr i) := by
    have h₁ := (hdE i).comp_left W
    have h₂ := (hG' i).comp_left (piSSetProj (X := X) i ≫ E i)
    exact h₁.trans (h₂.trans (hrE i).symm)
  have hWA : AreNaturallyEquivalent (W ≫ A) (𝟙 (piSSet X)) :=
    AreNaturallyEquivalent.piSSet_lift fun i => cancel i (f := W ≫ A) (g := 𝟙 _) (by
      obtain ⟨c⟩ := ha i
      exact ((CatTransfer.areNaturallyEquivalent_functor_compStruct
        (c.map opValue)).comp_left W).symm.trans (hW i))
  have hWB : AreNaturallyEquivalent (W ≫ B) (piSSetProj k ≫ piSSetInsert k fun l _ => o l) := by
    refine AreNaturallyEquivalent.piSSet_lift (f := fun i => (W ≫ B) ≫ piSSetProj i)
      (g := fun i => (piSSetProj k ≫ piSSetInsert k fun l _ => o l) ≫ piSSetProj i) fun i => ?_
    by_cases hi : i = k
    · subst hi
      obtain ⟨c⟩ := hb
      refine (congrArg (AreNaturallyEquivalent _) ?_).mp (cancel i (f := W ≫ B) (g := 𝟙 _)
        (((CatTransfer.areNaturallyEquivalent_functor_compStruct
          (c.map opValue)).comp_left W).symm.trans (hW i)))
      rw [Category.assoc, piSSetInsert_proj_self, Category.comp_id, Category.id_comp]
    · obtain rfl : i = j := by omega
      refine areNaturallyEquivalent_of_isHomInitial (fun v => ?_) fun v => ?_
      · have hv : W.app _ v = (piSSetInsert (0 : Fin 3) fun l _ => W.app _ v l).app _ o' := by
          funext l
          by_cases hl : l = 0
          · subst hl
            exact (SSet.const_app_vertex o' v).trans (congrArg (fun f : Y 0 ⟶ Y 0 => f.app _ o')
              (piSSetInsert_proj_self (0 : Fin 3) fun l _ => W.app _ v l)).symm
          · exact ((congrArg (fun f : Y 0 ⟶ Y l => f.app _ o') (piSSetInsert_proj_of_ne (0 : Fin 3)
              (fun l _ => W.app _ v l) hl)).trans (SSet.const_app_vertex _ _)).symm
        exact (congrArg (fun t => IsHomInitial (X i) ((B ≫ piSSetProj i).app _ t)) hv).mpr
          (isHomInitial_app_of_preservesSmallColimits
            (preservesSmallColimits_functor_proj C' C b hβ hβj fun l _ => W.app _ v l) ho')
      · rw [Category.assoc, piSSetInsert_proj_of_ne k _ hi, comp_const, const_app_vertex]
        exact ho i
  exact ⟨piSSetInsert k (fun l _ => o l) ≫ F,
    (hWA.comp_right F).symm.trans ((hF.comp_left W).trans (hWB.comp_right F))⟩

/-- Let the edge `a` forget the first of three presentable infinity-categories and let `b i` let it
act on the member `i` of the pair of the others.  If two functors out of the pair do not see the
action on the second and on the first member and together are an equivalence, they are equivalences
of the members. -/
theorem exists_isEquivalence_members {x y : PrLTensor.{w, u} _⦋0⦌}
    {z : Fin 2 → PrLTensor.{w, u} _⦋0⦌} {r : ∀ i, Edge y (z i)} {d : ∀ i, Edge x (z i)}
    (hr : ∀ i, IsCoCartesianEdge proj.{w, u} (r i).edge)
    (hr' : ∀ i, proj.{w, u}.app _ (r i).edge = (NFin.rho.{u + 1} 2 i).edge)
    (hd : ∀ i, IsCoCartesianEdge proj.{w, u} (d i).edge)
    (hd' : ∀ i, proj.{w, u}.app _ (d i).edge = (NFin.rho.{u + 1} 3 i.succ).edge)
    {a : Edge x y} (ha : ∀ i, Nonempty (Edge.CompStruct a (r i) (d i))) {b : Fin 2 → Edge x y}
    (hb : ∀ i j, i ≠ j → Nonempty (Edge.CompStruct (b i) (r j) (d j)))
    {β : Fin 2 → (FinPtd.of.{u + 1} 3 ⟶ FinPtd.of 2)}
    (hβ : ∀ i, proj.{w, u}.app _ (b i).edge = (nerve.edgeMk (β i)).edge)
    (hβ₀ : ∀ i, β i (0 : Fin 3) = some i) {N M : SSet.{u}}
    [Quasicategory N] [Quasicategory M] {F : (CatInfty.obj (opValue.app _ y)).obj ⟶ N}
    {G : (CatInfty.obj (opValue.app _ y)).obj ⟶ M} (hFG : IsEquivalence (lift F G))
    (hF : AreNaturallyEquivalent ((CatInfty.functor (a.map opValue)).hom ≫ F)
      ((CatInfty.functor ((b 1).map opValue)).hom ≫ F))
    (hG : AreNaturallyEquivalent ((CatInfty.functor (a.map opValue)).hom ≫ G)
      ((CatInfty.functor ((b 0).map opValue)).hom ≫ G)) :
    let C := toCatFamily (EnrichedFunctor.obj y ⟨⟨0⟩⟩ : PresentableFamily.subcategory.{w, u}.Obj)
    ∃ (e : Fin 2 ≃ Fin C.card) (f : C.member (e 0) ⟶ N) (g : C.member (e 1) ⟶ M),
      IsEquivalence f ∧ IsEquivalence g ∧
        AreNaturallyEquivalent F (piSSetProj (X := C.member) (e 0) ≫ f) ∧
        AreNaturallyEquivalent G (piSSetProj (X := C.member) (e 1) ≫ g) := by
  obtain ⟨C, rfl⟩ := exists_eq_object (n := 2) (x := y) (by
    rw [← (r 0).src_eq, δ_naturality_apply, hr']
    exact (NFin.rho 2 0).src_eq)
  obtain ⟨C', rfl⟩ := exists_eq_object (n := 3) (x := x) (by
    rw [← (d 0).src_eq, δ_naturality_apply, hd']
    exact (NFin.rho 3 1).src_eq)
  obtain ⟨f, hf⟩ := exists_factor_of_action C C' hr hr' hd hd' ha (j := 1) (k := 0) (by decide)
    (hb 1 0 (by decide)) (hβ 1) (hβ₀ 1) hF
  obtain ⟨g, hg⟩ := exists_factor_of_action C C' hr hr' hd hd' ha (j := 0) (k := 1) (by decide)
    (hb 0 1 (by decide)) (hβ 0) (hβ₀ 0) hG
  choose o _ using fun l => exists_isHomInitial_of_hasSmallColimits (C l).isPresentable.1
  obtain ⟨hf', hg'⟩ := isEquivalence_of_pair (X := fun l => (C l).carrier) o hFG hf hg
  exact ⟨Equiv.refl _, f, g, hf', hg', hf, hg⟩

end PrLTensor

end InfinityCat
