import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.FoldBalanced
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.PairMembers
import Canon.Lemmas.InfinityCat.InvertsCoCartesian
import Canon.Lemmas.InfinityCat.IsolatedFibre
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.BalancedPairs
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Separately

/-!
# Balanced functors out of a pair of modules among presentable infinity-categories

Let `X` be an object of `Mod_B(Pr^L)^⊗` over `⟨2⟩`, read as the pairs of objects of two modules `N`
and `M`.  Its values at the steps of the intervals, with two marked points, are the bar construction
of the two modules.  A functor out of it is balanced and preserves colimits in each variable if and
only if it inverts transport and preserves colimits separately in the variables of every value.

## Main definitions and results

* `InfinityCat.PrLTensor.stepValues X`: the values of `X` at the steps.
* `InfinityCat.PrLTensor.IsReading.isBalancedCocontinuous_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory FurtherNotions.MarkedFin
open FurtherNotions (bilinearDomain.bar bilinearDomain.ofBar bilinearDomain.swap)

noncomputable section

namespace InfinityCat

/-- Maps to the fibre over the empty set are naturally equivalent if they are so in the total
space. -/
theorem NMarked.areNaturallyEquivalent_of_fibre {ι : Type} {K Y : SSet.{u}}
    {p : Y ⟶ NMarked.{u} ι} [hp : InnerFibration p]
    {f g : K ⟶ (fibre p (NMarked.pt 0) : SSet.{u})}
    (h : AreNaturallyEquivalent (f ≫ (fibre p _).ι) (g ≫ (fibre p _).ι)) :
    AreNaturallyEquivalent f g := by
  have : InnerFibration (Y := nerve (MarkedFin.{u} ι)) p := hp
  exact areNaturallyEquivalent_of_subsingleton_end (D := MarkedFin.{u} ι) (v := NMarked.pt 0)
    ⟨fun a b => funext fun i : Fin 0 => i.elim0⟩ h

namespace bilinearDomain

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit}
  {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

/-- The two ends of the bar construction in terms of the two variables of a pair. -/
theorem exists_barEnds_equivalent (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) :
    ∃ (b : (fibre sM (NMarked.pt 0) : SSet.{u}) ⟶ (tensoredUnderlying (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.comp_eq) : SSet.{u}))
      (a : (fibre sN (NMarked.pt 0) : SSet.{u}) ⟶ (tensoredUnderlying (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq) : SSet.{u})),
      IsEquivalence b ∧ IsEquivalence a ∧ ∀ {K : SSet.{u}} {g : K ⟶ modulePairs sN rN sM rM}
        {j : K ⟶ (fibre (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM.comp_eq hN.comp_eq)
          (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})},
        (j ≫ (fibre _ _).ι) ≫ bilinearDomain.ofBar q sM rM sN rN hM.comp_eq hN.comp_eq ≫
          bilinearDomain.swap sM rM sN rN = g →
        ∀ {y : K ⟶ (fibre sM (NMarked.pt 0) : SSet.{u})}
          {x : K ⟶ (fibre sN (NMarked.pt 0) : SSet.{u})},
          AreNaturallyEquivalent (g ≫ sndVar sN rN sM rM) (y ≫ (fibre sM _).ι) →
          AreNaturallyEquivalent (g ≫ fstVar sN rN sM rM) (x ≫ (fibre sN _).ι) →
          AreNaturallyEquivalent (j ≫ barEnds (associativeMonoidal q) _ _)
            (lift y x ≫ (b ⊗ₘ a)) := by
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sN (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sM (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨e₀, b₀, a₀, he, hb₀, ha₀, hab⟩ :=
    FurtherNotions.bilinearDomain.exists_ends_ofBar q sM rM sN rN hM.comp_eq hN.comp_eq
  refine ⟨b₀.inv, a₀.inv, isEquivalence_of_isIso _, isEquivalence_of_isIso _, ?_⟩
  intro K g j hg y x hy hx
  have e₁ := ends_fst_ι sM rM sN rN
  have e₂ := ends_snd_ι sM rM sN rN
  rw [Category.assoc] at e₁ e₂
  have h₁ : AreNaturallyEquivalent (j ≫ e₀.hom ≫ ends sM rM sN rN ≫ fst _ _) y := by
    refine NMarked.areNaturallyEquivalent_of_fibre ?_
    rwa [Category.assoc, Category.assoc, Category.assoc, e₁, reassoc_of% he,
      ← FurtherNotions.bilinearDomain.swap_sndVar, ← Category.assoc j, ← Category.assoc,
      ← Category.assoc, Category.assoc (j ≫ _), hg]
  have h₂ : AreNaturallyEquivalent (j ≫ e₀.hom ≫ ends sM rM sN rN ≫ snd _ _) x := by
    refine NMarked.areNaturallyEquivalent_of_fibre ?_
    rwa [Category.assoc, Category.assoc, Category.assoc, e₂, reassoc_of% he,
      ← FurtherNotions.bilinearDomain.swap_fstVar, ← Category.assoc j, ← Category.assoc,
      ← Category.assoc, Category.assoc (j ≫ _), hg]
  have h₃ := (h₁.prod_lift h₂).comp_right (b₀.inv ⊗ₘ a₀.inv)
  have h₄ : lift (j ≫ e₀.hom ≫ ends sM rM sN rN ≫ fst _ _)
      (j ≫ e₀.hom ≫ ends sM rM sN rN ≫ snd _ _) ≫ (b₀.inv ⊗ₘ a₀.inv) =
        j ≫ barEnds (associativeMonoidal q) _ _ := by
    rw [← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc,
      ← hab, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  rwa [h₄] at h₃

/-- **Balanced functors preserve colimits separately** on a family of two infinity-categories that
is equivalent to the pairs of objects of the two modules. -/
theorem isBalancedCocontinuous_iff_of_members (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) {ι : Type} [DecidableEq ι] {Z : ι → SSet.{u}} {i j : ι}
    (hij : i ≠ j) (h : ∀ l, l = i ∨ l = j)
    {κ : piSSet Z ⟶ (fibre (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM.comp_eq
      hN.comp_eq) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})} (hκ : IsEquivalence κ)
    {g : piSSet Z ⟶ modulePairs sN rN sM rM}
    (hg : (κ ≫ (fibre _ _).ι) ≫ bilinearDomain.ofBar q sM rM sN rN hM.comp_eq hN.comp_eq ≫
      bilinearDomain.swap sM rM sN rN = g)
    {a : Z j ⟶ (fibre sN (NMarked.pt 0) : SSet.{u})} (ha : IsEquivalence a)
    {b : Z i ⟶ (fibre sM (NMarked.pt 0) : SSet.{u})} (hb : IsEquivalence b)
    (h₁ : AreNaturallyEquivalent (g ≫ fstVar sN rN sM rM) (piSSetProj j ≫ a ≫ (fibre sN _).ι))
    (h₂ : AreNaturallyEquivalent (g ≫ sndVar sN rN sM rM) (piSSetProj i ≫ b ≫ (fibre sM _).ι))
    {E : SSet.{u}} [Quasicategory E]
    {F : bilinearDomain.bar q sM rM sN rN hM.comp_eq hN.comp_eq ⟶ E} :
    IsBalancedCocontinuous.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq) F ↔
      (∀ e, IsCoCartesianEdge (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM.comp_eq
        hN.comp_eq) e → E.IsInvertibleEdge (F.app _ e)) ∧
          PreservesColimitsSeparately.{w} ((κ ≫ (fibre _ _).ι) ≫ F) := by
  obtain ⟨b₀, a₀, hb₀, ha₀, key⟩ := exists_barEnds_equivalent hN hM
  have hab := key hg (y := piSSetProj i ≫ b) (x := piSSetProj j ≫ a) (by rwa [Category.assoc])
    (by rwa [Category.assoc])
  rw [lift_map, Category.assoc, Category.assoc, ← lift_map] at hab
  have := isBalancedCocontinuous_iff_separately hij h hκ (hb.comp hb₀) (ha.comp ha₀) hab (G := F)
  rw [Category.assoc]
  exact this.trans (and_congr_left fun _ => forall₂_congr fun e he => isInvertibleEdge_iff_edge _)

end bilinearDomain

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  {hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2}

variable (X hX) in
/-- The values of an object over `⟨2⟩` at the steps with two marked points. -/
abbrev stepValues : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ PrLTensor.{w, u} :=
  SSet.uliftFunctor.{u + 1, u}.map (nerveMap cutAround) ≫
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked id)) ≫ valuesFrom X hX

/-- Along maps of intervals no member of the values is forgotten. -/
theorem active_stepValues {x y : (DeltaN.{u} 1)ᵒᵖ} (g : x ⟶ y) :
    TwoPointed.active (ComposableArrows.hom (proj.{w, u}.app _ ((stepValues X hX).app _
      ⟨(nerve.edgeMk g).edge⟩))) := by
  have h₁ : (nerveMap (SemiInertFrom.marked id)).app _
      ((nerveMap cutAround).app _ (nerve.edgeMk g).edge) =
        (nerve.edgeMk ((SemiInertFrom.marked id).map (cutAround.map g))).edge :=
    nerveMap_app_mk₁ (cutAround ⋙ SemiInertFrom.marked id) g
  have h₂ := congrArg (fun z => (valuesFrom X hX).app (op ⦋1⦌) ⟨z⟩) h₁
  have h₃ := (congrArg (proj.{w, u}.app (op ⦋1⦌)) (h₂.trans (valuesFrom_edgeMk X hX _))).trans
    (commutativeModulesOver.proj_valuesOver X hX _)
  refine (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => TwoPointed.active z.hom) h₃).mpr ?_
  exact fun i => (TwoPointed.steps.map g).prop_hom_right i

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit}
  {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {c : catElements (algebraDiagram B) ⟶ V}
  {m : catElements (markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶ modulePairs sN rN sM rM}

/-- The two members of a pair, at any vertex that is the set of the two marked points alone. -/
theorem IsReading.exists_members_of_eq (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) (hXr : IsReading X hX id q c
      (bilinearDomain.toBase sN rN sM rM) (bilinearDomain.toAlgebra sN rN sM rM) m)
    {v : (NMarked.{u} (Fin 2)) _⦋0⦌} (hv : v = NMarked.pt 0) :
    let C : CatFamily := PresentableFamily.toCatFamily (familyAt (valuesFrom X hX)
      ((nerveMap (SemiInertFrom.marked id)).app _ v))
    ∃ (e : Fin 2 ≃ Fin C.card) (a : C.member (e 0) ⟶ (fibre sN (NMarked.pt 0) : SSet.{u}))
      (b : C.member (e 1) ⟶ (fibre sM (NMarked.pt 0) : SSet.{u})),
      IsEquivalence a ∧ IsEquivalence b ∧
        AreNaturallyEquivalent (catElements.inclusion (markedDiagram X hX id) v ≫ m ≫
          bilinearDomain.fstVar sN rN sM rM)
          (piSSetProj (X := C.member) (e 0) ≫ a ≫ (fibre sN (NMarked.pt 0)).ι) ∧
        AreNaturallyEquivalent (catElements.inclusion (markedDiagram X hX id) v ≫ m ≫
          bilinearDomain.sndVar sN rN sM rM)
          (piSSetProj (X := C.member) (e 1) ≫ b ≫ (fibre sM (NMarked.pt 0)).ι) := by
  subst hv
  exact hXr.exists_members hN hM

/-- **Balanced functors out of a pair** are those that invert transport and preserve colimits
separately on all values. -/
theorem IsReading.isBalancedCocontinuous_iff (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) (hXr : IsReading X hX id q c
      (bilinearDomain.toBase sN rN sM rM) (bilinearDomain.toAlgebra sN rN sM rM) m)
    {G : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ PrLTensor.{w, u}}
    (hG : G = stepValues X hX)
    {t : catElements (products G) ⟶ bilinearDomain.bar q sM rM sN rN hM.comp_eq hN.comp_eq}
    (hte : IsEquivalenceOver (catElements.proj _)
      (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM.comp_eq hN.comp_eq) t)
    {hψ : products G = SSet.uliftFunctor.{u + 1, u}.map (nerveMap cutAround) ≫
      markedDiagram X hX id}
    (ht : t ≫ bilinearDomain.ofBar q sM rM sN rN _ _ ≫ bilinearDomain.swap sM rM sN rN =
      partOf hψ ≫ m) {E : SSet.{u}} [Quasicategory E]
    (F : bilinearDomain.bar q sM rM sN rN hM.comp_eq hN.comp_eq ⟶ E) :
    IsBalancedCocontinuous.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq) F ↔
      (∀ a, IsCoCartesianEdge (catElements.proj (products G)) a →
        E.IsInvertibleEdge ((t ≫ F).app _ a)) ∧
          ∀ s, PreservesColimitsSeparately.{w} (productAt G s ≫ t ≫ F) := by
  subst hG
  have hb := bilinearDomain.isCoCartesianFibration_toBase hM.comp_eq hM.isCoCartesianFibration
    hM.isCoCartesianEdge_map hN
  have hδ := hb.of_isPullback (FurtherNotions.bilinearDomain.isPullback_ofBar q sM rM sN rN hM.comp_eq
    hN.comp_eq)
  have hc : IsClassifyingEquivalence (products (stepValues X hX)) _ t := ⟨hδ, hte⟩
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨e, a, b, ha, hb, h₁, h₂⟩ := hXr.exists_members_of_eq hN hM
    (v := (nerveMap cutAround).app _ (NDelta.pt fun _ => ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let C : CatFamily := PresentableFamily.toCatFamily (familyAt (stepValues X hX)
    (NDelta.pt fun _ => ⦋0⦌))
  have hk : (hc.value (NDelta.pt fun _ => ⦋0⦌) ≫ (fibre _ _).ι) ≫
      bilinearDomain.ofBar q sM rM sN rN hM.comp_eq hN.comp_eq ≫
        bilinearDomain.swap sM rM sN rN = catElements.inclusion (markedDiagram X hX id)
          ((nerveMap cutAround).app _ (NDelta.pt fun _ => ⦋0⦌)) ≫ m := by
    have hi : productAt (stepValues X hX) (NDelta.pt fun _ => ⦋0⦌) ≫
        partOf (χ := markedDiagram X hX id) (r := nerveMap cutAround) rfl =
          catElements.inclusion (markedDiagram X hX id) ((nerveMap cutAround).app _
            (NDelta.pt fun _ => ⦋0⦌)) :=
      (congrArg (productAt (stepValues X hX) _ ≫ ·) (Category.id_comp _)).trans
        (inclusion_comp_elementsPull (markedDiagram X hX id) (nerveMap cutAround) _)
    have h {P A C D I : SSet.{u}} {v : P ⟶ I} {p : P ⟶ A} {t : A ⟶ I} {o : I ⟶ D} {f : A ⟶ C}
        {m : C ⟶ D} {i : P ⟶ C} (h₁ : v = p ≫ t) (h₂ : t ≫ o = f ≫ m) (h₃ : p ≫ f = i) :
        v ≫ o = i ≫ m := by rw [h₁, Category.assoc, h₂, ← Category.assoc, h₃]
    exact h (hc.value_ι _) ht hi
  have h₃ := bilinearDomain.isBalancedCocontinuous_iff_of_members hN hM (Z := C.member) (i := e 1)
    (j := e 0) (e.injective.ne (by decide)) (fun l => by
      obtain ⟨k, rfl⟩ := e.surjective l
      fin_cases k
      · exact Or.inr rfl
      · exact Or.inl rfl) (hc.isEquivalence_value _) hk ha hb
    ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr h₁)
    ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr h₂) (F := F)
  have hi := hte.inverts_comp_iff (isCoCartesianFibration_catElementsProj _) hδ (G := F)
  have hv : (hc.value (NDelta.pt fun _ => ⦋0⦌) ≫ (fibre _ _).ι) ≫ F =
      productAt (stepValues X hX) (NDelta.pt fun _ => ⦋0⦌) ≫ t ≫ F :=
    (congrArg (· ≫ F) (hc.value_ι _)).trans (Category.assoc _ _ _)
  refine h₃.trans ⟨fun h => ⟨hi.2 h.1, fun s => ?_⟩, fun h => ⟨hi.1 h.1, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := LeftTensored.exists_eq_pt s
    let g : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
      (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
        fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    refine preservesColimitsSeparately_productAt_of_edge (stepValues X hX) (hi.2 h.1)
      (nerve.edgeMk g) (active_stepValues g) ?_
    exact (congrArg (fun z => PreservesColimitsSeparately.{w} (X := C.member) z) hv).mp h.2
  · exact (congrArg (fun z => PreservesColimitsSeparately.{w} (X := C.member) z) hv).mpr (h.2 _)

end PrLTensor

end InfinityCat
