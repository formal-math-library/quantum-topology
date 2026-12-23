import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.NervePairArrow
import Canon.Lemmas.InfinityCat.OrderedMonoidSteps

/-!
# Left modules in an ordered commutative monoid as a module over itself

For an ordered commutative monoid `G` and an element `a` with `1 ≤ a` and `a * a ≤ a`, an
algebra in `G`, a family of elements `(c₁, …, cₙ, x)` over sets with a marked point in which
`a * x ≤ x` gives left `a`-modules in `G` as a module over itself: the family of the module `x`
and its objects `cᵢ` is `(c₁, …, cₙ, a, …, a, x)`.

## Main results

* `InfinityCat.OrderedMonoidModule.exists_leftModules`: the left modules of such a family.
* `InfinityCat.OrderedMonoidModule.exists_leftModules_vertex`: a single left module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G] {a : G} (h₁ : 1 ≤ a)
  (h₂ : a * a ≤ a)

/-- The family of the algebra of `a`. -/
theorem algebraFamily_algebraVertex :
    algebraFamily (proj G) (algebraVertex h₁ h₂) = nerveMap (algebraSections h₁ h₂) :=
  (congrArg (· ≫ pullback.fst _ _) (Equiv.symm_apply_apply _ _)).trans (pullback.lift_fst _ _ _)

variable {J : Type u} [Category.{0} J] (g : J ⥤ MarkedFin.{u} Unit)
  (v : ∀ j, (actionFunctor G).obj (g.obj j))
  (hv : ∀ {i j : J} (f : i ⟶ j), (actionFunctor G).map (g.map f) (v i) ≤ v j)
  (hx : ∀ j, a * v j (Fin.last _) ≤ v j (Fin.last _))

/-- The families `(c, a, …, a, x)` of families `(c, x)`. -/
def stepsSections : J × (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (actionFunctor G) :=
  OrderedElements.lift _ (g.prod (𝟭 _) ⋙ MarkedFin.addSteps ())
    (fun p => stepsFamily a _ (v p.1))
    fun {_ p'} f => prod_stepsFamily_le (g.map f.1) (MarkedFin.cut.map f.2) h₁ h₂ (hv f.1) (hx p'.1)

/-- The objects of a family. -/
def coefficientSections : J ⥤ OrderedElements (monoidFunctor G) :=
  OrderedElements.lift _ g v hv ⋙ OrderedElementsModule.toOrdered (forgetMap G)

/-- Keeping only the steps of the families `(c, a, …, a, x)` gives `a`. -/
theorem map_keepSteps (p : J × (DeltaN.{u} 1)ᵒᵖ) :
    (monoidFunctor G).map ((MarkedFin.keepSteps ()).app ((g.prod (𝟭 _)).obj p))
        ((forgetMap G).app _ ((stepsSections h₁ h₂ g v hv hx).obj p).val) = fun _ => a := by
  funext j
  change ∏ i with MarkedPos.sndPart _ _ i = some j, _ = a
  refine (Finset.prod_eq_single_of_mem (Fin.natAdd _ j) ?_ ?_).trans ?_
  rotate_left 2
  · refine (map_forgetMarked G _ (stepsFamily a _ (v p.1)) _).trans ?_
    exact (Fin.lastCases_castSucc (motive := fun _ => G) _).trans
      (Fin.addCases_right (motive := fun _ => G) _)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.addCases_right _⟩
  · intro i hi hne
    induction i using Fin.addCases with
    | left i =>
      exact absurd ((Fin.addCases_left _).symm.trans (Finset.mem_filter.1 hi).2)
        (Option.some_ne_none j).symm
    | right i =>
      exact absurd (Option.some.inj
        ((Fin.addCases_right _).symm.trans (Finset.mem_filter.1 hi).2))
        fun e => hne (congrArg (Fin.natAdd _) e)

/-- Forgetting the steps of the families `(c, a, …, a, x)` gives `c`. -/
theorem map_forgetSteps (p : J × (DeltaN.{u} 1)ᵒᵖ) :
    (monoidFunctor G).map ((MarkedFin.forgetSteps ()).app ((g.prod (𝟭 _)).obj p))
        ((forgetMap G).app _ ((stepsSections h₁ h₂ g v hv hx).obj p).val) =
      ((coefficientSections g v hv).obj p.1).val := by
  funext j
  change ∏ i with MarkedPos.fstPart _ _ i = some j, _ = _
  refine (Finset.prod_eq_single_of_mem (Fin.castAdd _ j) ?_ ?_).trans ?_
  rotate_left 2
  · refine (map_forgetMarked G _ (stepsFamily a _ (v p.1)) _).trans (Eq.trans ?_
      (map_forgetMarked G _ (v p.1) j).symm)
    exact (Fin.lastCases_castSucc (motive := fun _ => G) _).trans
      (Fin.addCases_left (motive := fun _ => G) _)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.addCases_left _⟩
  · intro i hi hne
    induction i using Fin.addCases with
    | left i =>
      exact absurd (Option.some.inj
        ((Fin.addCases_left _).symm.trans (Finset.mem_filter.1 hi).2))
        fun e => hne (congrArg (Fin.castAdd _) e)
    | right i =>
      exact absurd ((Fin.addCases_right _).symm.trans (Finset.mem_filter.1 hi).2)
        (Option.some_ne_none j).symm

/-- Keep only the steps. -/
def keepAlgebra :
    stepsSections h₁ h₂ g v hv hx ⋙ OrderedElementsModule.toOrdered (forgetMap G) ⟶
      CategoryTheory.Prod.snd _ _ ⋙ algebraSections h₁ h₂ where
  app p := ⟨(MarkedFin.keepSteps ()).app ((g.prod (𝟭 _)).obj p),
    (map_keepSteps h₁ h₂ g v hv hx p).le⟩
  naturality _ _ f :=
    Subtype.ext ((MarkedFin.keepSteps ()).naturality ((g.prod (𝟭 _)).map f))

/-- Forget the steps. -/
def keepObjects :
    stepsSections h₁ h₂ g v hv hx ⋙ OrderedElementsModule.toOrdered (forgetMap G) ⟶
      CategoryTheory.Prod.fst _ _ ⋙ coefficientSections g v hv where
  app p := ⟨(MarkedFin.forgetSteps ()).app ((g.prod (𝟭 _)).obj p),
    (map_forgetSteps h₁ h₂ g v hv hx p).le⟩
  naturality _ _ f :=
    Subtype.ext ((MarkedFin.forgetSteps ()).naturality ((g.prod (𝟭 _)).map f))

/-- Every inclusion of an interval that keeps the last vertex carries the families with steps
to one another. -/
theorem map_stepsSections_of_lastVertex (j : J) {X Y : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ Y)
    (hφ : NDelta.IsLastVertexEdge (ComposableArrows.mk₁ φ)) :
    (actionFunctor G).map
        ((MarkedFin.addSteps ()).map ((g.prod (𝟭 _)).map ((𝟙 j, φ) : (j, X) ⟶ (j, Y))))
        ((stepsSections h₁ h₂ g v hv hx).obj (j, X)).val =
      ((stepsSections h₁ h₂ g v hv hx).obj (j, Y)).val := by
  funext i
  have hm : ∀ c, MarkedFin.cut.map φ c ≠ MarkedPos.marked () := fun c hc => by
    change MarkedFin.cutPos φ.unop _ = _ at hc
    rw [MarkedFin.cutPos] at hc
    split at hc
    · cases hc
    · have hlast : (φ.unop 0).toOrderHom (Fin.last _) = Fin.last _ := hφ.2
      rw [if_neg (hlast ▸ not_le.2 (Fin.castSucc_lt_last _))] at hc
      cases hc
  have hu : ∀ l, ∃! c, MarkedFin.cut.map φ c = MarkedPos.elem l := fun l => by
    obtain ⟨c, hc, hc'⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hφ.1 l
    have e : ∀ c, (MarkedFin.cut.map φ c).elem? = (DeltaN.cut 1).map φ c := fun c =>
      congrFun (cut_collapse_map φ) c
    refine ⟨c, ?_, fun c' h' => hc' c' ((e c').symm.trans (by rw [h']; rfl))⟩
    have := (e c).trans hc
    rcases hcut : MarkedFin.cut.map φ c with _ | b | q <;> rw [hcut] at this
    · exact absurd this.symm (Option.some_ne_none _)
    · exact absurd this.symm (Option.some_ne_none _)
    · exact hcut.trans (congrArg MarkedPos.elem (Option.some.inj this))
  have hid : g.map (𝟙 j) = MarkedPos.elem := g.map_id j
  refine (congrArg (fun f => (monoidFunctor G).map (MarkedPos.keepMap
    (MarkedPos.sumMap () f (MarkedFin.cut.map φ))) (stepsFamily a _ (v j)) i) hid).trans ?_
  exact prod_stepsFamily_eq (MarkedFin.cut.map φ) hm hu (v j) i

/-- A family `(c, x)` over sets with a marked point with `a * x ≤ x` gives left `a`-modules in
`G` as a module over itself, over these sets, with objects `c` and families `(c, a, …, a, x)`. -/
theorem exists_leftModules :
    ∃ h : nerve J ⟶ leftModuleFamily (proj G) (toBase G) (toAlgebra G) (algebraVertex h₁ h₂),
      h ≫ leftModuleFamily.toBase _ _ _ _ = nerveMap g ∧
        h ≫ leftModuleFamily.toAlgebra _ _ _ _ = nerveMap (coefficientSections g v hv) ∧
          (NDelta.{u} 1 ◁ h) ≫ leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _ =
            nervePairMap (stepsSections h₁ h₂ g v hv hx) := by
  have hmem₁ : Subcomplex.range (nervePairArrow (keepAlgebra h₁ h₂ g v hv hx)) ≤
      coCartesianArrows (proj G) := range_le_fullSubcomplex _ fun k => by
    obtain ⟨d, hd⟩ := nerveEquiv.symm.surjective k.1
    obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective k.2
    obtain rfl : k = (nerveEquiv.symm d, nerveEquiv.symm j) := Prod.ext hd.symm hj.symm
    refine (congrArg (IsCoCartesianEdge (proj G)) (ihomEdge_nervePairArrow _ j d)).mpr ?_
    exact (OrderedElements.isCoCartesianEdge_iff _ _).2 (map_keepSteps h₁ h₂ g v hv hx (j, d))
  have hmem₂ : Subcomplex.range (nervePairArrow (keepObjects h₁ h₂ g v hv hx)) ≤
      coCartesianArrows (proj G) := range_le_fullSubcomplex _ fun k => by
    obtain ⟨d, hd⟩ := nerveEquiv.symm.surjective k.1
    obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective k.2
    obtain rfl : k = (nerveEquiv.symm d, nerveEquiv.symm j) := Prod.ext hd.symm hj.symm
    refine (congrArg (IsCoCartesianEdge (proj G)) (ihomEdge_nervePairArrow _ j d)).mpr ?_
    exact (OrderedElements.isCoCartesianEdge_iff _ _).2 (map_forgetSteps h₁ h₂ g v hv hx (j, d))
  obtain ⟨h, hb, ha, he⟩ := leftModuleFamily.exists_lift (A := algebraVertex h₁ h₂)
    (isCommutativeModule G).isWeakEnrichment (nerveMap g)
    (nerveMap (coefficientSections g v hv)) (nervePairMap (stepsSections h₁ h₂ g v hv hx))
    (Subcomplex.lift _ hmem₁) (Subcomplex.lift _ hmem₂) rfl
    (by rw [leftModuleFamily.uncurry_addSteps]; rfl)
    (by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Subcomplex.lift_ι _ hmem₁)).trans ?_)
      rw [comp_lift, comp_lift, nervePairArrow_arrowEnd_zero, nervePairArrow_arrowEnd_one]
      refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
      · exact (nervePairArrow_map _ (OrderedElements.π _)).trans
          (whiskerLeft_nervePairArrow (MarkedFin.keepSteps ()) g).symm
      · rw [algebraFamily_algebraVertex]
        rfl)
    (by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Subcomplex.lift_ι _ hmem₂)).trans ?_)
      rw [comp_lift, comp_lift, nervePairArrow_arrowEnd_zero, nervePairArrow_arrowEnd_one]
      refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
      exact (nervePairArrow_map _ (OrderedElements.π _)).trans
        (whiskerLeft_nervePairArrow (MarkedFin.forgetSteps ()) g).symm)
    (fun k e he => by
      obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
      obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
      refine (congrArg (IsCoCartesianEdge (toBase G)) (?_ : _ = ComposableArrows.mk₁
        ((stepsSections h₁ h₂ g v hv hx).map ((𝟙 j, φ) : (j, X) ⟶ (j, Y))))).mpr ?_
      · refine ComposableArrows.ext₁ rfl rfl ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact congrArg (stepsSections h₁ h₂ g v hv hx).map (Prod.ext rfl rfl)
      · exact (OrderedElements.isCoCartesianEdge_iff _ _).2
          (map_stepsSections_of_lastVertex h₁ h₂ g v hv hx j φ he))
  exact ⟨h, hb, ha, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) he).trans (lift_fst _ _))⟩

omit g v hv hx in
/-- The value of a composite at a vertex. -/
theorem app_app_of_comp_eq {K X Y : SSet.{u}} {b : X ⟶ Y} {f : K ⟶ X} {c : K ⟶ Y}
    (e : f ≫ b = c) (k : K _⦋0⦌) : b.app (op ⦋0⦌) (f.app (op ⦋0⦌) k) = c.app (op ⦋0⦌) k := by
  rw [← e]
  rfl

include hv hx in
/-- The values at an object of the left modules of a family. -/
theorem exists_leftModules_app (j : J) :
    ∃ L : (leftModuleFamily (proj G) (toBase G) (toAlgebra G) (algebraVertex h₁ h₂)) _⦋0⦌,
      (leftModuleFamily.toBase _ _ _ _).app _ L = nerveEquiv.symm (g.obj j) ∧
      (leftModuleFamily.toAlgebra _ _ _ _).app _ L =
        nerveEquiv.symm ((OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨g.obj j, v j⟩) ∧
      ∀ X : (DeltaN.{u} 1)ᵒᵖ, ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), L)).1 =
        nerveEquiv.symm ⟨(MarkedFin.addSteps ()).obj (g.obj j, X), stepsFamily a _ (v j)⟩ := by
  obtain ⟨h, hb, ha, he⟩ := exists_leftModules h₁ h₂ g v hv hx
  let pt : (nerve J) _⦋0⦌ := nerveEquiv.symm j
  refine ⟨h.app _ pt, ?_, ?_, fun X => ?_⟩
  · exact (app_app_of_comp_eq hb pt).trans (ComposableArrows.ext₀ rfl)
  · exact (app_app_of_comp_eq ha pt).trans (ComposableArrows.ext₀ rfl)
  · exact (app_app_of_comp_eq he (nerveEquiv.symm X, pt)).trans (ComposableArrows.ext₀ rfl)

omit g v hv hx in
/-- A family `(c₁, …, cₙ, x)` with `a * x ≤ x` gives a left `a`-module over `{1, …, n}`. -/
theorem exists_leftModules_vertex (n : ℕ) (w : (actionFunctor G).obj (MarkedFin.of.{u} n))
    (hw : a * w (Fin.last n) ≤ w (Fin.last n)) :
    ∃ L : (leftModuleFamily (proj G) (toBase G) (toAlgebra G) (algebraVertex h₁ h₂)) _⦋0⦌,
      (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt n ∧
      (leftModuleFamily.toAlgebra _ _ _ _).app _ L =
        nerveEquiv.symm ((OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨MarkedFin.of n, w⟩) ∧
      ∀ X : (DeltaN.{u} 1)ᵒᵖ, ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), L)).1 =
        nerveEquiv.symm ⟨(MarkedFin.addSteps ()).obj (MarkedFin.of n, X), stepsFamily a _ w⟩ :=
  exists_leftModules_app
    (J := InducedCategory (Fin 1) (fun _ : PUnit.{u + 1} => (0 : Fin 1))) h₁ h₂
    ((Functor.const _).obj (MarkedFin.of n)) (fun _ => w)
    (fun {_ _} _ => (ConcreteCategory.congr_hom ((actionFunctor G).map_id (MarkedFin.of n)) w).le)
    (fun _ => hw) PUnit.unit

end OrderedMonoidModule

end InfinityCat
