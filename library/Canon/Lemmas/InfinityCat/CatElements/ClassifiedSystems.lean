import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.InfinityCat.Straightening.StepB

/-!
# Systems of transports of any diagram

A diagram of infinity-categories lifts to coCartesian systems over a point, as forgetting the
systems is a trivial fibration.  Their families glue to a coCartesian family over the shape, on
which the lift consists of systems, and which the diagram classifies compatibly with their
transports.

## Main results

* `InfinityCat.DiagramTransports.vertexMap_ofSystems_pull`: restriction of systems.
* `InfinityCat.exists_systemsOn_of_diagram`: the family and the systems of a diagram.
* `InfinityCat.exists_isClassifyingEquivalence_ofSystems`: it classifies the family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten InfinityCat.Straightening InfinityCat.SystemTransports InfinityFoundations

namespace InfinityCat

variable {K : SSet.{u}}

/-- Reading in a restricted family, then in the family, is reading in the family. -/
theorem SystemTransports.readMap_pull {A : SSet.{u}} {n : SimplexCategory} (E : Family K)
    (i : A ⟶ K) (Q : SystemSimplex (Δ[0] : SSet.{u}) n) {g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ A}
    {g' : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K} (hg : g' = g ≫ i)
    (h : Q.family = (E.pull i).pull g) (h' : Q.family = E.pull g') :
    readMap (E.pull i) Q g h ≫ E.pullMap i = readMap E Q g' h' := by
  subst hg
  obtain ⟨f, Y, σ⟩ := Q
  obtain rfl : f = E.pull (g ≫ i) := h'
  rfl

/-- The transports of restricted systems are those of the systems. -/
theorem DiagramTransports.vertexMap_ofSystems_pull {A : SSet.{u}} (i : A ⟶ K) {E : Family K}
    {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (hL : IsSystemsOn E L)
    (hL' : IsSystemsOn (E.pull i) (SSet.uliftFunctor.{u + 1, u}.map i ≫ L)) (k : A _⦋0⦌) :
    (DiagramTransports.ofSystems hL').vertexMap k ≫ E.pullMap i =
      (DiagramTransports.ofSystems hL).vertexMap (i.app _ k) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let g : (Δ[0] : SSet.{u}) ⊗ Δ[(⦋0⦌ : SimplexCategory).len] ⟶ A :=
    snd _ _ ≫ SSet.yonedaEquiv.symm k
  have hg : snd _ _ ≫ SSet.yonedaEquiv.symm (i.app _ k) = g ≫ i := by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  have key := SystemTransports.readMap_pull E i (n := ⦋0⦌)
    (L.app (op ⦋0⦌) ⟨i.app _ k⟩).1 hg (hL' (op ⦋0⦌) k) (hL (op ⦋0⦌) (i.app _ k))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key d) _

/-- Systems over a point map to the infinity-categories by a trivial fibration. -/
theorem trivialFibrations_systemsToCatInfty :
    SSet.trivialFibrations systemsToCatInfty.{u} := by
  have := isIso_pointCoCartesianFibrationsToCatInfty.{u}
  have h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (coCartesianSystemsToNerve (Δ[0] : SSet.{u})) :=
    fun _ _ i hi => trivialFibrations_coCartesianSystemsToNerve _ i hi
  exact (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ pointCoCartesianFibrationsToCatInfty).2 h

/-- The families of a map to systems over a point form a family over its source. -/
theorem exists_isSystemsOn
    (L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})) :
    ∃ E : Family K, IsCoCartesianFamily E ∧ IsSystemsOn E L := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianUniverse.{u} :=
    { app := fun n => ↾fun b =>
        ⟨(L.app n b).1.family.pull (lift (SSet.const pt) (𝟙 _)), (L.app n b).2.family.pull _⟩
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext <| by
        change ((L.app m ((SSet.uliftFunctor.{u + 1, u}.obj K).map θ b)).1.family.pull
          (lift (SSet.const pt) (𝟙 _))) =
          ((L.app n b).1.family.pull (lift (SSet.const pt) (𝟙 _))).pull
            (SSet.stdSimplex.map θ.unop)
        rw [NatTrans.naturality_apply L θ b]
        change ((L.app n b).1.family.pull
          ((Δ[0] : SSet.{u}) ◁ SSet.stdSimplex.map θ.unop)).pull _ = _
        rw [Family.pull_pull, Family.pull_pull]
        refine congrArg (L.app n b).1.family.pull ?_
        simp }
  refine ⟨Family.classified F, ?_, fun e b => ?_⟩
  · exact isCoCartesianFamily_of_forall_simplex _ fun x => Family.classified_property F x
  · have hF : (L.app e ⟨b⟩).1.family.pull (lift (SSet.const pt) (𝟙 _)) =
        (Family.classified F).pull (SSet.yonedaEquiv.symm b) := (Family.classified_pull F b).symm
    have h := congrArg (fun G : Family (SSet.stdSimplex.{u}.obj e.unop) =>
      G.pull (snd (Δ[0] : SSet.{u}) _)) hF
    have hid : snd (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj e.unop) ≫
        lift (SSet.const pt) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    simp only [Family.pull_pull, hid, Family.pull_id] at h
    exact h

/-- **Every diagram has systems of transports on a coCartesian family.** -/
theorem exists_systemsOn_of_diagram (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    ∃ (E : Family K) (L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
        coCartesianSystems (Δ[0] : SSet.{u})),
      IsCoCartesianFamily E ∧ IsSystemsOn E L ∧ L ≫ systemsToCatInfty = p := by
  have h := trivialFibrations_systemsToCatInfty.{u}
  obtain ⟨E, hE, hEL⟩ := exists_isSystemsOn (p ≫ SSet.trivialFibrationSection h)
  exact ⟨E, _, hE, hEL, by
    rw [Category.assoc, SSet.trivialFibrationSection_comp, Category.comp_id]⟩

/-- **The diagram of systems classifies their family**, compatibly with the transports of the
values. -/
theorem exists_isClassifyingEquivalence_ofSystems [Quasicategory K] {E : Family K}
    (hE : IsCoCartesianFamily E)
    {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (hL : IsSystemsOn E L) :
    ∃ f : catElements (L ≫ systemsToCatInfty) ⟶ E.total,
      IsClassifyingEquivalence (L ≫ systemsToCatInfty) E.proj f ∧ ∀ k : K _⦋0⦌,
        AreNaturallyEquivalentOver E.proj ((DiagramTransports.ofSystems hL).vertexMap k)
          (catElements.inclusion (L ≫ systemsToCatInfty) k ≫ f) :=
  (DiagramTransports.ofSystems hL).exists_isClassifyingEquivalence hE
    (DiagramTransports.isCoCartesianEdge_ofSystems hL hE _) fun k =>
      have := (DiagramTransports.ofSystems hL).isIso_toFibre k
        (DiagramTransports.existsUnique_ofSystems hL _ k ⟨(0 : Fin 1)⟩)
      have := hE.1
      have : Quasicategory (fibre E.proj k : SSet.{u}) := quasicategory_fibre _ k
      isEquivalence_of_isIso _

end InfinityCat
