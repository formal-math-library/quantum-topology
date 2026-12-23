import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityTwo.CoreOfShapes

/-!
# Strict models of (∞,2)-categories

In a strict model of an (∞,2)-category the Segal condition and completeness are trivial fibrations.
The part with a space of objects of a simplicial object that is fibrant in both directions is one.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.IsStrictModel`
* `AdditionalLemmas.InfinityTwo.IsBifibrant.withSpaceOfObjects`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal
open InfinityCat (core coreMap)

namespace AdditionalLemmas.InfinityTwo

/-- The two forms of the core of a quasicategory agree. -/
theorem isoCore_eq_core (X : SSet.{u}) [Quasicategory X] : X.isoCore = core X := by
  ext U σ
  exact forall_congr' fun f =>
    (and_iff_right trivial).trans (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).symm

/-- The inclusion of the core of a quasicategory is an isofibration. -/
theorem isIsofibration_core_ι (X : SSet.{u}) [Quasicategory X] :
    InfinityCat.IsIsofibration (core X).ι := by
  have := InfinityCat.kanComplex_core_of_innerHorns X
  have key : ∀ {n : ℕ} (i : Fin (n + 3)), HasLiftingProperty Λ[n + 2, i].ι (core X).ι := fun i => by
    refine ⟨fun {t σ} sq => ?_⟩
    let l : Δ[_] ⟶ (core X : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨_, InfinityCat.CoreKan.mem_core_of_horn t σ sq.w.symm⟩
    have hl : l ≫ (core X).ι = σ := SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := hl }⟩⟩
    rw [← cancel_mono (core X).ι, Category.assoc, hl]
    exact sq.w.symm
  refine ⟨inferInstance, inferInstance, ⟨fun _ _ _ ⟨i, _, _⟩ => key i⟩, fun x y f ⟨I⟩ => ?_⟩
  have hf := InfinityCat.mem_core_of_isInvertibleEdge f
    (InfinityCat.isInvertibleEdge_of_invStruct I)
  let e := Edge.mk' (X := (core X : SSet.{u})) ⟨f.edge, hf⟩
  obtain ⟨J⟩ := (InfinityCat.isInvertibleEdge_of_kanComplex e).nonempty_invStruct
  exact ⟨⟨y, f.tgt_eq ▸ (core X).map (SimplexCategory.δ 0).op hf⟩,
    e.ofEq (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq), ⟨J.ofEq rfl⟩, rfl⟩

/-- Along a trivial cofibration of the Joyal model structure a map into a quasicategory lands in the
core as soon as its restriction does. -/
theorem mem_core_of_restrictionBijective {A B X : SSet.{u}} [Quasicategory X] {j : A ⟶ B} [Mono j]
    (hj : RestrictionBijective j) (f : B ⟶ X)
    (h : ∀ (q : SimplexCategoryᵒᵖ) (a : A.obj q), f.app q (j.app q a) ∈ (core X).obj q)
    {q : SimplexCategoryᵒᵖ} (b : B.obj q) : f.app q b ∈ (core X).obj q := by
  have := hj.hasLiftingProperty (isIsofibration_core_ι X)
  have sq : CommSq (Subcomplex.lift (j ≫ f) (by rintro q _ ⟨a, rfl⟩; exact h q a)) j (core X).ι f :=
    ⟨rfl⟩
  rw [← sq.fac_right]
  exact (sq.lift.app q b).2

variable {E : SimplicialObject SSet.{u}} {K L B : SSet.{u}}

/-- A simplex of the maps out of `K` has a space of objects when its values at the vertices lie in
the core. -/
def HasSpaceOfObjects {q : SimplexCategoryᵒᵖ} (s : (shapeSpace K E).obj q) : Prop :=
  ∀ x : K _⦋0⦌, shapeSpace.value s x ∈ (E _⦋0⦌).isoCore.obj q

/-- The inclusion of the part with a space of objects, on the maps out of `K`. -/
def shapeInclusion (K : SSet.{u}) (E : SimplicialObject SSet.{u}) :
    shapeSpace K (withSpaceOfObjects E) ⟶ shapeSpace K E where
  app q := ↾fun s =>
    { app := fun a => ↾fun x => (shapeSpace.value s x).1
      naturality := fun a b θ => by
        ext x
        exact congrArg Subtype.val (NatTrans.naturality_apply
          (s : K ⟶ (withSpaceOfObjects E).flip.obj q) θ x) }

/-- The inclusion is injective. -/
instance (K : SSet.{u}) (E : SimplicialObject SSet.{u}) : Mono (shapeInclusion K E) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun q => (mono_iff_injective _).2 fun s t h => shapeSpace.hom_ext fun a x => Subtype.ext ?_
  exact congrArg (fun r : (shapeSpace K E).obj q => shapeSpace.value r x) h

/-- The simplices in the image of the inclusion have a space of objects. -/
theorem hasSpaceOfObjects_shapeInclusion {q : SimplexCategoryᵒᵖ}
    (s : (shapeSpace K (withSpaceOfObjects E)).obj q) :
    HasSpaceOfObjects ((shapeInclusion K E).app q s) := fun x => by
  have := (mem_invertibleAtObjects_iff _).1 (shapeSpace.value s x).2 (𝟙 _)
  rwa [op_id, E.map_id] at this

/-- The maps whose simplices have a space of objects factor through the part with a space of
objects. -/
theorem exists_comp_shapeInclusion (f : B ⟶ shapeSpace K E)
    (h : ∀ q (b : B.obj q), HasSpaceOfObjects (f.app q b)) :
    ∃ g : B ⟶ shapeSpace K (withSpaceOfObjects E), g ≫ shapeInclusion K E = f := by
  refine ⟨{
    app := fun q => ↾fun b =>
      { app := fun a => ↾fun x => ⟨shapeSpace.value (f.app q b) x,
          (mem_invertibleAtObjects_iff _).2 fun i => ?_⟩
        naturality := fun a c θ => ?_ }
    naturality := fun q r θ => ?_ }, ?_⟩
  · exact (NatTrans.naturality_apply (f.app q b : K ⟶ E.flip.obj q) i.op x) ▸
      h q b (K.map i.op x)
  · ext x
    exact Subtype.ext (by exact NatTrans.naturality_apply (f.app q b : K ⟶ E.flip.obj q) θ x)
  · refine ConcreteCategory.hom_ext _ _ fun b => shapeSpace.hom_ext fun a x => Subtype.ext ?_
    exact congrArg (fun s : (shapeSpace K E).obj r => shapeSpace.value s x)
      (NatTrans.naturality_apply f θ b)
  · rfl

/-- Lifts to the maps with a space of objects. -/
theorem hasLiftingProperty_res_withSpaceOfObjects {A : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B)
    (hl : HasLiftingProperty j (shapeSpace.res i E))
    (h : ∀ f : B ⟶ shapeSpace L E, (∀ q (a : A.obj q), HasSpaceOfObjects (f.app q (j.app q a))) →
      (∀ q (b : B.obj q), HasSpaceOfObjects ((shapeSpace.res i E).app q (f.app q b))) →
      ∀ q (b : B.obj q), HasSpaceOfObjects (f.app q b)) :
    HasLiftingProperty j (shapeSpace.res i (withSpaceOfObjects E)) := by
  refine ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq (a ≫ shapeInclusion L E) j (shapeSpace.res i E) (b ≫ shapeInclusion K E) :=
    ⟨congrArg (· ≫ shapeInclusion K E) sq.w⟩
  obtain ⟨g, hg⟩ := exists_comp_shapeInclusion sq'.lift (h _
    (fun q x => by
      have := congrArg (fun t : A ⟶ shapeSpace L E => t.app q x) sq'.fac_left
      exact this ▸ hasSpaceOfObjects_shapeInclusion (a.app q x))
    fun q x => by
      have := congrArg (fun t : B ⟶ shapeSpace K E => t.app q x) sq'.fac_right
      exact this ▸ hasSpaceOfObjects_shapeInclusion (b.app q x))
  refine ⟨⟨{ l := g, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono (shapeInclusion L E), Category.assoc, hg, sq'.fac_left]
  · rw [← cancel_mono (shapeInclusion K E), ← sq'.fac_right, ← hg]
    rfl

/-- A strict model of an (∞,2)-category: a Reedy fibrant simplicial object whose level `0` is a
space, with the Segal condition and completeness in the form of trivial fibrations. These are
restriction of the maps out of a simplex to the faces before and after a vertex, and restriction of
the maps out of the interval of the Joyal model structure to its end. -/
structure IsStrictModel (H : SimplicialObject SSet.{u}) : Prop extends IsReedyFibrant H where
  kanComplex_zero : (H _⦋0⦌).KanComplex
  segal {n : ℕ} (p : Fin (n + 1)) : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (shapeSpace.res (Checks.FunctorSpace.splitShape p ∅).ι H)
  complete : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (shapeSpace.res (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge) H)

/-- **The part with a space of objects is a strict model of an (∞,2)-category.** -/
theorem IsBifibrant.withSpaceOfObjects (hE : IsBifibrant E) :
    IsStrictModel (withSpaceOfObjects E) := by
  have hq := hE.quasicategory
  have := hq (op ⦋0⦌)
  have hmem : ∀ {q : SimplexCategoryᵒᵖ} (s : (E _⦋0⦌).obj q),
      s ∈ (E _⦋0⦌).isoCore.obj q ↔ s ∈ (core (E _⦋0⦌)).obj q := fun s => by
    rw [isoCore_eq_core]
  refine ⟨isReedyFibrant_iff.2 fun {K L A B} i _ j _ hj => ?_, ?_, fun {n} p A B j hj => ?_,
    fun A B j hj => ?_⟩
  · refine hasLiftingProperty_res_withSpaceOfObjects i j
      (isReedyFibrant_iff.1 hE.toIsReedyFibrant i j hj) fun f h _ q b x => ?_
    exact (hmem _).2 (mem_core_of_restrictionBijective hj (f ≫ valueAt E x)
      (fun q a => (hmem _).1 (h q a x)) b)
  · have h : invertibleAtObjects E (op ⦋0⦌) = core (E _⦋0⦌) := by
      ext q σ
      rw [mem_invertibleAtObjects_iff, ← hmem]
      refine ⟨fun h => ?_, fun h i => ?_⟩
      · have := h (𝟙 _)
        rwa [op_id, E.map_id] at this
      · rw [Subsingleton.elim i (𝟙 _), op_id, E.map_id]
        exact h
    change KanComplex (invertibleAtObjects E (op ⦋0⦌) : SSet.{u})
    exact h ▸ InfinityCat.kanComplex_core_of_innerHorns _
  · have : Mono j := hj
    refine hasLiftingProperty_res_withSpaceOfObjects _ j (hE.rlp _ (restrictionBijective_of_llp
      fun _ _ q hq => Checks.FunctorSpace.innerAnodyne_splitShape p q hq.2.2.1.mem) j hj)
      fun f _ h q b x => ?_
    refine h q b ⟨x, ?_⟩
    refine (le_total (x.down.unop.toOrderHom 0) p).imp (fun h t => ?_)
      fun h => Or.inl fun t => ?_ <;>
    · rw [Subsingleton.elim (α := Fin 1) t 0]
      exact h
  · have : Mono j := hj
    have := SSet.stdSimplex.isTerminalObj₀.mono_from
      (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge.{u})
    have hr := hE.rlp _ (restrictionBijective_of_llp llp_isofibrations_end₀)
    refine hasLiftingProperty_res_withSpaceOfObjects _ j (hr j hj)
      fun f _ h q b x e => ⟨trivial, ?_⟩
    have := hE.quasicategory_shapeSpace
    have hi := (InfinityCat.isEquivalence_of_trivialFibration _ fun n =>
      hr _ (MorphismProperty.monomorphisms.infer_property _)).isInvertibleEdge_of_app
      (e := f.app _ (B.map e.op b)) ?_
    · obtain ⟨I⟩ := hi
      have hn := NatTrans.naturality_apply f e.op b
      exact ⟨(I.map (valueAt E x)).ofEq (congrArg (fun s : (shapeSpace _ E) _⦋1⦌ =>
        shapeSpace.value s x) hn)⟩
    · let r : (shapeSpace Δ[0] E) _⦋1⦌ :=
        (shapeSpace.res (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge) E).app _
          (f.app _ (B.map e.op b))
      obtain ⟨-, ⟨I⟩⟩ := h q b (SSet.yonedaEquiv (𝟙 _)) e
      have hr : (levelIso E 0).inv.app _ ((levelIso E 0).hom.app _ r) = r :=
        congrArg (fun t : shapeSpace (Δ[0] : SSet.{u}) E ⟶ _ => t.app _ r) (levelIso E 0).hom_inv_id
      refine ⟨(I.map (levelIso E 0).inv).ofEq (Eq.trans ?_ hr)⟩
      refine congrArg ((levelIso E 0).inv.app _) ?_
      have hn := NatTrans.naturality_apply f e.op b
      exact congrArg (fun s : (shapeSpace _ E) _⦋1⦌ => (levelIso E 0).hom.app _ ((shapeSpace.res
        (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge) E).app _ s)) hn.symm

end AdditionalLemmas.InfinityTwo
