import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Opposite

/-!
# Functors that invert coCartesian edges, fibre by fibre

Let `i` be a map of coCartesian fibrations over `S` that keeps coCartesian edges.  Restriction along
`i` is an equivalence between the functors that invert coCartesian edges and lie on the fibres in
given classes, as soon as it is one on every fibre.

See more: Lurie, *Higher topos theory*, Corollaries 3.2.2.13 and 3.3.4.3.

## Main results

* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_of_iso`: parts and isomorphisms.
* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_pre_of_coCartesian`: restriction.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open FurtherNotions.CofinalInverting

/-- Equivalences between parts are invariant under isomorphism. -/
theorem isEquivalenceBetween_of_iso {A B A' B' : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {R : A ⟶ B} {U : A' ⟶ B'} (Φ : A ≅ A') (Ψ : B ≅ B') (w : R ≫ Ψ.hom = Φ.hom ≫ U)
    {P : Set (A _⦋0⦌)} {Q : Set (B _⦋0⦌)} {P' : Set (A' _⦋0⦌)} {Q' : Set (B' _⦋0⦌)}
    (hP : ∀ x, x ∈ P ↔ Φ.hom.app _ x ∈ P') (hQ : ∀ x, x ∈ Q ↔ Ψ.hom.app _ x ∈ Q')
    (hU : IsEquivalenceBetween U P' Q') : IsEquivalenceBetween R P Q := by
  have := quasicategory_of_iso Φ
  have := quasicategory_of_iso Ψ
  refine SatakeTheory.isEquivalenceBetween_of_square w.symm
    (SatakeTheory.isEquivalenceBetween_preimage_of_isIso Φ.hom hP)
    (SatakeTheory.isEquivalenceBetween_preimage_of_isIso Ψ.hom hQ) hU fun x hx => (hQ _).2 ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app w _) x
  exact Set.mem_of_eq_of_mem e
    (SatakeTheory.app_mem_of_isEquivalenceBetween hU ((hP x).1 hx))

variable {S X Y E : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {i : X ⟶ Y}
  {P : ∀ s : S _⦋0⦌, Set (((ihom (fibre q s : SSet.{u})).obj E) _⦋0⦌)}
  {Q : ∀ s : S _⦋0⦌, Set (((ihom (fibre p s : SSet.{u})).obj E) _⦋0⦌)}

/-- Restriction to a fibre, on opposites. -/
theorem opFunctor_map_pre_fibre (q : Y ⟶ S) (E : SSet.{u}) (a : S _⦋0⦌) :
    opFunctor.map ((pre (fibre q a).ι).app E) ≫ (functorsOpIso q E a).hom =
      (ihomOpIso Y E).hom ≫ (pre (fibre (opFunctor.map q) (opObjEquiv.symm a)).ι).app E.op := by
  change _ ≫ (ihomOpIso _ E).hom ≫ (pre (fibreOpIso q a).inv).app E.op = _
  rw [← Category.assoc, opFunctor_map_pre, Category.assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map]
  rfl

/-- Restriction between fibres, on opposites. -/
theorem opFunctor_map_pre_fibreMap (hi : i ≫ q = p) (E : SSet.{u}) (a : S _⦋0⦌)
    (hi' : opFunctor.map i ≫ opFunctor.map q = opFunctor.map p) :
    opFunctor.map ((pre (fibreMap i hi a)).app E) ≫ (functorsOpIso p E a).hom =
      (functorsOpIso q E a).hom ≫
        (pre (fibreMap (opFunctor.map i) hi' (opObjEquiv.symm a))).app E.op := by
  change _ ≫ (ihomOpIso _ E).hom ≫ (pre (fibreOpIso p a).inv).app E.op =
    ((ihomOpIso _ E).hom ≫ (pre (fibreOpIso q a).inv).app E.op) ≫ _
  rw [← Category.assoc, opFunctor_map_pre, Category.assoc, Category.assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  rfl

/-- The functors on a coCartesian fibration that invert the coCartesian edges and lie in given
classes on the fibres, on opposites. -/
theorem mem_functorsWithin_op_iff [Quasicategory E] (hq : IsCoCartesianFibration q)
    (G : ((ihom Y).obj E) _⦋0⦌) :
    (ihomOpIso Y E).hom.app _ (opObjEquiv.symm G) ∈
        functorsWithin (opFunctor.map q) (cartesianEdges (opFunctor.map q)) (opClasses q P) ↔
      G ∈ functorsWithin q {x | IsCoCartesianEdge q x} P := by
  refine and_congr ?_ ⟨fun h a => ?_, fun h a => ?_⟩
  · change (∀ e ∈ cartesianEdges (opFunctor.map q), InvertsEdge (homOfVertex _) e) ↔
      ∀ e ∈ {x | IsCoCartesianEdge q x}, InvertsEdge (homOfVertex G) e
    rw [homOfVertex_ihomOpIso]
    have key : ∀ e : Y _⦋1⦌, InvertsEdge (homOfVertex G) e ↔
        InvertsEdge (opFunctor.map (homOfVertex G)) (opObjEquiv.symm e) := fun e => by
      have := SSet.JoyalHorn.quasicategory_op (S := E)
      rw [InvertsEdge, InvertsEdge, ← isInvertibleEdge_opEdge_iff, isInvertibleEdge_iff_edge,
        isInvertibleEdge_iff_edge]
      rfl
    exact ⟨fun h e he => (key e).2 (h _ ((mem_cartesianEdges_op_iff hq _).2 he)),
      fun h e he => (key _).1 (h _ ((mem_cartesianEdges_op_iff hq e).1 he))⟩
  · have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (opFunctor_map_pre_fibre q E a) _) (opObjEquiv.symm G)
    exact (mem_opClasses_iff _).1 (Set.mem_of_eq_of_mem e (h (opObjEquiv.symm a)))
  · obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
    have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (opFunctor_map_pre_fibre q E a) _) (opObjEquiv.symm G)
    exact Set.mem_of_eq_of_mem e.symm ((mem_opClasses_iff _).2 (h a))

/-- **Restriction of functors that invert coCartesian edges, fibre by fibre.** -/
theorem isEquivalenceBetween_pre_of_coCartesian [Quasicategory S] [Quasicategory X]
    [Quasicategory Y] [Quasicategory E] (hi : i ≫ q = p) (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    (hP : IsTransportClosed q P) (hQ : IsTransportClosed p Q)
    (hfib : ∀ s, IsEquivalenceBetween ((pre (fibreMap i hi s)).app E) (P s) (Q s)) :
    IsEquivalenceBetween ((pre i).app E) (functorsWithin q {x | IsCoCartesianEdge q x} P)
      (functorsWithin p {x | IsCoCartesianEdge p x} Q) := by
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := Y)
  have := SSet.JoyalHorn.quasicategory_op (S := E)
  have hop : ∀ {Z : SSet.{u}} {r : Z ⟶ S}, IsCoCartesianFibration r →
      InfinityCat.IsCartesianFibration (opFunctor.map r) := fun {Z r} hr => by
    have := hr.1
    have := SSet.JoyalHorn.innerFibration_op (F := r)
    exact isCartesianFibration_of_isCoCartesianFibration_op (hr.of_isPullback
      (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality r).symm⟩))
  have hi' : opFunctor.map i ≫ opFunctor.map q = opFunctor.map p := by
    rw [← Functor.map_comp, hi]
  have hs : ∀ s, IsEquivalenceBetween ((pre (fibreMap (opFunctor.map i) hi' s)).app E.op)
      (opClasses q P s) (opClasses p Q s) := fun s => by
    obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective s
    have := hq.1
    have := hp.1
    have : Quasicategory (fibre q a : SSet.{u}) := quasicategory_fibre q a
    have : Quasicategory (fibre p a : SSet.{u}) := quasicategory_fibre p a
    refine isEquivalenceBetween_of_iso (functorsOpIso q E a).symm (functorsOpIso p E a).symm ?_
      (fun G => Iff.rfl) (fun G => Iff.rfl) (isEquivalenceBetween_op (hfib a))
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
      opFunctor_map_pre_fibreMap hi E a hi', Iso.inv_hom_id_assoc]
  have key := isEquivalenceBetween_pre_of_cartesian (E := E.op) hi' (hop hq) (hop hp)
    (fun y hy => (mem_cartesianEdges_op_iff hq _).2
      (hc _ ((mem_cartesianEdges_op_iff hp _).1 hy)))
    (isPushforwardClosed_members (hop hq) (isPullbackClosed_opClasses hq hP))
    (isPushforwardClosed_members (hop hp) (isPullbackClosed_opClasses hp hQ)) hs
  have := SSet.JoyalHorn.quasicategory_op (S := (ihom Y).obj E)
  have := SSet.JoyalHorn.quasicategory_op (S := (ihom X).obj E)
  exact isEquivalenceBetween_of_op (isEquivalenceBetween_of_iso (ihomOpIso Y E) (ihomOpIso X E)
    (opFunctor_map_pre i) (fun G => (mem_functorsWithin_op_iff hq (opObjEquiv G)).symm)
    (fun G => (mem_functorsWithin_op_iff hp (opObjEquiv G)).symm) key)

end FurtherTheorems.FunctorFamilies
