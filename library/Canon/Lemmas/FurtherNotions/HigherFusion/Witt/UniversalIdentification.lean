import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.PushedContexts

/-!
# The identification of a weak equivalence is universal

Let `f` be a weak equivalence from a string of Witt equivalences to a linear Gray category.  Every
morphism with functor `f` to a string on this linear Gray category factors in a unique way through
the one to the identification that `f` gives.

## Main results

* `FurtherNotions.MugerFibre.toIdentified_comp`: the factorisation.
* `FurtherNotions.MugerFibre.eq_ofIdentified`: it is unique.
-/

open CategoryTheory Opposite HigherFusion TensorCat
open FurtherProofs FurtherProofs.MultifusionClassification
open FurtherProofs.Cells (mapFun)

namespace FurtherNotions.MugerFibre

variable {k : Type 1} [Field k] {n : ℕ} {A : SymmetricMultifusion k}
  {X : ContextOver.{1, 1, 1, 1} k A.carrier n} {Y : Grothendieck (contexts k n)}
  {b : Identified (centre X)} (g : Y ⟶ identified X b)
  (hg : LinearGrayCat.Functor.IsWeakEquivalence (functorOf g))

/-- The components of a morphism of identified contexts. -/
noncomputable def centralIsoApp (e : b.source.carrier) (i : Fin (n + 1)) :
    ((pushedFunctor X hg).obj (g.base.unop.functor.obj e) : X.1.toGrayCat.CentralEnd).app i ≅
      (b.map.functor.obj e : X.1.toGrayCat.CentralEnd).app i :=
  (g.fiber.1.compat.iso i).app e

/-- They commute with the half-braidings. -/
theorem centralIsoApp_comm (e : b.source.carrier) {i j : Fin (n + 1)} (x : X.1.toGrayCat.hom i j) :
    (X.1.toGrayCat.actRight x).map (centralIsoApp g hg e i).hom ≫
        ((b.map.functor.obj e : X.1.toGrayCat.CentralEnd).halfBraiding x).hom =
      (((pushedFunctor X hg).obj (g.base.unop.functor.obj e)).halfBraiding x).hom ≫
        (X.1.toGrayCat.actLeft x).map (centralIsoApp g hg e j).hom := by
  refine CentralEnd.comm_of_generates (fun i => (centralIsoApp g hg e i).hom) (hg.generates i j)
    (fun x => ?_) x
  have h := compat_iff.1 (g.fiber.1.compat.halfBraiding e x)
  have h' := CentralEnd.pushBraiding_obj ((isAdditivelyDense hg).hasImage
    (Y.fiber.1.central.obj (g.base.unop.functor.obj e))) x
  exact (Eq.trans (congrArg (fun t => t.hom ≫ _) h') h).symm

/-- The isomorphisms of a morphism of identified contexts, as isomorphisms of central
endomorphisms. -/
noncomputable def centralIso (e : b.source.carrier) :
    ((pushedFunctor X hg).obj (g.base.unop.functor.obj e) : X.1.toGrayCat.CentralEnd) ≅
      (b.map.functor.obj e : X.1.toGrayCat.CentralEnd) :=
  CentralEnd.isoMk (centralIsoApp g hg e) (centralIsoApp_comm g hg e)

/-- They are natural. -/
noncomputable def centralNatIso :
    (g.base.unop ≫ (pushedIdentification X hg).map).functor ≅ b.map.functor :=
  NatIso.ofComponents (centralIso g hg) fun {_ _} a =>
    CentralEnd.hom_ext fun i => (g.fiber.1.compat.iso i).hom.naturality a

/-- The morphism of identifications that a morphism to an identified context gives. -/
noncomputable def ofIdentified : Identified.Hom (pushedIdentification X hg) b where
  map := g.base.unop
  iso := centralNatIso g hg
  isMonoidal :=
    { unit := CentralEnd.hom_ext fun i => by
        have h := (g.fiber.1.compat.isMonoidal i).unit
        refine Eq.trans (congrArg (· ≫ _) ?_) (h.trans ?_)
        · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)
        · exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)
      tensor := fun e e' => CentralEnd.hom_ext fun i => by
        have h := (g.fiber.1.compat.isMonoidal i).tensor e e'
        refine Eq.trans (congrArg (· ≫ _) ?_) (h.trans ?_)
        · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)
        · exact congrArg (_ ≫ ·)
            ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)) }

/-- A morphism to an identified context factors through the universal one. -/
theorem toIdentified_comp : toIdentified X hg ≫ identifiedMap X (ofIdentified g hg) = g :=
  hom_ext (Category.id_comp g.base) ((functorOf_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (functorOf_toIdentified X hg)
      (functorOf_identifiedMap X (ofIdentified g hg))).trans (Category.comp_id _)))
    fun i e => (cellOf_comp (toIdentified X hg) (identifiedMap X (ofIdentified g hg)) i e).trans
      ((congrArg₂ (· * ·) ((mapFun_identifiedMap X (ofIdentified g hg) i _).trans
        (cellOf_toIdentified X hg i _)) (cellOf_identifiedMap X (ofIdentified g hg) i e)).trans
          (one_mul _))

/-- The factorisation is unique. -/
theorem eq_ofIdentified {m : pushedIdentification X hg ⟶ b}
    (h : toIdentified X hg ≫ identifiedMap X m = g) : m = ofIdentified g hg := by
  have hc i e := (cellOf_comp (toIdentified X hg) (identifiedMap X m) i e).trans
      ((congrArg₂ (· * ·) ((mapFun_identifiedMap X m i _).trans
        (cellOf_toIdentified X hg i _)) (cellOf_identifiedMap X m i e)).trans (one_mul _))
  have hb : m.map = g.base.unop := by
    have := congrArg (fun f : Y ⟶ identified X b => f.base.unop) h
    exact Eq.trans (congrArg Quiver.Hom.unop (Category.id_comp m.map.op)).symm this
  obtain ⟨t, s, hs⟩ := m
  dsimp only at hb
  subst hb
  refine Identified.Hom.ext' rfl fun e => heq_of_eq (CentralEnd.hom_ext fun i =>
    Cells.cell_injective ((hc i e).symm.trans ?_))
  rw [h]
  rfl

end FurtherNotions.MugerFibre
