import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Strings

/-!
# The superspace of nondegenerate braided fusion categories over super vector spaces

The simplices of the superspace `BMF1C^ndeg(sVect)`, whose edges are equivalences of braided fusion
categories together with a compatibility, are those whose edges are compatible equivalences.  So the
map to the superspace from the nerve of the category of compatible equivalences is a weak homotopy
equivalence.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings_nondegenerateSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherFusion.SVectNondegenerate BraidedEquivalenceGroupoid

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {A B : SVectNondegenerate k} {I : Type} [Preorder I]

/-- A braided equivalence with a compatibility, as a compatible equivalence. -/
noncomputable def ofEquivalence (f : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat)
    (i : A.embedding ⋙ functorOf f ≅ B.embedding) (h : NatTrans.IsMonoidal i.hom) : Hom A B :=
  have := f.of.property.1.1
  have := f.of.property.1.2
  letI : (functorOf f).Monoidal := Functor.Monoidal.ofLaxMonoidal _
  { functor := functorOf f
    braided := { braided := f.of.property.2.2.2 }
    equivalence := ⟨f.of.property.2.1.1, f.of.property.2.1.2, f.of.property.2.2.1⟩
    iso := i
    isMonoidal := h }

theorem ofEquivalence_toEquivalence (F : Hom A B) :
    ofEquivalence (Hom.toEquivalence F) F.iso F.isMonoidal = F :=
  Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl

/-- A 2-morphism which respects the compatibilities, as a compatible isomorphism. -/
noncomputable def HomIso.ofHom {F G : Hom A B} (η : Hom.toEquivalence F ⟶ Hom.toEquivalence G)
    (h : ∀ e, (natTrans η).app (A.embedding.obj e) ≫ G.iso.hom.app e = F.iso.hom.app e) :
    HomIso F G where
  iso :=
    { hom := natTrans η
      inv := η.iso.inv.hom.hom
      hom_inv_id := congrArg (fun f => f.hom.hom) η.iso.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom.hom) η.iso.inv_hom_id }
  isMonoidal := η.iso.hom.hom.isMonoidal
  comm := h

/-- The simplex with compatible equivalences as edges. -/
noncomputable def PseudoSimplex.ofSimplex (x : NondegenerateSimplex k I) : PseudoSimplex k I where
  obj := x.obj
  map p := ofEquivalence (x.hom p) (x.iso p) (x.iso_isMonoidal p)
  comp p q := HomIso.ofHom (x.comp p q) fun e => by
    rw [Hom.comp_iso]
    exact x.comp_iso p q e
  assoc p q r X := by
    exact (congrArg (fun η => (natTrans η).app X) (x.comp_assoc p q r)).trans
      (Category.id_comp ((natTrans (x.comp q r)).app ((functorOf (x.hom p)).obj X) ≫
        (natTrans (x.comp p (q.trans r))).app X))

/-- The simplex with braided equivalences and compatibilities as edges. -/
noncomputable def PseudoSimplex.toSimplex (σ : PseudoSimplex k I) : NondegenerateSimplex k I where
  obj := σ.obj
  hom p := Hom.toEquivalence (σ.map p)
  iso p := (σ.map p).iso
  iso_isMonoidal p := (σ.map p).isMonoidal
  comp p q := homMk (σ.comp p q).iso.hom (σ.comp p q).isMonoidal
    (Iso.isIso_hom (σ.comp p q).iso)
  comp_iso p q e := ((σ.comp p q).comm e).trans (Hom.comp_iso _ _ e)
  comp_assoc p q r := hom_ext fun X => (σ.assoc p q r X).trans (Category.id_comp _).symm

theorem PseudoSimplex.toSimplex_ofSimplex (x : NondegenerateSimplex k I) :
    (PseudoSimplex.ofSimplex x).toSimplex = x :=
  NondegenerateSimplex.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) fun _ _ =>
    heq_of_eq (hom_ext fun _ => rfl)

theorem HomIso.heq_of_app {F G F' G' : Hom A B} (hF : F = F') (hG : G = G') {a : HomIso F G}
    {b : HomIso F' G'} (h : ∀ X, HEq (a.app X) (b.app X)) : HEq a b := by
  subst hF hG
  exact heq_of_eq (HomIso.ext fun X => eq_of_heq (h X))

theorem PseudoSimplex.ofSimplex_toSimplex (σ : PseudoSimplex k I) :
    PseudoSimplex.ofSimplex σ.toSimplex = σ :=
  PseudoSimplex.ext' rfl (fun p => heq_of_eq (ofEquivalence_toEquivalence (σ.map p)))
    fun p q => HomIso.heq_of_app
      (congrArg₂ Hom.comp (ofEquivalence_toEquivalence (σ.map p))
        (ofEquivalence_toEquivalence (σ.map q)))
      (ofEquivalence_toEquivalence (σ.map (p.trans q))) fun _ => HEq.rfl

variable (k) in
/-- The simplices with compatible equivalences as edges are those of the superspace. -/
noncomputable def toNondegenerateSpace : (pseudoSimplices k).toSSet ≅ (nondegenerateSpace k).X where
  hom := { app _ := ↾PseudoSimplex.toSimplex, naturality _ _ _ := rfl }
  inv := { app _ := ↾PseudoSimplex.ofSimplex, naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n σ
    exact PseudoSimplex.ofSimplex_toSimplex σ
  inv_hom_id := by
    ext n x
    exact PseudoSimplex.toSimplex_ofSimplex x

variable (k) in
theorem ofStrings_comp_toNondegenerateSpace :
    ofStrings k ≫ (toNondegenerateSpace k).hom = (HigherFusion.ofStrings k).hom := by
  ext n x
  refine NondegenerateSimplex.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) fun p q =>
    heq_of_eq (hom_ext fun X => ?_)
  exact (HomIso.ofEq_app _ X).trans (natTrans_eqToHom (congrArg Hom.toEquivalence
    (Functor.map_comp x (homOfLE p) (homOfLE q))).symm X).symm

variable (k) in
/-- The nerve of the category of compatible braided equivalences is weakly equivalent to the
superspace `BMF1C^ndeg(sVect)`. -/
theorem isWeakEquivalence_ofStrings_nondegenerateSpace :
    IsWeakEquivalence (HigherFusion.ofStrings k).hom := by
  rw [← ofStrings_comp_toNondegenerateSpace]
  exact (isWeakEquivalence_ofStrings k).comp (isWeakEquivalence_of_isIso _)

end FurtherProofs.MultifusionClassification
