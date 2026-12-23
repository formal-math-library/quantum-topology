import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSections
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartRestriction
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleRings
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ResolutionDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.NaturalEdges
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SheafClasses
import Mathlib.CategoryTheory.Category.ULift

/-!
# Uniqueness of the sheaf of a representation

On the power of a classifying stack sheaves descend along the trivial torsors, and the sheaves
discrete at the trivial torsor over the field are the systems of their homology of degree zero.
Two sheaves of one representation have isomorphic systems, so they are naturally equivalent, and
so are two objects given by one representation.

## Main results

* `LanglandsTheory.areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf`;
* `LanglandsTheory.areNaturallyEquivalentOver_of_isGivenByRepresentation`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement
open InfinityCat.MappingFamily (family toBase toFamily)
open InfinityCat.MarkedPair (Descends baseAt)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

namespace LanglandsTheory

section Roots

variable {k : Type u} [Field k] [CharZero k] {K : Type u} [CommRing K] [HopfAlgebra k K]

/-- The resolutions of the trivial torsors are those of the diagram of their algebras. -/
theorem resolutionsMap_eq_resolutionDiagram :
    (nerveLiftHomsIso.{u + 1, u, u + 1} (TrivialTorsors k K)).inv ≫
        TrivialTorsors.resolutionsMap k K =
      resolutionDiagram ((ULiftHom.down : ULiftHom.{u + 1} (TrivialTorsors k K) ⥤ _) ⋙
        ActedFunctor.QuotientPoint.forget _) :=
  congrArg (_ ≫ ·) TrivialTorsors.resolutionsMap_eq

/-- The trivial torsor over the field is a flat root of the resolutions. -/
theorem flatRoots_resolutions :
    FlatRoots ((nerveLiftHomsIso.{u + 1, u, u + 1} (TrivialTorsors k K)).inv ≫
        TrivialTorsors.resolutionsMap k K)
      {a | a = ULiftHom.objUp (TrivialTorsors.origin k K)} := by
  rw [resolutionsMap_eq_resolutionDiagram]
  exact flatRoots_resolutionDiagram (fun a => ⟨_, rfl,
    ⟨ULiftHom.up.map ⟨CommAlgCat.ofHom (Algebra.ofId k a.objDown.base), 1, rfl⟩⟩⟩)
    fun _ ha => ha ▸ Field.toIsField k

end Roots

section Sheaves

/-- Isomorphic sheaves have naturally equivalent sections. -/
theorem areNaturallyEquivalentOver_sectionMap_of_vertexIso {k : Type u} [CommRing k] [Algebra ℚ k]
    {Y : Prestack k} {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : (Prestack.QCoh Y : SSet.{u + 1}).VertexIso E E') :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (Prestack.sectionMap Y E)
      (Prestack.sectionMap Y E') := by
  have := Prestack.quasicategory_qcoh Y
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  let z := SSet.yonedaEquiv.symm e.edge
  have hz : ∀ j : Fin 2, z.app _ (stdSimplex.obj₀Equiv.symm j) = ![E, E'] j := fun j => by
    fin_cases j
    · exact (yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq
    · exact (yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq
  let H := (Prestack.dgPoints Y : SSet.{u + 1}) ◁ z ≫ Prestack.qcohFamily Y
  have hend : ∀ j, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H =
      Prestack.sectionMap Y (![E, E'] j) := fun j => by
    rw [Prestack.sectionMap_eq_qcohFamily, ← hz j]
    simp only [H, ← Category.assoc, lift_whiskerLeft, SSet.const_comp]
  refine areNaturallyEquivalentOver_of_transformation H (hend 0) (hend 1) ?_ fun y => ?_
  · rw [Prestack.sectionMap_proj, Category.assoc, Prestack.qcohFamily_comp_proj,
      whiskerLeft_fst_assoc]
  · refine isInvertibleEdge_of_edge_eq ?_
      (he.map (lift (SSet.const y) (𝟙 _) ≫ Prestack.qcohFamily Y))
    let m := lift (SSet.const y) (𝟙 (Prestack.QCoh Y : SSet.{u + 1})) ≫ Prestack.qcohFamily Y
    refine Eq.trans (b := SSet.yonedaEquiv (z ≫ m))
      ((congrArg (m.app _) (SSet.yonedaEquiv.apply_symm_apply e.edge)).symm.trans
        (SSet.yonedaEquiv_comp z m).symm) ?_
    refine congrArg SSet.yonedaEquiv ?_
    simp only [H, m, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
      lift_whiskerLeft, Category.id_comp]

end Sheaves

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- Sheaves on a classifying stack descend along lifts of the trivial torsors. -/
theorem exists_torsorPoints_descends (hη : IsClassifyingStack k H η) :
    ∃ s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints BG : SSet.{u + 1}),
      s ≫ Prestack.dgPoints.algebra BG = TrivialTorsors.resolutionsMap k H ∧
      AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ BG.points)
        (s ≫ Prestack.dgPoints.point BG) ∧
      Descends (moduleFamilyProj k)
        (baseAt (Prestack.dgPoints.algebra BG ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) s := by
  have := quasicategory_dgAlgebra k
  have hm : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs, G, hsη, -, hG, hGR⟩ := PerfectStacks.exists_sectionsEquivalence hm hη
  refine ⟨s, hs, hsη, ?_⟩
  have hq := hm.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  let g := Prestack.dgPoints.algebra BG ▷ NFin.{u + 1}
  have hsg := (comp_whiskerRight s (Prestack.dgPoints.algebra BG) NFin.{u + 1}).symm.trans
    (congrArg (· ▷ NFin.{u + 1}) hs)
  have := hG.1
  have := hG.2.1
  have hR : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hsg) :=
    IsEquivalence.of_comp_left hG ((isEquivalence_of_isIso_map (𝟙 _)).of_areNaturallyEquivalent
      hGR.areNaturallyEquivalent.symm)
  have hres : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) g s) := by
    have key : ∀ {g₁ : nerve (TrivialTorsors k H) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
        (h : s ▷ NFin.{u + 1} ≫ g = g₁),
        InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k) s h) →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) g s) := by
      rintro _ rfl h
      have e : coCartesianSectionsRestrictTo (moduleFamilyProj k) s rfl =
          coCartesianSectionsRestrict (moduleFamilyProj k) g s := by
        rw [← cancel_mono (coCartesianSections _ _).ι, coCartesianSectionsRestrictTo,
          Category.assoc, Subcomplex.homOfLE_ι]
      rwa [e] at h
    exact key hsg hR
  have hp := hq.isCoCartesianFibration_familiesProj (g := g)
  have hp' := hq.isCoCartesianFibration_familiesProj (g := s ▷ NFin.{u + 1} ≫ g)
  have := hp.1
  have := hp'.1
  exact (isEquivalence_fibreMap_restrict_iff_descends hq.1 g s (NFin.pt.{u + 1} 1)).1
    ((hres.isEquivalenceOver hp hp'
      (coCartesianSectionsRestrict_proj _ g s)).isEquivalence_fibreMap _)

section Diagrams

variable {Y : Prestack k} {I : Type (u + 1)} [SmallCategory I]
  {d : nerve I ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
  {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

omit [CharZero k] in
/-- Sections whose pairs are read from the points of a diagram are isomorphic when a bijection of
their homology of degree zero is linear over equal elements of the rings of homology. -/
theorem vertexIso_of_homologyEquiv [Algebra ℚ k] {g : nerve I ⟶ DGAlgebra k}
    {r : I ⥤ CommAlgCat.{u} k} (D : DiagramRings g r) {A : Set I} (hR : FlatRoots g A)
    {x x' : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌}
    {Z : SSet.{u + 1}} (d : nerve I ⟶ Z) {P P' : Z _⦋0⦌ → SemifreePair k}
    (hP : ∀ a, (P (d.app _ (nerveEquiv.symm a))).alg =
      algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hP' : ∀ a, (P' (d.app _ (nerveEquiv.symm a))).alg =
      algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    {f : ∀ {a b : I}, (a ⟶ b) →
      (P (d.app _ (nerveEquiv.symm a)) ⟶ P (d.app _ (nerveEquiv.symm b)))}
    {f' : ∀ {a b : I}, (a ⟶ b) →
      (P' (d.app _ (nerveEquiv.symm a)) ⟶ P' (d.app _ (nerveEquiv.symm b)))}
    (hf : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f θ) =
      ((InfinityCat.sectionMap x ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌)
        (ComposableArrows.mk₁ θ)).1)
    (hf' : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f' θ) =
      ((InfinityCat.sectionMap x' ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌)
        (ComposableArrows.mk₁ θ)).1)
    (hA : ∀ a ∈ A, ∀ q : ℤ, q ≠ 0 →
      (P (d.app _ (nerveEquiv.symm a))).module.toDGModule.HomologyVanishes q ∧
      (P' (d.app _ (nerveEquiv.symm a))).module.toDGModule.HomologyVanishes q)
    (γ : ∀ a, (P (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0 ≃+
      (P' (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0)
    (hγs : ∀ a (x : (P (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology)
      (x' : (P' (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology), x ≍ x' →
        ∀ c, γ a (x • c) = x' • γ a c)
    (hγ : ∀ {a b : I} (θ : a ⟶ b) c,
      γ b (pairPushClass (f θ) c) = pairPushClass (f' θ) (γ a c)) :
    (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}).VertexIso x x' := by
  have hD : ∀ {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : I}
      (h : R = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
      (h' : R' = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))) c,
      (D.isoAt h).hom.hom c ≍ (D.isoAt h').hom.hom c := by
    rintro R _ a h rfl c
    subst h
    rfl
  exact hR.vertexIso_of_homologyEquiv D hP hP' hf hf' (fun a ha q hq => (hA a ha q hq).1)
    (fun a ha q hq => (hA a ha q hq).2) γ (fun a c => hγs a _ _ (hD (hP a) (hP' a) c)) hγ

/-- **Sheaves with the same homology of degree zero along a diagram along which they descend,
discrete at flat roots of it, are naturally equivalent.** -/
theorem areNaturallyEquivalentOver_sectionMap_of_homologyEquiv
    (hd : Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) d)
    {A : Set I} (hR : FlatRoots (d ≫ Prestack.dgPoints.algebra Y) A)
    (hA : ∀ a ∈ A, ∀ q : ℤ, q ≠ 0 →
      (Prestack.sheafPair E (d.app _ (nerveEquiv.symm a))).module.toDGModule.HomologyVanishes q ∧
      (Prestack.sheafPair E' (d.app _ (nerveEquiv.symm a))).module.toDGModule.HomologyVanishes q)
    (γ : ∀ a, (Prestack.sheafPair E (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0 ≃+
        (Prestack.sheafPair E' (d.app _ (nerveEquiv.symm a))).module.toDGModule.homology 0)
    (hγs : ∀ a (x : (Prestack.sheafPair E (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology)
        (x' : (Prestack.sheafPair E' (d.app _ (nerveEquiv.symm a))).alg.1.zeroHomology), x ≍ x' →
          ∀ c, γ a (x • c) = x' • γ a c)
    (hγ : ∀ {a b : I} (θ : a ⟶ b) c,
        γ b (pairPushClass (Prestack.sheafEdge E ((nerve.edgeMk θ).map d)) c) =
          pairPushClass (Prestack.sheafEdge E' ((nerve.edgeMk θ).map d)) (γ a c)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (Prestack.sectionMap Y E)
      (Prestack.sectionMap Y E') := by
  let g := d ≫ Prestack.dgPoints.algebra Y
  obtain ⟨Ψ, hΨ, hΨv⟩ := Prestack.exists_isEquivalence_familySections Y d hd
  let D : DiagramRings g (nerveValues (g ≫ toAnimated k ≫ animatedAlgebras.piZero k)) :=
    DiagramRings.ofValues (Iso.refl _)
  have hX : ∀ F a, (Prestack.sheafPair F (d.app _ (nerveEquiv.symm a))).alg =
      algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)) := fun F _ => Prestack.alg_sheafPair F _
  have hf : ∀ F {a b : I} (θ : a ⟶ b),
      SemifreePair.edge (Prestack.sheafEdge F ((nerve.edgeMk θ).map d)) =
        ((InfinityCat.sectionMap (Ψ.app (op ⦋0⦌) F) ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌)
          (ComposableArrows.mk₁ θ)).1 := fun F {a b} θ => by
    have hsec : InfinityCat.sectionMap (Ψ.app (op ⦋0⦌) F) ≫ toFamily (singleModulesProj k) g =
        d ≫ Prestack.sheafSingle F := by
      refine (cancel_mono (singleModules k).ι).1 ?_
      refine (Category.assoc _ _ _).trans ((hΨv F).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (d ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm
    rw [hsec]
    exact SemifreePair.edge_edgeMap (((nerve.edgeMk θ).map d).map (Prestack.sheafSingle F))
  obtain ⟨j⟩ := vertexIso_of_homologyEquiv D hR d (P := Prestack.sheafPair E)
    (P' := Prestack.sheafPair E') (hX E) (hX E') (hf E) (hf E') hA γ hγs hγ
  have := isEquivalence_hoFunctor_map hΨ
  exact areNaturallyEquivalentOver_sectionMap_of_vertexIso
    ⟨(hoFunctor.map Ψ).toFunctor.preimageIso j⟩

end Diagrams

/-- **Two sheaves of one representation on the power of a classifying stack are naturally
equivalent.** -/
theorem areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf
    (hη : IsClassifyingStack k H η) {m : ℕ} {V : PowerRepresentation k H m}
    {E E' : (Prestack.QCoh (prestackPower BG m) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationSheaf (powerClassifyingMap η m) V E)
    (hE' : IsRepresentationSheaf (powerClassifyingMap η m) V E') :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (Prestack.sectionMap _ E)
      (Prestack.sectionMap _ E') := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily (k := k)
  have := animatedAlgebras.quasicategory k
  let Y := prestackPower BG m
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨K, _, _, e, hK⟩ := exists_isClassifyingStack_power hη m
  obtain ⟨s, hs, hsη, hdesc⟩ := exists_torsorPoints_descends hK
  -- the diagram of lifts, its sections and its rings
  let down : ULiftHom.{u + 1} (TrivialTorsors k K) ⥤ TrivialTorsors k K := ULiftHom.down
  let L := nerveLiftHomsIso.{u + 1, u, u + 1} (TrivialTorsors k K)
  let d := L.inv ≫ s
  let g := d ≫ Prestack.dgPoints.algebra Y
  have hg : g = L.inv ≫ TrivialTorsors.resolutionsMap k K := by
    rw [← hs]
    exact Category.assoc _ _ _
  have hd : Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) d :=
    hdesc.comp (MarkedPair.descends_of_isIso (isCoCartesianFamily_moduleFamilyProj k).1.1
      L.inv)
  let o := ULiftHom.objUp.{u + 1} (TrivialTorsors.origin k K)
  have hR : FlatRoots g {a | a = o} := hg ▸ flatRoots_resolutions
  -- frames natural in the torsor
  let Q : ULiftHom.{u + 1} (TrivialTorsors k K) ⥤ PowerTorsor k H m :=
    down ⋙ (ClassicalPrestack.classifyingHom e.hom).toFunctor
  let q₀ := L.inv ≫ nerveMap (ClassicalPrestack.classifyingHom e.hom).toFunctor
  have hdη : AreNaturallyEquivalent (q₀ ≫ (powerClassifyingMap η m).left)
      (d ≫ Prestack.dgPoints.point Y) := hsη.comp_left L.inv
  obtain ⟨f, -, hf⟩ := exists_natural_edges hdη
    (x := fun a => (powerClassifyingMap η m).left.app _ (ComposableArrows.mk₀ (Q.obj a)))
    (fun a => congrArg ((powerClassifyingMap η m).left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (fun θ => (nerve.edgeMk (Q.map θ)).map (powerClassifyingMap η m).left)
    (fun θ => congrArg ((powerClassifyingMap η m).left.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hE := isRepresentationSheaf_iff.1 hE
  have hE' := isRepresentationSheaf_iff.1 hE'
  obtain ⟨γ, hγs, hγ⟩ := exists_equiv_sheafHomology Q (d := d) hE hE' f fun θ => hf θ
  refine areNaturallyEquivalentOver_sectionMap_of_homologyEquiv hd hR (fun a _ q hq => ?_) γ hγs @hγ
  have hal : ∀ F, (Prestack.sheafPair F (d.app (op ⦋0⦌) (nerveEquiv.symm a))).alg =
      resolvedObj k a.objDown.base := fun F =>
    (Prestack.alg_sheafPair F _).trans (congrArg algebraOf (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hg.trans resolutionsMap_eq_resolutionDiagram) (op ⦋0⦌))
        (nerveEquiv.symm a)))
  have hvan : ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (_ : R = resolvedObj k a.objDown.base),
      ∀ r ∈ R.1.obj.deg q, R.1.obj.d r = 0 → ∃ b ∈ R.1.obj.deg (q + 1), R.1.obj.d b = r := by
    rintro _ rfl r hr hd
    exact mem_homogeneousBoundaries_resolvedObj a.objDown.base hq ⟨r, hr, hd⟩
  exact ⟨homologyVanishes_sheafPair hE ⟨Q.obj a, f a⟩ q (hvan (hal E)),
    homologyVanishes_sheafPair hE' ⟨Q.obj a, f a⟩ q (hvan (hal E'))⟩

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (n : ℕ)

/-- **Two objects given by one representation are naturally equivalent.** -/
theorem areNaturallyEquivalentOver_of_isGivenByRepresentation (hη : IsClassifyingStack k H η)
    {V : PowerRepresentation k H (n + 1)}
    {F F' : (sheafFamily (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG)) _⦋0⦌}
    (hF : IsGivenByRepresentation X η n V F) (hF' : IsGivenByRepresentation X η n V F') :
    ∃ (h : F.1 = wholeVertex n) (h' : F'.1 = wholeVertex n),
      AreNaturallyEquivalentOver (moduleFamilyProj k)
        (eqToHom (congrArg (partPoints _) h.symm) ≫ F.2.1)
        (eqToHom (congrArg (partPoints _) h'.symm) ≫ F'.2.1) := by
  obtain ⟨h, E, hE, hEq⟩ := hF
  obtain ⟨h', E', hE', hEq'⟩ := hF'
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  exact ⟨h, h', CatTransfer.areNaturallyEquivalentOver_trans hq hEq
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left (markedEvaluation X BG n)
        (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη hE hE'))
      (CatTransfer.areNaturallyEquivalentOver_symm hq hEq'))⟩

end LanglandsTheory

end
