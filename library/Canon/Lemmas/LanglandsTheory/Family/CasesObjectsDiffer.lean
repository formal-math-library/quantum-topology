import Canon.InfinityCat.EquivalentOver
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Equivalent objects of a family have equivalent values

Objects over one tuple that are values of maps naturally equivalent over the tuples are joined by
an invertible edge of sections over the tuple, so their values at each point are equivalent
modules.  In particular free sheaves of degree zero and of degree one over a colour are not
equivalent over the tuples.

## Main results

* `LanglandsSpectral.exists_invStruct_valueVertex`: equivalent objects come from equivalent
  sections.
* `LanglandsStatement.RepresentationFamilyFixtures.not_areNaturallyEquivalentOver_degree`: free
  sheaves of different degrees are not equivalent over the tuples.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W C : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ₀ : ComposableArrows O 0}

/-- Maps naturally equivalent over the tuples have at each object values that come from sections
over the tuple joined by an invertible edge. -/
theorem exists_invStruct_valueVertex [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]
    {F G : C ⟶ correspondenceFamily ω β p}
    (h : AreNaturallyEquivalentOver (correspondenceFamily.proj ω β p) F G) (a : C _⦋0⦌)
    {s t : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    (ht : IsCorrespondenceSection ω β p (constantChain σ₀ 0) t)
    (hF : (sectionSimplex hs).1 = F.app _ a) (hG : (sectionSimplex ht).1 = G.app _ a) :
    ∃ γ : Edge (valueVertex hs (mkTriple 0 0 0)) (valueVertex ht (mkTriple 0 0 0)),
      Nonempty γ.InvStruct := by
  have := h.innerFibration
  obtain ⟨-, H, h₀, h₁, -, hk⟩ := h
  obtain ⟨e, he, hinv⟩ := hk a
  have hσ : (F ≫ correspondenceFamily.proj ω β p).app _ a = (σ₀ : (nerve O) _⦋0⦌) := by
    rw [NatTrans.comp_app_apply, ← hF]
    exact (vertex_mem_fibre_iff _ _ _).1 (sectionSimplex hs).2
  have key : ∀ {v : (nerve O) _⦋0⦌}
      (e : (fibre (correspondenceFamily.proj ω β p) v : SSet.{w}) _⦋1⦌), v = σ₀ →
      (correspondenceFamily ω β p).δ 1 e.1 = F.app _ a →
      (correspondenceFamily ω β p).δ 0 e.1 = G.app _ a → IsInvertibleEdge (Edge.mk' e) →
      ∃ γ : Edge (valueVertex hs (mkTriple 0 0 0)) (valueVertex ht (mkTriple 0 0 0)),
        Nonempty γ.InvStruct := by
    intro v e hv hsrc htgt hi
    subst hv
    have := quasicategory_fibre (correspondenceFamily.proj ω β p) v
    let a' : Edge ((toFibre ω β p v).app _ (valueVertex hs (mkTriple 0 0 0)))
        ((toFibre ω β p v).app _ (valueVertex ht (mkTriple 0 0 0))) :=
      Edge.mk e (Subtype.ext (hsrc.trans (hF.symm.trans
          (congrArg Subtype.val (toFibre_valueVertex hs).symm))))
        (Subtype.ext (htgt.trans (hG.symm.trans
          (congrArg Subtype.val (toFibre_valueVertex ht).symm))))
    obtain ⟨γ, hγ, -⟩ := exists_toFibre_homMk_eq a'
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (f' := a') rfl hi).nonempty_invStruct
    exact ⟨γ, hγ⟩
  exact key e hσ (by rw [he, δ_one_component, h₀]) (by rw [he, δ_zero_component, h₁]) hinv

/-- The value of the sections over the tuple at a point. -/
def sectionsAtPoint (x : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌) :
    vertexSections ω β p σ₀ ⟶ E :=
  lift (SSet.const x) (𝟙 _) ≫ vertexFamily ω β p σ₀

/-- The values at a point lie over one point of the base. -/
theorem sectionsAtPoint_comp (x : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌) :
    sectionsAtPoint (β := β) (p := p) x ≫ p = SSet.const ((vertexBase ω β σ₀).app _ x) := by
  have h := whiskerLeft_vertexFamily_comp ω β p σ₀ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [sectionsAtPoint, Category.assoc, h, lift_fst_assoc, SSet.const_comp]

/-- The value of the section of a value is the value of the section. -/
theorem sectionsAtPoint_valueVertex {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    (x : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌) :
    (sectionsAtPoint x).app _ (valueVertex hs (mkTriple 0 0 0)) = s.app _ x := by
  have e : insertParts ω σ₀ (OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0)) = fst _ Δ[0] :=
    hom_ext_of_partAt (fun d y k => (partAt_insertParts ω σ₀ _ y k).trans (part_ext
      (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
      HEq.rfl)) (insertParts_snd ω σ₀ _)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [sectionsAtPoint, comp_lift_assoc, SSet.comp_const, Category.comp_id,
    ← Category.id_comp (valueSimplex ω β p σ₀ hs _), ← lift_whiskerLeft_assoc,
    whiskerLeft_valueSimplex, e, lift_fst_assoc, SSet.const_comp]
  exact InfinityCat.const_app_zero (X := Δ[0]) _ (stdSimplex.objEquiv.symm (𝟙 _))

section Modules

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {σ₀ : ComposableArrows O 0}

/-- A property of the homology of modules that holds at a point for the value of one of two
sections joined by an invertible edge holds there for the value of the other. -/
theorem forall_tupleOf_of_invStruct {s t : partPoints ω (constantChain σ₀ 0) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (constantChain σ₀ 0) s)
    (ht : IsCorrespondenceSection ω β (moduleFamilyProj k) (constantChain σ₀ 0) t)
    {γ : Edge (valueVertex hs (mkTriple 0 0 0)) (valueVertex ht (mkTriple 0 0 0))}
    (hγ : Nonempty γ.InvStruct) (x : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌)
    {y z : (moduleFamily k) _⦋0⦌} (hy : s.app _ x = y) (hz : t.app _ x = z)
    {v : (DGAlgebra k) _⦋0⦌} (hv : (moduleFamilyToAlgebra k).app _ y = v)
    (hone : (moduleFamilyToNFin k).app _ y = NFin.pt.{u + 1} 1)
    (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (ht' : ∀ a, P ((tupleOf z).obj a).toDGModule) :
    ∀ a, P ((tupleOf y).obj a).toDGModule := by
  subst hy hz
  obtain ⟨I⟩ := hγ
  let f : vertexSections ω β (moduleFamilyProj k) σ₀ ⟶ moduleFamily k := sectionsAtPoint x
  have hp : f ≫ moduleFamilyProj k = SSet.const ((moduleFamilyProj k).app _ (s.app _ x)) :=
    (sectionsAtPoint_comp x).trans (congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) x).symm)
  have hbase : f ≫ moduleFamilyToAlgebra k = SSet.const v := by
    rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc]
    exact (congrArg (· ≫ fst _ _) hp).trans ((SSet.const_comp _ _).trans (congrArg SSet.const hv))
  have hnfin : f ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc]
    exact (congrArg (· ≫ snd _ _) hp).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const hone))
  let g : vertexSections ω β (moduleFamilyProj k) σ₀ ⟶
      (underlying (modProj v) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.lift f (range_le_fibre _ _ _ hbase))
      (range_le_fibre _ _ _ ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans hnfin))
  have := isIso_homMk_of_invStruct (I.map g)
  have hsx := sectionsAtPoint_valueVertex hs x
  have htx := sectionsAtPoint_valueVertex ht x
  have key := forall_tupleOf_of_retract
    (Retract.ofIso (@asIso _ _ _ _ _ this)) P hP
    (fun a => by rw [← htx] at ht'; exact ht' a)
  rw [← hsx]
  exact key

end Modules

end LanglandsSpectral

namespace LanglandsStatement.RepresentationFamilyFixtures

open DerivedGeometry CentralTwistFixtures

variable (k : Type u) [Field k] [CharZero k]

/-- The object of free modules of degree zero, for `true`, or one over the one-label colour. -/
def degreeObject (b : Bool) : (representationFamily (spectrum k) (twoPoints k)) _⦋0⦌ :=
  casesObject _ _ (wholeVertex.{u} 0) (SSet.const ⟨b⟩)

omit [CharZero k] in
/-- The homology in degree zero of a free module in degree one over the ground field vanishes. -/
theorem homologyVanishes_free_one :
    (SemifreeModule.free (groundSemifree k).1.obj (degree.{u} false)).toDGModule.HomologyVanishes
      0 := by
  intro z hz
  have hz0 : z = 0 := Finsupp.ext fun j =>
    (eq_zero_of_mem_groundDeg k (show (0 : ℤ) - 1 ≠ 0 by omega) (hz.1 j)).trans rfl
  rw [hz0]
  exact zero_mem _

/-- The homology in degree zero of a free module in degree zero over the ground field does not
vanish. -/
theorem not_homologyVanishes_free_zero :
    ¬ (SemifreeModule.free (groundSemifree k).1.obj
      (degree.{u} true)).toDGModule.HomologyVanishes 0 := by
  intro h
  have hmem : (Finsupp.single PUnit.unit (1 : k) : PUnit.{u + 1} →₀ k) ∈
      (SemifreeModule.free (groundSemifree k).1.obj (degree.{u} true)).toDGModule.cycles 0 := by
    refine ⟨SemifreeModule.single_mem _
      (show (1 : k) ∈ groundDeg k 0 by simp [groundDeg]) (zero_add _), ?_⟩
    refine (SemifreeModule.extendD_single _ _ _).trans ?_
    show Finsupp.single PUnit.unit (0 : k) + Twist.twist (groundSemifree k).1.obj (1 : k) •
      (0 : PUnit.{u + 1} →₀ k) = 0
    rw [Finsupp.single_zero, smul_zero, add_zero]
  obtain ⟨b, hb, hdb⟩ := h hmem
  have hb0 : b = 0 := Finsupp.ext fun j =>
    (eq_zero_of_mem_groundDeg k (show (0 : ℤ) + 1 - 0 ≠ 0 by omega) (hb j)).trans rfl
  subst hb0
  rw [map_zero] at hdb
  exact one_ne_zero ((Finsupp.single_eq_zero.1 hdb.symm : (1 : k) = 0))

/-- The algebra of a constant map at its point is the ground field. -/
theorem algebra_partVertex :
    (wholePartPoints.algebra (spectrum k) (twoPoints k) 0).app _
      (SSet.yonedaEquiv (partVertex k false)) = groundPoint k := by
  refine (SSet.yonedaEquiv_comp (partVertex k false) _).symm.trans ?_
  unfold partVertex
  erw [pullback.lift_snd_assoc, pullback.lift_snd]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- Constant degrees have the free module of that degree as value there. -/
theorem constObject_app_partVertex (b : Bool) :
    (lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0)
      (SSet.const (⟨b⟩ : ULift.{u + 1} Bool) : _ ⟶ boolSet.{u}) ≫ casesSection k).app _
      (SSet.yonedaEquiv (partVertex k false)) =
      (freeSection (degree.{u} b)).app _ (groundPoint k) := by
  refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
  change _ = (casesSection k).app (op ⦋0⦌) (groundPoint k, (⟨b⟩ : ULift.{u + 1} Bool))
  refine congrArg (fun c => (casesSection k).app (op ⦋0⦌) c) (Prod.ext ?_ ?_)
  · exact algebra_partVertex k
  · change (SSet.const (⟨b⟩ : ULift.{u + 1} Bool) : _ ⟶ boolSet.{u}).app (op ⦋0⦌) _ = _
    exact InfinityCat.const_app_zero _ _

open LanglandsSpectral in
/-- **Free sheaves of degrees zero and one are not equivalent over the tuples.** -/
theorem not_areNaturallyEquivalentOver_degree {C : SSet.{u + 1}}
    {F G : C ⟶ representationFamily (spectrum k) (twoPoints k)} (a : C _⦋0⦌)
    (hF : F.app _ a = degreeObject k true) (hG : G.app _ a = degreeObject k false) :
    ¬ AreNaturallyEquivalentOver (representationFamily.proj (spectrum k) (twoPoints k)) F G := by
  intro h
  have := quasicategory_dgAlgebra (k := k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  let x := SSet.yonedaEquiv (partVertex k false)
  let ω := pullback.fst (representationPoints.toAlgebras (spectrum k) (twoPoints k)) (toAnimated k) ≫
    representationPoints.toOperation (spectrum k) (twoPoints k)
  let β := pullback.snd (representationPoints.toAlgebras (spectrum k) (twoPoints k)) (toAnimated k)
  have hs : IsCorrespondenceSection _ _ _ (constantChain (wholeVertex.{u} 0) 0) _ :=
    isCorrespondenceSection_cases ω β (wholeVertex.{u} 0) (SSet.const ⟨true⟩)
  have ht : IsCorrespondenceSection _ _ _ (constantChain (wholeVertex.{u} 0) 0) _ :=
    isCorrespondenceSection_cases ω β (wholeVertex.{u} 0) (SSet.const ⟨false⟩)
  obtain ⟨γ, hγ⟩ := exists_invStruct_valueVertex (σ₀ := wholeVertex.{u} 0) h a hs ht
    hF.symm hG.symm
  have key := forall_tupleOf_of_invStruct (σ₀ := wholeVertex.{u} 0) hs ht hγ x (constObject_app_partVertex k true)
    (constObject_app_partVertex k false) (v := groundPoint k) rfl rfl
    (fun M => M.HomologyVanishes 0) (fun g g' hg hN => hN.of_maps g g' hg)
    fun _ => homologyVanishes_free_one k
  exact not_homologyVanishes_free_zero k (key (0 : Fin 1))

end LanglandsStatement.RepresentationFamilyFixtures

end
