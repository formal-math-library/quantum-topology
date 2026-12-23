import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Pullback of D-modules to a jointly covering family is jointly conservative

An edge of coCartesian sections at a parameter is invertible as soon as every position receives an
edge from one where its value is invertible.  So, as D-modules descend to the points reached by a
smooth local cover, pullbacks along a family of morphisms whose images reach every point smooth
locally reflect invertible edges jointly.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `LanglandsSpectral.isInvertibleEdge_sectionsAt_of_values`
* `LanglandsSpectral.isInvertibleEdge_of_descends_family`
* `LanglandsSpectral.isInvertibleEdge_of_forall_dmodPullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MarkedPair

section

variable {X S T K : SSet.{u}} [Quasicategory S] [Quasicategory T] {q : X ⟶ S} {g : K ⊗ T ⟶ S}
  {t : T _⦋0⦌}

/-- An edge of coCartesian sections at a parameter is invertible when every position receives an
edge from one at which its value is invertible. -/
theorem isInvertibleEdge_sectionsAt_of_values (hq : IsCoCartesianFibration q)
    {a b : (sectionsAt q g t : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (h : ∀ k : K _⦋0⦌, ∃ v, Nonempty (Edge v k) ∧ InfinityCat.IsInvertibleEdge
      (e.map (lift (SSet.const v) (𝟙 _) ≫ MarkedPair.sectionFamily q g t))) :
    InfinityCat.IsInvertibleEdge e := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let ε := e.map (sectionsAt q g t).ι
  have hε : (coCartesianSectionsProj q g).app _ ε.edge = T.σ 0 t :=
    (congrArg (fun φ : (sectionsAt q g t : SSet.{u}) ⟶ T => φ.app (op ⦋1⦌) e.edge)
      (fibre_ι_comp (coCartesianSectionsProj q g) t)).trans (const_app_one _ _)
  have hinv : (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge :=
    isInvertibleEdge_coCartesianFamilies_of_forall ε hε fun k => by
      obtain ⟨v, ⟨f⟩, hv⟩ := h k
      refine isInvertibleEdge_eval_of_edge ε hε f ?_
      have hw := (isInvertibleEdge_iff_edge _).1 hv
      have heq : lift (SSet.const v) (𝟙 _) ≫ MarkedPair.sectionFamily q g t =
          (sectionsAt q g t).ι ≫ coCartesianSectionsEval q g v := by
        rw [coCartesianSectionsEval, MarkedPair.sectionFamily, MonoidalClosed.uncurry_natural_left,
          ← Category.assoc, lift_whiskerLeft, comp_lift_assoc, SSet.comp_const, Category.id_comp,
          Category.comp_id]
      exact (congrArg (fun φ => X.IsInvertibleEdge (φ.app (op ⦋1⦌) e.edge)) heq).mp hw
  have hp := hq.isCoCartesianFibration_familiesProj (g := g)
  have := hp.1
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp e.edge
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) hinv))

variable {ι : Type*} {C T' : ι → SSet.{u}} {g' : ∀ i, C i ⊗ T' i ⟶ S} {t' : ∀ i, (T' i) _⦋0⦌}
  {r : ∀ i, C i ⟶ K}
  {F : ∀ i, (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q (g' i) (t' i) : SSet.{u})}

/-- **Maps that restrict families along maps jointly covering a part to which sections descend
reflect invertible edges jointly.** -/
theorem isInvertibleEdge_of_descends_family (hq : IsCoCartesianFibration q)
    (hF : ∀ i, C i ◁ F i ≫ MarkedPair.sectionFamily q (g' i) (t' i) = r i ▷ _ ≫
      MarkedPair.sectionFamily q g t)
    {K' : SSet.{u}} (j : K' ⟶ K) (r₀ : ∀ i, C i ⟶ K') (hj : ∀ i, r₀ i ≫ j = r i)
    (hd : Descends q (baseAt g t) j) (hr₀ : ∀ k, ∃ i c, Nonempty (Edge ((r₀ i).app _ c) k))
    {a b : (sectionsAt q g t : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (he : ∀ i, InfinityCat.IsInvertibleEdge (e.map (F i))) : InfinityCat.IsInvertibleEdge e := by
  have := hq.1
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  obtain ⟨E, hE⟩ := exists_restrict (q := q) (g := g) (t := t)
    (g' := fst K' Δ[0] ≫ j ≫ baseAt g t) (t' := stdSimplex.obj₀Equiv.symm 0) j
    (baseAt_fst _).symm
  have hEq : InfinityCat.IsEquivalence E :=
    (Descends.iff_isEquivalence hq.1 rfl (baseAt_fst _) hE).2 hd
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  refine hEq.isInvertibleEdge_of_map e
    (isInvertibleEdge_sectionsAt_of_values hq (e.map E) fun k => ?_)
  obtain ⟨i, c, ⟨f⟩⟩ := hr₀ k
  refine ⟨(r₀ i).app _ c, ⟨f⟩, ?_⟩
  have hv := (he i).map (lift (SSet.const c) (𝟙 _) ≫ MarkedPair.sectionFamily q (g' i) (t' i))
  have heq : F i ≫ lift (SSet.const c) (𝟙 _) ≫ MarkedPair.sectionFamily q (g' i) (t' i) =
      E ≫ lift (SSet.const ((r₀ i).app _ c)) (𝟙 _) ≫
        MarkedPair.sectionFamily q (fst K' Δ[0] ≫ j ≫ baseAt g t)
          (stdSimplex.obj₀Equiv.symm 0) := by
    have h₁ : F i ≫ lift (SSet.const c) (𝟙 _) =
        lift (SSet.const c) (𝟙 (sectionsAt q g t : SSet.{u})) ≫ C i ◁ F i := by
      rw [comp_lift, lift_whiskerLeft, SSet.comp_const, Category.comp_id, Category.id_comp]
    have h₂ : E ≫ lift (SSet.const ((r₀ i).app _ c)) (𝟙 _) =
        lift (SSet.const ((r₀ i).app _ c)) (𝟙 (sectionsAt q g t : SSet.{u})) ≫ K' ◁ E := by
      rw [comp_lift, lift_whiskerLeft, SSet.comp_const, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, h₁, Category.assoc, hF, ← Category.assoc E, h₂, Category.assoc, hE,
      ← Category.assoc, ← Category.assoc (lift (SSet.const ((r₀ i).app _ c)) _),
      lift_whiskerRight, lift_whiskerRight, SSet.const_comp, SSet.const_comp, ← hj i,
      NatTrans.comp_app_apply]
  refine isInvertibleEdge_of_edge_eq ?_ hv
  exact congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) heq

end

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {ι : Type (u + 1)}
  {Z : ι → ClassicalPrestack k} (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (z : (Z i).obj) (b : X.obj) (m : x ⟶ b), Nonempty ((G i).obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hG

/-- **Pullbacks of D-modules to a family of morphisms that reaches every point smooth locally
reflect invertible edges jointly.** -/
theorem isInvertibleEdge_of_forall_dmodPullback
    ⦃a b : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌⦄ (e : Edge a b)
    (he : ∀ i, InfinityCat.IsInvertibleEdge
      (e.map (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i))))) :
    InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let pts : (Σ i, (Z i).obj) → X.obj := fun z => (G z.1).obj z.2
  have hle : ∀ i, Subcomplex.range (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (G i))) ≤
      InfinityCat.fullSubcomplex _ (X.reachedPoints pts) := fun i => by
    refine range_le_fullSubcomplex _ fun z₀ =>
      ⟨⟨i, ClassicalPrestack.classicalPointAt z₀⟩, ⟨eqToHom ?_⟩⟩
    exact congrArg nerveEquiv (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ClassicalPrestack.dgPointsMap_classicalPoints (G i)) _) z₀).symm
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine isInvertibleEdge_of_descends_family hq
    (fun i => Prestack.whiskerLeft_underlyingPullback_family (ClassicalPrestack.deRhamMap (G i)))
    _ (fun i => Subcomplex.lift _ (hle i)) (fun i => Subcomplex.lift_ι _ (hle i))
    (X.descends_reachedPoints pts fun x hx p => ?_) (fun w => ?_) e he
  · obtain ⟨i, z, b', m, hzb, hm, hp⟩ := hG x hx p
    exact ⟨⟨i, z⟩, b', m, hzb, hm, hp⟩
  · obtain ⟨⟨i, z⟩, ⟨g⟩⟩ := (vertex_mem_fullSubcomplex_iff w.1).1 w.2
    obtain ⟨z₀, ⟨f⟩⟩ := ClassicalPrestack.exists_edge_dgPointsMap (G i) w.1 g
    have h := (vertex_mem_fullSubcomplex_iff _).1 ((Subcomplex.lift _ (hle i)).app _ z₀).2
    exact ⟨i, z₀, ⟨Edge.mk (X := (InfinityCat.fullSubcomplex _ (X.reachedPoints pts) :
      SSet.{u + 1})) ⟨f.edge, mem_fullSubcomplex_of_edge f h
      ((vertex_mem_fullSubcomplex_iff w.1).1 w.2)⟩ (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq)⟩⟩

end LanglandsSpectral

end
