import Canon.Lemmas.InfinityCat.NerveBarBounds

/-!
# Sections of acyclic diagrams bound as their values at an object do

Let the homology of a simplicial diagram of modules have no higher `Ext` from the constant functor
and let natural families of classes be detected at an object.  Then a section without faces is a
boundary as soon as its value at the object is one: for vertices this is the comparison of maps
out of a projective resolution, and in higher dimensions the section is moved to the loops.

## Main definitions

* `InfinityCat.RelativeNerve.IsAcyclicAt`

## Main results

* `InfinityCat.RelativeNerve.exists_filler`
-/

universe w v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity
  DerivedGeometry CategoryTheory.SimplicialObject Abelian

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  [HasExt.{w, max u v, max (u + 1) (v + 1)} (I ⥤ ModuleCat.{max u v} k)]

/-- The homology of the diagram has no higher `Ext` from the constant functor, and natural
families of classes are detected at `i₀`. -/
structure IsAcyclicAt (G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)) (i₀ : I) : Prop where
  /-- No higher `Ext`. -/
  subsingleton_ext : ∀ n q : ℕ, Subsingleton
    (Ext.{w} (constantRing k I) ((mooreChains G).homology n) (q + 1))
  /-- Families of classes are detected at the object. -/
  detected : ∀ (n : ℕ) (φ : constantRing k I ⟶ (mooreChains G).homology n),
    φ.app i₀ (ULift.up 1) = 0 → φ = 0

/-- Subsingleton `Ext` groups are invariant under isomorphism of the target. -/
theorem subsingleton_ext_of_iso {X Y Y' : I ⥤ ModuleCat.{max u v} k} (e : Y ≅ Y') {q : ℕ}
    [Subsingleton (Ext.{w} X Y q)] : Subsingleton (Ext.{w} X Y' q) where
  allEq a b := by
    have h (c : Ext.{w} X Y' q) :
        (c.comp (Ext.mk₀ e.inv) (add_zero q)).comp (Ext.mk₀ e.hom) (add_zero q) = c := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
    rw [← h a, ← h b, Subsingleton.elim (a.comp (Ext.mk₀ e.inv) (add_zero q))
      (b.comp (Ext.mk₀ e.inv) (add_zero q))]

variable {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} {i₀ : I}

/-- Loops of an acyclic diagram are acyclic. -/
theorem IsAcyclicAt.loop (h : IsAcyclicAt.{w} G i₀) : IsAcyclicAt.{w} (loopObject G) i₀ where
  subsingleton_ext n q :=
    have := h.subsingleton_ext (n + 1) q
    subsingleton_ext_of_iso (loopObjectHomologyIso G n).symm
  detected n φ hφ := by
    rw [← cancel_mono (loopObjectHomologyIso G n).hom, zero_comp]
    refine h.detected (n + 1) _ ?_
    exact (congrArg ((loopObjectHomologyIso G n).hom.app i₀) hφ).trans
      (map_zero ((loopObjectHomologyIso G n).hom.app i₀).hom)

/-- The chains over objects into themselves times a point. -/
def overToTimesZero : (overSimplices (𝟙 (nerve I))).flip ⟶ (timesSimplex I).obj ⦋0⦌ where
  app n :=
    { app := fun a => ↾fun x : OverSimplex (𝟙 (nerve I)) a n.unop =>
        (x, stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Forgetting a point. -/
def timesZeroToOver : (timesSimplex I).obj ⦋0⦌ ⟶ (overSimplices (𝟙 (nerve I))).flip where
  app n :=
    { app := fun a => ↾fun p : OverSimplex (𝟙 (nerve I)) a n.unop × (Δ[0] : SSet.{u}).obj n => p.1
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

omit [HasExt.{w, max u v, max (u + 1) (v + 1)} (I ⥤ ModuleCat.{max u v} k)] in
variable (k I) in
/-- The chains over objects, times a point. -/
def toBarTimesZero : barSimplicial k I ⟶ (barTimes k I).obj ⦋0⦌ :=
  Functor.whiskerRight overToTimesZero ((Functor.whiskeringRight I _ _).obj (freeModule.{v, u} k))

omit [HasExt.{w, max u v, max (u + 1) (v + 1)} (I ⥤ ModuleCat.{max u v} k)] in
variable (k I) in
/-- Forgetting the point. -/
def fromBarTimesZero : (barTimes k I).obj ⦋0⦌ ⟶ barSimplicial k I :=
  Functor.whiskerRight timesZeroToOver ((Functor.whiskeringRight I _ _).obj (freeModule.{v, u} k))

private lemma hom_zero {A B : AddCommGrpCat.{w}} (f : A ⟶ B) : f (0 : A) = 0 :=
  map_zero f.hom

private lemma comp_zero_comp {V : Type*} [Category V] [Preadditive V] {K L M N P : ChainComplex V ℕ}
    (a : K ⟶ L) (b : L ⟶ M) (d : N ⟶ P) : a ≫ (b ≫ (0 : M ⟶ N)) ≫ d = 0 := by
  rw [comp_zero, zero_comp, comp_zero]

/-- A vertex section whose value at the point bounds has null homotopic normalised chain map. -/
theorem nullHomotopic_of_isAcyclicAt (h : IsAcyclicAt.{w} G i₀)
    (z : (sectionsGroup G).obj (op ⦋0⦌))
    (hr : Bounds (A := valuesAt G i₀) ((sectionAt G i₀).app (op ⦋0⦌) z)) :
    Nonempty (_root_.Homotopy
      ((normalizedMooreComplex _).map (show (barTimes k I).obj ⦋0⦌ ⟶ G from z)) 0) := by
  let z' : (barTimes k I).obj ⦋0⦌ ⟶ G := z
  let f := toBarTimesZero k I ≫ z'
  let C := (alternatingFaceMapComplex (I ⥤ ModuleCat.{max u v} k)).obj G
  let g : (barResolution k I).complex ⟶ C := (alternatingFaceMapComplex _).map f
  let e (n : ℕ) : C.homology n ≅ (mooreChains G).homology n :=
    ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := G)).toHomologyIso n).symm
  have hC (n : ℕ) :
      Subsingleton (Ext.{w} (constantRing k I) (C.homology (n + 1)) (n + 1)) :=
    have := h.subsingleton_ext (n + 1) n
    subsingleton_ext_of_iso (e (n + 1)).symm
  have hg : g.f 0 ≫ C.pOpcycles 0 = 0 := by
    have hd : (barResolution k I).complex.d 1 0 ≫ g.f 0 ≫ C.pOpcycles 0 = 0 := by
      rw [← Category.assoc, ← g.comm 1 0, Category.assoc, HomologicalComplex.d_pOpcycles,
        comp_zero]
    let φ : constantRing k I ⟶ C.opcycles 0 :=
      (barResolution k I).isColimitCokernelCofork.desc (CokernelCofork.ofπ _ hd)
    have hφ : (barResolution k I).π.f 0 ≫ φ = g.f 0 ≫ C.pOpcycles 0 :=
      (barResolution k I).isColimitCokernelCofork.fac _ WalkingParallelPair.one
    suffices φ = 0 by
      rw [← hφ, this]
      exact comp_zero
    have h0 : φ.app i₀ (ULift.up 1) = 0 := by
      let v : OverSimplex (𝟙 (nerve I)) i₀ ⦋0⦌ := vertexOver i₀
      have h₁ := congr($(congr(($hφ).app i₀)) (Finsupp.single v (1 : k)))
      have h₂ : ((barResolution k I).π.f 0).app i₀ (Finsupp.single v (1 : k)) = ULift.up 1 := by
        change (((barAugmented k I).hom.app (op ⦋0⦌)).app i₀) (Finsupp.single v (1 : k)) = _
        exact coefficientSum_single k v
      obtain ⟨b, hb₀, hb₁⟩ := hr
      have h₃ : (f.app (op ⦋0⦌)).app i₀ (Finsupp.single v (1 : k)) = (C.d 1 0).app i₀ b := by
        refine (congrArg ((z'.app (op ⦋0⦌)).app i₀) (freeModule_map_single k _ v)).trans ?_
        refine Eq.trans (Eq.trans ?_ hb₀.symm) ?_
        · change value z v _ = value z (pointSimplex i₀ ⦋0⦌) (𝟙 ⦋0⦌)
          have hv : pointSimplex i₀ ⦋0⦌ = v := by
            rw [pointSimplex, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
              SimplexCategory.hom_zero_zero _]
            exact congrArg (fun q => q v)
              (congrArg (ConcreteCategory.hom ·) ((overObj (𝟙 (nerve I)) i₀).map_id _))
          rw [hv, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.hom_zero_zero _]
        · have hd : C.d 1 0 = G.δ 0 - G.δ 1 := by
            simp [C, Fin.sum_univ_two,
              sub_eq_add_neg]
          rw [hd]
          exact ((congrArg ((valuesAt G i₀).δ 0 b - ·) (hb₁ 0)).trans (sub_zero _)).symm
      refine ((congrArg (φ.app i₀) h₂).symm.trans h₁).trans ?_
      exact (congrArg ((C.pOpcycles 0).app i₀) h₃).trans
        congr(($(C.d_pOpcycles 1 0)).app i₀ b)
    rw [← cancel_mono ((C.isoHomologyι₀).symm ≪≫ e 0).hom, zero_comp]
    refine h.detected 0 _ ?_
    exact (congrArg (((C.isoHomologyι₀).symm ≪≫ e 0).hom.app i₀) h0).trans
      (map_zero (((C.isoHomologyι₀).symm ≪≫ e 0).hom.app i₀).hom)
  obtain ⟨H⟩ := (barResolution k I).nullHomotopic_of_acyclic hC g hg
  have hz : z' = fromBarTimesZero k I ≫ f := barTimes_hom_ext fun n a x s => by
    refine Eq.trans ?_ (congrArg ((f.app (op n)).app a) (freeModule_map_single k _ _)).symm
    refine Eq.trans ?_ (congrArg ((z'.app (op n)).app a) (freeModule_map_single k _ _)).symm
    exact congrArg ((z'.app (op n)).app a) (gen_congr rfl fun l =>
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _)
  refine ⟨((Homotopy.ofEq ?_).trans (((H.compLeft (inclusionOfMooreComplexMap _)).compRight
    (DoldKan.PInftyToNormalizedMooreComplex G)).compLeft
      ((normalizedMooreComplex _).map (fromBarTimesZero k I)))).trans (Homotopy.ofEq ?_)⟩
  · change (normalizedMooreComplex _).map z' = _
    rw [hz, Functor.map_comp, normalized_map_eq f]
    rfl
  · exact comp_zero_comp _ _ _

/-- **A section without faces bounds if its value at the point does.** -/
theorem exists_filler : ∀ {m : ℕ} {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}
    (_ : IsAcyclicAt.{w} G i₀) (z : (sectionsGroup G) _⦋m⦌),
    HasNoFaces (A := sectionsGroup G) z →
      Bounds (A := valuesAt G i₀) ((sectionAt G i₀).app (op ⦋m⦌) z) →
        Bounds (A := sectionsGroup G) z
  | 0, G, h, z, _, hr => by
    obtain ⟨y, rfl⟩ := exists_path_lift z (nullHomotopic_of_isAcyclicAt h z hr)
    obtain ⟨W, hW₀, hW⟩ := exists_path_filler y trivial
    exact ⟨(sectionsMap (pathEnd G)).app _ W, (δ_sectionsMap _ _ W).trans (congrArg _ hW₀),
      fun l => (δ_sectionsMap _ _ W).trans ((congrArg _ (hW l)).trans (map_zero _))⟩
  | m + 1, G, h, z, hz, hr => by
    obtain ⟨y, a, hpy, hy, ha, han⟩ := exists_path_loop z hz
    let P := pathObject G
    have hu : ∀ l : Fin (m + 1),
        (valuesAt P i₀).δ l.succ ((sectionAt P i₀).app (op ⦋m + 1⦌) y) = 0 := fun l => by
      rw [δ_sectionAt, hy, hom_zero]
    have har : Bounds (A := valuesAt (loopObject G) i₀) ((sectionAt (loopObject G) i₀).app _ a) :=
      bounds_loop ((sectionAt P i₀).app _ y) _ hu
        (by rw [← sectionAt_sectionsMap, ha, δ_sectionAt])
        (by rw [← sectionAt_sectionsMap, hpy]; exact hr)
    obtain ⟨w, hw₀, hw⟩ := exists_filler h.loop a han har
    obtain ⟨W, hW₀, hW⟩ := exists_path_filler (y - (sectionsMap (loopIncl G)).app _ w)
      (show ∀ l, _ = _ from Fin.cases (by rw [map_sub, δ_sectionsMap, hw₀, ha, sub_self])
        fun l => by rw [map_sub, δ_sectionsMap, hw, hy, map_zero, sub_zero])
    have hpl : (sectionsMap (pathEnd G)).app (op ⦋m + 1⦌)
        ((sectionsMap (loopIncl G)).app _ w) = 0 :=
      (Category.assoc _ _ _).trans ((congrArg _ (loopIncl_pathEnd G)).trans comp_zero)
    refine ⟨(sectionsMap (pathEnd G)).app _ W, ?_,
      fun l => (δ_sectionsMap _ _ W).trans ((congrArg _ (hW l)).trans (map_zero _))⟩
    rw [δ_sectionsMap, hW₀, map_sub, hpy, hpl, sub_zero]

end InfinityCat.RelativeNerve
