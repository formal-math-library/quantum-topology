import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.LevelValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# The fibre over a tuple as diagrams of sections on triples of levels

The points over the parts of a constant chain are the pairs of a point over the parts of the tuple
and a triple of levels.  So the fibre of a family on correspondences over a tuple consists of the
diagrams on triples of coCartesian sections over the tuple that invert the steps keeping the
middle level, and pullback of families is postcomposition with restriction of sections.

See more: Lurie, *Higher topos theory*, Section 4.3.2.

## Main definitions and results

* `LanglandsTheory.Sections.fibreIso`: the isomorphism, with `fibreIso_hom_constantEdge`.
* `LanglandsTheory.Sections.pullbackSections`: restriction of sections over the tuple.
* `LanglandsTheory.Sections.fibreMap_pullback`: pullback on the fibre over a tuple.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0) {n m : ℕ}

/-- The triples of the parts under a simplex of points. -/
def tripleChain (n : ℕ) : partPoints ω (constantChain σ₀ n) ⟶ triples n where
  app d := ↾fun x => ⟨⟨fun k => tripleOf (partAt ω _ x k), fun a b h => tripleOf_le
    (((pullback.fst (nerveMap (SubOperation.toOperation _)) ω).app d x).map (homOfLE h))⟩⟩
  naturality _ _ φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply ULift.ext
    apply OrderHom.ext
    funext k
    exact congrArg tripleOf (partAt_map ω (constantChain σ₀ n) φ x k)

/-- The point over the tuple and the triples, under the points over the parts. -/
abbrev toPair (n : ℕ) :
    partPoints ω (constantChain σ₀ n) ⟶ partPoints ω (constantChain σ₀ 0) ⊗ triples n :=
  lift (collapse ω σ₀ n) (tripleChain ω σ₀ n)

/-- A part of the tuple placed at a triple. -/
def placeFunctor (n : ℕ) :
    SubOperation π (constantChain σ₀ 0) × LevelTriple n ⥤ SubOperation π (constantChain σ₀ n) where
  obj x := partOfTriple x.1.root x.2
  map f := ⟨f.2.le.1, f.2.le.2.1, f.2.le.2.2, f.1.map_root⟩
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- Placed parts keep the operations. -/
theorem placeFunctor_toOperation (n : ℕ) :
    placeFunctor (π := π) σ₀ n ⋙ SubOperation.toOperation _ =
      CategoryTheory.Prod.fst _ _ ⋙ SubOperation.toOperation _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Operation.Hom.ext rfl rfl)

/-- The chains of parts of the tuple placed along chains of triples. -/
def placeNerve (n : ℕ) :
    nerve (SubOperation π (constantChain σ₀ 0)) ⊗ triples n ⟶
      nerve (SubOperation π (constantChain σ₀ n)) where
  app _ := ↾fun x => Functor.prod' x.1 x.2.down.monotone.functor ⋙ placeFunctor σ₀ n
  naturality _ _ _ := rfl

/-- **The points over the tuple placed at triples.** -/
def placeParts (n : ℕ) :
    partPoints ω (constantChain σ₀ 0) ⊗ triples n ⟶ partPoints ω (constantChain σ₀ n) :=
  pullback.lift (pullback.fst _ _ ▷ triples n ≫ placeNerve σ₀ n) (fst _ _ ≫ pullback.snd _ _) (by
    rw [Category.assoc, Category.assoc]
    have e : placeNerve (π := π) σ₀ n ≫ nerveMap (SubOperation.toOperation _) =
        fst _ _ ≫ nerveMap (SubOperation.toOperation _) := by
      ext d x
      exact congrArg (fun F => Functor.prod' x.1 x.2.down.monotone.functor ⋙ F)
        (placeFunctor_toOperation σ₀ n)
    rw [e, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) pullback.condition)

/-- A placed point has the same point. -/
theorem placeParts_snd (n : ℕ) :
    placeParts ω σ₀ n ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The part of a placed point. -/
theorem partAt_placeParts {d : SimplexCategoryᵒᵖ}
    (x : (partPoints ω (constantChain σ₀ 0) ⊗ triples n).obj d) (k : Fin (d.unop.len + 1)) :
    partAt ω _ ((placeParts ω σ₀ n).app d x) k =
      partOfTriple (partAt ω _ x.1 k).root (x.2.down k) :=
  congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show placeParts ω σ₀ n ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω = _
      from pullback.lift_fst _ _ _) d) x)

/-- Taking the point and the triples of a placed point gives them back. -/
theorem placeParts_toPair (n : ℕ) : placeParts ω σ₀ n ≫ toPair ω σ₀ n = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, Category.id_comp]
    refine hom_ext_of_partAt (fun d x k => ?_) ?_
    · rw [NatTrans.comp_app_apply]
      refine (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) _ k).trans
        ((congrArg (SubOperation.restrict (constantChain σ₀ 0) (OrderHom.const _ 0)).obj
          (partAt_placeParts ω σ₀ x k)).trans ?_)
      exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
        HEq.rfl
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (restrict_snd ω _)).trans (placeParts_snd ω σ₀ n)
  · rw [Category.assoc, lift_snd, Category.id_comp]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply ULift.ext
    apply OrderHom.ext
    funext k
    exact (congrArg tripleOf (partAt_placeParts ω σ₀ x k)).trans rfl

/-- A point placed at its triples is the point. -/
theorem toPair_placeParts (n : ℕ) : toPair ω σ₀ n ≫ placeParts ω σ₀ n = 𝟙 _ := by
  refine hom_ext_of_partAt (fun d x k => ?_) ?_
  · rw [NatTrans.comp_app_apply]
    refine (partAt_placeParts ω σ₀ _ k).trans (part_ext ?_ ?_)
    · rfl
    exact (congr_arg_heq SubOperation.root
      (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) x k)).trans HEq.rfl
  · rw [Category.assoc, placeParts_snd, lift_fst_assoc, Category.id_comp]
    exact restrict_snd ω _

/-- Placing keeps the base. -/
theorem placeParts_base (n : ℕ) :
    placeParts ω σ₀ n ≫ partPoints.base ω β (constantChain σ₀ n) =
      fst _ _ ≫ vertexBase ω β σ₀ := by
  rw [← collapse_base, show collapse ω σ₀ n = toPair ω σ₀ n ≫ fst _ _ from (lift_fst _ _).symm,
    Category.assoc, reassoc_of% (placeParts_toPair ω σ₀ n)]

/-- Point and level are point and middle level. -/
theorem toPair_middleLevels (n : ℕ) :
    toPair ω σ₀ n ≫ _ ◁ middleLevels n = toLevel ω σ₀ n := by
  rw [lift_whiskerLeft]
  rfl

/-- Point and triples commute with restriction. -/
theorem restrict_toPair (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω (constantChain σ₀ n) θ.toOrderHom ≫ toPair ω σ₀ n =
      toPair ω σ₀ m ≫ _ ◁ triplesMap (tripleMap θ.toOrderHom) := by
  rw [comp_lift, lift_whiskerLeft]
  refine congrArg₂ lift (partPoints.restrict_comp ω (constantChain σ₀ 0) θ.toOrderHom
    (OrderHom.const (Fin (n + 1)) (0 : Fin 1))).symm ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply ULift.ext
  apply OrderHom.ext
  funext k
  exact (congrArg tripleOf (partAt_restrict ω (constantChain σ₀ n) θ.toOrderHom x k)).trans rfl

/-- The section over the parts of a diagram of sections over the tuple. -/
abbrev diagramSection (y : triples n ⟶ vertexSections ω β p σ₀) :
    partPoints ω (constantChain σ₀ n) ⟶ E :=
  toPair ω σ₀ n ≫ _ ◁ y ≫ vertexFamily ω β p σ₀

/-- A section over the parts is that of one diagram. -/
theorem exists_diagram {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) :
    ∃ y : triples n ⟶ vertexSections ω β p σ₀, diagramSection ω β p σ₀ y = s ∧
      partPoints ω (constantChain σ₀ 0) ◁ y ≫ vertexFamily ω β p σ₀ =
        placeParts ω σ₀ n ≫ s := by
  obtain ⟨y, hy⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
    (g := fst (partPoints ω (constantChain σ₀ 0)) Δ[0] ≫ vertexBase ω β σ₀)
    (t := stdSimplex.obj₀Equiv.symm 0) (placeParts ω σ₀ n ≫ s) (by
      rw [Category.assoc, hs.1, placeParts_base]
      exact congrArg (fst _ _ ≫ ·)
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm) fun e t => by
      refine hs.2 _ ?_
      exact (congrArg SubOperation.level (partAt_placeParts ω σ₀ (e, (triples n).σ 0 t) 0)).trans
        (congrArg SubOperation.level (partAt_placeParts ω σ₀ (e, (triples n).σ 0 t) 1)).symm
  refine ⟨y, ?_, hy⟩
  rw [diagramSection, hy, ← Category.assoc, toPair_placeParts, Category.id_comp]

/-- The diagram of a section is determined by it. -/
theorem diagramSection_injective :
    Function.Injective (diagramSection ω β p σ₀ (n := n)) := fun y y' h => by
  refine MarkedPair.sectionsAt_hom_ext ?_
  have h' := congrArg (placeParts ω σ₀ n ≫ ·) h
  simp only [diagramSection, ← Category.assoc, placeParts_toPair, Category.id_comp] at h'
  exact h'

variable [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]

/-- The diagram of a section inverts the steps that keep the middle level. -/
theorem isInvertibleEdge_diagram {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s)
    {y : triples n ⟶ vertexSections ω β p σ₀}
    (hy : partPoints ω (constantChain σ₀ 0) ◁ y ≫ vertexFamily ω β p σ₀ =
      placeParts ω σ₀ n ≫ s) (τ : (triples.{w} n) _⦋1⦌) (hτ : IsLevelStep τ) :
    (vertexSections ω β p σ₀).IsInvertibleEdge (y.app _ τ) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  refine MarkedPair.nonempty_invStruct_sectionsAt (q := p) inferInstance _ fun k => ?_
  let u : (partPoints ω (constantChain σ₀ 0) ⊗ triples n : SSet.{w}) _⦋1⦌ :=
    ((partPoints ω (constantChain σ₀ 0)).σ 0 k, τ)
  have h : IsCoCartesianEdge p
      ((partPoints ω (constantChain σ₀ 0) ◁ y ≫ vertexFamily ω β p σ₀).app _ u) := by
    rw [hy]
    exact hs.2 _ ((congrArg SubOperation.level (partAt_placeParts ω σ₀ u 0)).trans
      (hτ.trans (congrArg SubOperation.level (partAt_placeParts ω σ₀ u 1)).symm))
  refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) h
  exact congrArg (fun t => (vertexFamily ω β p σ₀).app (op ⦋1⦌)
    ((partPoints ω (constantChain σ₀ 0)).σ 0 k, t))
    (SSet.yonedaEquiv_symm_app_id (y.app _ τ)).symm

/-- A diagram that inverts the steps keeping the middle level gives a section over the parts. -/
theorem isCorrespondenceSection_diagram (y : triples n ⟶ vertexSections ω β p σ₀)
    (hy : ∀ τ, IsLevelStep τ → (vertexSections ω β p σ₀).IsInvertibleEdge (y.app _ τ)) :
    IsCorrespondenceSection ω β p (constantChain σ₀ n) (diagramSection ω β p σ₀ y) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, whiskerLeft_vertexFamily_comp, lift_fst_assoc, collapse_base]
  let P := partPoints ω (constantChain σ₀ 0)
  let k : P _⦋1⦌ := (collapse ω σ₀ n).app _ e
  let τ : (triples.{w} n) _⦋1⦌ := (tripleChain ω σ₀ n).app _ e
  let F := P ◁ y ≫ vertexFamily ω β p σ₀
  let T : (P ⊗ triples n : SSet.{w}) _⦋2⦌ := (P.σ 0 k, (triples n).σ 1 τ)
  change IsCoCartesianEdge p (F.app _ (k, τ))
  have h₂ : IsCoCartesianEdge p (E.δ 2 (F.app _ T)) := by
    rw [← δ_naturality_apply]
    obtain ⟨J⟩ := hy τ he
    have h := MarkedPair.isCoCartesianEdge_component_sectionsAt (q := p) inferInstance
      (Edge.mk' (y.app _ τ)) ⟨J⟩ (P.δ 1 k)
    refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) h
    refine congrArg (fun t => (vertexFamily ω β p σ₀).app (op ⦋1⦌) t) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) k).symm
    · exact (SSet.yonedaEquiv_symm_app_id _).trans
        (congrArg (y.app _) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) τ)).symm
  have h₀ : IsCoCartesianEdge p (E.δ 0 (F.app _ T)) := by
    rw [← δ_naturality_apply]
    refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) (MarkedPair.isCoCartesianEdge_sectionFamily
      (q := p) k (y.app _ ((triples n).δ 0 τ)))
    refine congrArg (fun t => (vertexFamily ω β p σ₀).app (op ⦋1⦌) t) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_self_apply (i := (0 : Fin 2)) k).symm
    · exact (σ_naturality_apply y 0 _).symm.trans
        (congrArg (y.app _) (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ)).symm
  refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_)
    (IsCoCartesianEdge.long_of_triangle (p := p) inferInstance (F.app _ T) h₂ h₀)
  rw [← δ_naturality_apply]
  exact congrArg (fun z => F.app _ z) (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 2)) k)
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) τ))

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- The section of a restricted diagram is the restricted section. -/
theorem diagramSection_triplesMap (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : triples n ⟶ vertexSections ω β p σ₀) :
    diagramSection ω β p σ₀ (triplesMap (tripleMap θ.toOrderHom) ≫ y) =
      partsMap ω σ₀ (tripleMap θ.toOrderHom) ≫ diagramSection ω β p σ₀ y := by
  have e : partsMap ω σ₀ (tripleMap θ.toOrderHom) ≫ toPair ω σ₀ n =
      toPair ω σ₀ m ≫ _ ◁ triplesMap (tripleMap θ.toOrderHom) :=
    (congrArg (· ≫ toPair ω σ₀ n) (restrict_eq_partsMap ω σ₀ θ.toOrderHom)).symm.trans
      (restrict_toPair ω σ₀ θ)
  rw [diagramSection, diagramSection, reassoc_of% e, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- A diagram as a simplex of the fibre over the tuple. -/
def diagramSimplex :
    levelValues (vertexSections ω β p σ₀) ⟶ tupleFibre ω β p σ₀ where
  app d := ↾fun y => sectionSimplex (isCorrespondenceSection_diagram ω β p σ₀ y.1 y.2)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => Eq.symm ?_
    have h := isCorrespondenceSection_diagram ω β p σ₀ _
      ((levelValues (vertexSections ω β p σ₀)).map θ y).2
    have e := diagramSection_triplesMap ω β p σ₀ θ.unop y.1
    exact (map_sectionSimplex (isCorrespondenceSection_diagram ω β p σ₀ y.1 y.2) θ.unop
      (e ▸ h)).trans (sectionSimplex_congr _ h e.symm)

/-- Every simplex of the fibre comes from one diagram. -/
theorem diagramSimplex_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((diagramSimplex ω β p σ₀).app d) := by
  obtain ⟨⟨n⟩⟩ := d
  refine ⟨fun y y' h => levelValues.ext (diagramSection_injective ω β p σ₀
    (sectionSimplex_inj h)), fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq x
  obtain ⟨y, hys, hy⟩ := exists_diagram ω β p σ₀ hs
  exact ⟨⟨y, isInvertibleEdge_diagram ω β p σ₀ hs hy⟩, sectionSimplex_congr _ hs hys⟩

/-- **The fibre over a tuple consists of the diagrams of sections on triples.** -/
def fibreIso : levelValues (vertexSections ω β p σ₀) ≅ tupleFibre ω β p σ₀ :=
  haveI : IsIso (diagramSimplex ω β p σ₀) := by
    have := fun d => (isIso_iff_bijective _).2 (diagramSimplex_bijective ω β p σ₀ d)
    exact NatIso.isIso_of_isIso_app _
  asIso (diagramSimplex ω β p σ₀)

/-- It sends a diagram to its section. -/
theorem fibreIso_hom : (fibreIso ω β p σ₀).hom = diagramSimplex ω β p σ₀ := rfl

/-- A constant diagram gives the edge of the sections over the tuple in the fibre. -/
theorem fibreIso_hom_constantEdge (e : (vertexSections ω β p σ₀) _⦋1⦌) :
    (fibreIso ω β p σ₀).hom.app _ (levelValues.constantEdge e) =
      (toFibre ω β p σ₀).app _ e := by
  rw [fibreIso_hom]
  refine Subtype.ext (CorrespondenceSimplex.mk_congr ?_ _ _)
  change toPair ω σ₀ 1 ≫ _ ◁ (middleLevels 1 ≫ _) ≫ _ = toLevel ω σ₀ 1 ≫ _ ◁ _ ≫ _
  rw [← toPair_middleLevels, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

section Pullback

variable {ω β} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (g : W' ⟶ W)
  (hω : g ≫ ω = ω') (hβ : g ≫ β = β')

/-- **The restriction of sections over a tuple along a map of points.** -/
abbrev pullbackSections : vertexSections ω β p σ₀ ⟶ vertexSections ω' β' p σ₀ :=
  MarkedPair.restriction p (partPoints.map g hω (constantChain σ₀ 0))
    (partPoints.map_base g hω hβ (constantChain σ₀ 0))

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- Point and triples of a mapped point. -/
theorem map_toPair (n : ℕ) :
    partPoints.map g hω (constantChain σ₀ n) ≫ toPair ω σ₀ n =
      toPair ω' σ₀ n ≫ partPoints.map g hω (constantChain σ₀ 0) ▷ _ := by
  rw [comp_lift, lift_whiskerRight]
  refine congrArg₂ lift
    (partPoints.restrict_map g hω (constantChain σ₀ 0) (OrderHom.const _ 0)) ?_
  have h : partPoints.map g hω (constantChain σ₀ n) ≫
      pullback.fst (nerveMap (SubOperation.toOperation _)) ω = pullback.fst _ ω' :=
    pullback.lift_fst _ _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply ULift.ext
  apply OrderHom.ext
  funext k
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
  exact congrArg (fun F : ComposableArrows _ d.unop.len => tripleOf (F.obj k)) e

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
/-- Pullback on the simplex of a section. -/
theorem fibreMap_sectionSimplex {s : partPoints ω (constantChain σ₀ n) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ n) s) :
    (fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)).app (op ⦋n⦌)
      (sectionSimplex hs) = sectionSimplex (hs.comp_map p g hω hβ) :=
  Subtype.ext rfl

/-- **Pullback on the fibre over a tuple** postcomposes diagrams with restriction of sections. -/
theorem fibreMap_pullback :
    fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌) =
      (fibreIso ω β p σ₀).inv ≫ levelValues.mapFunctor (pullbackSections p σ₀ g hω hβ) ≫
        (fibreIso ω' β' p σ₀).hom := by
  rw [Iso.eq_inv_comp, fibreIso_hom, fibreIso_hom]
  ext ⟨⟨n⟩⟩ y
  refine (fibreMap_sectionSimplex p σ₀ g hω hβ
    (isCorrespondenceSection_diagram ω β p σ₀ y.1 y.2)).trans (sectionSimplex_congr _
      (isCorrespondenceSection_diagram ω' β' p σ₀ _
        ((levelValues.mapFunctor (pullbackSections p σ₀ g hω hβ)).app _ y).2) ?_)
  change partPoints.map g hω _ ≫ toPair ω σ₀ n ≫ _ ◁ y.1 ≫ vertexFamily ω β p σ₀ =
    toPair ω' σ₀ n ≫ _ ◁ (y.1 ≫ pullbackSections p σ₀ g hω hβ) ≫ vertexFamily ω' β' p σ₀
  rw [reassoc_of% (map_toPair σ₀ g hω n), MarkedPair.whiskerLeft_restrict_sectionFamily
    (MarkedPair.restriction_family _ _)]

end Pullback

end LanglandsTheory.Sections

end
