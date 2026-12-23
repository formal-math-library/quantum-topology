import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.TwistedArrow.Extension
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.TangleGeneral.Fibration.Deformation

/-!
# Maps out of the twisted arrows with source in the image of a functor

Let `j : C ⟶ D` be a functor of quasicategories and `R` the twisted arrows of `D` with source in
the image of `j`.  A map from `R` to a left fibration over `Cᵒᵖ ⊗ D` is determined, up to natural
equivalence over the base, by its restriction to the twisted arrows of `C`: it is the value on
the diagonal pairs of its own lift to all pairs, and such lifts form a trivial fibration.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 5.6.9.
See more: Lurie, Kerodon, Proposition 8.2.4.9, Variant 8.2.4.5, Definition 7.2.1.1 (tags 045P,
045G, 02N1).

## Main result

* `FurtherTheory.TwistedArrowUnique.areNaturallyEquivalentOver_of_ofArrows`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SSet.TwistedArrow

noncomputable section

namespace FurtherTheory.TwistedArrowUnique

variable {C D E E' : SSet.{u}} (j : C ⟶ D)

/-- The twisted arrows of `D` with source in the image of `j`. -/
abbrev arrowsFrom : SSet.{u} := pullback D.twistedDiagonal (opFunctor.map j ▷ D)

/-- The twisted arrow underlying a point of `arrowsFrom`. -/
abbrev arrow : arrowsFrom j ⟶ edgewiseSubdivision.obj D := pullback.fst _ _

/-- The source and target of a point of `arrowsFrom`. -/
abbrev base : arrowsFrom j ⟶ C.op ⊗ D := pullback.snd _ _

/-- The source of a point of `arrowsFrom`, in `C`. -/
abbrev source : arrowsFrom j ⟶ C.op := base j ≫ fst _ _

theorem arrow_comp_fst :
    arrow j ≫ D.twistedDiagonal ≫ fst _ _ = source j ≫ opFunctor.map j := by
  rw [pullback.condition_assoc, whiskerRight_fst, Category.assoc]

theorem lift_source_eq_base :
    lift (source j) (arrow j ≫ D.twistedDiagonal ≫ snd _ _) = base j := by
  refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ?_
  rw [lift_snd, pullback.condition_assoc, whiskerRight_snd]

/-- All pairs of a simplex of `arrowsFrom`, in the twisted arrows of `D`. -/
def pairsArrow {n : ℕ} (σ : D.obj (op (SimplexCategory.edgewise.obj ⦋n⦌))) :
    (pairs.{u} n : SSet.{u}) ⟶ edgewiseSubdivision.obj D where
  app k := ↾fun z => D.map (chain z).op σ
  naturality k k' f := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg (fun h => D.map (Quiver.Hom.op h) σ) (chain_map f z)).trans
      (map_comp_op D _ _ σ)

/-- All pairs of a simplex of `arrowsFrom`. -/
def pairsFamily {d : SimplexCategoryᵒᵖ} (x : (arrowsFrom j).obj d) :
    (pairs.{u} d.unop.len : SSet.{u}) ⟶ arrowsFrom j :=
  pullback.lift (pairsArrow ((arrow j).app d x))
    (pairsBase ((source j).app d x) ((arrow j).app d x)) (by
      refine SSet.hom_ext fun k => ?_
      refine ConcreteCategory.hom_ext _ _ fun z => ?_
      refine Prod.ext ?_ ?_
      · have hσ : (opFunctor.map j).app d ((source j).app d x) =
            (D.twistedDiagonal ≫ fst _ _).app d ((arrow j).app d x) :=
          (congrArg (fun g : arrowsFrom j ⟶ D.op => g.app d x) (arrow_comp_fst j)).symm
        refine ((map_comp_op D _ _ _).symm.trans ((congrArg
          (fun h => D.map (Quiver.Hom.op h) ((arrow j).app d x)) (inl'_comp_chain z)).trans
            (map_comp_op D _ _ _))).trans ?_
        exact ((congrArg (fun y : D.op.obj d => D.op.map (stdSimplex.objEquiv z.1.1).op y) hσ).symm.trans
          (NatTrans.naturality_apply (opFunctor.map j) (stdSimplex.objEquiv z.1.1).op _).symm)
      · exact (map_comp_op D _ _ _).symm.trans
          (congrArg (fun h => D.map (Quiver.Hom.op h) ((arrow j).app d x)) (inr'_comp_chain z)))

theorem pairsMap_comp_pairsFamily {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (x : (arrowsFrom j).obj d) :
    pairsMap f.unop ≫ pairsFamily j x = pairsFamily j ((arrowsFrom j).map f x) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pairsFamily, pairsFamily, pullback.lift_fst, pullback.lift_fst,
      NatTrans.naturality_apply]
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg (fun h => D.map (Quiver.Hom.op h) ((arrow j).app d x))
      (chain_pairsMap f.unop z)).trans (map_comp_op D _ _ _)
  · rw [Category.assoc, pairsFamily, pairsFamily, pullback.lift_snd, pullback.lift_snd,
      NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact pairsMap_comp_pairsBase _ _ _

variable {j} in
/-- A simplex of `arrowsFrom j` is determined by its arrow and its ends. -/
theorem app_eq_of_components {d : SimplexCategoryᵒᵖ} {x y : (arrowsFrom j).obj d}
    (h₁ : (arrow j).app d x = (arrow j).app d y) (h₂ : (base j).app d x = (base j).app d y) :
    x = y := by
  refine (yonedaEquiv (X := arrowsFrom j) (n := ⦋d.unop.len⦌)).symm.injective
    (pullback.hom_ext (f := D.twistedDiagonal) ?_ ?_)
  · exact (yonedaEquiv_symm_comp x (arrow j)).trans
      ((congrArg yonedaEquiv.symm h₁).trans (yonedaEquiv_symm_comp y (arrow j)).symm)
  · exact (yonedaEquiv_symm_comp x (base j)).trans
      ((congrArg yonedaEquiv.symm h₂).trans (yonedaEquiv_symm_comp y (base j)).symm)

/-- The action of `j` on arrows. -/
def ofArrows (h : edgewiseSubdivision.map j ≫ D.twistedDiagonal =
    (C.twistedDiagonal ≫ (C.op ◁ j)) ≫ (opFunctor.map j ▷ D)) :
    edgewiseSubdivision.obj C ⟶ arrowsFrom j :=
  pullback.lift (edgewiseSubdivision.map j) (C.twistedDiagonal ≫ (C.op ◁ j)) h

variable {j} {h : edgewiseSubdivision.map j ≫ D.twistedDiagonal =
  (C.twistedDiagonal ≫ (C.op ◁ j)) ≫ (opFunctor.map j ▷ D)}
  {q : E ⟶ C.op ⊗ D}

/-- A map out of `arrowsFrom j` over the base gives, on all pairs, a lift of its restriction to
the arrows of `C`. -/
theorem isPairsLift_pairsFamily (φ : arrowsFrom j ⟶ E) (hφ : φ ≫ q = base j)
    {d : SimplexCategoryᵒᵖ} (x : (arrowsFrom j).obj d) :
    IsPairsLift q (ofArrows j h ≫ φ) (arrow j) (source j) x (pairsFamily j x ≫ φ) := by
  refine ⟨by rw [Category.assoc, hφ, pairsFamily, pullback.lift_snd], ?_⟩
  have hlow : lowInclusion d.unop.len ≫ pairsFamily j x =
      lowMap (ofArrows j h) ((source j).app d x) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairsFamily, pullback.lift_fst]
      have hσ : j.app _ (opObjEquiv ((source j).app d x)) =
          D.map (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj ⦋d.unop.len⦌)
            ⦋d.unop.len⦌).op ((arrow j).app d x) :=
        (congrArg (fun g : arrowsFrom j ⟶ D.op => g.app d x) (arrow_comp_fst j)).symm
      refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => Eq.symm ?_
      refine (congrArg (fun g : edgewiseSubdivision.obj C ⟶ edgewiseSubdivision.obj D =>
        g.app k (C.map (lowChain z).op (opObjEquiv ((source j).app d x))))
          (pullback.lift_fst _ _ h)).trans ?_
      refine ((NatTrans.naturality_apply j (lowChain z).op _).trans
        (congrArg (D.map _) hσ)).trans ?_
      exact (map_comp_op D _ _ _).symm.trans
        (congrArg (fun g => D.map (Quiver.Hom.op g) ((arrow j).app d x)) (lowChain_comp z))
    · rw [Category.assoc, pairsFamily, pullback.lift_snd]
      exact (lowMap_comp (j := j) (q := base j) (e := ofArrows j h) (r := arrow j)
        (cl := source j) (pullback.lift_snd _ _ _) (arrow_comp_fst j) x).symm
  rw [← Category.assoc, hlow]
  rfl

/-- The section of the lifts to all pairs given by a map out of `arrowsFrom j`. -/
def pairsSection (φ : arrowsFrom j ⟶ E) (hφ : φ ≫ q = base j) :
    arrowsFrom j ⟶ pairsLifts q (ofArrows j h ≫ φ) (arrow j) (source j) where
  app d := ↾fun x => ⟨(x, pairsFamily j x ≫ φ), isPairsLift_pairsFamily φ hφ x⟩
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · exact ((congrArg (· ≫ φ) (pairsMap_comp_pairsFamily j f x)).symm.trans (Category.assoc _ _ _))

theorem pairsSection_proj (φ : arrowsFrom j ⟶ E) (hφ : φ ≫ q = base j) :
    pairsSection (h := h) φ hφ ≫ pairsLifts.proj q _ _ _ = 𝟙 _ :=
  rfl

theorem pairsSection_eval (φ : arrowsFrom j ⟶ E) (hφ : φ ≫ q = base j) :
    pairsSection (h := h) φ hφ ≫ pairsLifts.eval q _ _ _ = φ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  change φ.app d ((pairsFamily j x).app d (diagonalPair d.unop.len)) = φ.app d x
  refine congrArg (φ.app d) (app_eq_of_components ?_ ?_)
  · refine (congrArg (fun g : (pairs.{u} d.unop.len : SSet.{u}) ⟶ edgewiseSubdivision.obj D =>
      g.app d (diagonalPair d.unop.len)) (pullback.lift_fst _ _ _)).trans ?_
    change D.map (chain (diagonalPair d.unop.len)).op _ = _
    rw [chain_diagonalPair, op_id]
    exact Functor.map_id_apply D _ _
  · refine (congrArg (fun g : (pairs.{u} d.unop.len : SSet.{u}) ⟶ C.op ⊗ D =>
      g.app d (diagonalPair d.unop.len)) (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans (b := (lift (source j) (arrow j ≫ D.twistedDiagonal ≫ snd _ _)).app d x) ?_
      (congrArg (fun g : arrowsFrom j ⟶ C.op ⊗ D => g.app d x) (lift_source_eq_base j))
    refine Prod.ext ?_ rfl
    exact Functor.map_id_apply C.op d ((source j).app d x)

/-- Lifts to all pairs push forward along maps over the base. -/
def pushLifts {q' : E' ⟶ C.op ⊗ D} {e' : edgewiseSubdivision.obj C ⟶ E'}
    {e : edgewiseSubdivision.obj C ⟶ E} (t : E' ⟶ E) (ht : t ≫ q = q') (he : e' ≫ t = e) :
    pairsLifts q' e' (arrow j) (source j) ⟶ pairsLifts q e (arrow j) (source j) where
  app d := ↾fun w => ⟨(w.1.1, w.1.2 ≫ t), by
    refine ⟨by rw [Category.assoc, ht, w.2.1], ?_⟩
    rw [← Category.assoc, w.2.2, ← he]
    rfl⟩
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (Prod.ext rfl ?_)
    exact Category.assoc _ _ _

variable [Quasicategory C] [Quasicategory D]

/-- A homotopy over the base of a left fibration is a natural equivalence over it. -/
theorem areNaturallyEquivalentOver_of_homotopy (hq : leftFibrations q) {X : SSet.{u}}
    {F G : X ⟶ E} (H : X ⊗ Δ[1] ⟶ E) (H₀ : ι₀ ≫ H = F) (H₁ : ι₁ ≫ H = G)
    (hH : H ≫ q = fst _ _ ≫ F ≫ q) : InfinityCat.AreNaturallyEquivalentOver q F G := by
  have := hq.innerFibration
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ D) := InfinityCat.quasicategory_tensorObj _ _
  have : Quasicategory E := quasicategory_of_innerFibration q
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation H H₀ H₁ hH fun k =>
    (InfinityCat.isInvertibleEdge_iff_edge _).2 (hq.isInvertibleEdge_of_map ?_)
  change SSet.IsInvertibleEdge _ (q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, InfinityCat.component_fst_comp]
  exact (InfinityCat.isInvertibleEdge_iff_edge (Edge.id _)).1 (InfinityCat.isInvertibleEdge_id _)

/-- Two sections of the lifts to all pairs have naturally equivalent values. -/
theorem areNaturallyEquivalentOver_eval (hq : leftFibrations q)
    {e : edgewiseSubdivision.obj C ⟶ E} (he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j))
    (s s' : arrowsFrom j ⟶ pairsLifts q e (arrow j) (source j))
    (hs : s ≫ pairsLifts.proj q e (arrow j) (source j) = 𝟙 _)
    (hs' : s' ≫ pairsLifts.proj q e (arrow j) (source j) = 𝟙 _) :
    InfinityCat.AreNaturallyEquivalentOver q
      (s ≫ pairsLifts.eval q e (arrow j) (source j))
      (s' ≫ pairsLifts.eval q e (arrow j) (source j)) := by
  obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
    (rlp_pairsLifts_proj hq he (arrow_comp_fst j)) (⊥ : (arrowsFrom j).Subcomplex).ι s s'
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim) (hs.trans hs'.symm)
  refine areNaturallyEquivalentOver_of_homotopy hq (G ≫ pairsLifts.eval q e (arrow j) (source j))
    (by rw [reassoc_of% hG₀]) (by rw [reassoc_of% hG₁]) ?_
  simp only [Category.assoc, pairsLifts.eval_comp, reassoc_of% hG]

/-- **Uniqueness of extensions.**  Maps over `Cᵒᵖ ⊗ D` from the twisted arrows of `D` with source
in the image of `j` to a left fibration are naturally equivalent over the base as soon as their
restrictions to the twisted arrows of `C` are. -/
theorem areNaturallyEquivalentOver_of_ofArrows (hq : leftFibrations q)
    {φ φ' : arrowsFrom j ⟶ E} (hφ : φ ≫ q = base j) (hφ' : φ' ≫ q = base j)
    (hg : InfinityCat.AreNaturallyEquivalentOver q (ofArrows j h ≫ φ) (ofArrows j h ≫ φ')) :
    InfinityCat.AreNaturallyEquivalentOver q φ φ' := by
  obtain ⟨-, H, H₀, H₁, hH, -⟩ := hg
  have hcc := hq.isCoCartesianFibration
  let q' : VerticalPath q ⟶ C.op ⊗ D := VerticalPath.proj q
  have hq' : leftFibrations q' := by
    have e : q' = VerticalPath.ends q ≫ pullback.fst q q ≫ q := by
      rw [← Category.assoc, VerticalPath.ends_fst, VerticalPath.source_comp]
    rw [e]
    exact leftHornInclusions.rlp.comp_mem _ _ hq.leftFibrations_ends
      (leftHornInclusions.rlp.comp_mem _ _
        (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hq) hq)
  let e' : edgewiseSubdivision.obj C ⟶ VerticalPath q := VerticalPath.curry q H hH
  have he₀ : e' ≫ VerticalPath.source q = ofArrows j h ≫ φ := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, H₀]
  have he₁ : e' ≫ VerticalPath.target q = ofArrows j h ≫ φ' := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, H₁]
  have hbase : ∀ {ψ : arrowsFrom j ⟶ E}, ψ ≫ q = base j →
      (ofArrows j h ≫ ψ) ≫ q = C.twistedDiagonal ≫ (C.op ◁ j) := fun {ψ} hψ => by
    rw [Category.assoc, hψ, ofArrows, pullback.lift_snd]
  have he' : e' ≫ q' = C.twistedDiagonal ≫ (C.op ◁ j) := by
    rw [← hbase hφ, ← he₀, Category.assoc, VerticalPath.source_comp]
  have hW := rlp_pairsLifts_proj hq' he' (arrow_comp_fst j)
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over
    (pairsLifts.proj q' e' (arrow j) (source j))
    fun _ => hW _ (MorphismProperty.monomorphisms.infer_property _)
  let ψ := s ≫ pairsLifts.eval q' e' (arrow j) (source j)
  have hψ₀ : InfinityCat.AreNaturallyEquivalentOver q φ (ψ ≫ VerticalPath.source q) := by
    have k := areNaturallyEquivalentOver_eval hq (hbase hφ) (pairsSection (h := h) φ hφ)
      (s ≫ pushLifts (VerticalPath.source q) (VerticalPath.source_comp q) he₀)
      (pairsSection_proj φ hφ) hs
    rwa [pairsSection_eval] at k
  have hψ₁ : InfinityCat.AreNaturallyEquivalentOver q φ' (ψ ≫ VerticalPath.target q) := by
    have k := areNaturallyEquivalentOver_eval hq (hbase hφ') (pairsSection (h := h) φ' hφ')
      (s ≫ pushLifts (VerticalPath.target q) (VerticalPath.target_comp q) he₁)
      (pairsSection_proj φ' hφ') hs
    rwa [pairsSection_eval] at k
  have hmid : InfinityCat.AreNaturallyEquivalentOver q (ψ ≫ VerticalPath.source q)
      (ψ ≫ VerticalPath.target q) :=
    areNaturallyEquivalentOver_of_homotopy hq ((ψ ▷ Δ[1]) ≫ VerticalPath.ev q)
      (VerticalPath.comp_source q ψ).symm (VerticalPath.comp_target q ψ).symm
      (by simp only [ψ, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
        VerticalPath.source_comp])
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hcc hψ₀
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hcc hmid
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hcc hψ₁))

end FurtherTheory.TwistedArrowUnique
