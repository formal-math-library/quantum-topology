import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionMappingSpaces
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The pointwise criterion for universal arrows to restriction of sections

Let `F` restrict coCartesian sections along `z : Z ⟶ K` and let `e : x ⟶ F d` be a morphism.  The
composites of `e` with the restrictions of the arrows out of values of `d` give, for every
section `b`, a map out of pairs.  If composition with it is a weak equivalence on the arrows out
of every vertex of `K`, then `e` is a universal arrow to `F`: `d` is the value at `x` of the left
adjoint of `F`, computed pointwise.

## Main results

* `InfinityCat.sectionsAt.exists_precomposite`: the map out of pairs.
* `InfinityCat.sectionsAt.isUniversalArrow_of_pairsPush`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A map between mapping spaces of quasicategories that is a weak equivalence is a homotopy
equivalence. -/
theorem MapSpace.isHomotopyEquivalence_of_isWeakEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {a b : C _⦋0⦌} {c d : D _⦋0⦌}
    {f : SSet.mapSpace C a b ⟶ SSet.mapSpace D c d} (hf : HigherCat.IsWeakEquivalence f) :
    InfinityFoundations.IsHomotopyEquivalence f := by
  have := underObjects.kanComplex_mapSpace (C := C) a b
  have := underObjects.kanComplex_mapSpace (C := D) c d
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  have hcls : ∀ {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌} {M : SSet.{u}}
      {f g : M ⟶ SSet.mapSpace X a b}, HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g →
        MapSpace.cls f = MapSpace.cls g := by
    intro X _ a b M f g h
    induction HigherCat.HomotopyClass.mk_eq_mk_iff.1 h with
    | rel f g hfg => exact (MapSpace.nonempty_homotopy_iff f g).1 hfg
    | refl => rfl
    | symm f g r ih => exact (ih (HigherCat.HomotopyClass.mk_eq_mk_iff.2 r)).symm
    | trans f g k r r' ih ih' =>
      exact (ih (HigherCat.HomotopyClass.mk_eq_mk_iff.2 r)).trans
        (ih' (HigherCat.HomotopyClass.mk_eq_mk_iff.2 r'))
  exact (MapSpace.isHomotopyEquivalence_iff f).2 ⟨g, hcls h₁, hcls h₂⟩

open mappingFibration

variable {K Z B E T : SSet.{u}}

/-- The evaluation of composition with a map out of pairs. -/
theorem whiskerLeft_pairsPush_ev {W M : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {m : M ⟶ K}
    (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z) (S : Over K) :
    pullback S.hom z ◁ pairsPush c₀ hc₀ S ≫ mapOver.ev _ _ =
      cylinderPair S.hom z _ ≫ pairsMap (mapOver.ev S.hom m) (mapOver.ev_comp _ _) z ≫ c₀ := by
  let Φ := cylinderPair S.hom z _ ≫ pairsMap (mapOver.ev S.hom m) (mapOver.ev_comp _ _) z ≫ c₀
  have hΦ : Φ ≫ p = fst _ _ ≫ pullback.snd S.hom z := by
    simp only [Φ, Category.assoc, hc₀, pairsMap, pullback.lift_snd, cylinderPair]
  suffices h : pairsPush c₀ hc₀ S = mapOver.curry _ _ Φ hΦ by
    rw [h, mapOver.whiskerLeft_curry_ev]
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change cylinderPair S.hom z _ ≫ pairsMap h.1 h.2 z ≫ c₀ =
    pullback S.hom z ◁ (SSet.yonedaEquiv (n := n.unop)).symm h ≫ Φ
  simp only [Φ]
  rw [← reassoc_of% cylinderPair_natural S.hom z ((SSet.yonedaEquiv (n := n.unop)).symm h)]
  refine congrArg (cylinderPair S.hom z _ ≫ ·) ?_
  rw [← Category.assoc, pairsMap_comp]
  congr 2
  exact (mapOver.whiskerLeft_yonedaEquiv_symm_ev _ _ h).symm

namespace sectionsAt

variable {q : E ⟶ B} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {t : T _⦋0⦌} {z : Z ⟶ K}
  {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {x : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} {d b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- The map `c` out of pairs composes `e` with the restrictions of arrows, by the prism `P`. -/
abbrev IsPrecomposite (z : Z ⟶ K) (e : Edge x (F.app _ d))
    (c : arrowPoints d b z ⟶ sectionArrows q (value q G' t x) (value q G' t (F.app _ b)))
    (P : arrowPoints d b z ⊗ Δ[2] ⟶ E) : Prop :=
  c ≫ sectionArrows.proj q _ _ = pullback.snd _ z ∧
    P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t ∧
    (_ ◁ stdSimplex.δ 2) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder e ∧
    (_ ◁ stdSimplex.δ 0) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z) ∧
    (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c

/-- **Composites with `e`**: a map out of pairs with the prism that exhibits its composites. -/
theorem exists_precomposite [InnerFibration q]
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) (e : Edge x (F.app _ d))
    (b : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    ∃ c P, IsPrecomposite (b := b) z e c P := by
  let L := arrowPoints d b z
  let w : L ⟶ Z := pullback.snd _ z
  let f : L ⟶ sectionArrows q (value q G t d) (value q G t b) := pullback.fst _ z
  have hw : f ≫ sectionArrows.proj q _ _ = w ≫ z := pullback.condition
  have hbase : base G' t = z ≫ base G t := by
    rw [← value_comp (F.app _ d), value_app hF, Category.assoc, value_comp]
  let A : L ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ sectionArrows.arrow f
  have hA : A ≫ q = fst _ _ ≫ w ≫ base G' t := by
    rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hw, value_comp, hbase,
      braiding_hom_snd_assoc]
  have h : ι₁ ≫ w ▷ Δ[1] ≫ cylinder e = ι₀ ≫ A := by
    rw [ι₁_comp_assoc, ι₁_cylinder, value_app hF]
    symm
    rw [SSet.ι₀, ← Category.assoc, lift_braiding_hom,
      sectionArrows.endIncl_zero_arrow, reassoc_of% hw]
  obtain ⟨P, hPq, hP₂, hP₀⟩ := exists_vertical_comp q (w ▷ Δ[1] ≫ cylinder e) A (w ≫ base G' t)
    (by rw [Category.assoc, cylinder_comp, whiskerRight_fst_assoc]) hA h
  obtain ⟨c, hc, hc'⟩ := sectionArrows.exists_lift (q := q) (a := value q G' t x)
    (b := value q G' t (F.app _ b)) w ((β_ Δ[1] L).hom ≫ (L ◁ stdSimplex.δ 1) ≫ P)
    (by
      rw [← Category.assoc, endIncl_braiding, ← SSet.ι₀, ← Category.assoc,
        show ι₀ ≫ L ◁ stdSimplex.δ 1 = ι₀ ≫ L ◁ stdSimplex.δ 2 from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
            simp [SSet.ι₀, const_comp]
            congr 1), Category.assoc, hP₂, ι₀_comp_assoc, ι₀_cylinder])
    (by
      rw [← Category.assoc, endIncl_braiding, ← SSet.ι₁, ← Category.assoc,
        show ι₁ ≫ L ◁ stdSimplex.δ 1 = ι₁ ≫ L ◁ stdSimplex.δ 0 from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
            simp [SSet.ι₁, const_comp]
            congr 1), Category.assoc, hP₀, SSet.ι₁, ← Category.assoc, lift_braiding_hom,
        sectionArrows.endIncl_one_arrow, reassoc_of% hw, value_app hF])
    (by
      rw [Category.assoc, Category.assoc, hPq, whiskerLeft_fst_assoc, braiding_hom_fst_assoc,
        value_comp])
  exact ⟨c, P, hc, hPq, hP₂, hP₀, by rw [hc', SymmetricCategory.symmetry_assoc]⟩

variable [Quasicategory (sectionsAt q G t : SSet.{u})]
  [Quasicategory (sectionsAt q G' t : SSet.{u})]

/-- **The pointwise criterion for universal arrows.**  If, for every section `b` and some
precomposite with `e`, composition is a weak equivalence on the arrows out of every vertex, then
`e` is a universal arrow to restriction. -/
theorem isUniversalArrow_of_pairsPush [Quasicategory K] (hq : IsCoCartesianFibration q)
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) (e : Edge x (F.app _ d))
    (h : ∀ b, ∃ c P, ∃ hc : IsPrecomposite (b := b) z e c P, ∀ y : K _⦋0⦌,
      HigherCat.IsWeakEquivalence (pairsPush c hc.1 (outArrows (SSet.const y : Δ[0] ⟶ K)))) :
    IsUniversalArrow F e := by
  intro b
  have := hq.1
  obtain ⟨c, P, ⟨hc, hPq, hP₂, hP₀, hP₁⟩, hy⟩ := h b
  have hπ := isWeakEquivalence_pairsPush
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value d) (isCoCartesianEdge_value b))
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value x) (isCoCartesianEdge_value (F.app _ b))) c hc hy
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_mapSpace_iso d b
  obtain ⟨Φ', hΦi', hΦ'⟩ := exists_mapSpace_iso x (F.app _ b)
  let graph : Z ⟶ pullback (𝟙 K) z := pullback.lift z (𝟙 Z) (by simp)
  have hgraph : graph ≫ pullback.snd (𝟙 K) z = 𝟙 Z := pullback.lift_snd _ _ _
  have hgraph' : pullback.snd (𝟙 K) z ≫ graph = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  let p' := sectionArrows.proj q (value q G' t x) (value q G' t (F.app _ b))
  let J := mapOver.precomp graph hgraph p'
  have : IsIso J := by
    refine ⟨mapOver.precomp (pullback.snd (𝟙 K) z) (Category.comp_id _) p', ?_, ?_⟩
    all_goals refine mapOver.hom_ext _ _ ?_
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
        whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, hgraph',
        id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
        whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, hgraph,
        id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let M := SSet.mapSpace (sectionsAt q G t : SSet.{u}) d b
  let n : K ⊗ M ⟶ sectionArrows q (value q G t d) (value q G t b) := K ◁ Φ ≫ mapOver.ev _ _
  let w : Z ⊗ M ⟶ arrowPoints d b z := pullback.lift (z ▷ M ≫ n) (fst Z M)
    (by rw [Category.assoc, hΦ.1, whiskerRight_fst])
  let φ : M ⟶ SSet.mapSpace (sectionsAt q G' t : SSet.{u}) x (F.app _ b) :=
    Φ ≫ pairsPush c hc (Over.mk (𝟙 K)) ≫ J ≫ inv Φ'
  have hev : pullback (𝟙 K) z ◁ pairsPush c hc (Over.mk (𝟙 K)) ≫ mapOver.ev (pullback.snd (𝟙 K) z) p'
      = cylinderPair (𝟙 K) z _ ≫ pairsMap (mapOver.ev (𝟙 K) _) (mapOver.ev_comp _ _) z ≫ c :=
    whiskerLeft_pairsPush_ev c hc (Over.mk (𝟙 K))
  have hwc : Z ◁ (φ ≫ Φ') ≫ mapOver.ev _ _ = w ≫ c := by
    have e : φ ≫ Φ' = Φ ≫ pairsPush c hc (Over.mk (𝟙 K)) ≫ J := by
      simp only [φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [e, ← Category.assoc Φ, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev]
    refine (whisker_exchange_assoc graph (Φ ≫ pairsPush c hc (Over.mk (𝟙 K)))
      (mapOver.ev _ p')).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine (congrArg (fun g => graph ▷ M ≫ _ ◁ Φ ≫ g)
      hev).trans ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ c) (pullback.hom_ext ?_ ?_)
    · simp only [w, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pairsMap,
        cylinderPair]
      simp only [n, ← Category.assoc]
      refine congrArg (· ≫ mapOver.ev _ _) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
          whiskerLeft_fst, whiskerRight_fst, graph, pullback.lift_fst]
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd, whiskerRight_snd_assoc]
    · simp only [w, Category.assoc, pullback.lift_snd, pairsMap, cylinderPair,
        whiskerLeft_fst_assoc, whiskerRight_fst_assoc, graph, Category.comp_id]
  have hφ : IsFamilyOf (w ≫ c) φ := by
    have h := hΦ'.precomp φ
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hwc, Category.comp_id] at h
    exact h
  refine ⟨φ, ?_, MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((HigherCat.isWeakEquivalence_of_isIso Φ).comp (hπ.comp
      ((HigherCat.isWeakEquivalence_of_isIso J).comp
        (HigherCat.isWeakEquivalence_of_isIso (inv Φ')))))⟩
  -- the prism
  let l₀ : (Z ⊗ M) ⊗ Δ[2] ⟶ E := w ▷ Δ[2] ≫ P
  have hw₂ : w ≫ pullback.snd _ z = fst Z M := pullback.lift_snd _ _ _
  have hface₂ : (_ ◁ stdSimplex.δ 2) ≫ l₀ = fst Z M ▷ Δ[1] ≫ cylinder e := by
    rw [whisker_exchange_assoc, hP₂, ← comp_whiskerRight_assoc, hw₂]
  have hface₁ : (_ ◁ stdSimplex.δ 1) ≫ l₀ = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (w ≫ c) := by
    rw [whisker_exchange_assoc, hP₁, sectionArrows.arrow_comp,
      BraidedCategory.braiding_naturality_left_assoc]
  have hend : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, ∃ a : (sectionsAt q G' t : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (SSet.const v) ≫ l₀ = fst Z M ≫ value q G' t a := by
    refine forall_lift_const_two (R := fun g => ∃ a, g = fst Z M ≫ value q G' t a) l₀
      ⟨x, ?_⟩ ⟨F.app _ d, ?_⟩ ⟨F.app _ b, ?_⟩
    · rw [hface₁, SSet.ι₀, ← Category.assoc, lift_braiding_hom,
        sectionArrows.endIncl_zero_arrow, ← Category.assoc (w ≫ c), hφ.1]
    · rw [hface₂, ι₁_comp_assoc, ι₁_cylinder]
    · rw [hface₁, SSet.ι₁, ← Category.assoc, lift_braiding_hom,
        sectionArrows.endIncl_one_arrow, ← Category.assoc (w ≫ c), hφ.1]
  let l : Z ⊗ (M ⊗ Δ[2]) ⟶ E := (α_ Z M Δ[2]).inv ≫ l₀
  obtain ⟨σ, hσ⟩ := exists_lift (q := q) (G := G') (t := t) l
    (by
      rw [Category.assoc, Category.assoc, hPq, whiskerRight_fst_assoc, reassoc_of% hw₂,
        associator_inv_fst_fst_assoc])
    (fun v e' => by
      obtain ⟨a, ha⟩ := hend v.2
      have hs : lift (𝟙 Z) (SSet.const v) ≫ l = value q G' t a := by
        refine Eq.trans ?_ ((congrArg (lift (𝟙 Z) (SSet.const v.1) ≫ ·) ha).trans
          ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
        simp only [l, ← Category.assoc]
        refine congrArg (· ≫ l₀) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [comp_const]; rfl)
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)
      rw [hs]
      exact isCoCartesianEdge_value a e')
  have hassoc : ∀ i : Fin 3, Z ◁ (M ◁ stdSimplex.δ i) ≫ l =
      (α_ Z M Δ[1]).inv ≫ ((Z ⊗ M) ◁ stdSimplex.δ i) ≫ l₀ := fun i => by
    simp only [l]
    rw [MonoidalCategory.tensor_whiskerLeft]
    simp
  have hcollect : (α_ Z M Δ[1]).inv ≫ (β_ (Z ⊗ M) Δ[1]).hom = collect Z M := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine ⟨σ, hom_ext ?_, hom_ext ?_, hom_ext ?_⟩
  all_goals rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hσ, hassoc]
  · rw [hface₂, cylinder, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ family q G' t) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) (by simp [M])
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hF, whisker_exchange_assoc,
      whisker_exchange_assoc, hP₀, BraidedCategory.braiding_naturality_left_assoc,
      ← sectionArrows.arrow_comp, pullback.lift_fst, sectionArrows.arrow_comp, hΦ.2,
      MapSpace.family_id, reassoc_of% hcollect]
    simp only [← Category.assoc]
    refine congrArg (· ≫ family q G t) (congrArg (· ≫ K ◁ mapSpaceEval _ d b) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [M]) (by simp [M])
  · rw [hface₁, hφ.2, reassoc_of% hcollect, ← Category.assoc (collect Z M), collect_spread,
      Category.id_comp]
    rfl

end sectionsAt

end InfinityCat
