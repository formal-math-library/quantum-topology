import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCone
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalDetection
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The extensions that give restrictions

Values on the given part that are coCartesian on inert arrows at each level extend to a map that
gives a restriction: at an object outside, the singleton pieces at the lowest levels have a cone
of coCartesian legs by the Segal condition, and it spreads to a limit cone on all the given
objects under it (compare Lurie, *Higher algebra*, Lemma 3.4.3.3, Corollary 3.4.3.4).

## Main results

* `InfinityCat.MarkedPointed.exists_cone`
* `InfinityCat.MarkedPointed.exists_mem_restrictionFamilies`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension InfinityCat.Reflective

namespace InfinityCat.MarkedPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q] {b : WithLevel.{u}ᵒᵖ}

section Cone

variable (D : nerve (Below IsGivenPart.{u} b) ⟶ C.op)
  (hDq : D ≫ opFunctor.map q =
    nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget)

variable (b) in
/-- The lowest singleton pieces under `b`. -/
abbrev LowestSingletons : Type u :=
  ObjectProperty.FullSubcategory fun s : ObjectProperty.FullSubcategory (IsSingleton b) ↦
    IsLowest b b.unop.2 s.obj.obj

variable (b) in
/-- The cone of the lowest singleton pieces in the cone of all the given objects. -/
abbrev lowestCone : Join (LowestSingletons b) (Fin 1) ⥤ Join (Below IsGivenPart.{u} b) (Fin 1) :=
  inclFull _ 0 ⋙ JoinChains.part 0 (IsSingleton b) ⋙ inclFull (IsPiece b) 0

include hDq in
/-- The lowest singleton pieces have a limit cone with coCartesian legs. -/
theorem exists_discrete_cone :
    ∃ F : nerve (Join (LowestSingletons b) (Fin 1)) ⟶ C.op,
      F ≫ opFunctor.map q =
          nerveMap (lowestCone b ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget ∧
        nerveMap (Join.inclLeft (LowestSingletons b) (Fin 1)) ≫ F =
          nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ D ∧
        NerveCone.IsColimitOver (opFunctor.map q) F ∧
        ∀ c, IsCoCartesianEdge q
          (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) := by
  let y : LowestSingletons b → C _⦋0⦌ := fun c ↦
    opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj.obj))
  have hy : ∀ c, q.app _ (y c) = NFin.pt c.obj.obj.obj.left.obj.unop.1.right.card := fun c ↦
    (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj.obj))) hDq).trans
      (ComposableArrows.ext₀ rfl)
  have hpart := existsUnique_lowest_singleton b
    (r := fun c ↦ (arrowOf b c.obj.obj.obj).1.right) fun _ ↦ rfl
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_partition (p := q)
    (m := b.unop.1.right.card) (k := fun c ↦ c.obj.obj.obj.left.obj.unop.1.right.card)
    (α := fun c : LowestSingletons b ↦ (arrowOf b c.obj.obj.obj).1.right)
    (fun c ↦ show FinPtd.IsInert (arrowOf b c.obj.obj.obj).1.right from c.obj.obj.2) hpart y hy
  choose e he heq using he
  obtain ⟨F, hFx, hFe⟩ := NerveCone.exists_of_edges fun c ↦ opEdge (e c)
  have hFq : F ≫ opFunctor.map q =
      nerveMap (lowestCone b ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget := by
    refine NerveCone.hom_ext_of_edges ?_ fun c ↦ opObjEquiv.injective ?_
    · refine (congrArg ((opFunctor.map q).app (op ⦋0⦌)) hFx).trans ?_
      exact congrArg opObjEquiv.symm (hx.trans (ComposableArrows.ext₀ rfl))
    · refine ((congrArg (fun z ↦ q.app (op ⦋1⦌) (opObjEquiv z)) (hFe c)).trans (heq c)).trans ?_
      rw [app_nerveMap_edge, dual_edge]
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨F, hFq, NerveCone.hom_ext_of_isDiscrete fun c ↦ ?_, ?_, fun c ↦ (hFe c).symm ▸ he c⟩
  · have h : (nerve (Join (LowestSingletons b) (Fin 1))).δ 1
        (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) = nerveEquiv.symm (Join.left c) :=
      ComposableArrows.ext₀ rfl
    refine Eq.trans ?_ ((opEdge (e c)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (C.op.δ 1) (hFe c))
    refine Eq.trans (congrArg (F.app (op ⦋0⦌)) ?_) (δ_naturality_apply F 1 _)
    exact Eq.trans (ComposableArrows.ext₀ rfl) h.symm
  · have hleg : ∀ c : LowestSingletons b,
        ((lowestCone b ⋙ outsideCone IsGivenPart.{u} b).map
          (Join.edge c (0 : Fin 1))).unop.1.right = (arrowOf b c.obj.obj.obj).1.right :=
      fun c ↦ Category.id_comp _
    exact isColimitOver_of_legs _ F hFq (fun c ↦ hleg c ▸ c.obj.obj.2)
      (existsUnique_lowest_singleton b hleg) fun c ↦ (hFe c).symm ▸ he c

variable (hD : ∀ {e e' : Below IsGivenPart.{u} b} (m : e ⟶ e'),
    e'.left.obj.unop.2 = e.left.obj.unop.2 → FinPtd.IsInert m.left.hom.unop.1.right →
      IsCoCartesianEdge q (opObjEquiv (D.app (op ⦋1⦌) (ComposableArrows.mk₁ m))))

include hDq hD

/-- **The cone of restriction exists.** -/
theorem exists_cone : ∃ F : nerve (Join (Below IsGivenPart.{u} b) (Fin 1)) ⟶ C.op,
    nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧
      F ≫ opFunctor.map q = nerveMap (outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget ∧
      NerveCone.IsColimitOver (opFunctor.map q) F ∧
      ∀ e, IsPiece b e → e.left.obj.unop.1.right = FinPtd.of 1 → IsLowest b b.unop.2 e →
        IsCoCartesianEdge q
          (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))))) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  obtain ⟨F₀, hF₀q, hF₀D, hF₀, hlegs⟩ := exists_discrete_cone D hDq
  let w₂ : nerve (Join (ObjectProperty.FullSubcategory (IsPiece b)) (Fin 1)) ⟶ NFin.{u}.op :=
    nerveMap (inclFull (IsPiece b) 0 ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget
  obtain ⟨F₁, hF₁i, hF₁D, hF₁q, hF₁⟩ := exists_isColimitOver_extension
    (p := opFunctor.map q) (hasReflections_isLowest (b := b)) F₀
    (nerveMap (ObjectProperty.ι (IsSingleton b)) ≫ nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D)
    (nerveMap (JoinChains.part 0 (IsSingleton b)) ≫ w₂) hF₀q
    (by rw [Category.assoc, Category.assoc, hDq]; rfl) hF₀D.symm hF₀
  obtain ⟨F₂, hF₂D, hF₂i, hF₂q, hF₂⟩ := InfinityCat.KanExtension.exists_cone_extension
    (P := IsSingleton b)
    (q := opFunctor.map q) (nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D) F₁ w₂ hF₁D
    (by rw [Category.assoc, hDq]; rfl) hF₁q
    (fun p _ ↦ isColimitOver_piece D hDq hD p)
  obtain ⟨F, hFi, hFD, hFq, hF⟩ := exists_isColimitOver_extension
    (p := opFunctor.map q) (hasReflections_isPiece (b := b)) F₂ D
    (nerveMap (outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget) hF₂q hDq hF₂D.symm
    (hF₂ hF₁)
  refine ⟨F, hFD, hFq, hF, fun e he h₁ hl ↦ ?_⟩
  let c : LowestSingletons b := ⟨⟨⟨e, he⟩, h₁⟩, hl⟩
  have hc : nerveMap (lowestCone b) ≫ F = F₀ := by
    rw [← hF₁i, ← hF₂i, ← hFi]
    rfl
  have hedge : (nerveMap (lowestCone b)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
        ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)
  rw [← hedge]
  exact (congrArg (fun φ ↦ IsCoCartesianEdge q (opObjEquiv
    (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) hc).mpr (hlegs c)

end Cone

/-- For every point of an object at the level `0` there is an inert arrow to a singleton at the
lowest level that keeps it. -/
theorem exists_point (z : WithLevel.{u}) (i : Fin z.1.right.card) :
    ∃ (s : WithLevel.{u}) (k : z ⟶ s), IsGivenPart (op s) ∧ FinPtd.IsInert k.1.right ∧
      s.1.right = FinPtd.of 1 ∧ (FinPtd.IsNull s.1.hom → s.2 = z.2) ∧
        levelTarget.app (op ⦋1⦌) (ComposableArrows.mk₁ k) =
          (NFin.rho.{u} z.1.right.card i).edge := by
  obtain ⟨e, he, h₁, hl, hi, -⟩ := exists_singleton (b := op z) z.2 le_rfl i
  obtain ⟨⟨⟨⟨⟨⟨⟩⟩, x, α⟩, j⟩, hy⟩, ⟨_⟩, f⟩ := e
  obtain rfl : x = FinPtd.of.{u} 1 := h₁
  obtain ⟨t, ht, ht'⟩ := exists_eq_rho f.unop.1.right he
  obtain rfl : i = t := (ht' i).1 hi
  refine ⟨_, f.unop, hy, he, rfl, hl, ?_⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (ht.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **Values on the given part extend to maps that give restrictions.** -/
theorem exists_mem_restrictionFamilies
    (g : (chainsIn IsGivenPart.{u} : SSet.{u}) ⟶ C)
    (hg : g ≫ q = (chainsIn IsGivenPart.{u}).ι ≫ levelTarget)
    (hgi : IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι g) :
    ∃ G, (chainsIn IsGivenPart.{u}).ι ≫ G = g ∧ G ≫ q = levelTarget ∧
      G ∈ restrictionFamilies q := by
  have hi : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C := quasicategory_of_innerFibration q
  choose F hFD hFq hF hleg using fun b : WithLevel.{u}ᵒᵖ ↦
    exists_cone (q := q) (belowGiven b g) (belowGiven_comp b hg) fun m hl hin ↦ by
      let z : (chainsIn IsGivenPart.{u} : SSet.{u}) _⦋1⦌ :=
        ⟨ComposableArrows.mk₁ m.left.hom.unop, fun i ↦ by
          fin_cases i <;> exact ObjectProperty.FullSubcategory.property _⟩
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) (hgi z hl hin)
      refine congrArg (g.app (op ⦋1⦌)) (Subtype.ext ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨G, hGg, hGq, hGF⟩ := exists_chainsIn_extension g levelTarget hg (fun b _ ↦ F b)
    (fun b _ ↦ hFq b) (fun b _ ↦ hF b) (fun b _ ↦ hFD b)
  -- the given part and the legs
  have hgiven : ∀ {y z : WithLevel.{u}} (h : y ⟶ z), IsGivenPart (op y) → IsGivenPart (op z) →
      y.2 = z.2 → FinPtd.IsInert h.1.right →
        IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) := fun h hy hz hl hin ↦ by
    let w : (chainsIn IsGivenPart.{u} : SSet.{u}) _⦋1⦌ :=
      ⟨ComposableArrows.mk₁ h, fun i ↦ by fin_cases i <;> assumption⟩
    exact Eq.mp (congrArg (IsCoCartesianEdge q)
      (congrArg (fun φ ↦ φ.app (op ⦋1⦌) w) hGg).symm) (hgi w hl hin)
  have hout : ∀ {y s : WithLevel.{u}} (h : y ⟶ s), ¬ IsGivenPart (op y) → IsGivenPart (op s) →
      FinPtd.IsInert h.1.right → s.1.right = FinPtd.of 1 → (FinPtd.IsNull s.1.hom → s.2 = y.2) →
        IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) := fun {y s} h hy hs hin h₁ hl ↦ by
    have := hleg (op y) (mkUnder hs h) hin h₁ hl
    rw [← hGF (op y) hy, app_nerveMap_edge, dual_edge] at this
    refine Eq.mp (congrArg (IsCoCartesianEdge q) (congrArg (G.app (op ⦋1⦌)) ?_)) this
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨G, hGg, hGq, fun e he hin ↦ ?_, ?_⟩
  · obtain ⟨y, z, h, rfl⟩ := ComposableArrows.mk₁_surjective (C := WithLevel.{u}) e
    replace he : y.2 = z.2 := he
    replace hin : FinPtd.IsInert h.1.right := hin
    by_cases hy : IsGivenPart (op y)
    · refine hgiven h hy (hy.imp (fun h₁ : y.2 = 1 ↦ he ▸ h₁) (isNull_of_hom h.1)) he hin
    let E : Edge (G.app _ (nerveEquiv.symm y)) (G.app _ (nerveEquiv.symm z)) :=
      (nerve.edgeMk h).map G
    refine IsSymmetricMonoidal.isCoCartesianEdge_of_points (q := q) (n := z.1.right.card) E
      ((congrArg (fun φ ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm z)) hGq).trans
        (ComposableArrows.ext₀ rfl)) fun i ↦ ?_
    obtain ⟨s, k, hs, hk, hs₁, hsl, hkr⟩ := exists_point z i
    refine ⟨_, (nerve.edgeMk k).map G, (nerve.edgeMk (h ≫ k)).map G, ?_, ?_, ?_,
      ⟨(Classical.choice ((nerve.nonempty_compStruct_iff h k (h ≫ k)).2 rfl)).map G⟩⟩
    · by_cases hz : IsGivenPart (op z)
      · have hn : FinPtd.IsNull z.1.hom := hz.resolve_left fun h₁ ↦ hy (Or.inl (he.trans h₁))
        exact hgiven k hz hs (hsl (isNull_of_hom k.1 hn)).symm hk
      · exact hout k hz hs hk hs₁ hsl
    · exact hout (h ≫ k) hy hs (hin.comp hk) hs₁ fun hn ↦ (hsl hn).trans he.symm
    · exact (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) hGq).trans hkr
  · have hid : ¬ FinPtd.IsNull (Under.mk (𝟙 (FinPtd.of.{u} 1))).hom := fun h ↦
      Option.some_ne_none (0 : Fin 1) (h (0 : Fin 1))
    have hcart : IsCoCartesianEdge q (G.app (op ⦋1⦌) levelEdge) :=
      hout _ (fun h ↦ h.elim (fun e ↦ absurd (congrArg Fin.val e) (by simp)) hid) (Or.inl rfl)
        (fun j ↦ ⟨j, rfl, fun i hi ↦ Option.some.inj hi⟩) rfl (fun h ↦ absurd h hid)
    obtain ⟨I⟩ := hcart.invStruct_of_degenerate (s := NFin.pt 1)
      ((congrArg (fun φ ↦ φ.app (op ⦋1⦌) levelEdge) hGq).trans
        ((show levelTarget.app (op ⦋1⦌) levelEdge = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) from
          ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
            (nerve.σ₀_mk₀_eq (C := FinPtd.{u}) _).symm))
    exact (isInvertibleEdge_iff_edge _).2 ⟨I.ofEq rfl⟩

end InfinityCat.MarkedPointed
