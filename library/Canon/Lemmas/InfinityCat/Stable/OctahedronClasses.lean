import Canon.Lemmas.InfinityCat.Stable.CofibreShift
import Canon.Lemmas.InfinityCat.Stable.PrismArrows

/-!
# The cofibre diagrams of a map of arrows

A map of arrows `m` and a section `s` of the restriction of cofibre diagrams to first arrows give
a family of two cofibre diagrams, a map of the prism.  The maps of the triangles of the arrows of
this prism are classes of it, and the comparison of the target arrow with the one below it is the
map of arrows of the prism between them.

## Main definitions and results

* `InfinityCat.arrowRectangles`: the family.
* `InfinityCat.isPrismClass_mor₁`, `InfinityCat.isPrismClass_mor₂`,
  `InfinityCat.isPrismClass_hom₃`: the classes.
* `InfinityCat.exists_arrowShiftNat_arrowsObj`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The first arrow of the rectangle at a time. -/
abbrev topArrow (t : Fin 2) : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (0, 0, t) (1, 0, t) ⟨Fin.zero_le _, le_rfl, le_rfl⟩

/-- The arrow below the first one at a time. -/
abbrev lowerArrow (t : Fin 2) : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (0, 1, t) (1, 1, t) ⟨Fin.zero_le _, le_rfl, le_rfl⟩

/-- The family of cofibre diagrams of a map of arrows. -/
abbrev arrowRectangles (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u}))
    (m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : rectanglePrism.{u} ⟶ C :=
  MonoidalClosed.uncurry (m ≫ s ≫ (cofibreDiagrams C).ι)

variable {H : rectanglePrism.{u} ⟶ C}

/-- Classes may be conjugated by identifications. -/
theorem IsPrismClass.conj {x y : rectanglePrism.{u} _⦋0⦌} {A A' B B' : hoFunctor.obj C}
    {f : A ⟶ B} (hf : IsPrismClass H x y f) (p : A' = A) (q : B = B') :
    IsPrismClass H x y (eqToHom p ≫ f ≫ eqToHom q) :=
  (isPrismClass_eqToHom p (p.trans hf.1)).comp
    (hf.comp (isPrismClass_eqToHom q hf.2.1.symm))

/-- A class is invertible when another class between the same points is. -/
theorem IsPrismClass.isIso_of_isIso {x y : rectanglePrism.{u} _⦋0⦌} {A A' B B' : hoFunctor.obj C}
    {f : A ⟶ B} {g : A' ⟶ B'} (hf : IsPrismClass H x y f) (hg : IsPrismClass H x y g)
    (h : IsIso g) : IsIso f := by
  have e := (hg.conj (hf.1.trans hg.1.symm) (hg.2.1.symm.trans hf.2.1)).unique hf
  rw [← e]
  infer_instance

variable [Quasicategory C]
  {s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})}
  {m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
  {v w : Fin 2 →o Fin 3 × Fin 2 × Fin 2}

omit [Quasicategory C] in
/-- The first arrows of the family form the map of arrows. -/
theorem topLeftEdge_arrowRectangles (hs : s ≫ firstArrow C = 𝟙 _) :
    topLeftEdge ▷ Δ[1] ≫ arrowRectangles s m = MonoidalClosed.uncurry m := by
  rw [arrowRectangles, ← uncurry_comp_pre, Category.assoc, Category.assoc,
    show s ≫ (cofibreDiagrams C).ι ≫ (MonoidalClosed.pre topLeftEdge).app C = 𝟙 _ from hs,
    Category.comp_id]

/-- The map of the first arrows of the prism is the map of the top left edge. -/
theorem prismSquare_topArrow (h₀ : topArrow 0 0 ≤ topArrow 1 0)
    (h₁ : topArrow 0 1 ≤ topArrow 1 1) :
    prismSquare.{u} h₀ h₁ = topLeftEdge ▷ Δ[1] := by
  refine rectanglePrism_hom_ext fun (⟨p, q⟩ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
  fin_cases i <;> fin_cases j <;>
    exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

omit [Quasicategory C] in
/-- The map of the first arrows of the family is the given one. -/
theorem arrowsEdge_topArrow (hs : s ≫ firstArrow C = 𝟙 _) (h₀ : topArrow 0 0 ≤ topArrow 1 0)
    (h₁ : topArrow 0 1 ≤ topArrow 1 1) :
    (arrowsEdge (arrowRectangles s m) h₀ h₁).edge = SSet.yonedaEquiv m := by
  rw [arrowsEdge_edge, prismSquare_topArrow, topLeftEdge_arrowRectangles hs,
    MonoidalClosed.curry_uncurry]

omit [Quasicategory C] in
/-- The cofibre diagram of a first arrow of the family is the family at its time. -/
theorem homOfVertex_section_topArrow (hs : s ≫ firstArrow C = 𝟙 _) (t : Fin 2) :
    homOfVertex (s.app _ (arrowsObj (arrowRectangles s m) (topArrow t))).1 =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ arrowRectangles s m := by
  have h : arrowsObj (arrowRectangles s m) (topArrow t) =
      m.app _ (stdSimplex.obj₀Equiv.symm t) := by
    refine (homVertexEquiv _ C).symm.injective ?_
    refine Eq.trans (homOfVertex_arrowsObj (arrowRectangles s m) (topArrow t)) ?_
    refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry m _).symm
    rw [← topLeftEdge_arrowRectangles hs, ← Category.assoc]
    refine congrArg (· ≫ arrowRectangles s m) (eq_yonedaEquiv_symm_prismSimplex _ fun i => ?_).symm
    fin_cases i <;>
      exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  rw [h]
  exact homVertexEquiv_symm_app_eq_lift_comp_uncurry (m ≫ s ≫ (cofibreDiagrams C).ι) _

/-- The first map of the triangle of an arrow is its class. -/
theorem isPrismClass_mor₁ (hs : s ≫ firstArrow C = 𝟙 _) (v : Fin 2 →o Fin 3 × Fin 2 × Fin 2) :
    IsPrismClass H (prismPoint (v 0)) (prismPoint (v 1))
      ((cornerHom C 0 0 1 0).app ((hoFunctor.map s).toFunctor.obj (hoObj (arrowsObj H v)))) := by
  change IsPrismClass H _ _ ((cornerHom C 0 0 1 0).app (hoObj (s.app _ (arrowsObj H v))))
  rw [cornerHom_app _ 0 0 1 0]
  refine IsPrismClass.conj ?_ _ _
  refine isPrismClass_of_edge ((cofiberShapeEdge 0 0 1 0).map _)
    (prismEdge (v.monotone (Fin.zero_le 1))) ?_
  have h : homVertexEquiv _ C (topLeftEdge ≫ homOfVertex (s.app _ (arrowsObj H v)).1) =
      arrowsObj H v := by
    rw [← pre_app_homVertexEquiv]
    refine Eq.trans ?_ (congrArg (fun f => f.app _ (arrowsObj H v)) hs)
    exact congrArg ((MonoidalClosed.pre topLeftEdge).app C |>.app _)
      ((homVertexEquiv _ C).apply_symm_apply _)
  replace h := ((Equiv.eq_symm_apply _).2 h).trans (homOfVertex_arrowsObj H v)
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv h).trans ?_)
  · rw [SSet.yonedaEquiv_comp, Edge.map_edge]
    exact congrArg ((homOfVertex _).app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine congrArg (fun v => H.app _ (prismSimplex v)) (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl

/-- The second map of the triangle of a first arrow of the family is its class. -/
theorem isPrismClass_mor₂ (hs : s ≫ firstArrow C = 𝟙 _) (t : Fin 2) :
    IsPrismClass (arrowRectangles s m) (prismPoint (1, 0, t)) (prismPoint (1, 1, t))
      ((cornerHom C 1 0 1 1).app
        ((hoFunctor.map s).toFunctor.obj
          (hoObj (arrowsObj (arrowRectangles s m) (topArrow t))))) := by
  change IsPrismClass _ _ _
    ((cornerHom C 1 0 1 1).app (hoObj (s.app _ (arrowsObj (arrowRectangles s m) (topArrow t)))))
  rw [cornerHom_app _ 1 0 1 1]
  refine IsPrismClass.conj ?_ _ _
  refine isPrismClass_of_edge ((cofiberShapeEdge 1 0 1 1).map _)
    (prismEdge (P := (1, 0, t)) (Q := (1, 1, t)) ⟨le_rfl, Fin.zero_le _, le_rfl⟩) ?_
  rw [Edge.map_edge, homOfVertex_section_topArrow hs, NatTrans.comp_app_apply]
  refine congrArg ((arrowRectangles s m).app _) (Prod.ext (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

omit [Quasicategory C] in
/-- The map of cofibres of the map of arrows is its class. -/
theorem isPrismClass_hom₃ (hs : s ≫ firstArrow C = 𝟙 _) (h₀ : topArrow 0 0 ≤ topArrow 1 0)
    (h₁ : topArrow 0 1 ≤ topArrow 1 1) :
    IsPrismClass (arrowRectangles s m) (prismPoint (1, 1, 0)) (prismPoint (1, 1, 1))
      ((cornerFunctor C 1 1).map
        ((hoFunctor.map s).toFunctor.map (arrowsMap (arrowRectangles s m) h₀ h₁))) := by
  refine isPrismClass_of_edge (((arrowsEdge _ h₀ h₁).map s).map (rectangleCorner C 1 1))
    (prismEdge (P := (1, 1, 0)) (Q := (1, 1, 1)) (by decide)) ?_
  rw [Edge.map_edge, Edge.map_edge, arrowsEdge_topArrow hs, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp, Category.assoc, rectangleCorner, ← Category.assoc s,
    ← Category.assoc m, comp_evalAt, SSet.yonedaEquiv_comp]
  refine congrArg ((arrowRectangles s m).app _) ((congrArg SSet.yonedaEquiv
    (eq_yonedaEquiv_symm_prismSimplex (prismPair (1, 1, 0) (1, 1, 1)) fun i => ?_)).trans
      (Equiv.apply_symm_apply _ _))
  fin_cases i <;>
    exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- **The comparison of the target arrow is the map of arrows to the one below it.** -/
theorem exists_arrowShiftNat_arrowsObj (hs : s ≫ firstArrow C = 𝟙 _)
    (h₀ : topArrow 1 0 ≤ lowerArrow 1 0) (h₁ : topArrow 1 1 ≤ lowerArrow 1 1) :
    ∃ e : (hoFunctor.map (bottomArrow s)).toFunctor.obj
        (hoObj (arrowsObj (arrowRectangles s m) (topArrow 1))) =
          hoObj (arrowsObj (arrowRectangles s m) (lowerArrow 1)),
      (arrowShiftNat hs).app _ ≫ eqToHom e = arrowsMap (arrowRectangles s m) h₀ h₁ := by
  let x := arrowsObj (arrowRectangles s m) (topArrow 1)
  let c := MapEdge.component (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift x
  have he : c.edge = (arrowsEdge (arrowRectangles s m) h₀ h₁).edge := by
    rw [arrowsEdge_edge]
    refine congrArg SSet.yonedaEquiv ((MonoidalClosed.eq_curry_iff _ _).2 ?_)
    rw [uncurry_lift_arrowShift, homOfVertex_section_topArrow hs, ← Category.assoc]
    refine congrArg (· ≫ arrowRectangles s m)
      (rectanglePrism_hom_ext fun (⟨p, q⟩ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) => ?_)
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
    fin_cases i <;> fin_cases j <;>
      exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  have hy : (bottomArrow s).app _ x = arrowsObj (arrowRectangles s m) (lowerArrow 1) :=
    c.tgt_eq.symm.trans ((congrArg (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) he).trans
      (arrowsEdge _ h₀ h₁).tgt_eq)
  refine ⟨congrArg hoObj hy, ?_⟩
  rw [arrowShiftNat_app]
  refine (congrArg (· ≫ eqToHom (congrArg hoObj hy))
    (homMk_eq_conj_of_edge_eq c (arrowsEdge _ h₀ h₁) he rfl hy)).trans ?_
  exact (conj_eqToHom_comp _ _ _ _).trans (Category.id_comp _)

end InfinityCat
