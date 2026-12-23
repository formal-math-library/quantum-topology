import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Pullback squares and pushout squares under reversal of simplices

Reversing the simplices of a square and exchanging its two coordinates keeps the lower left
corner and exchanges the upper left corner with the lower right one.  This turns pullback squares
of a quasicategory into pushout squares of the opposite quasicategory, and conversely.

## Main definitions and results

* `InfinityCat.opSquare`: the reversed square.
* `InfinityCat.isPullbackSquare_iff_opSquare`, `InfinityCat.isPushoutSquare_iff_opSquare`:
  duality of pullback and pushout squares.
* `InfinityCat.isZeroVertex_op_iff`: zero vertices of the opposite.
* `InfinityCat.isColimitCocone_whiskerRight_iff`: colimit cocones under isomorphisms of shapes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- A pair of simplices of the opposites is a simplex of the opposite of the product. -/
def opPair (A B : SSet.{u}) : A.op ⊗ B.op ⟶ (A ⊗ B).op where
  app _ := ↾fun x => opObjEquiv.symm (opObjEquiv x.1, opObjEquiv x.2)
  naturality _ _ _ := rfl

theorem inv_prodComparison_opFunctor_eq_opPair (A B : SSet.{u}) :
    inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} A B) = opPair A B := by
  apply IsIso.inv_eq_of_hom_inv_id
  ext d x
  rfl

variable {K X : SSet.{u}} {p : K ⟶ X}

theorem coconeCylinder_coneOpIso (c : (coneSpace p) _⦋0⦌) :
    coconeCylinder ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
      K.op ◁ (stdSimplexOpIso 1).inv ≫ opPair K Δ[1] ≫ opFunctor.map (coneCylinder c) := by
  have h0 : SSet.yonedaEquiv.symm ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) ≫
      pullback.fst _ _ = (stdSimplexOpIso 0).inv ≫
        opFunctor.map (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _) ≫ (legsOpIso K X).hom := by
    refine SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans (congrArg
      ((pullback.fst _ _ : coconeSpace (opFunctor.map p) ⟶ _).app _)
      (Equiv.apply_symm_apply _ _))).trans ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (coneOpIso_hom_fst K p) (op ⦋0⦌))
      (opObjEquiv.symm c)).trans (Eq.symm ?_)
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine congrArg (fun v => (legsOpIso K X).hom.app _ ((opFunctor.map (pullback.fst _ _ :
      coneSpace p ⟶ _)).app _ (opObjEquiv.symm v))) ?_
    exact (congrArg (fun φ => (coneSpace p).map φ c) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 ⦋0⦌)))).trans
        ((coneSpace p).map_id_apply _ c)
  have h1 : ∀ {A B W : SSet.{u}} (g : B ⟶ (ihom A).obj W),
      MonoidalClosed.uncurry (opFunctor.map g ≫ (expComparison opFunctor.{u} A).natTrans.app W) =
        opPair A B ≫ opFunctor.map (MonoidalClosed.uncurry g) := by
    intro A B W g
    have h := opFunctor_map_curry_comp_expComparison (MonoidalClosed.uncurry g)
    rw [MonoidalClosed.curry_uncurry, inv_prodComparison_opFunctor_eq_opPair] at h
    exact (congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _)
  let g := SSet.yonedaEquiv.symm c ≫ pullback.fst _ _
  have hg : MonoidalClosed.uncurry ((stdSimplexOpIso 0).inv ≫ opFunctor.map g ≫
      (legsOpIso K X).hom) = K.op ◁ (stdSimplexOpIso 0).inv ≫ opPair K Δ[0] ≫
        opFunctor.map (MonoidalClosed.uncurry g) ≫ (pathOpIso X).hom := by
    refine (MonoidalClosed.uncurry_natural_left _ _).trans (congrArg (_ ≫ ·) ?_)
    refine ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm).trans
      (MonoidalClosed.uncurry_natural_right _ _)).trans ?_
    exact (congrArg (· ≫ (pathOpIso X).hom) (h1 g)).trans (Category.assoc _ _ _)
  have hg' : MonoidalClosed.uncurry (opFunctor.map (MonoidalClosed.uncurry g) ≫
      (pathOpIso X).hom) = (stdSimplexOpIso 1).inv ▷ _ ≫ opPair Δ[1] _ ≫
        opFunctor.map (MonoidalClosed.uncurry (MonoidalClosed.uncurry g)) := by
    refine ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm).trans
      (uncurry_comp_pre _ _)).trans ?_
    exact congrArg (_ ≫ ·) (h1 _)
  refine (congrArg (fun t => lift _ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry t))
    h0).trans ?_
  refine (congrArg (fun t => lift _ _ ≫ MonoidalClosed.uncurry t) hg).trans ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  refine (congrArg (fun t => lift _ _ ≫ Δ[1] ◁ _ ≫ Δ[1] ◁ _ ≫ t) hg').trans ?_
  ext d ⟨k, t⟩
  rfl

variable {K' : SSet.{u}}

/-- Reindexing a slice along a map of shapes. -/
noncomputable def altSliceReindex (j : K' ⟶ K) (q : K ⟶ X) :
    altSlice q ⟶ altSlice (j ≫ q) where
  app n := ↾fun s => ⟨⟨(j ▷ SSet.stdSimplex.obj n.unop) ▷ Δ[1] ≫ s.1.1, s.1.2⟩, by
    constructor
    · rw [ι₀_comp_assoc, s.2.1, whiskerRight_fst_assoc]
    · rw [ι₁_comp_assoc, s.2.2, whiskerRight_snd_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ rfl)
    ext d x
    rfl

theorem isIso_altSliceReindex (e : K' ≅ K) (q : K ⟶ X) : IsIso (altSliceReindex e.hom q) := by
  have : ∀ n, IsIso ((altSliceReindex e.hom q).app n) := fun n => by
    rw [isIso_iff_bijective]
    have hj : IsIso ((e.hom ▷ SSet.stdSimplex.obj n.unop) ▷ (Δ[1] : SSet.{u})) := inferInstance
    refine ⟨fun s s' h => ?_, fun s => ?_⟩
    · have h₁ := congrArg (fun t => t.1.1) h
      have h₂ := congrArg (fun t => t.1.2) h
      exact Subtype.ext (Prod.ext ((cancel_epi _).1 h₁) h₂)
    · refine ⟨⟨⟨inv ((e.hom ▷ SSet.stdSimplex.obj n.unop) ▷ Δ[1]) ≫ s.1.1, s.1.2⟩, ?_, ?_⟩,
        Subtype.ext (Prod.ext (IsIso.hom_inv_id_assoc _ _) rfl)⟩
      · refine (cancel_epi (e.hom ▷ SSet.stdSimplex.obj n.unop)).1 ?_
        rw [← ι₀_comp_assoc, IsIso.hom_inv_id_assoc, s.2.1, whiskerRight_fst_assoc]
      · refine (cancel_epi (e.hom ▷ SSet.stdSimplex.obj n.unop)).1 ?_
        rw [← ι₁_comp_assoc, IsIso.hom_inv_id_assoc, s.2.2, whiskerRight_snd_assoc]
  exact NatIso.isIso_of_isIso_app _

/-- **Colimit cocones are invariant under isomorphisms of shapes.** -/
theorem isColimitCocone_whiskerRight_iff (e : K' ≅ K) (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌)
    (hx : ι₁ ≫ h = const x) :
    IsColimitCocone (e.hom ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x := by
  have := isIso_altSliceReindex e (ι₀ ≫ h)
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := e.hom ≫ ι₀ ≫ h) _ x
    (ι₀_comp_assoc _ _) (by rw [ι₁_comp_assoc, hx, comp_const]),
    isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx,
    ← isStronglyInitial_app_iff_of_isIso (altSliceReindex e.hom (ι₀ ≫ h))]
  refine iff_of_eq (congrArg IsStronglyInitial (Subtype.ext (Prod.ext ?_ rfl)))
  ext d y
  rfl

/-- The reversal of the interval. -/
abbrev intervalReverse : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op :=
  (stdSimplexOpIso 1).inv

/-- The square reversed, its coordinates exchanged: the corner `(i, j)` reads the corner
`(1 - j, 1 - i)`. -/
def opSquare (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X.op :=
  lift (snd _ _ ≫ intervalReverse) (fst _ _ ≫ intervalReverse) ≫ opPair _ _ ≫ opFunctor.map z

/-- The corners of a reversed square. -/
theorem opSquare_app_vertex (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) (i j : Fin 2) :
    (opSquare z).app _ (unitSquareVertex i j) =
      opObjEquiv.symm (z.app _ (unitSquareVertex j.rev i.rev)) := by
  refine congrArg (fun v => opObjEquiv.symm (z.app (op ⦋0⦌) v)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The pushout square of the opposite of the cospan. -/
theorem isPushout_op_cospan :
    IsPushout (opFunctor.map (SSet.stdSimplex.{u}.δ (0 : Fin 2)))
      (opFunctor.map (SSet.stdSimplex.{u}.δ (0 : Fin 2)))
      (opFunctor.map horn₂₂.ι₀₂) (opFunctor.map horn₂₂.ι₁₂) :=
  horn₂₂.isPushout.{u}.map opFunctor.{u}

/-- The reversal exchanges the ends of the interval. -/
theorem δ_comp_intervalReverse :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ intervalReverse =
      (stdSimplexOpIso 0).inv ≫ opFunctor.map (SSet.stdSimplex.{u}.δ (0 : Fin 2)) := by
  refine SSet.yonedaEquiv.injective ?_
  refine congrArg opObjEquiv.symm (SSet.stdSimplex.ext _ _ fun l => ?_)
  obtain rfl := Subsingleton.elim (α := Fin 1) l 0
  rfl

/-- The reversal of the interval exchanges its ends, from the opposite. -/
theorem opFunctor_map_δ_comp_stdSimplexOpIso :
    opFunctor.map (SSet.stdSimplex.{u}.δ (0 : Fin 2)) ≫ (stdSimplexOpIso 1).hom =
      (stdSimplexOpIso 0).hom ≫ SSet.stdSimplex.{u}.δ (1 : Fin 2) := by
  ext d x
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  change ((0 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom (opObjEquiv x) l.rev)).rev =
    (1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom (opObjEquiv x) l.rev).rev
  exact (by decide : ∀ a : Fin 1, ((0 : Fin 2).succAbove a).rev = (1 : Fin 2).succAbove a.rev) _

/-- The span is the opposite of the cospan. -/
def spanOpIso : (Λ[2, 0] : SSet.{u}) ≅ opFunctor.obj (Λ[2, 2] : SSet.{u}) where
  hom := horn₂₀.isPushout.desc (intervalReverse ≫ opFunctor.map horn₂₂.ι₀₂)
    (intervalReverse ≫ opFunctor.map horn₂₂.ι₁₂) (by
      rw [← Category.assoc, ← Category.assoc, δ_comp_intervalReverse, Category.assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) isPushout_op_cospan.w)
  inv := isPushout_op_cospan.desc ((stdSimplexOpIso 1).hom ≫ horn₂₀.ι₀₁)
    ((stdSimplexOpIso 1).hom ≫ horn₂₀.ι₀₂) (by
      rw [← Category.assoc, ← Category.assoc]
      simp only [opFunctor_map_δ_comp_stdSimplexOpIso, Category.assoc]
      exact congrArg (_ ≫ ·) horn₂₀.isPushout.w)
  hom_inv_id := horn₂₀.isPushout.hom_ext
    (by
      rw [IsPushout.inl_desc_assoc, Category.assoc, IsPushout.inl_desc, Category.comp_id]
      exact Iso.inv_hom_id_assoc _ _)
    (by
      rw [IsPushout.inr_desc_assoc, Category.assoc, IsPushout.inr_desc, Category.comp_id]
      exact Iso.inv_hom_id_assoc _ _)
  inv_hom_id := isPushout_op_cospan.hom_ext
    (by
      rw [IsPushout.inl_desc_assoc, Category.assoc, IsPushout.inl_desc, Category.comp_id]
      exact Iso.hom_inv_id_assoc _ _)
    (by
      rw [IsPushout.inr_desc_assoc, Category.assoc, IsPushout.inr_desc, Category.comp_id]
      exact Iso.hom_inv_id_assoc _ _)

/-- A reversed cylinder, read along an arm. -/
theorem whiskerRight_intervalReverse_comp {L : SSet.{u}} (f : Δ[1] ⟶ L) (φ : L ⊗ Δ[1] ⟶ X) :
    (intervalReverse ≫ opFunctor.map f) ▷ Δ[1] ≫
        L.op ◁ intervalReverse ≫ opPair _ _ ≫ opFunctor.map φ =
      lift (fst _ _ ≫ intervalReverse) (snd _ _ ≫ intervalReverse) ≫ opPair _ _ ≫
        opFunctor.map (f ▷ Δ[1] ≫ φ) := by
  ext d x
  rfl

/-- A reversed larger coordinate is the smaller of the reversed coordinates. -/
theorem rev_max (a b : Fin 2) : (max a b).rev = min a.rev b.rev :=
  (by decide : ∀ a b : Fin 2, (max a b).rev = min a.rev b.rev) a b

/-- The collapse of the span is the reversed collapse of the cospan. -/
theorem spanCollapse_comp_opSquare (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    spanCollapse ≫ opSquare z = spanOpIso.hom ▷ Δ[1] ≫
      (Λ[2, 2] : SSet.{u}).op ◁ intervalReverse ≫ opPair _ _ ≫
        opFunctor.map (cospanCollapse ≫ z) := by
  refine (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ opSquare z) ι₀₁_spanCollapse)).trans
      (Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _))
    refine Eq.trans ?_ ((congrArg (fun φ => φ ▷ (Δ[1] : SSet.{u}) ≫ _)
      (horn₂₀.isPushout.inl_desc _ _ _))).symm
    rw [whiskerRight_intervalReverse_comp]
    refine Eq.trans ?_ (congrArg (fun φ => lift _ _ ≫ opPair _ _ ≫ opFunctor.map (φ : _ ⟶ _))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) ι₀₂_cospanCollapse))).symm
    ext d ⟨s, t⟩
    refine congrArg (fun v => opObjEquiv.symm (z.app _ v)) (Prod.ext ?_ ?_)
    · rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      change (max (SSet.stdSimplex.asOrderHom s l.rev) (SSet.stdSimplex.asOrderHom t l.rev)).rev =
        min (SSet.stdSimplex.asOrderHom s l.rev).rev (SSet.stdSimplex.asOrderHom t l.rev).rev
      exact rev_max _ _
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ opSquare z) ι₀₂_spanCollapse)).trans
      (Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _))
    refine Eq.trans ?_ ((congrArg (fun φ => φ ▷ (Δ[1] : SSet.{u}) ≫ _)
      (horn₂₀.isPushout.inr_desc _ _ _))).symm
    rw [whiskerRight_intervalReverse_comp]
    refine Eq.trans ?_ (congrArg (fun φ => lift _ _ ≫ opPair _ _ ≫ opFunctor.map (φ : _ ⟶ _))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) ι₁₂_cospanCollapse))).symm
    ext d ⟨s, t⟩
    refine congrArg (fun v => opObjEquiv.symm (z.app _ v)) (Prod.ext ?_ ?_)
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      change (max (SSet.stdSimplex.asOrderHom s l.rev) (SSet.stdSimplex.asOrderHom t l.rev)).rev =
        min (SSet.stdSimplex.asOrderHom s l.rev).rev (SSet.stdSimplex.asOrderHom t l.rev).rev
      exact rev_max _ _
    · rfl

variable [Quasicategory X]

/-- A cone on the cospan is a limit exactly when its reversal, read on the span, is a colimit
cocone. -/
theorem isLimitCone_iff_spanOpIso {q : (Λ[2, 2] : SSet.{u}) ⟶ X} (c : (coneSpace q) _⦋0⦌) :
    IsLimitCone c ↔ IsColimitCocone (spanOpIso.hom ▷ Δ[1] ≫
      (Λ[2, 2] : SSet.{u}).op ◁ intervalReverse ≫ opPair _ _ ≫ opFunctor.map (coneCylinder c))
        (opObjEquiv.symm (coneApex c)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have hapex : coconeApex ((coneOpIso _ q).hom.app _ (opObjEquiv.symm c)) =
      (opObjEquiv.symm (coneApex c) : X.op _⦋0⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coneOpIso_hom_snd _ q) (op ⦋0⦌))
      (opObjEquiv.symm c)
  rw [isLimitCone_iff_isColimitCocone_coneOpIso, ← coconeCylinder_coneOpIso c, ← hapex]
  refine Iff.trans ?_
    (isColimitCocone_whiskerRight_iff spanOpIso _ _ (ι₁_coconeCylinder _)).symm
  exact ⟨isColimitCocone_of_sset, fun h => h.sset⟩

/-- **A square is a pullback square exactly when the reversed square is a pushout square.** -/
theorem isPullbackSquare_iff_opSquare (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map (opSquare z))
        ((unitSquareTriangle 1 0).map (opSquare z)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq (p := hornCospan _ _) (cospanCollapse ≫ z) _
    (ι₀_cospanCollapse_comp z) (ι₁_cospanCollapse_comp z)
  have h := isLimitCone_iff_spanOpIso c
  rw [hc, hx, ← spanCollapse_comp_opSquare z] at h
  have hv : (opObjEquiv.symm (z.app _ (unitSquareVertex 0 0)) : X.op _⦋0⦌) =
      (opSquare z).app _ (unitSquareVertex 1 1) := (opSquare_app_vertex z 1 1).symm
  rw [hv] at h
  refine Iff.trans (isPullbackSquare_iff_isFinalCone z) (Iff.trans ?_
    (Iff.trans h (isPushoutSquare_iff_isColimitCocone (opSquare z)).symm))
  rw [← hc, ← hx]
  exact (isLimitCone_iff_isFinalCone c).symm

omit [Quasicategory X] in
/-- A square reversed twice, read back in `X`, is the square. -/
theorem opSquare_opSquare (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    opSquare (opSquare z) ≫ opFunctorCompOpFunctorIso.hom.app X = z := by
  ext d ⟨s, t⟩
  refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
  · refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

/-- **A square is a pushout square exactly when the reversed square is a pullback square.** -/
theorem isPushoutSquare_iff_opSquare (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map (opSquare z))
        ((unitSquareTriangle 1 0).map (opSquare z)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory X.op.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare, isPushoutSquare_iff_isColimitCocone,
    isPushoutSquare_iff_isColimitCocone]
  let φ := opFunctorCompOpFunctorIso.hom.app X
  have hφ : trivialFibrations φ := MorphismProperty.rlp_of_isIso _ _
  refine Iff.trans ?_ (isColimitCocone_comp_iff_of_trivialFibration hφ
    (ι₁_spanCollapse_comp (opSquare (opSquare z))))
  have hz : opSquare (opSquare z) ≫ φ = z := opSquare_opSquare z
  refine iff_of_eq (congrArg₂ IsColimitCocone ?_ ?_)
  · exact (congrArg (spanCollapse ≫ ·) hz).symm.trans (Category.assoc _ _ _).symm
  · exact (congrArg (fun w => w.app _ (unitSquareVertex 1 1)) hz).symm

omit [Quasicategory X] in
/-- A vertex is initial exactly when it is terminal in the opposite. -/
theorem isHomInitial_iff_isHomTerminal_op (v : X _⦋0⦌) :
    IsHomInitial X v ↔ IsHomTerminal X.op (opObjEquiv.symm v) := by
  rw [isHomTerminal_iff_isHomInitial_op X.op]
  exact ⟨fun h => isHomInitial_map_of_iso (opFunctorCompOpFunctorIso.app X).symm h,
    fun h => isHomInitial_map_of_iso (opFunctorCompOpFunctorIso.app X) h⟩

omit [Quasicategory X] in
/-- Zero vertices are zero vertices of the opposite. -/
theorem isZeroVertex_op_iff (v : X _⦋0⦌) :
    IsZeroVertex X.op (opObjEquiv.symm v) ↔ IsZeroVertex X v := by
  rw [IsZeroVertex, IsZeroVertex, ← isHomInitial_iff_isHomTerminal_op,
    ← isHomTerminal_iff_isHomInitial_op]
  exact and_comm

end InfinityCat
