import Canon.Lemmas.InfinityCat.Proofs.JoinSliceLimit

/-!
# Pullback squares as limit diagrams on the join of a point with a cospan

The join of a point with a cospan, the horn `Λ[2, 2]`, consists of two triangles with a common edge,
from the point to the end of the cospan: it is a square.  So a commutative square in an ∞-category
`X` is an object of the slice over its cospan.  It is a pullback square in the sense of Lurie if it
is terminal there.  This agrees with `SSet.IsPullbackSquare`, which asks for a limit among the
natural transformations to the cospan from constant diagrams.

## Main results

* `SSet.exists_sliceOver_hornCospan`: a square is an object of the slice over its cospan.
* `SSet.isPullbackSquare_iff_exists_sliceOver`: the comparison of pullback squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory FurtherNotions InfinityCat
open SSet.sliceUnder.JoinPos (unpos)

namespace SSet

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The square that an object of the slice over a diagram gives on an edge `e` of the shape.  Its
first half is the triangle on the join of the point with `e`, and its second half is degenerate on
the edge from the point to the end of `e`. -/
theorem squareTriangle_sliceOverCylinder (v : (sliceOver p) _⦋0⦌) (e : Δ[1] ⟶ K) :
    squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceOverCylinder v) 0 =
        JoinCones.overSimplex v (yonedaEquiv e) ∧
      squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceOverCylinder v) 1 =
        X.σ 0 (X.δ 1 (JoinCones.overSimplex v (yonedaEquiv e) : X _⦋2⦌)) := by
  have key : ∀ (i : Fin 2) (θ : ⦋2⦌ ⟶ ⦋1⦌),
      stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _) = stdSimplex.objEquiv.symm θ →
      squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceOverCylinder v) i = X.map
        (JoinCones.cutOver ⦋2⦌ (stdSimplex.asOrderHom.{u}
          (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _))) ≫
            (WithInitial.down (𝟙 (WithInitial.of ⦋0⦌) ⊗ₘ WithInitial.incl.map θ) :
              tensorObjOf ⦋0⦌ ⦋2⦌ ⟶ tensorObjOf ⦋0⦌ ⦋1⦌)).op
        (JoinCones.overSimplex v (yonedaEquiv e)) := by
    intro i θ hθ
    rw [squareTriangle_comp_square]
    have h : e.app _ (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _)) =
        K.map θ.op (yonedaEquiv e) := by
      rw [hθ]
      refine (congrArg (e.app (op ⦋2⦌)) ?_).trans
        (NatTrans.naturality_apply e θ.op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      exact congrArg stdSimplex.objEquiv.symm (Category.comp_id θ).symm
    refine (congrArg (fun a ↦ X.map _ (JoinCones.overSimplex v a)) h).trans ?_
    rw [JoinCones.overSimplex_map]
    exact (Functor.map_comp_apply X _ _ _).symm
  have cut : ∀ (t : Fin (⦋2⦌.len + 1) →o Fin 2) (θ : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3),
      (JoinCones.cutOver ⦋2⦌ t ≫
        (WithInitial.down (𝟙 (WithInitial.of ⦋0⦌) ⊗ₘ WithInitial.incl.map θ) :
          tensorObjOf ⦋0⦌ ⦋2⦌ ⟶ tensorObjOf ⦋0⦌ ⦋1⦌)).toOrderHom i =
        unpos 0 1 (if t i = 0 then Sum.inlₗ 0 else Sum.inrₗ (θ.toOrderHom i)) := by
    intro t θ i
    refine (sliceUnder.tensorHom_toOrderHom_unpos (𝟙 (WithInitial.of ⦋0⦌))
      (WithInitial.incl.map θ) (if t i = 0 then Sum.inlₗ 0 else Sum.inrₗ i)).trans ?_
    split_ifs <;> rfl
  constructor
  · refine (key 0 (SimplexCategory.σ 0) (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)).trans
      ((congrArg (fun φ : ⦋2⦌ ⟶ ⦋2⦌ ↦ X.map φ.op _) ?_).trans (X.map_id_apply _ _))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (cut _ _ i).trans ?_))
    fin_cases i <;> rfl
  · refine (key 1 (SimplexCategory.σ 1) (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)).trans
      ((congrArg (fun φ : ⦋2⦌ ⟶ ⦋2⦌ ↦ X.map φ.op _) ?_).trans
        (Functor.map_comp_apply X (SimplexCategory.δ 1).op (SimplexCategory.σ 0).op _))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (cut _ _ i).trans ?_))
    fin_cases i <;> rfl

/-- The simplicial set whose `m`-simplices are the maps `Δ[0] ⋆ Δ[m] ⟶ X`. -/
noncomputable def pointedSimplices (X : SSet.{u}) : SSet.{u} :=
  (inclusion ⋙ (curriedTensor _).obj (.of ⦋0⦌)).op ⋙ X.trivAugmentationPresheaf

/-- The restriction of a map `Δ[0] ⋆ Δ[m] ⟶ X` to `Δ[m]`. -/
noncomputable def pointedSimplices.face (X : SSet.{u}) : pointedSimplices X ⟶ X where
  app m := X.map (inr' ⦋0⦌ m.unop).op
  naturality m n θ := (X.map_comp _ _).symm.trans ((congrArg (fun φ ↦ X.map φ.op)
    (inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌) (x₂ := .of n.unop) (y₂ := .of m.unop)
      (𝟙 _) θ.unop)).trans (X.map_comp _ _))

/-- The restriction of a map `Δ[0] ⋆ Δ[m] ⟶ X` to the point. -/
noncomputable def pointedSimplices.vertex (X : SSet.{u}) :
    pointedSimplices X ⟶ (Functor.const _).obj (X _⦋0⦌) where
  app m := X.map (inl' ⦋0⦌ m.unop).op
  naturality m n θ := (X.map_comp _ _).symm.trans ((congrArg (fun φ ↦ X.map φ.op)
    (inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌) (x₂ := .of n.unop) (y₂ := .of m.unop)
      (𝟙 _) θ.unop)).trans (Category.comp_id _).symm)

/-- A compatible family of maps on the joins of the point with the simplices of `K` that extends `p`
and sends the point to `x` is an object of the slice over `p`. -/
theorem exists_sliceOver_eq (φ : K ⟶ pointedSimplices X) (x : X _⦋0⦌)
    (hx : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m), X.map (inl' ⦋0⦌ m.unop).op (φ.app m σ) = x)
    (hp : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m),
      X.map (inr' ⦋0⦌ m.unop).op (φ.app m σ) = p.app m σ) :
    ∃ c : (sliceOver p) _⦋0⦌, ∀ (m : SimplexCategory) (σ : K.obj (op m)),
      JoinCones.overSimplex c σ = φ.app (op m) σ := by
  refine ⟨⟨{
    app b := match b with
      | ⟨.of m⟩ => φ.app (op m)
      | ⟨.star⟩ => ↾fun _ ↦ x
    naturality b c f := ?_ }, ?_⟩, fun m σ ↦ rfl⟩
  · rcases b with ⟨b | b⟩ <;> rcases c with ⟨c | c⟩
    · exact φ.naturality f.unop.op
    · refine ConcreteCategory.hom_ext _ _ fun σ ↦ (hx (op b) σ).symm.trans ?_
      exact congrArg (fun g : ⦋0⦌ ⟶ tensorObjOf ⦋0⦌ b ↦ X.map g.op (φ.app (op b) σ))
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    · exact (show PEmpty from f.unop).elim
    · refine ConcreteCategory.hom_ext _ _ fun σ ↦ (X.map_id_apply _ x).symm.trans ?_
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op x) (Subsingleton.elim _ _)
  · rintro ⟨b | b⟩ σ
    · exact hp (op b) σ
    · exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

variable {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
  {f : Edge x y} {h : Edge x'' y}

/-- **A commutative square is an object of the slice over its cospan**: its two halves make up a map
on the join of a point with the cospan. -/
theorem exists_sliceOver_hornCospan (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    ∃ c : (sliceOver (hornCospan f g)) _⦋0⦌,
      JoinCones.overSimplex c (yonedaEquiv horn₂₂.ι₀₂) = τ₂.simplex ∧
      JoinCones.overSimplex c (yonedaEquiv horn₂₂.ι₁₂) = τ₁.simplex := by
  let s₁ : (pointedSimplices X) _⦋1⦌ := (τ₁.simplex : X _⦋2⦌)
  let s₂ : (pointedSimplices X) _⦋1⦌ := (τ₂.simplex : X _⦋2⦌)
  have hs₁ : (pointedSimplices X).δ 0 s₁ = h.edge := Eq.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₁.simplex) (by decide)) τ₁.d₁
  have hs₂ : (pointedSimplices X).δ 0 s₂ = h.edge := Eq.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₂.simplex) (by decide)) τ₂.d₁
  let φ : (Λ[2, 2] : SSet.{u}) ⟶ pointedSimplices X :=
    horn₂₂.isPushout.desc (yonedaEquiv.symm s₂) (yonedaEquiv.symm s₁) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hs₂, hs₁])
  have hφ₂ : horn₂₂.ι₀₂ ≫ φ = yonedaEquiv.symm s₂ := horn₂₂.isPushout.inl_desc _ _ _
  have hφ₁ : horn₂₂.ι₁₂ ≫ φ = yonedaEquiv.symm s₁ := horn₂₂.isPushout.inr_desc _ _ _
  have hface : φ ≫ pointedSimplices.face X = hornCospan f g := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hφ₂, hornCospan, horn₂₂.isPushout.inl_desc]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₂.simplex) (by decide)) τ₂.d₀
    · rw [← Category.assoc, hφ₁, hornCospan, horn₂₂.isPushout.inr_desc]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₁.simplex) (by decide)) τ₁.d₀
  have first {a b : X _⦋0⦌} {e : Edge x'' a} {e' : Edge a b} {k : Edge x'' b}
      (τ : Edge.CompStruct e e' k) : X.map (inl' ⦋0⦌ ⦋1⦌).op (τ.simplex : X _⦋2⦌) = x'' := by
    refine Eq.trans ?_ ((congrArg (X.δ 1) τ.d₁).trans k.src_eq)
    refine Eq.trans ?_ (Functor.map_comp_apply X (SimplexCategory.δ 1).op
      (SimplexCategory.δ 1).op τ.simplex)
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ.simplex) (by decide)
  have hvertex : φ ≫ pointedSimplices.vertex X =
      { app m := ↾fun _ ↦ x'', naturality _ _ _ := rfl } := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hφ₂]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact first τ₂
    · rw [← Category.assoc, hφ₁]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact first τ₁
  obtain ⟨c, hc⟩ := exists_sliceOver_eq (p := hornCospan f g) φ x''
    (fun m σ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hvertex m) σ)
    (fun m σ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hface m) σ)
  refine ⟨c, (hc _ _).trans ((yonedaEquiv_comp _ _).symm.trans ?_),
    (hc _ _).trans ((yonedaEquiv_comp _ _).symm.trans ?_)⟩
  · rw [hφ₂, Equiv.apply_symm_apply]
  · rw [hφ₁, Equiv.apply_symm_apply]

/-- **Pullback squares are the squares that are terminal in the slice over their cospan.**  For an
∞-category `X`, a commutative square with the halves `τ₁` and `τ₂` is a pullback square if and only
if it is a limit diagram: the map `c` on the join of a point with the cospan, whose values on the
joins of the point with the two edges are the two halves, is a terminal object of the slice of `X`
over the cospan. -/
theorem isPullbackSquare_iff_exists_sliceOver [Quasicategory X] (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) :
    IsPullbackSquare τ₁ τ₂ ↔ ∃ c : (sliceOver (hornCospan f g)) _⦋0⦌,
      JoinCones.overSimplex c (yonedaEquiv horn₂₂.ι₀₂) = τ₂.simplex ∧
      JoinCones.overSimplex c (yonedaEquiv horn₂₂.ι₁₂) = τ₁.simplex ∧
      IsHomTerminal (sliceOver (hornCospan f g)) c := by
  have key (v : (sliceOver (hornCospan f g)) _⦋0⦌)
      (h₂ : JoinCones.overSimplex v (yonedaEquiv horn₂₂.ι₀₂) = τ₂.simplex)
      (h₁ : JoinCones.overSimplex v (yonedaEquiv horn₂₂.ι₁₂) = τ₁.simplex) :
      ∃ c : (coneSpace (hornCospan f g)) _⦋0⦌, (IsHomTerminal _ v ↔ IsLimitCone c) ∧
        squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = τ₂.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₀₂) 1 = X.σ 0 h.edge ∧
        squareTriangle (coneSquare c horn₂₂.ι₁₂) 0 = τ₁.simplex ∧
        squareTriangle (coneSquare c horn₂₂.ι₁₂) 1 = X.σ 0 h.edge := by
    obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq _ _ (JoinCones.ι₀_sliceOverCylinder v)
      (JoinCones.ι₁_sliceOverCylinder v)
    obtain ⟨a₀, a₁⟩ := squareTriangle_sliceOverCylinder v horn₂₂.ι₀₂
    obtain ⟨b₀, b₁⟩ := squareTriangle_sliceOverCylinder v horn₂₂.ι₁₂
    refine ⟨c, isHomTerminal_sliceOver_iff_isLimitCone v c hc hx, ?_⟩
    simp only [coneSquare_eq_cylinder, hc]
    exact ⟨a₀.trans h₂, a₁.trans (congrArg (X.σ 0) ((congrArg (X.δ 1) h₂).trans τ₂.d₁)),
      b₀.trans h₁, b₁.trans (congrArg (X.σ 0) ((congrArg (X.δ 1) h₁).trans τ₁.d₁))⟩
  constructor
  · rintro ⟨c', e₁, e₂, e₃, e₄, hc'⟩
    obtain ⟨v, h₂, h₁⟩ := exists_sliceOver_hornCospan τ₁ τ₂
    obtain ⟨c, hvc, a₁, a₂, a₃, a₄⟩ := key v h₂ h₁
    refine ⟨v, h₂, h₁, hvc.2 ?_⟩
    rw [coneSquare_eq_cylinder] at e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄
    have he : coneCylinder c' = coneCylinder c := by
      refine cospanCylinder_hom_ext (squareTriangle_hom_ext fun i ↦ ?_)
        (squareTriangle_hom_ext fun i ↦ ?_) <;> fin_cases i
      exacts [e₁.trans a₁.symm, e₂.trans a₂.symm, e₃.trans a₃.symm, e₄.trans a₄.symm]
    have hx : coneApex c' = coneApex c := by
      have hk := congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⟶ X ↦ φ.app _
        (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))) ((ι₀_coneCylinder c').symm.trans
          ((congrArg (ι₀ ≫ ·) he).trans (ι₀_coneCylinder c)))
      exact (const_app_vertex _ _).symm.trans (hk.trans (const_app_vertex _ _))
    rwa [isLimitCone_iff_isFinalCone, ← he, ← hx, ← isLimitCone_iff_isFinalCone]
  · rintro ⟨v, h₂, h₁, hv⟩
    obtain ⟨c, hvc, h⟩ := key v h₂ h₁
    exact ⟨c, h.1, h.2.1, h.2.2.1, h.2.2.2, hvc.1 hv⟩

end SSet
