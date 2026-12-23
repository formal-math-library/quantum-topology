import Canon.AlgebraicTopology.SimplicialSet.Cone
import Canon.Lemmas.Checks.InfinityCat.Proofs.ColimitJoinSlice
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.FurtherNotions.JoinCones

/-!
# Pushout squares as colimit diagrams on the join of a span with a point

The join of a span, the horn `Λ[2, 0]`, with a point consists of two triangles with a common edge,
from the start of the span to the point: it is a square.  So a commutative square in an ∞-category
`X` is an object of the slice under its span, and it is a pushout square in the sense of Lurie if it
is initial there.  This agrees with `SSet.IsPushoutSquare`, which asks for a colimit among the
natural transformations from the span to constant diagrams.

## Main results

* `SSet.exists_sliceUnder_hornSpan`: a square is an object of the slice under its span.
* `SSet.isPushoutSquare_iff_exists_sliceUnder`: the comparison of pushout squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory FurtherNotions InfinityCat ComparisonTheorems.ColimitSlice
open SSet.sliceUnder.JoinPos (unpos)

namespace SSet

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The square that an object of the slice under a diagram gives on an edge `e` of the shape.  Its
second half is the triangle on the join of `e` with the point, and its first half is degenerate on
the edge from the start of `e` to the point. -/
theorem squareTriangle_sliceUnderCylinder (v : (sliceUnder p) _⦋0⦌) (e : Δ[1] ⟶ K) :
    squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceUnderCylinder v) 1 =
        JoinCones.underSimplex v (yonedaEquiv e) ∧
      squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceUnderCylinder v) 0 =
        X.σ 1 (X.δ 1 (JoinCones.underSimplex v (yonedaEquiv e) : X _⦋2⦌)) := by
  have key : ∀ (i : Fin 2) (θ : ⦋2⦌ ⟶ ⦋1⦌),
      stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _) = stdSimplex.objEquiv.symm θ →
      squareTriangle (squareTransposition ≫ e ▷ Δ[1] ≫ JoinCones.sliceUnderCylinder v) i = X.map
        (JoinCones.cutUnder ⦋2⦌ (stdSimplex.asOrderHom.{u}
          (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _))) ≫
            (WithInitial.down (WithInitial.incl.map θ ⊗ₘ 𝟙 (WithInitial.of ⦋0⦌)) :
              tensorObjOf ⦋2⦌ ⦋0⦌ ⟶ tensorObjOf ⦋1⦌ ⦋0⦌)).op
        (JoinCones.underSimplex v (yonedaEquiv e)) := by
    intro i θ hθ
    rw [squareTriangle_comp_square]
    have h : e.app _ (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _)) =
        K.map θ.op (yonedaEquiv e) := by
      rw [hθ]
      refine (congrArg (e.app (op ⦋2⦌)) ?_).trans
        (NatTrans.naturality_apply e θ.op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      exact congrArg stdSimplex.objEquiv.symm (Category.comp_id θ).symm
    refine (congrArg (fun a ↦ X.map _ (JoinCones.underSimplex v a)) h).trans ?_
    rw [JoinCones.underSimplex_map]
    exact (Functor.map_comp_apply X _ _ _).symm
  have cut : ∀ (t : Fin (⦋2⦌.len + 1) →o Fin 2) (θ : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3),
      (JoinCones.cutUnder ⦋2⦌ t ≫
        (WithInitial.down (WithInitial.incl.map θ ⊗ₘ 𝟙 (WithInitial.of ⦋0⦌)) :
          tensorObjOf ⦋2⦌ ⦋0⦌ ⟶ tensorObjOf ⦋1⦌ ⦋0⦌)).toOrderHom i =
        unpos 1 0 (if t i = 0 then Sum.inlₗ (θ.toOrderHom i) else Sum.inrₗ 0) := by
    intro t θ i
    refine (sliceUnder.tensorHom_toOrderHom_unpos (WithInitial.incl.map θ)
      (𝟙 (WithInitial.of ⦋0⦌)) (if t i = 0 then Sum.inlₗ i else Sum.inrₗ 0)).trans ?_
    split_ifs <;> rfl
  constructor
  · refine (key 1 (SimplexCategory.σ 1) (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)).trans
      ((congrArg (fun φ : ⦋2⦌ ⟶ ⦋2⦌ ↦ X.map φ.op _) ?_).trans (X.map_id_apply _ _))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (cut _ _ i).trans ?_))
    fin_cases i <;> rfl
  · refine (key 0 (SimplexCategory.σ 0) (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)).trans
      ((congrArg (fun φ : ⦋2⦌ ⟶ ⦋2⦌ ↦ X.map φ.op _) ?_).trans
        (Functor.map_comp_apply X (SimplexCategory.δ 1).op (SimplexCategory.σ 1).op _))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (cut _ _ i).trans ?_))
    fin_cases i <;> rfl

/-- The cylinder of an object of the slice under a diagram, in its two forms. -/
theorem sliceUnderCylinder_eq_cylinder (v : (sliceUnder p) _⦋0⦌) :
    fst K Δ[0] ▷ Δ[1] ≫ JoinCones.sliceUnderCylinder v = cylinder v := by
  ext m z
  refine congrArg (fun φ : m.unop ⟶ tensorObjOf m.unop ⦋0⦌ ↦ X.map φ.op
    (JoinCones.underSimplex v z.1.1)) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ (apply_ite (unpos m.unop.len 0) _ _ _).trans ?_)))
  exact ite_congr rfl (fun _ ↦ (sliceUnder.inl'_toOrderHom m.unop ⦋0⦌ i).symm) fun _ ↦
    (congrArg (unpos m.unop.len 0) (congrArg Sum.inrₗ (Subsingleton.elim (α := Fin 1) _ _))).trans
      (sliceUnder.inr'_toOrderHom m.unop ⦋0⦌ _).symm

/-- The simplicial set whose `m`-simplices are the maps `Δ[m] ⋆ Δ[0] ⟶ X`. -/
noncomputable def conedSimplices (X : SSet.{u}) : SSet.{u} :=
  (inclusion ⋙ (curriedTensor _).flip.obj (.of ⦋0⦌)).op ⋙ X.trivAugmentationPresheaf

/-- The restriction of a map `Δ[m] ⋆ Δ[0] ⟶ X` to `Δ[m]`. -/
noncomputable def conedSimplices.face (X : SSet.{u}) : conedSimplices X ⟶ X where
  app m := X.map (inl' m.unop ⦋0⦌).op
  naturality m n θ := (X.map_comp _ _).symm.trans ((congrArg (fun φ ↦ X.map φ.op)
    (inl_comp_tensorHom (x₁ := .of n.unop) (y₁ := .of m.unop) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌)
      θ.unop (𝟙 _))).trans (X.map_comp _ _))

/-- The restriction of a map `Δ[m] ⋆ Δ[0] ⟶ X` to the point. -/
noncomputable def conedSimplices.vertex (X : SSet.{u}) :
    conedSimplices X ⟶ (Functor.const _).obj (X _⦋0⦌) where
  app m := X.map (inr' m.unop ⦋0⦌).op
  naturality m n θ := (X.map_comp _ _).symm.trans ((congrArg (fun φ ↦ X.map φ.op)
    (inr_comp_tensorHom (x₁ := .of n.unop) (y₁ := .of m.unop) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌)
      θ.unop (𝟙 _))).trans (Category.comp_id _).symm)

/-- A compatible family of maps on the joins of the simplices of `K` with the point that extends `p`
and sends the point to `x` is an object of the slice under `p`. -/
theorem exists_sliceUnder_eq (φ : K ⟶ conedSimplices X) (x : X _⦋0⦌)
    (hx : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m), X.map (inr' m.unop ⦋0⦌).op (φ.app m σ) = x)
    (hp : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m),
      X.map (inl' m.unop ⦋0⦌).op (φ.app m σ) = p.app m σ) :
    ∃ c : (sliceUnder p) _⦋0⦌, ∀ (m : SimplexCategory) (σ : K.obj (op m)),
      JoinCones.underSimplex c σ = φ.app (op m) σ := by
  refine ⟨⟨{
    app b := match b with
      | ⟨.of m⟩ => φ.app (op m)
      | ⟨.star⟩ => ↾fun _ ↦ x
    naturality b c f := ?_ }, ?_⟩, fun m σ ↦ rfl⟩
  · rcases b with ⟨b | b⟩ <;> rcases c with ⟨c | c⟩
    · exact φ.naturality f.unop.op
    · refine ConcreteCategory.hom_ext _ _ fun σ ↦ (hx (op b) σ).symm.trans ?_
      exact congrArg (fun g : ⦋0⦌ ⟶ tensorObjOf b ⦋0⦌ ↦ X.map g.op (φ.app (op b) σ))
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    · exact (show PEmpty from f.unop).elim
    · refine ConcreteCategory.hom_ext _ _ fun σ ↦ (X.map_id_apply _ x).symm.trans ?_
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op x) (Subsingleton.elim _ _)
  · rintro ⟨b | b⟩ σ
    · exact hp (op b) σ
    · exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

variable {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
  {f : Edge x y} {h : Edge x'' y}

/-- **A commutative square is an object of the slice under its span**: its two halves make up a map
on the join of the span with a point. -/
theorem exists_sliceUnder_hornSpan (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    ∃ c : (sliceUnder (hornSpan g'' f'')) _⦋0⦌,
      JoinCones.underSimplex c (yonedaEquiv horn₂₀.ι₀₁) = τ₂.simplex ∧
      JoinCones.underSimplex c (yonedaEquiv horn₂₀.ι₀₂) = τ₁.simplex := by
  let s₁ : (conedSimplices X) _⦋1⦌ := (τ₁.simplex : X _⦋2⦌)
  let s₂ : (conedSimplices X) _⦋1⦌ := (τ₂.simplex : X _⦋2⦌)
  have hs₁ : (conedSimplices X).δ 1 s₁ = h.edge := Eq.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₁.simplex) (by decide)) τ₁.d₁
  have hs₂ : (conedSimplices X).δ 1 s₂ = h.edge := Eq.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₂.simplex) (by decide)) τ₂.d₁
  let φ : (Λ[2, 0] : SSet.{u}) ⟶ conedSimplices X :=
    horn₂₀.isPushout.desc (yonedaEquiv.symm s₂) (yonedaEquiv.symm s₁) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hs₂, hs₁])
  have hφ₂ : horn₂₀.ι₀₁ ≫ φ = yonedaEquiv.symm s₂ := horn₂₀.isPushout.inl_desc _ _ _
  have hφ₁ : horn₂₀.ι₀₂ ≫ φ = yonedaEquiv.symm s₁ := horn₂₀.isPushout.inr_desc _ _ _
  have hface : φ ≫ conedSimplices.face X = hornSpan g'' f'' := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hφ₂, hornSpan, horn₂₀.isPushout.inl_desc]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₂.simplex) (by decide)) τ₂.d₂
    · rw [← Category.assoc, hφ₁, hornSpan, horn₂₀.isPushout.inr_desc]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ₁.simplex) (by decide)) τ₁.d₂
  have last {a b : X _⦋0⦌} {e : Edge a b} {e' : Edge b y} {k : Edge a y}
      (τ : Edge.CompStruct e e' k) : X.map (inr' ⦋1⦌ ⦋0⦌).op (τ.simplex : X _⦋2⦌) = y := by
    refine Eq.trans ?_ ((congrArg (X.δ 0) τ.d₁).trans k.tgt_eq)
    refine Eq.trans ?_ (Functor.map_comp_apply X (SimplexCategory.δ 1).op
      (SimplexCategory.δ 0).op τ.simplex)
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ ↦ X.map φ.op τ.simplex) (by decide)
  have hvertex : φ ≫ conedSimplices.vertex X =
      { app m := ↾fun _ ↦ y, naturality _ _ _ := rfl } := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hφ₂]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact last τ₂
    · rw [← Category.assoc, hφ₁]
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact last τ₁
  obtain ⟨c, hc⟩ := exists_sliceUnder_eq (p := hornSpan g'' f'') φ y
    (fun m σ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hvertex m) σ)
    (fun m σ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hface m) σ)
  refine ⟨c, (hc _ _).trans ((yonedaEquiv_comp _ _).symm.trans ?_),
    (hc _ _).trans ((yonedaEquiv_comp _ _).symm.trans ?_)⟩
  · rw [hφ₂, Equiv.apply_symm_apply]
  · rw [hφ₁, Equiv.apply_symm_apply]

/-- **Pushout squares are the squares that are initial in the slice under their span.**  For an
∞-category `X`, a commutative square with the halves `τ₁` and `τ₂` is a pushout square if and only
if it is a colimit diagram: the map `c` on the join of the span with a point, whose values on the
joins of the two edges with the point are the two halves, is an initial object of the slice of `X`
under the span. -/
theorem isPushoutSquare_iff_exists_sliceUnder [Quasicategory X] (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) :
    IsPushoutSquare τ₁ τ₂ ↔ ∃ c : (sliceUnder (hornSpan g'' f'')) _⦋0⦌,
      JoinCones.underSimplex c (yonedaEquiv horn₂₀.ι₀₁) = τ₂.simplex ∧
      JoinCones.underSimplex c (yonedaEquiv horn₂₀.ι₀₂) = τ₁.simplex ∧
      IsHomInitial (sliceUnder (hornSpan g'' f'')) c := by
  have key (v : (sliceUnder (hornSpan g'' f'')) _⦋0⦌)
      (h₂ : JoinCones.underSimplex v (yonedaEquiv horn₂₀.ι₀₁) = τ₂.simplex)
      (h₁ : JoinCones.underSimplex v (yonedaEquiv horn₂₀.ι₀₂) = τ₁.simplex) :
      ∃ c : (coconeSpace (hornSpan g'' f'')) _⦋0⦌, (IsColimitCocone c ↔ IsHomInitial _ v) ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = τ₂.simplex ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₁) 0 = X.σ 1 h.edge ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₂) 1 = τ₁.simplex ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₂) 0 = X.σ 1 h.edge := by
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq _ _ (JoinCones.ι₀_sliceUnderCylinder v)
      (JoinCones.ι₁_sliceUnderCylinder v)
    obtain ⟨a₁, a₀⟩ := squareTriangle_sliceUnderCylinder v horn₂₀.ι₀₁
    obtain ⟨b₁, b₀⟩ := squareTriangle_sliceUnderCylinder v horn₂₀.ι₀₂
    have := quasicategory_sliceUnder (hornSpan g'' f'')
    refine ⟨c, (isColimitCocone_iff_isColimitVertex c v
      (hc ▸ sliceUnderCylinder_eq_cylinder v) hx).trans
        ((isColimitVertex_iff_isStronglyInitial v).trans
          ⟨fun h ↦ h.isHomInitial, isStronglyInitial_of_isHomInitial⟩), ?_⟩
    simp only [coconeSquare_eq_cylinder, hc]
    exact ⟨a₁.trans h₂, a₀.trans (congrArg (X.σ 1) ((congrArg (X.δ 1) h₂).trans τ₂.d₁)),
      b₁.trans h₁, b₀.trans (congrArg (X.σ 1) ((congrArg (X.δ 1) h₁).trans τ₁.d₁))⟩
  constructor
  · rintro ⟨c', e₁, e₂, e₃, e₄, hc'⟩
    obtain ⟨v, h₂, h₁⟩ := exists_sliceUnder_hornSpan τ₁ τ₂
    obtain ⟨c, hvc, a₁, a₂, a₃, a₄⟩ := key v h₂ h₁
    refine ⟨v, h₂, h₁, hvc.1 ?_⟩
    rw [coconeSquare_eq_cylinder] at e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄
    have he : coconeCylinder c' = coconeCylinder c := by
      refine spanCylinder_hom_ext (squareTriangle_hom_ext fun i ↦ ?_)
        (squareTriangle_hom_ext fun i ↦ ?_) <;> fin_cases i
      exacts [e₂.trans a₂.symm, e₁.trans a₁.symm, e₄.trans a₄.symm, e₃.trans a₃.symm]
    have hx : coconeApex c' = coconeApex c := by
      have hk := congrArg (fun φ : (Λ[2, 0] : SSet.{u}) ⟶ X ↦ φ.app _
        (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0))) ((ι₁_coconeCylinder c').symm.trans
          ((congrArg (ι₁ ≫ ·) he).trans (ι₁_coconeCylinder c)))
      exact (const_app_vertex _ _).symm.trans (hk.trans (const_app_vertex _ _))
    have h' := isColimitCocone_of_sset hc'
    rw [he, hx] at h'
    exact h'.sset
  · rintro ⟨v, h₂, h₁, hv⟩
    obtain ⟨c, hvc, h⟩ := key v h₂ h₁
    exact ⟨c, h.1, h.2.1, h.2.2.1, h.2.2.2, hvc.2 hv⟩

end SSet
