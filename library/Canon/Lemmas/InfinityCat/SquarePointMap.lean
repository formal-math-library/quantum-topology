import Canon.Lemmas.InfinityCat.SquarePointEdges
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Points over squares along maps of squares

An edge of the fibre product by paths is a square of the base and of paths.  So a point over a
strictly commutative square gives one over any square that receives it by a map: the edges of the
points of `X`, `V`, `U` and of the fibre product over the components are all that is needed.

## Main results

* `InfinityCat.pathFibreProduct.exists_square_of_edge`: the square of an edge.
* `InfinityCat.IsSquarePoint.exists_map`: points over squares along maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {Θ : nerve D ⟶ B}

/-- **An edge of the fibre product by paths is a square of paths over its arrow.** -/
theorem pathFibreProduct.exists_square_of_edge {R L : D} {ρ : R ⟶ L}
    {z y : (pathFibreProduct f g).left _⦋0⦌} (e : Edge z y)
    (he : IsOverArrow Θ (pathFibreProduct f g).hom ρ e) :
    ∃ d : Edge (f.left.app _ ((fst f g).left.app _ z)) (g.left.app _ ((snd f g).left.app _ y)),
      IsOverComposite Θ V.hom ρ (𝟙 L) (mapEdge f (e.map (fst f g).left)) (vertexPath f g y) d ∧
      IsOverComposite Θ V.hom (𝟙 R) ρ (vertexPath f g z) (mapEdge g (e.map (snd f g).left)) d := by
  let b : (Δ[1] : SSet.{u}) ⟶ (pathFibreProduct f g).left := SSet.yonedaEquiv.symm e.edge
  let H : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ V.left :=
    (CartesianMonoidalCategory.snd _ _ ≫ b) ▷ Δ[1] ≫ homotopy f g
  have hfst : pointSegment ≫ ι₀ ≫ H =
      SSet.yonedaEquiv.symm (mapEdge f (e.map (fst f g).left)).edge := by
    simp only [H]
    rw [ι₀_comp_assoc, ι₀_homotopy]
    simp [b, SSet.yonedaEquiv_symm_comp]
  have hsnd : pointSegment ≫ ι₁ ≫ H =
      SSet.yonedaEquiv.symm (mapEdge g (e.map (snd f g).left)).edge := by
    simp only [H]
    rw [ι₁_comp_assoc, ι₁_homotopy]
    simp [b, SSet.yonedaEquiv_symm_comp]
  have hend : ∀ (i : Fin 2) (p : (pathFibreProduct f g).left _⦋0⦌),
      (pathFibreProduct f g).left.δ i e.edge = p →
      pointSegment ≫ (stdSimplex.δ i ≫ pointSegment) ▷ Δ[1] ≫ H =
        SSet.yonedaEquiv.symm (vertexPath f g p).edge := fun i p hp => by
    have : stdSimplex.δ i ≫ pointSegment ≫ CartesianMonoidalCategory.snd _ _ ≫ b = SSet.const p := by
      rw [lift_snd_assoc, Category.id_comp]
      refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
      rw [hp, SSet.yonedaEquiv_symm_zero]
    simp only [H]
    rw [← comp_whiskerRight_assoc, Category.assoc, this]
    simp only [vertexPath, componentEdge, homotopyEdge]
    rw [Equiv.eq_symm_apply]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg ((homotopy f g).app (op ⦋1⦌)) ?_
    rw [lift_whiskerRight, const_comp, InfinityCat.const_app_zero]
    exact Prod.ext (SSet.yonedaEquiv_const_one p) rfl
  have hb : H ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫
      SSet.yonedaEquiv.symm (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ)) := by
    simp only [H, Category.assoc, homotopy_hom, whiskerRight_fst_assoc, b,
      SSet.yonedaEquiv_symm_comp, show (pathFibreProduct f g).hom.app _ e.edge = _ from he]
  have side : ∀ (i : Fin 3) (φ : (Δ[2] : SSet.{u}) ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]),
      V.left.δ i (SSet.yonedaEquiv (φ ≫ H)) = SSet.yonedaEquiv ((stdSimplex.δ i ≫ φ) ≫ H) :=
    fun i φ => by rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  let l := SSet.yonedaEquiv ((pointTriangle ≫ lowerTriangle Δ[0]) ≫ H)
  let u := SSet.yonedaEquiv ((pointTriangle ≫ upperTriangle Δ[0]) ≫ H)
  have l₂ : V.left.δ 2 l = (mapEdge f (e.map (fst f g).left)).edge := by
    rw [side, δ_two_lowerTriangle, Category.assoc, hfst, Equiv.apply_symm_apply]
  have l₀ : V.left.δ 0 l = (vertexPath f g y).edge := by
    rw [side, δ_zero_lowerTriangle, Category.assoc, ← δ_zero_pointSegment, hend 0 y e.tgt_eq,
      Equiv.apply_symm_apply]
  have u₂ : V.left.δ 2 u = (vertexPath f g z).edge := by
    rw [side, δ_two_upperTriangle, Category.assoc, ← δ_one_pointSegment, hend 1 z e.src_eq,
      Equiv.apply_symm_apply]
  have u₀ : V.left.δ 0 u = (mapEdge g (e.map (snd f g).left)).edge := by
    rw [side, δ_zero_upperTriangle, Category.assoc, hsnd, Equiv.apply_symm_apply]
  have u₁ : V.left.δ 1 u = V.left.δ 1 l := by
    rw [side, side, δ_one_upperTriangle]
  have deg := fun i : Fin 2 => SSet.yonedaEquiv_symm_naturality_left (X := B)
    (SimplexCategory.σ i) (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ))
  have hl : V.hom.app _ l = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ ρ (𝟙 L)) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hb, ← σ_app_nerve (σ₁_mk₁ ρ)]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (deg 1)
    simp [lowerTriangle]
  have hu : V.hom.app _ u = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 R) ρ) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hb, ← σ_app_nerve (σ₀_mk₁ ρ)]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (deg 0)
    simp [upperTriangle]
  refine ⟨Edge.mk (V.left.δ 1 l) ?_ ?_, ⟨Edge.CompStruct.mk l l₂ l₀ rfl, hl⟩,
    ⟨Edge.CompStruct.mk u u₂ u₀ u₁, hu⟩⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl l).symm.trans
      ((congrArg (V.left.δ 1) l₂).trans (mapEdge f (e.map (fst f g).left)).src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl l).trans
      ((congrArg (V.left.δ 0) l₀).trans (vertexPath f g y).tgt_eq)

/-- **Points over squares are carried along maps of squares.** -/
theorem IsSquarePoint.exists_map (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) {P A' A C L P₁ A'₁ A₁ C₁ L₁ : D} {ε : P ⟶ A'} {pr : A' ⟶ A}
    {α : A' ⟶ L} {γ : P ⟶ C} {β : C ⟶ L} {ε₁ : P₁ ⟶ A'₁} {pr₁ : A'₁ ⟶ A₁} {α₁ : A'₁ ⟶ L₁}
    {γ₁ : P₁ ⟶ C₁} {β₁ : C₁ ⟶ L₁} (mP : P ⟶ P₁) (mA' : A' ⟶ A'₁) (mA : A ⟶ A₁) (mC : C ⟶ C₁)
    (q : L ⟶ L₁) (hε : ε ≫ mA' = mP ≫ ε₁) (hpr : pr ≫ mA = mA' ≫ pr₁)
    (hα : α ≫ q = mA' ≫ α₁) (hγ : γ ≫ mC = mP ≫ γ₁) (hβ : β ≫ q = mC ≫ β₁)
    (hsq₀ : ε ≫ α = γ ≫ β) (hsq : ε₁ ≫ α₁ = γ₁ ≫ β₁)
    {x x₁ : X.left _⦋0⦌} {w w₁ : U.left _⦋0⦌} {v v₁ : V.left _⦋0⦌}
    (lx : Edge x x₁) (hlx : IsOverArrow Θ X.hom mA lx) (lw : Edge w w₁)
    (hlw : IsOverArrow Θ U.hom mC lw) (lv : Edge v v₁) (hlv : IsOverArrow Θ V.hom mP lv)
    {y y₁ : (pathFibreProduct f g).left _⦋0⦌} (ly : Edge y y₁)
    (hly : IsOverArrow Θ (pathFibreProduct f g).hom q ly)
    {b : Edge w ((pathFibreProduct.snd f g).left.app _ y)}
    (h : IsSquarePoint f g Θ ε pr α γ β (x := x) (w := w) v
      (pathFibreProduct.vertexPath f g y) b) :
    ∃ (b₁ : Edge w₁ ((pathFibreProduct.snd f g).left.app _ y₁))
      (bl : Edge w ((pathFibreProduct.snd f g).left.app _ y₁)),
      IsSquarePoint f g Θ ε₁ pr₁ α₁ γ₁ β₁ (x := x₁) (w := w₁) v₁
        (pathFibreProduct.vertexPath f g y₁) b₁ ∧
      IsOverComposite Θ U.hom β q b (ly.map (pathFibreProduct.snd f g).left) bl ∧
      IsOverComposite Θ U.hom mC β₁ lw b₁ bl := by
  obtain ⟨x'', a, a', E, e, M, c, N, ha, ha', hb, tE, tM, tN, tp⟩ := h
  have hXV : ∀ {a b : D} {r : a ⟶ b} {s t : X.left _⦋0⦌} {l : Edge s t},
      IsOverArrow Θ X.hom r l → IsOverArrow Θ V.hom r (mapEdge f l) := fun {_ _ _ _ _ l} hl =>
    (congrArg (fun φ : X.left ⟶ B => φ.app _ l.edge) (Over.w f)).trans hl
  have hUV : ∀ {a b : D} {r : a ⟶ b} {s t : U.left _⦋0⦌} {l : Edge s t},
      IsOverArrow Θ U.hom r l → IsOverArrow Θ V.hom r (mapEdge g l) := fun {_ _ _ _ _ l} hl =>
    (congrArg (fun φ : U.left ⟶ B => φ.app _ l.edge) (Over.w g)).trans hl
  let ξ := ly.map (pathFibreProduct.fst f g).left
  let η := ly.map (pathFibreProduct.snd f g).left
  have hξ : IsOverArrow Θ X.hom q ξ :=
    (congrArg (fun φ : (pathFibreProduct f g).left ⟶ B => φ.app _ ly.edge)
      (Over.w (pathFibreProduct.fst f g))).trans hly
  have hη : IsOverArrow Θ U.hom q η :=
    (congrArg (fun φ : (pathFibreProduct f g).left ⟶ B => φ.app _ ly.edge)
      (Over.w (pathFibreProduct.snd f g))).trans hly
  -- the corner
  obtain ⟨l, hl, hlq⟩ := hX.exists_lift_edge x'' (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ mA'))
    ((δ_app_nerve (t := ComposableArrows.mk₀ A') (ComposableArrows.ext₀ rfl)).trans ha.src.symm)
  let la : Edge x'' (X.left.δ 0 l) := Edge.mk l hl rfl
  have hla : IsOverArrow Θ X.hom mA' la := hlq
  obtain ⟨_, tal⟩ := hX.exists_overComposite_comp ha hlx
  obtain ⟨a₁, ta₁⟩ := hX.exists_overComposite_left hpr.symm hla tal.long
  obtain ⟨_, tal'⟩ := hX.exists_overComposite_comp ha' hξ
  obtain ⟨a'₁, ta'₁⟩ := hX.exists_overComposite_left hα.symm hla tal'.long
  obtain ⟨bl, tbl⟩ := hU.exists_overComposite_comp hb hη
  obtain ⟨b₁, tb₁⟩ := hU.exists_overComposite_left hβ.symm hlw tbl.long
  -- the edges out of the point of `V`
  obtain ⟨El, tEl⟩ := hV.exists_overComposite_comp tE.first (hXV hla)
  obtain ⟨E₁, tE₁⟩ := hV.exists_overComposite_left hε.symm hlv tEl.long
  obtain ⟨e₁, te₁⟩ := hV.exists_overComposite_comp tE₁.second (hXV ta₁.second)
  obtain ⟨M₁, tM₁⟩ := hV.exists_overComposite_comp tE₁.second (hXV ta'₁.second)
  obtain ⟨cl, tcl⟩ := hV.exists_overComposite_comp tN.first (hUV hlw)
  obtain ⟨c₁, tc₁⟩ := hV.exists_overComposite_left hγ.symm hlv tcl.long
  obtain ⟨N₁, tN₁⟩ := hV.exists_overComposite_comp tc₁.second (hUV tb₁.second)
  refine ⟨b₁, bl, ⟨_, a₁, a'₁, E₁, e₁, M₁, c₁, N₁, ta₁.second, ta'₁.second, tb₁.second, te₁,
    tM₁, tN₁, ?_⟩, tbl, tb₁⟩
  -- the transports of `M` and `N`
  obtain ⟨Mq, tMq⟩ := hV.exists_overComposite_comp tp.first (hXV hξ)
  obtain ⟨Nq, tNq⟩ := hV.exists_overComposite_comp tN.long (hUV hη)
  have tMl : IsOverComposite Θ V.hom ε (α ≫ q) E (mapEdge f _) Mq :=
    hV.overComposite_face₂ rfl hsq₀ tM tMq (tal'.map (Over.w f))
  have tMA : IsOverComposite Θ V.hom (ε ≫ mA') α₁ El (mapEdge f a'₁) Mq :=
    hV.overComposite_face₁ hα.symm rfl tEl tMl (ta'₁.map (Over.w f))
  have tMv : IsOverComposite Θ V.hom mP (ε₁ ≫ α₁) lv M₁ Mq :=
    hV.overComposite_face₂ rfl hε.symm tE₁ tMA tM₁
  have tNl : IsOverComposite Θ V.hom γ (β ≫ q) c (mapEdge g _) Nq :=
    hV.overComposite_face₂ rfl rfl tN tNq (tbl.map (Over.w g))
  have tNA : IsOverComposite Θ V.hom (γ ≫ mC) β₁ cl (mapEdge g b₁) Nq :=
    hV.overComposite_face₁ hβ.symm rfl tcl tNl (tb₁.map (Over.w g))
  have tNv : IsOverComposite Θ V.hom mP (γ₁ ≫ β₁) lv N₁ Nq :=
    hV.overComposite_face₂ rfl hγ.symm tc₁ tNA tN₁
  -- the path
  obtain ⟨d, tl, tu⟩ := pathFibreProduct.exists_square_of_edge ly hly
  have hγβ : (γ ≫ β) ≫ q = mP ≫ γ₁ ≫ β₁ := by
    rw [Category.assoc, hβ, ← Category.assoc, hγ, Category.assoc]
  have tdN : IsOverComposite Θ V.hom (γ ≫ β) q M d Nq :=
    hV.overComposite_face₂ (Category.id_comp q) (Category.comp_id _) tp tNq tu
  have tq : IsOverComposite Θ V.hom (mP ≫ γ₁ ≫ β₁) (𝟙 L₁) Mq
      (pathFibreProduct.vertexPath f g y₁) Nq :=
    hV.overComposite_face₁ (Category.comp_id q) hγβ tMq tdN tl
  exact hV.overComposite_face₀ (Category.comp_id _) rfl (hsq ▸ tMv) tNv tq

end InfinityCat
