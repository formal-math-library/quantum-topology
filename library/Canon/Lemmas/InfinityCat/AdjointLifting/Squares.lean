import Canon.Lemmas.InfinityCat.AdjointLifting.Colimits
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.MapSpaceConjugation
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Universal arrows out of colimits in squares of functors

Let a square of functors commute up to a transformation, from `U : X ⟶ S` on the left to
`U' : X' ⟶ S'` on the right.  An arrow from an object of `S` to a value of `U` has an image: an
arrow from the image of the object to a value of `U'`.  If the functors between the sides preserve
colimits of some shape, the objects which have a universal arrow to `U` with a universal image are
closed under these colimits.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16 and its proof.

## Main results

* `InfinityCat.isUniversalArrow_image_of_isColimitCocone`: universal images out of colimits.
* `InfinityCat.hasUniversalImage_of_isColimitCocone`: the objects with universal images are closed
  under colimits.
* `InfinityCat.hasUniversalPair_of_isColimitCocone`: the same for strictly commuting squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

noncomputable section

namespace InfinityCat

variable {K X S X' S' : SSet.{u}} [Quasicategory X] [Quasicategory S] [Quasicategory X']
  [Quasicategory S'] {U : X ⟶ S} {U' : X' ⟶ S'} {w : S ⟶ S'} {v : X ⟶ X'} {α : X ⊗ Δ[1] ⟶ S'}

/-- The arrow `e` from `x` to a value of `U` is universal and so is its image, an arrow from the
image of `x` to a value of `U'`. -/
def IsUniversalWithImage (α₀ : ι₀ ≫ α = U ≫ w) (α₁ : ι₁ ≫ α = v ≫ U') {x : S _⦋0⦌} {m : X _⦋0⦌}
    (e : Edge x (U.app _ m)) : Prop :=
  IsUniversalArrow U e ∧ ∀ e' : Edge (w.app _ x) (U'.app _ (v.app _ m)),
    Edge.CompStruct (e.map w) (MapEdge.component α α₀ α₁ m) e' → IsUniversalArrow U' e'

omit [Quasicategory X] [Quasicategory S] in
/-- **Universal images out of colimits**: an arrow out of a colimit has a universal image if, on the
diagram, it is a family of arrows with universal images followed by a colimit cocone. -/
theorem isUniversalArrow_image_of_isColimitCocone (α₀ : ι₀ ≫ α = U ≫ w) (α₁ : ι₁ ≫ α = v ≫ U')
    {y : K ⟶ S} {g : K ⟶ X} {H : K ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ H = y) (h₁ : ι₁ ≫ H = g ≫ U)
    (hu : ∀ k (e' : Edge (w.app _ (y.app _ k)) (U'.app _ (v.app _ (g.app _ k)))),
      Edge.CompStruct ((MapEdge.component H h₀ h₁ k).map w)
        (MapEdge.component α α₀ α₁ (g.app _ k)) e' → IsUniversalArrow U' e')
    {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hy : ι₀ ≫ h = y) (hx : ι₁ ≫ h = SSet.const x)
    (hh : IsColimitCocone (h ≫ w) (w.app _ x)) {c : K ⊗ Δ[1] ⟶ X} {m : X _⦋0⦌} (hg : ι₀ ≫ c = g)
    (hm : ι₁ ≫ c = SSet.const m) (hc : IsColimitCocone (c ≫ v) (v.app _ m))
    {e : Edge x (U.app _ m)} (w₀ : ι₀ ≫ c ≫ U = g ≫ U) (w₁ : ι₁ ≫ c ≫ U = SSet.const (U.app _ m))
    (he : MapEdge.cls h hy hx ≫ constCls K e = MapEdge.cls H h₀ h₁ ≫ MapEdge.cls (c ≫ U) w₀ w₁)
    {e' : Edge (w.app _ x) (U'.app _ (v.app _ m))}
    (s : Edge.CompStruct (e.map w) (MapEdge.component α α₀ α₁ m) e') : IsUniversalArrow U' e' := by
  obtain ⟨H', h₀', h₁', hH'⟩ := MapEdge.exists_cls_eq (MapEdge.cls (f := y ≫ w) (g := g ≫ U ≫ w)
    (H ≫ w) (by rw [reassoc_of% h₀]) (by rw [reassoc_of% h₁]) ≫ MapEdge.cls (g := (g ≫ v) ≫ U')
      (g ▷ Δ[1] ≫ α) (by rw [ι₀_comp_assoc, α₀]) (by rw [ι₁_comp_assoc, α₁, Category.assoc]))
  refine isUniversalArrow_of_isColimitCocone h₀' h₁' (fun k => ?_) (h := h ≫ w)
    (by rw [reassoc_of% hy]) hh (c := c ≫ v) (by rw [reassoc_of% hg]) hc e'
    (by rw [Category.assoc, reassoc_of% hg, Category.assoc])
    (by rw [Category.assoc, reassoc_of% hm, const_comp]; rfl) ?_
  · obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hH'.symm
    obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := by rw [reassoc_of% h₀])
      (a₁ := by rw [reassoc_of% h₁]) (b₀ := by rw [ι₀_comp_assoc, α₀])
      (b₁ := by rw [ι₁_comp_assoc, α₁, Category.assoc]) (c₀ := h₀') (c₁ := h₁') s₂ s₀ s₁ k
    exact hu k _ (t.ofEq (SSet.yonedaEquiv_comp _ _)
      (MapEdge.component_precomp_edge α α₀ α₁ g _ _ k) rfl)
  · have h₁ := congrArg (MapEdge.postcompHom w (show y ≫ w = y ≫ w from rfl)
      (const_comp (U.app _ m) w)) he
    rw [MapEdge.postcompHom_comp w rfl (const_comp x w), MapEdge.postcompHom_cls,
      MapEdge.postcompHom_comp w rfl (show (g ≫ U) ≫ w = g ≫ U ≫ w from Category.assoc _ _ _),
      MapEdge.postcompHom_cls, MapEdge.postcompHom_cls,
      MapEdge.postcompHom_constCls w rfl rfl e (e.map w) rfl] at h₁
    refine (congrArg (MapEdge.cls (f := y ≫ w) (g := SSet.const (w.app _ x)) (h ≫ w) _ _ ≫ ·)
      (constCls_comp s).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ constCls K _) h₁).trans ((Category.assoc _ _ _).trans ?_)))
    refine Eq.trans (congrArg (MapEdge.cls (H ≫ w) _ _ ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ MapEdge.cls ((c ≫ v) ≫ U') _ _) hH'.symm))
    refine MapEdge.cls_square (c ▷ Δ[1] ≫ α) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [ι₀_comp_assoc, α₀, Category.assoc]
    · rw [← comp_whiskerRight_assoc, hm]
      refine Eq.trans ?_ (congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _)).symm
      rw [← Category.assoc]
      exact congrArg (· ≫ α) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · rw [← comp_whiskerRight_assoc, hg]
    · rw [ι₁_comp_assoc, α₁, Category.assoc]

/-- The object `x` has a universal arrow to a value of `U` whose image is universal. -/
def HasUniversalImage (α₀ : ι₀ ≫ α = U ≫ w) (α₁ : ι₁ ≫ α = v ≫ U') (x : S _⦋0⦌) : Prop :=
  ∃ (m : X _⦋0⦌) (e : Edge x (U.app _ m)), IsUniversalWithImage α₀ α₁ e

/-- If one universal arrow out of an object has a universal image, all have. -/
theorem HasUniversalImage.isUniversalWithImage {α₀ : ι₀ ≫ α = U ≫ w} {α₁ : ι₁ ≫ α = v ≫ U'}
    {x : S _⦋0⦌} (h : HasUniversalImage α₀ α₁ x) {m : X _⦋0⦌} {e : Edge x (U.app _ m)}
    (he : IsUniversalArrow U e) : IsUniversalWithImage α₀ α₁ e := by
  obtain ⟨m₀, e₀, h₀, h₀'⟩ := h
  obtain ⟨γ, hγ, h⟩ := h₀.exists_iso he
  refine ⟨he, fun e' s => ?_⟩
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk
    (e₀.map w).toTruncated ≫
      Truncated.HomotopyCategory.homMk (MapEdge.component α α₀ α₁ m₀).toTruncated)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 he₁.symm
  have := isIso_homMk_map v γ
  refine (h₀' e₁ s₁).of_homMk_eq (γ.map v) ?_
  have h₁ := MapEdge.edgeClass_component_natural α α₀ α₁ γ
  have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  have h₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.map w⟩
  refine (congrArg (· ≫ _) he₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).trans h₂))))

/-- The objects which have a universal arrow with a universal image are closed under the colimits
which the square preserves, if the source of `U` has colimits of the same shape. -/
theorem hasUniversalImage_of_isColimitCocone {α₀ : ι₀ ≫ α = U ≫ w} {α₁ : ι₁ ≫ α = v ≫ U'}
    (hX : HasColimitsOfShape K X) (hv : PreservesColimitsOfShape K v) {h : K ⊗ Δ[1] ⟶ S}
    {x : S _⦋0⦌} (hh : IsColimitCocone h x) (hw : IsColimitCocone (h ≫ w) (w.app _ x))
    (hu : ∀ k, HasUniversalImage α₀ α₁ ((ι₀ ≫ h).app _ k)) : HasUniversalImage α₀ α₁ x := by
  obtain ⟨g, H, h₀, h₁, hH⟩ := exists_diagram_of_isUniversalArrow (ι₀ ≫ h) fun k => by
    obtain ⟨m, e, he, -⟩ := hu k
    exact ⟨m, e, he⟩
  obtain ⟨c, m, hg, hc⟩ := hX g
  obtain ⟨e, he⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (MapEdge.cls H h₀ h₁ ≫
    MapEdge.cls (c ≫ U) (by rw [reassoc_of% hg]) (by rw [reassoc_of% hc.1, const_comp]))
  exact ⟨m, e, isUniversalArrow_of_isColimitCocone h₀ h₁ hH rfl hh hg hc e _ _ he, fun e' s =>
    isUniversalArrow_image_of_isColimitCocone α₀ α₁ h₀ h₁
      (fun k e'' t => ((hu k).isUniversalWithImage (hH k)).2 e'' t) rfl hh.1 hw hg hc.1
        (hv c m hc) _ _ he s⟩

variable (U U' w v) in
/-- The object `x` has a universal arrow to a value of `U` which the strictly commuting square of
`U` and `U'` maps to a universal arrow to a value of `U'`. -/
def HasUniversalPair (x : S _⦋0⦌) : Prop :=
  ∃ (m : X _⦋0⦌) (e : Edge x (U.app _ m)) (e' : Edge (w.app _ x) (U'.app _ (v.app _ m))),
    e'.edge = w.app _ e.edge ∧ IsUniversalArrow U e ∧ IsUniversalArrow U' e'

omit [Quasicategory X] [Quasicategory S] in
/-- A strictly commuting square commutes up to a constant transformation. -/
theorem hasUniversalPair_iff (hsq : U ≫ w = v ≫ U') {x : S _⦋0⦌} :
    HasUniversalPair U U' w v x ↔ HasUniversalImage (α := fst X Δ[1] ≫ U ≫ w) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans hsq) x := by
  have hc (m : X _⦋0⦌) : (MapEdge.component (fst X Δ[1] ≫ U ≫ w) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans hsq) m).edge = S'.σ 0 ((U ≫ w).app _ m) :=
    congrArg Edge.edge (MapEdge.component_fst (U ≫ w) m (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
  refine ⟨fun ⟨m, e, e', he', h, h'⟩ => ⟨m, e, h, fun e'' s => ?_⟩, fun ⟨m, e, h, h'⟩ => ?_⟩
  · exact h'.of_isInvertibleEdge (Edge.id _) (isInvertibleEdge_id _)
      (Edge.CompStruct.mk s.simplex (s.d₂.trans he'.symm) ((s.d₀.trans (hc m)).trans
        ((congrArg (S'.σ 0) (congrArg (fun φ : X ⟶ S' => φ.app _ m) hsq)).trans
          (congrArg Edge.edge (Edge.map_id _ U')).symm)) s.d₁)
  · let e' : Edge (w.app _ x) (U'.app _ (v.app _ m)) :=
      (e.map w).ofEq rfl (congrArg (fun φ : X ⟶ S' => φ.app _ m) hsq)
    exact ⟨m, e, e', rfl, h, h' e' ((Edge.CompStruct.compId (e.map w)).ofEq rfl (hc m).symm rfl)⟩

/-- In a strictly commuting square, the objects which have a universal arrow that is mapped to a
universal arrow are closed under the colimits which the square preserves, if the source of `U` has
colimits of the same shape. -/
theorem hasUniversalPair_of_isColimitCocone (hsq : U ≫ w = v ≫ U') (hX : HasColimitsOfShape K X)
    (hv : PreservesColimitsOfShape K v) {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hh : IsColimitCocone h x)
    (hw : IsColimitCocone (h ≫ w) (w.app _ x))
    (hu : ∀ k, HasUniversalPair U U' w v ((ι₀ ≫ h).app _ k)) : HasUniversalPair U U' w v x :=
  (hasUniversalPair_iff hsq).2 (hasUniversalImage_of_isColimitCocone hX hv hh hw fun k =>
    (hasUniversalPair_iff hsq).1 (hu k))

end InfinityCat
