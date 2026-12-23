import Canon.InfinityCat.RightComplete.Completion
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.Stable.SquareTriangle

/-!
# The universal property of truncation edges

For a t-structure on a stable infinity-category an edge `x → y` is a truncation edge exactly when
`x` lies in the degrees in question and every map to `y` from an object in these degrees factors
uniquely through it in the homotopy category.

See more: Lurie, *Higher algebra*, Proposition 1.2.1.5.

## Main results

* `InfinityCat.isTruncationEdge_iff_bijective`: the universal property.
* `InfinityCat.exists_isTruncationEdge`: every object is the target of a truncation edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations Pretriangulated Triangulated

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The upper edge of a square, as a map from the interval and as an edge. -/
theorem yonedaEquiv_upperEdge (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ z) =
      z.app _ (unitSquareEdge 0 0 1 0).edge :=
  congrArg (z.app (op ⦋1⦌)) (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

section Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

/-- In a triangle whose third object has degrees above `k` every map to the second object from one
in degrees up to `k` factors uniquely through the first. -/
theorem bijective_comp_of_distTriang {T : Triangle D} (hT : T ∈ distTriang D) {k : ℤ}
    (h₃ : t.ge (k + 1) T.obj₃) {W : D} (hW : t.le k W) :
    Function.Bijective fun g : W ⟶ T.obj₁ => g ≫ T.mor₁ := by
  have : t.IsLE W k := ⟨hW⟩
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor D (1 : ℤ)).map (a - b)) (by
      rw [← Functor.map_comp, Preadditive.sub_comp, sub_eq_zero.2 hab, Functor.map_zero])
    rw [t.zero_of_isLE_of_isGE g (k - 1) (k + 1) (by omega) (t.isLE_shift W k 1 (k - 1) (by omega))
      ⟨h₃⟩, Limits.zero_comp] at hg
    exact sub_eq_zero.1
      ((shiftFunctor D (1 : ℤ)).map_injective (hg.trans (Functor.map_zero _ _ _).symm))
  · obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT b
      (t.zero_of_isLE_of_isGE _ k (k + 1) (by omega) this ⟨h₃⟩)
    exact ⟨a, ha.symm⟩

/-- If the first object of a triangle has degrees up to `k` and every map to the second object from
such an object factors uniquely through the first, then the third object has degrees above `k`. -/
theorem ge_of_bijective_comp {T : Triangle D} (hT : T ∈ distTriang D) {k : ℤ}
    (h₁ : t.le k T.obj₁)
    (h : ∀ W, t.le k W → Function.Bijective fun g : W ⟶ T.obj₁ => g ≫ T.mor₁) :
    t.ge (k + 1) T.obj₃ := by
  obtain ⟨A, B, hA, hB, u, v, w, hT'⟩ := t.exists_triangle T.obj₂ k (k + 1) rfl
  obtain ⟨l, hl⟩ : ∃ l : A ⟶ T.obj₁, l ≫ T.mor₁ = u := (h A hA).2 u
  obtain ⟨r, hr⟩ : ∃ r : T.obj₁ ⟶ A, r ≫ u = T.mor₁ :=
    (bijective_comp_of_distTriang t hT' hB h₁).2 T.mor₁
  let e : A ≅ T.obj₁ :=
    { hom := l
      inv := r
      hom_inv_id := (bijective_comp_of_distTriang t hT' hB hA).1
        (show (l ≫ r) ≫ u = 𝟙 A ≫ u by rw [Category.assoc, hr, hl, Category.id_comp])
      inv_hom_id := (h _ h₁).1
        (show (r ≫ l) ≫ T.mor₁ = 𝟙 _ ≫ T.mor₁ by rw [Category.assoc, hl, hr, Category.id_comp]) }
  exact (t.ge (k + 1)).prop_of_iso (Triangle.π₃.mapIso
    (isoTriangleOfIso₁₂ _ _ hT' hT e (Iso.refl _) ((Category.comp_id _).trans hl.symm))) hB

end Triangulated

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- **The universal property of truncation edges.** -/
theorem isTruncationEdge_iff_bijective (k : ℤ) {x y : C _⦋0⦌} (e : Edge x y) :
    IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm e.edge) ↔
      x ∈ connectiveFrom C P (-k) ∧ ∀ w ∈ connectiveFrom C P (-k),
        Function.Bijective fun g : hoObj w ⟶ hoObj x =>
          g ≫ (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj x ⟶ hoObj y) := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  obtain ⟨t, hP, hQ⟩ := h.exists_homotopy_tStructure (φ := φ) fun T => Iff.rfl
  obtain rfl : {x | t.le 0 (hoObj x)} = P := Set.ext hP
  obtain rfl : {x | t.ge 0 (hoObj x)} = Q := Set.ext hQ
  rw [IsTruncationEdge, connectiveFrom_neg_le_eq φ hC t, coconnectiveUpTo_neg_ge_eq φ hC t]
  let f : hoObj x ⟶ hoObj y := Truncated.HomotopyCategory.homMk e.toTruncated
  constructor
  · rintro ⟨F, ⟨hz, hpo⟩, he, h₀, h₁⟩
    have he' : (homOfVertex F).app _ (unitSquareEdge 0 0 1 0).edge = e.edge := by
      rw [← yonedaEquiv_upperEdge, he, Equiv.apply_symm_apply]
    let g := (unitSquareEdge 1 0 1 1).map (homOfVertex F)
    have hx : squareCorner C F 0 0 = x :=
      ((unitSquareEdge 0 0 1 0).map (homOfVertex F)).src_eq.symm.trans
        ((congrArg (C.δ 1) he').trans e.src_eq)
    have hy : squareCorner C F 1 0 = y :=
      ((unitSquareEdge 0 0 1 0).map (homOfVertex F)).tgt_eq.symm.trans
        ((congrArg (C.δ 0) he').trans e.tgt_eq)
    obtain ⟨δ, hT⟩ := exists_isCofiberTriangle_of_square hC φ hz hpo e
      (Edge.mk g.edge (g.src_eq.trans hy) g.tgt_eq) he' rfl
    exact ⟨hx ▸ h₀, fun w hw => bijective_comp_of_distTriang t hT h₁ hw⟩
  · rintro ⟨hx, hu⟩
    obtain ⟨s, hs, hz, hpo⟩ := exists_nullPushout hC e
    let g := (unitSquareEdge 1 0 1 1).map s
    have hx' : s.app _ (unitSquareVertex 0 0) = x :=
      ((unitSquareEdge 0 0 1 0).map s).src_eq.symm.trans ((congrArg (C.δ 1) hs).trans e.src_eq)
    have hy' : s.app _ (unitSquareVertex 1 0) = y :=
      ((unitSquareEdge 0 0 1 0).map s).tgt_eq.symm.trans ((congrArg (C.δ 0) hs).trans e.tgt_eq)
    obtain ⟨δ, hT⟩ := exists_isCofiberTriangle_of_square hC φ hz hpo e
      (Edge.mk g.edge (g.src_eq.trans hy') g.tgt_eq) hs rfl
    refine ⟨diagramVertex s, ?_⟩
    simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
    exact ⟨⟨hz, hpo⟩, SSet.yonedaEquiv.injective ((yonedaEquiv_upperEdge s).trans
      (hs.trans (Equiv.apply_symm_apply _ _).symm)), hx' ▸ hx,
      ge_of_bijective_comp t hT hx fun W hW => hu W.as.as hW⟩

/-- **Every object is the target of a truncation edge.** -/
theorem exists_isTruncationEdge (k : ℤ) (y : C _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (e : Edge x y), IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm e.edge) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨x, hx, f, hf⟩ := FurtherTheory.exists_coreflection h (-k) y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact ⟨x, e, (isTruncationEdge_iff_bijective h k e).2 ⟨hx, hf⟩⟩

/-- **The cover of an object of degree at most `m` has degree at most `m`.** -/
theorem IsTruncationEdge.mem_coconnectiveUpTo {k m : ℤ} {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm e.edge))
    (hy : y ∈ coconnectiveUpTo C Q m) : x ∈ coconnectiveUpTo C Q m := by
  let := hoPreadditive h.isStableCategory
  obtain ⟨hx, hu⟩ := (isTruncationEdge_iff_bijective h k e).1 he
  rw [SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h] at hy ⊢
  have hanti := SatakeTheory.DerivedFoundations.connectiveFrom_antitone h
  intro w hw
  rcases le_total (-k) (m + 1) with hk | hk
  · have := hy w hw
    exact (hu w (hanti hk hw)).1.subsingleton
  · have := hy x (hanti hk hx)
    have := (hu x hx).1.subsingleton
    exact ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, Subsingleton.elim (𝟙 (hoObj x)) 0,
        Limits.comp_zero, Limits.comp_zero]⟩

end InfinityCat

end
