import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Colimits in the homotopy category

A colimit cocone `h` under a diagram `p : K ⟶ C` with vertex `x` in a quasicategory has the
universal property of a colimit read in homotopy categories: every cocone under `p`, as a
morphism of the homotopy category of the maps from `K` to `C`, factors through `h` by exactly
one morphism of the homotopy category of `C` out of `x`.  As a consequence a natural
transformation of maps that carry `h` to colimit cocones is invertible at `x` as soon as it is
invertible at the values of `p`.

## Main results

* `InfinityCat.IsColimitCocone.exists_cls_comp_constCls_eq`: existence of the factorisation.
* `InfinityCat.IsColimitCocone.homMk_eq_of_cls_comp_eq`: its uniqueness.
* `InfinityCat.IsColimitCocone.isInvertibleEdge_component`: invertibility at the vertex of a
  colimit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls mapEdge mapVertex)

variable {K C D : SSet.{u}}

/-- An edge of `C` as a homotopy between constant maps. -/
noncomputable def constEdge (K : SSet.{u}) {x z : C _⦋0⦌} (u : Edge x z) : K ⊗ Δ[1] ⟶ C :=
  snd K Δ[1] ≫ SSet.yonedaEquiv.symm u.edge

/-- The start of the homotopy of an edge is constant at its source. -/
theorem ι₀_constEdge {x z : C _⦋0⦌} (u : Edge x z) : ι₀ ≫ constEdge K u = SSet.const x := by
  have e : ι₀ ≫ snd K Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 0) := rfl
  rw [constEdge, ← Category.assoc, e, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ u.src_eq)
  refine congrArg (C.map · u.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- The end of the homotopy of an edge is constant at its target. -/
theorem ι₁_constEdge {x z : C _⦋0⦌} (u : Edge x z) : ι₁ ≫ constEdge K u = SSet.const z := by
  have e : ι₁ ≫ snd K Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 1) := rfl
  rw [constEdge, ← Category.assoc, e, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ u.tgt_eq)
  refine congrArg (C.map · u.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- The class of the homotopy of an edge, between the constant maps at its ends. -/
noncomputable def constCls (K : SSet.{u}) {x z : C _⦋0⦌} (u : Edge x z) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K C))
        (mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const z)) :=
  cls (constEdge K u) (ι₀_constEdge u) (ι₁_constEdge u)

/-- The homotopy of a degenerate edge has the identity as its class. -/
theorem constCls_id (K : SSet.{u}) (x : C _⦋0⦌) :
    constCls K (Edge.id x) = 𝟙 _ := by
  refine Eq.trans ?_ (MapEdge.cls_fst (SSet.const x : K ⟶ C) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
  refine congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext ?_)
  refine congrArg TwoCells.funSimplex ?_
  have e : (SSet.yonedaEquiv.symm (Edge.id x).edge : Δ[1] ⟶ C) = SSet.const x :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
  rw [constEdge, e, comp_const, comp_const]

/-- The classes of the homotopies of the sides of a triangle compose. -/
theorem constCls_comp [Quasicategory C] {x y z : C _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (s : Edge.CompStruct a b c) :
    constCls K a ≫ constCls K b = constCls K c := by
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨snd K Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩
  all_goals rw [whiskerLeft_snd_assoc, SSet.δ_comp_yonedaEquiv_symm, constEdge]
  · rw [s.d₂]
  · rw [s.d₀]
  · rw [s.d₁]

/-- The map from the square onto the triangle that collapses the side over the first vertex of
the second factor. -/
def squareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun st => stdSimplex.objMk
    ⟨fun l => (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) (stdSimplex.asOrderHom st.1 l)
      (stdSimplex.asOrderHom st.2 l), fun i j hij => by
      have hQ : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
          (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 1], ![0, 2]] a' b' := by
        decide
      exact hQ _ _ _ _ ((stdSimplex.asOrderHom st.1).monotone hij)
        ((stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

namespace altSlice

variable [Quasicategory C] {p : K ⟶ C}

/-- An edge of the slice gives a factorisation of cocones in the homotopy category. -/
theorem cls_comp_constCls_eq_of_edge {h c : K ⊗ Δ[1] ⟶ C} {x z : C _⦋0⦌} (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const z)
    (e : Edge (coconeVertexOf h x h₀ h₁) (coconeVertexOf c z c₀ c₁)) (u : Edge x z)
    (hu : SSet.yonedaEquiv e.edge.1.2 = u.edge) :
    cls h h₀ h₁ ≫ constCls K u = cls c c₀ c₁ := by
  obtain ⟨⟨⟨G, v⟩, hG₀, hG₁⟩, he₀, he₁⟩ := e
  obtain rfl : v = SSet.yonedaEquiv.symm u.edge := SSet.yonedaEquiv.injective
    (hu.trans (Equiv.apply_symm_apply _ _).symm)
  have hend : ∀ (i : Fin 2) (g : K ⊗ Δ[1] ⟶ C),
      ((K ◁ stdSimplex.δ i) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ g →
      ((CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (K ◁ stdSimplex.δ i)) ▷ Δ[1]) ≫
          G = g := by
    intro i g hg
    rw [comp_whiskerRight_assoc, hg, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight,
      Category.id_comp]
  have hh : (ι₀ ▷ Δ[1]) ≫ G = h := hend 1 h (congrArg (fun w => w.1.1) he₀)
  have hc : (ι₁ ▷ Δ[1]) ≫ G = c := hend 0 c (congrArg (fun w => w.1.1) he₁)
  have sq := MapEdge.cls_square G (fst K Δ[1] ≫ p) c h (constEdge K u) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) c₀ c₁ h₀ h₁ (ι₀_constEdge u) (ι₁_constEdge u) hG₀ hc hh hG₁
  rw [MapEdge.cls_fst, Category.id_comp] at sq
  exact sq.symm

/-- A factorisation of cocones in the homotopy category gives an edge of the slice. -/
theorem exists_edge_of_cls_comp_constCls_eq {h c : K ⊗ Δ[1] ⟶ C} {x z : C _⦋0⦌}
    (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const x) (c₀ : ι₀ ≫ c = p)
    (c₁ : ι₁ ≫ c = SSet.const z) (u : Edge x z)
    (hu : cls h h₀ h₁ ≫ constCls K u = cls c c₀ c₁) :
    ∃ e : Edge (coconeVertexOf h x h₀ h₁) (coconeVertexOf c z c₀ c₁),
      SSet.yonedaEquiv e.edge.1.2 = u.edge := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  let G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ
  have hG₀ : ι₀ ≫ G = fst K Δ[1] ≫ p := by
    rw [← h₀, ← s₂]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove 0) (stdSimplex.asOrderHom q.2 l)))
  have hG₁ : ι₁ ≫ G = snd K Δ[1] ≫ SSet.yonedaEquiv.symm u.edge := by
    refine Eq.trans ?_ s₀
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  have hs : ∀ {j : Fin 3} (i : Fin 2) (g : K ⊗ Δ[1] ⟶ C), (K ◁ stdSimplex.δ j) ≫ σ = g →
      (∀ a b : Fin 2, b = i.succAbove 0 →
        (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) b a = j.succAbove a) →
      ((K ◁ stdSimplex.δ i) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ g := by
    intro j i g hg hij
    rw [← hg]
    ext m ⟨⟨k, t₀⟩, t⟩
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      hij (stdSimplex.asOrderHom t l) _
        (congrArg i.succAbove (Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom t₀ l) 0))))
  refine ⟨Edge.mk ⟨⟨G, SSet.yonedaEquiv.symm u.edge⟩, hG₀, hG₁⟩
    (Subtype.ext (Prod.ext (hs 1 h s₂ (by decide)) ?_))
    (Subtype.ext (Prod.ext (hs 0 c s₁ (by decide)) ?_)), Equiv.apply_symm_apply _ _⟩
  · refine (SSet.δ_comp_yonedaEquiv_symm 1 u.edge).trans ?_
    rw [u.src_eq]
    exact SSet.yonedaEquiv_symm_zero x
  · refine (SSet.δ_comp_yonedaEquiv_symm 0 u.edge).trans ?_
    rw [u.tgt_eq]
    exact SSet.yonedaEquiv_symm_zero z

end altSlice

namespace IsColimitCocone

variable [Quasicategory C] {p : K ⟶ C} {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}

/-- Every cocone factors through a colimit cocone in the homotopy category. -/
theorem exists_cls_comp_constCls_eq (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) {z : C _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom K C)) (mapVertex p) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const z))) :
    ∃ u : Edge x z, cls h h₀ h₁ ≫ constCls K u = m := by
  obtain ⟨c, c₀, c₁, rfl⟩ := MapEdge.exists_cls_eq m
  subst h₀
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf c₀ c₁
  obtain ⟨u, hu⟩ : ∃ u : Edge x z, SSet.yonedaEquiv e.edge.1.2 = u.edge :=
    ⟨(e.map (altSlice.forget _)).ofEq (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _), rfl⟩
  exact ⟨u, altSlice.cls_comp_constCls_eq_of_edge rfl h₁ c₀ c₁ e u hu⟩

/-- Two morphisms out of a colimit that agree after the colimit cocone are equal in the homotopy
category. -/
theorem homMk_eq_of_cls_comp_eq (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) {z : C _⦋0⦌} (u₁ u₂ : Edge x z)
    (hu : cls h h₀ h₁ ≫ constCls K u₁ = cls h h₀ h₁ ≫ constCls K u₂) :
    Truncated.HomotopyCategory.homMk u₁.toTruncated =
      Truncated.HomotopyCategory.homMk u₂.toTruncated := by
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls h h₀ h₁ ≫ constCls K u₁)
  obtain ⟨e₁, he₁⟩ :=
    altSlice.exists_edge_of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ u₁ hc.symm
  obtain ⟨e₂, he₂⟩ :=
    altSlice.exists_edge_of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ u₂ (hu.symm.trans hc.symm)
  obtain ⟨σ, hσ₀, hσ⟩ := exists_boundary_two e₁ (Edge.id _) e₂
  obtain ⟨s⟩ := hσ.1
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ h₁).1 hh 1 σ hσ₀)
  have ex : (altSlice.forget p).app _ (altSlice.coconeVertexOf h x h₀ h₁) = x :=
    SSet.yonedaEquiv_const _
  have ez : (altSlice.forget p).app _ (altSlice.coconeVertexOf c z c₀ c₁) = z :=
    SSet.yonedaEquiv_const _
  have t : Edge.CompStruct u₁ (Edge.id z) u₂ :=
    (s.map (altSlice.forget p)).ofEq (f₀₁ := u₁) (f₁₂ := Edge.id z) (f₀₂ := u₂) he₁
      ((SSet.σ_naturality_apply (altSlice.forget p) 0 _).trans (congrArg (C.σ 0) ez)) he₂
  refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated)
  exact (Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)

omit [Quasicategory C] in
/-- **Invertibility passes to colimits.**  If two maps of quasicategories carry a colimit cocone
to colimit cocones, a transformation between them that is invertible at the values of the
diagram is invertible at the vertex of the colimit. -/
theorem isInvertibleEdge_component [Quasicategory D] (H : C ⊗ Δ[1] ⟶ D)
    (hx : ι₁ ≫ h = SSet.const x)
    (h₀ : IsColimitCocone (h ≫ ι₀ ≫ H) ((ι₀ ≫ H).app _ x))
    (h₁ : IsColimitCocone (h ≫ ι₁ ≫ H) ((ι₁ ≫ H).app _ x))
    (hH : ∀ k : K _⦋0⦌, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const ((ι₀ ≫ h).app _ k)) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) := by
  let F := ι₀ ≫ H
  let G := ι₁ ≫ H
  let α : Edge (F.app _ x) (G.app _ x) := MapEdge.component H rfl rfl x
  let W : K ⊗ Δ[1] ⟶ D := ((ι₀ ≫ h) ▷ Δ[1]) ≫ H
  have hF₁ : ι₁ ≫ h ≫ F = SSet.const (F.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hG₁ : ι₁ ≫ h ≫ G = SSet.const (G.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hα : (ι₁ ▷ Δ[1]) ≫ (h ▷ Δ[1]) ≫ H = constEdge K α := by
    have e : (SSet.const x : K ⟶ C) ▷ Δ[1] =
        snd K Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) := by
      ext : 1 <;> simp
    rw [← comp_whiskerRight_assoc, hx, e, Category.assoc]
    refine congrArg (snd K Δ[1] ≫ ·) ?_
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hW : IsInvertibleTransformation W := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_) (hH k)
    rw [← Category.assoc, lift_whiskerRight, const_comp]
  have sq := MapEdge.cls_square ((h ▷ Δ[1]) ≫ H) (f := ι₀ ≫ h ≫ F)
    (g := SSet.const (F.app _ x)) (g' := ι₀ ≫ h ≫ G) (k := SSet.const (G.app _ x))
    (h ≫ F) (constEdge K α) W (h ≫ G) rfl hF₁ (ι₀_constEdge α) (ι₁_constEdge α)
    (by rw [ι₀_comp_assoc, Category.assoc]) (by rw [ι₁_comp_assoc, Category.assoc]) rfl hG₁
    (ι₀_comp_assoc _ _) hα (by rw [← comp_whiskerRight_assoc]) (ι₁_comp_assoc _ _)
  have := MapEdge.isIso_cls W
    (f := ι₀ ≫ h ≫ F) (g := ι₀ ≫ h ≫ G) (by rw [ι₀_comp_assoc, Category.assoc])
    (by rw [ι₁_comp_assoc, Category.assoc]) hW
  obtain ⟨γ, hγ⟩ := h₁.exists_cls_comp_constCls_eq rfl hG₁ (inv (cls W
    (f := ι₀ ≫ h ≫ F) (g := ι₀ ≫ h ≫ G) _ _) ≫ cls (h ≫ F) rfl hF₁)
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk α.toTruncated ≫
    Truncated.HomotopyCategory.homMk γ.toTruncated)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk γ.toTruncated ≫
    Truncated.HomotopyCategory.homMk α.toTruncated)
  obtain ⟨sa⟩ := (TwoCells.nonempty_compStruct_iff α γ a).2 ha.symm
  obtain ⟨sb⟩ := (TwoCells.nonempty_compStruct_iff γ α b).2 hb.symm
  have ea := h₀.homMk_eq_of_cls_comp_eq rfl hF₁ a (Edge.id _)
    ((congrArg (cls (h ≫ F) rfl hF₁ ≫ ·) (constCls_comp sa).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls K γ) sq).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγ).trans
          ((IsIso.hom_inv_id_assoc _ _).trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (constCls_id K _).symm))))))))
  have eb := h₁.homMk_eq_of_cls_comp_eq rfl hG₁ b (Edge.id _)
    ((congrArg (cls (h ≫ G) rfl hG₁ ≫ ·) (constCls_comp sb).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls K α) hγ).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq).trans
          ((IsIso.inv_hom_id_assoc _ _).trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (constCls_id K _).symm))))))))
  refine (MapEdge.isInvertibleTransformation_iff_at H rfl rfl x).2
    ⟨Truncated.HomotopyCategory.homMk γ.toTruncated, ?_, ?_⟩
  · exact ha.symm.trans (ea.trans (Truncated.HomotopyCategory.homMk_id _))
  · exact hb.symm.trans (eb.trans (Truncated.HomotopyCategory.homMk_id _))

end IsColimitCocone

end InfinityCat
