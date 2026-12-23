import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport

/-!
# A colimit cone over a fibration is a transformation followed by a colimit cocone

A colimit cone over a coCartesian fibration over a nerve moves along coCartesian edges to the fibre
over its apex, where it becomes a colimit cocone.  The homotopy that moves it is invertible at the
apex.  So the cocone of the cone is the composite of a coCartesian transformation of diagrams and
a colimit cocone of the fibre with the same vertex (Lurie, *Higher topos theory*,
Propositions 4.3.1.9 and 4.3.1.10).

## Main results

* `InfinityCat.exists_triangle_of_homotopy`
* `InfinityCat.NerveCone.exists_triangle_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MapEdge (cls cls_comp_cls_iff)

noncomputable section

namespace InfinityCat

section

variable {X Y C : SSet.{u}} (H : Δ[1] ⊗ Y ⟶ C)

/-- The homotopy of maps out of `X` that a map to the source of a homotopy gives. -/
abbrev pullHomotopy (g : X ⟶ Y) : X ⊗ Δ[1] ⟶ C :=
  lift (snd _ _) (fst _ _ ≫ g) ≫ H

/-- It starts at the start. -/
theorem ι₀_pullHomotopy (g : X ⟶ Y) : ι₀ ≫ pullHomotopy H g = g ≫ atEnd 0 H := by
  rw [comp_lift_assoc, ι₀_snd, ι₀_fst_assoc, comp_lift_assoc, comp_const, Category.comp_id]

/-- It ends at the end. -/
theorem ι₁_pullHomotopy (g : X ⟶ Y) : ι₁ ≫ pullHomotopy H g = g ≫ atEnd 1 H := by
  rw [comp_lift_assoc, ι₁_snd, ι₁_fst_assoc, comp_lift_assoc, comp_const, Category.comp_id]

/-- Its component at a vertex is the component at the image. -/
theorem component_pullHomotopy (g : X ⟶ Y) (k : X _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ pullHomotopy H g) =
      component H (g.app _ k) := by
  rw [comp_lift_assoc, lift_snd, lift_fst_assoc, const_comp]

/-- **The square of a homotopy of cocones**: the cocone at the start followed by the edge of the
vertices is the homotopy of the diagrams followed by the cocone at the end. -/
theorem cls_square_of_homotopy [SSet.Quasicategory C] (f : X ⊗ Δ[1] ⟶ Y) {v : Y _⦋0⦌}
    (hv : ι₁ ≫ f = SSet.const v) {x x' : C _⦋0⦌} (e : Edge x x') (he : e.edge = component H v)
    {a b : X ⊗ Δ[1] ⟶ C} (ha : f ≫ atEnd 0 H = a) (hb : f ≫ atEnd 1 H = b)
    (a₁ : ι₁ ≫ a = SSet.const x) (b₁ : ι₁ ≫ b = SSet.const x')
    (t₀ : ι₀ ≫ pullHomotopy H (ι₀ ≫ f) = ι₀ ≫ a) (t₁ : ι₁ ≫ pullHomotopy H (ι₀ ≫ f) = ι₀ ≫ b) :
    cls a rfl a₁ ≫ constCls X e = cls (pullHomotopy H (ι₀ ≫ f)) t₀ t₁ ≫ cls b rfl b₁ := by
  refine MapEdge.cls_square (pullHomotopy H f) a (constEdge X e) _ b rfl a₁
    (ι₀_constEdge e) (ι₁_constEdge e) t₀ t₁ rfl b₁ ((ι₀_pullHomotopy H f).trans ha) ?_ ?_
    ((ι₁_pullHomotopy H f).trans hb)
  · rw [constEdge, he, Equiv.symm_apply_apply, comp_lift_assoc, comp_lift_assoc, comp_const,
      Category.comp_id, whiskerRight_snd, whiskerRight_fst_assoc, hv, comp_const]
  · rw [comp_lift_assoc, whiskerRight_snd, whiskerRight_fst_assoc]

/-- **A homotopy of cocones whose end is a colimit cocone of `U`** with an invertible edge between
the vertices factors its start through a colimit cocone of `U`. -/
theorem exists_triangle_of_homotopy [SSet.Quasicategory C] {U : SSet.{u}} [SSet.Quasicategory U]
    (i : U ⟶ C) (f : X ⊗ Δ[1] ⟶ Y) {v : Y _⦋0⦌} (hv : ι₁ ≫ f = SSet.const v) (F : Y ⟶ U)
    (hF : F ≫ i = atEnd 1 H) (hc : IsColimitCocone (f ≫ F) (F.app _ v)) {y : U _⦋0⦌}
    (e : Edge y (F.app _ v)) (I : e.InvStruct) (he : i.app _ e.edge = component H v) :
    ∃ (σ : X ⊗ Δ[2] ⟶ C) (c : X ⊗ Δ[1] ⟶ U), X ◁ stdSimplex.δ 1 ≫ σ = f ≫ atEnd 0 H ∧
      X ◁ stdSimplex.δ 2 ≫ σ = pullHomotopy H (ι₀ ≫ f) ∧ X ◁ stdSimplex.δ 0 ≫ σ = c ≫ i ∧
        IsColimitCocone c y := by
  obtain ⟨hx, -⟩ := id hc
  obtain ⟨c, c₀, c₁, hcc⟩ := MapEdge.exists_cls_eq (cls (f ≫ F) rfl hx ≫ constCls X I.inv)
  obtain ⟨ε, hε⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl hx c₀ c₁ I.inv hcc.symm
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hcc.symm
  let a : X ⊗ Δ[1] ⟶ C := f ≫ atEnd 0 H
  let b : X ⊗ Δ[1] ⟶ C := (f ≫ F) ≫ i
  have hb : f ≫ atEnd 1 H = b := (congrArg (f ≫ ·) hF.symm).trans (Category.assoc _ _ _).symm
  have a₁ : ι₁ ≫ a = SSet.const (i.app _ y) := by
    rw [← Category.assoc, hv, const_comp]
    exact congrArg SSet.const ((NerveCone.δ_component H v 0).symm.trans
      ((congrArg (C.δ 1) he.symm).trans (e.map i).src_eq))
  have b₁ : ι₁ ≫ b = SSet.const (i.app _ (F.app _ v)) := by rw [← Category.assoc, hx, const_comp]
  have t₀ : ι₀ ≫ pullHomotopy H (ι₀ ≫ f) = ι₀ ≫ a :=
    (ι₀_pullHomotopy _ _).trans (Category.assoc _ _ _)
  have t₁ : ι₁ ≫ pullHomotopy H (ι₀ ≫ f) = ι₀ ≫ b :=
    (ι₁_pullHomotopy _ _).trans ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hb))
  have hci₀ : ι₀ ≫ c ≫ i = ι₀ ≫ b := by rw [← Category.assoc, c₀, Category.assoc]
  have hci₁ : ι₁ ≫ c ≫ i = SSet.const (i.app _ y) := by rw [← Category.assoc, c₁, const_comp]
  have tri : cls b rfl b₁ ≫ constCls X (I.inv.map i) = cls (c ≫ i) hci₀ hci₁ :=
    (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ ≫ i, by rw [← Category.assoc, τ₂],
      by rw [← Category.assoc, τ₀, constEdge, constEdge, Category.assoc,
          SSet.yonedaEquiv_symm_comp]; rfl, by rw [← Category.assoc, τ₁]⟩
  have sq := cls_square_of_homotopy H f hv (e.map i) he rfl hb a₁ b₁ t₀ t₁
  have key : cls (pullHomotopy H (ι₀ ≫ f)) t₀ t₁ ≫ cls (c ≫ i) hci₀ hci₁ = cls a rfl a₁ :=
    calc _ = cls (pullHomotopy H (ι₀ ≫ f)) t₀ t₁ ≫ cls b rfl b₁ ≫ constCls X (I.inv.map i) :=
          congrArg (_ ≫ ·) tri.symm
      _ = (cls (pullHomotopy H (ι₀ ≫ f)) t₀ t₁ ≫ cls b rfl b₁) ≫ constCls X (I.inv.map i) :=
          (Category.assoc _ _ _).symm
      _ = (cls a rfl a₁ ≫ constCls X (e.map i)) ≫ constCls X (I.inv.map i) :=
          congrArg (· ≫ constCls X (I.inv.map i)) sq.symm
      _ = cls a rfl a₁ ≫ constCls X (e.map i) ≫ constCls X (I.inv.map i) := Category.assoc _ _ _
      _ = cls a rfl a₁ ≫ constCls X ((Edge.id y).map i) :=
          congrArg (_ ≫ ·) (constCls_comp (I.homInvId.map i))
      _ = cls a rfl a₁ := by
          rw [Edge.map_id, constCls_id, Category.comp_id]
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 key
  exact ⟨σ, c, σ₁, σ₂, σ₀, (hc.iff_isInvertibleEdge hx c₀ c₁ ε).2
    (isInvertibleEdge_of_edge_eq (f := I.inv) hε.symm ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)⟩

end

namespace NerveCone

variable {K D : Type u} [Category.{0} K] [Category.{0} D] {C : SSet.{u}} {q : C ⟶ nerve D}

/-- **A colimit cone over a coCartesian fibration is a coCartesian transformation followed by a
colimit cocone** of the fibre over its apex. -/
theorem exists_triangle_of_isColimitOver (hp : IsCoCartesianFibration q)
    (γ : Join K (Fin 1) ⥤ D) {s : (nerve D) _⦋0⦌} (hγ : nerveEquiv.symm (γ.obj (.right 0)) = s)
    (hcolim : HasColimitsOfShape (nerve K) (fibre q s : SSet.{u}))
    (Fc : nerve (Join K (Fin 1)) ⟶ C) (hFq : Fc ≫ q = nerveMap γ) (hcol : IsColimitOver q Fc)
    (y : (fibre q s : SSet.{u}) _⦋0⦌) (hy : y.1 = Fc.app _ (rightVertex K 0 0)) :
    ∃ (σ : nerve K ⊗ Δ[2] ⟶ C) (c : nerve K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})),
      nerve K ◁ stdSimplex.δ 1 ≫ σ = cylinder K ≫ Fc ∧
        (∀ k : (nerve K) _⦋0⦌, IsCoCartesianEdge q
          (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ))) ∧
        nerve K ◁ stdSimplex.δ 0 ≫ σ = c ≫ (fibre q s).ι ∧ IsColimitCocone c y := by
  have := hp.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_fibre q s
  obtain ⟨H, F, e, I, -, hH₀, hH, hF, he, hc⟩ := exists_fibreCone_of_isColimitOver hp γ hγ hcolim
    (𝟭 K) ((Export.isCofinal_iff_o _).1 (isCofinal_nerveMap_of_adjunction Adjunction.id)) Fc hFq
    hcol y hy
  obtain ⟨σ, c, σ₁, σ₂, σ₀, hcy⟩ :=
    exists_triangle_of_homotopy H (fibre q s).ι (cylinder K) ι₁_cylinder F hF hc e I he
  refine ⟨σ, c, σ₁.trans (congrArg (cylinder K ≫ ·) hH₀), fun k ↦ ?_, σ₀, hcy⟩
  have e₂ : lift (SSet.const k) (stdSimplex.δ 2) ≫ σ =
      lift (SSet.const k) (𝟙 Δ[1]) ≫ pullHomotopy H (ι₀ ≫ cylinder K) := by
    rw [← σ₂, lift_whiskerLeft_assoc, Category.id_comp]
  rw [e₂, component_pullHomotopy]
  exact hH _

end NerveCone

end InfinityCat
