import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.PrLDuality.ArrowFamilies

/-!
# Terminal arrows and universal arrows of homotopy categories

When a functor `f` has terminal arrows to all objects, its terminal arrows induce bijections
`Hom(x, c) ≅ Hom(f x, d)` in the homotopy categories.  Conversely an arrow with this property,
to an object that has some terminal arrow, is terminal.

## Main results

* `InfinityCat.IsHomUniversal`.
* `InfinityCat.IsTerminalArrow.isHomUniversal`, `InfinityCat.IsHomUniversal.isTerminalArrow`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The arrow `α : f c ⟶ d` is universal for the homotopy categories. -/
def IsHomUniversal (f : C ⟶ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (α : Edge (f.app _ c) d) : Prop :=
  ∀ x : C _⦋0⦌, Function.Bijective fun
    h : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ HomotopyCategory.mk c =>
      (SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)).map h ≫
        HomotopyCategory.homMk α.toTruncated

/-- Universality only depends on the object and the simplex of the arrow. -/
theorem IsHomUniversal.congr {f : C ⟶ D} {c c' : C _⦋0⦌} {d d' : D _⦋0⦌}
    {α : Edge (f.app _ c) d} {α' : Edge (f.app _ c') d'} (h : IsHomUniversal f α) (hc : c = c')
    (he : α.edge = α'.edge) : IsHomUniversal f α' := by
  subst hc
  obtain rfl : d = d' := α.tgt_eq.symm.trans ((congrArg _ he).trans α'.tgt_eq)
  obtain rfl := Edge.ext he
  exact h

/-- Two universal arrows to one object are related by an invertible morphism. -/
theorem IsHomUniversal.isIso {f : C ⟶ D} {c c₀ : C _⦋0⦌} {d : D _⦋0⦌}
    {α : Edge (f.app _ c) d} {α₀ : Edge (f.app _ c₀) d} (hα : IsHomUniversal f α)
    (hα₀ : IsHomUniversal f α₀)
    (h : HomotopyCategory.mk (V := (truncation 2).obj C) c ⟶ HomotopyCategory.mk c₀)
    (hh : (SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)).map h ≫
      HomotopyCategory.homMk α₀.toTruncated = HomotopyCategory.homMk α.toTruncated) : IsIso h := by
  obtain ⟨k, hk⟩ := (hα c₀).2 (HomotopyCategory.homMk α₀.toTruncated)
  replace hk : (SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)).map k ≫
      HomotopyCategory.homMk α.toTruncated = HomotopyCategory.homMk α₀.toTruncated := hk
  refine ⟨k, (hα c).1 ?_, (hα₀ c₀).1 ?_⟩
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hk).trans (hh.trans (Category.id_comp _).symm))
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hh).trans (hk.trans (Category.id_comp _).symm))

/-- The vertex of `arrowsFrom f` of an arrow. -/
noncomputable def arrowVertex {f : C ⟶ D} (c : C _⦋0⦌) (α : D _⦋1⦌) (h : D.δ 1 α = f.app _ c) :
    (arrowsFrom f) _⦋0⦌ :=
  SSet.yonedaEquiv (arrowsFrom.mk (SSet.yonedaEquiv.symm c)
    (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm α) (by
      rw [SSet.yonedaEquiv_symm_zero, const_comp, ← h]
      ext k x
      change (SSet.yonedaEquiv.symm α).app k _ = D.map _ (D.δ 1 α)
      refine Eq.trans ?_ (Functor.map_comp_apply D _ _ α)
      exact congrArg (fun φ => D.map φ α) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => rfl))))))

/-- The object of the vertex of an arrow. -/
theorem base_arrowVertex {f : C ⟶ D} (c : C _⦋0⦌) (α : D _⦋1⦌) (h : D.δ 1 α = f.app _ c) :
    (arrowsFrom.base f).app _ (arrowVertex c α h) = c := by
  rw [arrowVertex, ← SSet.yonedaEquiv_comp, arrowsFrom.mk_base, Equiv.apply_symm_apply]

/-- The arrow of the vertex of an arrow. -/
theorem vertexArrow_arrowVertex {f : C ⟶ D} (c : C _⦋0⦌) (α : D _⦋1⦌) (h : D.δ 1 α = f.app _ c) :
    vertexArrow (arrowVertex c α h) = α := by
  rw [vertexArrow, arrowVertex, Equiv.symm_apply_apply, arrowsFrom.homotopy_mk, arrowAt]
  exact (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm α))).trans
    (Equiv.apply_symm_apply _ _)

/-- The target of a vertex of `arrowsFrom f` is that of its arrow. -/
theorem π_app_eq {f : C ⟶ D} (z : (arrowsFrom f) _⦋0⦌) :
    (arrowsFrom.π f).app _ z = D.δ 0 (vertexArrow z) := by
  rw [vertexArrow, δ_zero_arrowAt, endMap_one_swap, arrowsFrom.ι₁_homotopy,
    SSet.yonedaEquiv_symm_zero,
    const_comp, const_app_zero]

/-- A terminal arrow is final over the target. -/
theorem isFinalOver_π_of_isTerminalArrow [Quasicategory D] {f : C ⟶ D}
    {z : (arrowsFrom f) _⦋0⦌}
    (hz : IsTerminalArrow f ((arrowsFrom.base f).app _ z) (vertexArrow z)) :
    IsFinalOver (arrowsFrom.π f) z := by
  intro n σ τ hστ hlast
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let last := boundaryVertex.{u} n (Fin.last (n + 1))
  let a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D :=
    lift (snd Δ[1] _) (fst Δ[1] _) ≫ arrowsFrom.homotopy σ
  obtain ⟨τc, l, hτc, hl, hl₀, hl₁⟩ := exists_terminal_arrow_boundary
    (F := fst C Δ[0] ≫ f) (fun c e =>
      LocalizationExistence.isInvertibleEdge_app f (isInvertibleEdge_map_const c)) τ
    (SSet.const pt) (σ ≫ arrowsFrom.base f) a
    (by rw [endMap_zero_swap, arrowsFrom.ι₀_homotopy, lift_fst_assoc])
    (by rw [endMap_one_swap, arrowsFrom.ι₁_homotopy, hστ])
    (by
      rw [show memberAt (fst C Δ[0] ≫ f) ((SSet.const pt : Δ[n + 1] ⟶ Δ[0]).app _
          (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) = f from
        (lift_fst_assoc _ _ _).trans (Category.id_comp f), ← vertexArrow_app, hlast]
      rw [show (σ ≫ arrowsFrom.base f).app _ last = (arrowsFrom.base f).app _ z from
        congrArg ((arrowsFrom.base f).app _) hlast]
      exact hz)
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ D := lift (snd _ Δ[1]) (fst _ Δ[1]) ≫ l
  have hsw : ∀ (Y : SSet.{u}),
      lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ lift (snd Y Δ[1]) (fst Y Δ[1]) = 𝟙 _ := fun Y => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  have hH₀ : ι₀ ≫ H = τc ≫ f := by
    rw [← endMap_zero_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, hl₀,
      lift_fst_assoc]
  have hH₁ : ι₁ ≫ H = τ := by
    rw [← endMap_one_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, hl₁]
  refine ⟨arrowsFrom.mk τc H hH₀, arrowsFrom.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, arrowsFrom.mk_base, hτc]
  · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk]
    refine (Eq.trans ?_ (congrArg (lift (snd _ Δ[1]) (fst _ Δ[1]) ≫ ·) hl)).trans ?_
    · rw [← Category.assoc, ← Category.assoc]
      rfl
    · rw [← Category.assoc]
      conv_rhs => rw [← Category.id_comp (arrowsFrom.homotopy σ)]
      rfl
  · rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, hH₁]

/-- If `f` has terminal arrows to all objects, its terminal arrows are universal for the homotopy
categories. -/
theorem IsTerminalArrow.isHomUniversal [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)
    {c₀ : C _⦋0⦌} {d₀ : D _⦋0⦌} (α₀ : Edge (f.app _ c₀) d₀)
    (hα₀ : IsTerminalArrow f c₀ α₀.edge) : IsHomUniversal f α₀ := by
  classical
  have hchoice : ∀ d : D _⦋0⦌, ∃ z : (arrowsFrom f) _⦋0⦌, (arrowsFrom.π f).app _ z = d ∧
      IsFinalOver (arrowsFrom.π f) z ∧
      (d = d₀ → (arrowsFrom.base f).app _ z = c₀ ∧ vertexArrow z = α₀.edge) := fun d => by
    by_cases hd : d = d₀
    · refine ⟨arrowVertex c₀ α₀.edge α₀.src_eq, ?_, isFinalOver_π_of_isTerminalArrow ?_,
        fun _ => ⟨base_arrowVertex _ _ _, vertexArrow_arrowVertex _ _ _⟩⟩
      · rw [π_app_eq, vertexArrow_arrowVertex, α₀.tgt_eq, hd]
      · rwa [base_arrowVertex, vertexArrow_arrowVertex]
    · obtain ⟨c, α, h₁, h₀, ht⟩ := hex d
      refine ⟨arrowVertex c α h₁, ?_, isFinalOver_π_of_isTerminalArrow ?_,
        fun h => absurd h hd⟩
      · rw [π_app_eq, vertexArrow_arrowVertex, h₀]
      · rwa [base_arrowVertex, vertexArrow_arrowVertex]
  choose m hm hfin hm₀ using hchoice
  obtain ⟨s, hs, hsπ⟩ := IsFinalOver.exists_extension_vertices m (𝟙 D) hm
    fun _ _ _ => hfin _
  have hfin' : ∀ d, IsFinalOver (arrowsFrom.π f) (s.app _ d) := fun d => (hs d).symm ▸ hfin d
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
  let f' : C' ⟶ D' := ObjectProperty.homMk f
  let g' : D' ⟶ C' := ObjectProperty.homMk (s ≫ arrowsFrom.base f)
  obtain ⟨W, hW₀, hW₁, hWπ⟩ := arrowsFrom.exists_unit_prism hsπ hfin'
  let adj : InfinityCat.Adjunction f' g' :=
    { unit := W ≫ arrowsFrom.base f
      counit := arrowsFrom.homotopy s
      ι₀_unit := by
        rw [← Category.assoc, hW₀, arrowsFrom.idArrow_base]
      ι₁_unit := by
        rw [← Category.assoc, hW₁, Category.assoc]
        rfl
      ι₀_counit := arrowsFrom.ι₀_homotopy s
      ι₁_counit := (arrowsFrom.ι₁_homotopy s).trans hsπ
      left_triangle := arrowsFrom.exists_left_prism (F := f') (G := g') hsπ rfl hW₀ hW₁ hWπ
      right_triangle := arrowsFrom.exists_right_prism hsπ hfin' hW₀ hW₁ hWπ }
  have hc : (arrowsFrom.base f).app _ (s.app _ d₀) = c₀ := by rw [hs]; exact (hm₀ d₀ rfl).1
  let e : Edge (f.app _ (g'.hom.app _ d₀)) d₀ :=
    TwoCells.componentEdge (f := g' ≫ f') (g := 𝟙 D') adj.counit adj.ι₀_counit adj.ι₁_counit d₀
  have he : e.edge = α₀.edge := by
    refine Eq.trans ?_ ((vertexArrow_app s d₀).symm.trans ((congrArg vertexArrow (hs d₀)).trans
      (hm₀ d₀ rfl).2))
    rfl
  refine IsHomUniversal.congr (α := e) (fun x => ?_) hc he
  have h := (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x)
    (HomotopyCategory.mk d₀)).symm.bijective
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_)) h
  exact (adj.homotopyCategoryAdjunction.homEquiv_counit (X := HomotopyCategory.mk x)
    (Y := HomotopyCategory.mk d₀) (g := g)).symm

/-- In a family of arrows to `d` over an interval, the first arrow is the image of the edge of
objects followed by the second arrow, in the homotopy category. -/
theorem homMk_map_comp_of_family [Quasicategory D] {f : C ⟶ D} {B : SSet.{u}}
    {S : Δ[1] ⊗ B ⟶ arrowsFrom f} {d : D _⦋0⦌} (hSπ : S ≫ arrowsFrom.π f = SSet.const d)
    (b : B _⦋0⦌) {c c₀ : C _⦋0⦌} (he : Edge c c₀)
    (hhe : he.edge = homotopyTrace (lift (snd B Δ[1]) (fst B Δ[1]) ≫ S ≫ arrowsFrom.base f) b)
    (α : Edge (f.app _ c) d)
    (hα : α.edge = vertexArrow (S.app _ (stdSimplex.obj₀Equiv.symm 0, b)))
    (α₀ : Edge (f.app _ c₀) d)
    (hα₀ : α₀.edge = vertexArrow (S.app _ (stdSimplex.obj₀Equiv.symm 1, b))) :
    (SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)).map
      (HomotopyCategory.homMk he.toTruncated) ≫ HomotopyCategory.homMk α₀.toTruncated =
        HomotopyCategory.homMk α.toTruncated := by
  let Φ : (Δ[1] ⊗ B : SSet.{u}) ⊗ Δ[1] ⟶ D := arrowsFrom.homotopy S
  let v : Fin 2 → (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌ := fun i => (stdSimplex.obj₀Equiv.symm i, b)
  let p : Edge (v 0) (v 1) :=
    Edge.mk (X := (Δ[1] ⊗ B : SSet.{u})) (SSet.yonedaEquiv (𝟙 Δ[1]), B.σ 0 b)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (SSet.δ_comp_σ_succ_apply (S := B) (i := 0) b))
      (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (SSet.δ_comp_σ_self_apply (S := B) (i := 0) b))
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have key := LocalizationExistence.homMk_square Φ p q
  have hright : (Φ.app _ ((Edge.id (v 1)).edge, q.edge) : D _⦋1⦌) = α₀.edge := by
    refine Eq.trans ?_ ((vertexArrow_app S (v 1)).symm.trans hα₀.symm)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Φ.app _ ((Δ[1] ⊗ B : SSet.{u}).map φ.op (v 1),
      SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _)
  have hbottom : (Φ.app _ ((Edge.id (v 0)).edge, q.edge) : D _⦋1⦌) = α.edge := by
    refine Eq.trans ?_ ((vertexArrow_app S (v 0)).symm.trans hα.symm)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Φ.app _ ((Δ[1] ⊗ B : SSet.{u}).map φ.op (v 0),
      SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _)
  have htop : (Φ.app _ (p.edge, (Edge.id (stdSimplex.obj₀Equiv.symm 1 :
      (Δ[1] : SSet.{u}) _⦋0⦌)).edge) : D _⦋1⦌) = (Edge.id d).edge := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((arrowsFrom.ι₁_homotopy S).trans hSπ) _) p.edge).trans ?_)
    · rfl
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op d) (Subsingleton.elim _ _)
  have hleft : (Φ.app _ (p.edge, (Edge.id (stdSimplex.obj₀Equiv.symm 0 :
      (Δ[1] : SSet.{u}) _⦋0⦌)).edge) : D _⦋1⦌) = (he.map f).edge := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (arrowsFrom.ι₀_homotopy S) _) p.edge).trans ?_)
    · rfl
    · change f.app _ _ = f.app _ he.edge
      rw [hhe]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => f.app _ ((arrowsFrom.base f).app _
        (S.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), B.map φ.op b)))) (Subsingleton.elim _ _)
  refine (HoCat.square_congr key hleft hright hbottom htop).trans ?_
  exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- An arrow that is universal for the homotopy categories, to an object with a terminal arrow
that is universal too, is terminal. -/
theorem IsHomUniversal.isTerminalArrow [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
    {c c₀ : C _⦋0⦌} {d : D _⦋0⦌} {α : Edge (f.app _ c) d} (hα : IsHomUniversal f α)
    {α₀ : Edge (f.app _ c₀) d} (hu₀ : IsHomUniversal f α₀)
    (ht₀ : IsTerminalArrow f c₀ α₀.edge) : IsTerminalArrow f c α.edge := by
  intro n σ a ha₀ ha₁ hσ hlastα
  rw [α.tgt_eq] at ha₁ ⊢
  let B : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v, v ∈ A.obj (op ⦋0⦌) := fun v => by simp [A, boundary_obj_eq_univ]
  let last : B _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  have hsw : ∀ (Y : SSet.{u}),
      lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ lift (snd Y Δ[1]) (fst Y Δ[1]) = 𝟙 _ := fun Y => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  let H : B ⊗ Δ[1] ⟶ D := lift (snd B Δ[1]) (fst B Δ[1]) ≫ a
  have hH₀ : ι₀ ≫ H = σ ≫ f := by
    rw [← endMap_zero_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, ha₀]
  have hH₁ : ι₁ ≫ H = SSet.const d := by
    rw [← endMap_one_swap, ← Category.assoc (lift (snd Δ[1] _) _), hsw, Category.id_comp, ha₁]
  let z₀ := arrowVertex c₀ α₀.edge α₀.src_eq
  have hz₀ : IsFinalOver (arrowsFrom.π f) z₀ := isFinalOver_π_of_isTerminalArrow (by
    rwa [base_arrowVertex, vertexArrow_arrowVertex])
  let s₀ : B ⟶ arrowsFrom f := arrowsFrom.mk σ H hH₀
  have hs₀ : s₀ ≫ arrowsFrom.π f = SSet.const d := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, hH₁]
  have hd₀ : (arrowsFrom.π f).app _ z₀ = d := by
    rw [π_app_eq, vertexArrow_arrowVertex, α₀.tgt_eq]
  -- a cylinder to the terminal arrow
  obtain ⟨gE, hgE₀, hgE₁⟩ := exists_cylinder_ends (snd Δ[1] B ≫ s₀)
    (SSet.const z₀ : Δ[1] ⊗ B ⟶ arrowsFrom f)
  let f₀ : (endsSub B : SSet.{u}) ⟶ arrowsFrom f := HomInitial.endMap 0 _ ≫ gE
  have hf₀₀ : ∀ k (x : B.obj k) h, f₀.app k ⟨(endSimplex k 0, x), h⟩ = s₀.app k x :=
    fun k x h => hgE₀ k _ x h
  have hf₀₁ : ∀ k (x : B.obj k) h, f₀.app k ⟨(endSimplex k 1, x), h⟩ =
      (arrowsFrom f).map (SimplexCategory.const k.unop ⦋0⦌ 0).op z₀ :=
    fun k x h => hgE₁ k _ x h
  obtain ⟨S, hS, hSπ⟩ := IsFinalOver.exists_extension (π := arrowsFrom.π f) (endsSub B)
    vertex_mem_endsSub f₀
    (SSet.const d) (by
      ext k ⟨⟨t, x⟩, h⟩
      obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex k i := exists_eq_of_mem_endsSub h
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · refine Eq.trans ?_ ((congrArg ((arrowsFrom.π f).app k) (hf₀₀ k x h)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ k) x))
        rfl
      · refine Eq.trans ?_ ((congrArg ((arrowsFrom.π f).app k) (hf₀₁ k x h)).trans ?_)
        · rfl
        rw [NatTrans.naturality_apply, hd₀]
        rfl)
    fun m b _ hbA => by
      have hlast := (ends_of_notMem_endsSub hbA).2
      let bl := (Δ[1] ⊗ B : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
      have hbl : bl = (endSimplex (op ⦋0⦌) 1, bl.2) :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun _ => hlast) rfl
      refine Eq.mpr (congrArg (IsFinalOver _) ?_) hz₀
      refine (congrArg (f₀.app _) (Subtype.ext hbl)).trans
        ((hf₀₁ _ _ (endSimplex_mem_endsSub 1 _)).trans (const_app_zero z₀ last))
  have hS₀ : ∀ k (x : B.obj k), S.app k (endSimplex k 0, x) = s₀.app k x := fun k x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hS k)
      ⟨_, endSimplex_mem_endsSub 0 x⟩).trans (hf₀₀ k x _)
  have hS₁ : ∀ k (x : B.obj k), S.app k (endSimplex k 1, x) =
      (arrowsFrom f).map (SimplexCategory.const k.unop ⦋0⦌ 0).op z₀ := fun k x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hS k)
      ⟨_, endSimplex_mem_endsSub 1 x⟩).trans (hf₀₁ k x _)
  let HC : B ⊗ Δ[1] ⟶ C := lift (snd B Δ[1]) (fst B Δ[1]) ≫ S ≫ arrowsFrom.base f
  have hHC₁ : ι₁ ≫ HC = A.ι ≫ SSet.const c₀ := by
    ext k x
    refine (congrArg ((arrowsFrom.base f).app k) (hS₁ k x)).trans ?_
    rw [NatTrans.naturality_apply, base_arrowVertex]
    rfl
  have hHC₀ : ι₀ ≫ HC = σ := by
    ext k x
    exact (congrArg ((arrowsFrom.base f).app k) (hS₀ k x)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsFrom.mk_base σ H hH₀) k) x)
  -- its component at the last vertex is invertible
  let he : Edge c c₀ := Edge.mk (homotopyTrace HC last)
    ((δ_one_component HC last).trans (by rw [hHC₀]; exact hσ))
    ((δ_zero_component HC last).trans (by rw [hHC₁, comp_const]; exact const_app_zero c₀ last))
  have hsq := homMk_map_comp_of_family hSπ last he rfl α
    (hlastα.symm.trans (by
      rw [show a = lift (snd Δ[1] B) (fst Δ[1] B) ≫ arrowsFrom.homotopy s₀ by
        rw [arrowsFrom.homotopy_mk, ← Category.assoc, hsw, Category.id_comp], ← vertexArrow_app]
      exact congrArg vertexArrow (hS₀ _ last).symm))
    α₀ ((vertexArrow_arrowVertex c₀ α₀.edge α₀.src_eq).symm.trans
      (congrArg vertexArrow ((hS₁ _ last).trans (const_app_zero z₀ last)).symm))
  have hiso : IsIso (HomotopyCategory.homMk he.toTruncated) := hα.isIso hu₀ _ hsq
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk he hiso
  obtain ⟨Hfull, hHfull, hHfull₁⟩ := exists_cylinder_extension A hA HC (SSet.const c₀) hHC₁
    fun m b _ hb => by
      refine ⟨I.ofEq (congrArg (homotopyTrace HC)
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => ?_)))⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      exact le_antisymm (hi.symm.le.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
        (Fin.le_last _)
  -- the arrows
  let GA : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    lift (lift (snd _ _) (fst _ _ ≫ fst B Δ[1])) (fst _ _ ≫ snd B Δ[1]) ≫ arrowsFrom.homotopy S
  let r : Fin 2 → (B ⟶ Δ[1] ⊗ B) := fun i =>
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 B)
  have hGA : ∀ i : Fin 2, ![ι₀, ι₁] i ≫ GA = arrowsFrom.homotopy (r i ≫ S) := fun i => by
    rw [arrowsFrom.homotopy_comp, ← Category.assoc]
    refine congrArg (· ≫ arrowsFrom.homotopy S) ?_
    fin_cases i <;> rfl
  have hr₀ : r 0 ≫ S = s₀ :=
    SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => hS₀ k x
  have hr₁ : r 1 ≫ S = SSet.const z₀ :=
    SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => hS₁ k x
  have hGA₀ : ι₀ ≫ GA = H :=
    (hGA 0).trans ((congrArg _ hr₀).trans (arrowsFrom.homotopy_mk σ H hH₀))
  have hGA₁ : ι₁ ≫ GA = snd B Δ[1] ≫ SSet.yonedaEquiv.symm α₀.edge := by
    refine (hGA 1).trans ((congrArg _ (hr₁.trans ((comp_const
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[0]) z₀).symm.trans
      (congrArg (_ ≫ ·) (SSet.yonedaEquiv_symm_zero z₀).symm)))).trans ?_)
    rw [arrowsFrom.homotopy_comp]
    exact (congrArg (_ ≫ ·) ((congrArg arrowsFrom.homotopy (Equiv.symm_apply_apply _ _)).trans
      (arrowsFrom.homotopy_mk _ _ _))).trans (whiskerRight_snd_assoc _ _ _)
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_one A GA (Hfull ≫ f)
    (fst _ _ ≫ SSet.const d) (snd _ _ ≫ SSet.yonedaEquiv.symm α₀.edge)
    (by
      refine Eq.trans ?_ ((congrArg (· ≫ f) hHfull).symm.trans (Category.assoc _ _ _))
      have h := congrArg (fun φ => lift (snd B Δ[1]) (fst B Δ[1]) ≫ φ) (arrowsFrom.ι₀_homotopy S)
      refine Eq.trans ?_ (h.trans (by simp only [HC, Category.assoc]))
      rfl)
    (by
      have h := congrArg (fun φ => lift (snd B Δ[1]) (fst B Δ[1]) ≫ φ)
        ((arrowsFrom.ι₁_homotopy S).trans hSπ)
      refine Eq.trans ?_ (h.trans ?_)
      · rfl
      · rfl)
    (by
      rw [hGA₁]
      exact (whiskerRight_snd_assoc _ _ _).symm)
    (by
      rw [← Category.assoc ι₁, hHfull₁, const_comp]
      ext k x
      refine Eq.trans ?_ (congrArg (D.map _) α₀.src_eq)
      change (SSet.yonedaEquiv.symm α₀.edge).app k _ = _
      refine Eq.trans ?_ (Functor.map_comp_apply D _ _ α₀.edge)
      exact congrArg (fun φ => D.map φ α₀.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => rfl)))))
    (by
      rw [ι₁_fst_assoc]
      ext k x
      refine Eq.trans ?_ (congrArg (D.map _) α₀.tgt_eq)
      change (SSet.yonedaEquiv.symm α₀.edge).app k _ = _
      refine Eq.trans ?_ (Functor.map_comp_apply D _ _ α₀.edge)
      exact congrArg (fun φ => D.map φ α₀.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => rfl)))))
    fun m b _ => by
      obtain ⟨J⟩ := isInvertibleEdge_map_const d
      refine ⟨J.ofEq ?_⟩
      rw [homotopyTrace_fst, const_app_zero]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op d) (Subsingleton.elim _ _)
  refine ⟨ι₀ ≫ Hfull, lift (snd Δ[1] _) (fst Δ[1] _) ≫ ι₀ ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hHfull, hHC₀]
  · have h := congrArg (lift (snd Δ[1] B) (fst Δ[1] B) ≫ ι₀ ≫ ·) hLA
    rw [hGA₀] at h
    refine Eq.trans ?_ (h.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) (hsw B)).trans (Category.id_comp a))))
    rfl
  · rw [endMap_zero_swap, ← ι₀_comp_assoc, hL₀, Category.assoc]
  · rw [endMap_one_swap, ← ι₀_comp_assoc, hL₁, ι₀_fst_assoc]

end InfinityCat
