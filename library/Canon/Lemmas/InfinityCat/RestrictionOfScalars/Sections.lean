import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Restriction of scalars

For a left-tensored infinity-category, a family of algebras ending in the algebras of a family
of modules lifts to a family of modules with that end whose components are invertible on
underlying objects (the forgetful map is a Cartesian fibration with these Cartesian edges: Lurie,
*Higher algebra*, Corollary 4.2.3.2).  In particular restriction along a morphism of algebras
exists.

The lift is made in the vertical arrows of `M`: over each entry `[n]` one such arrow is chosen
with invertible marked component, and these are final over their images in `A`.

## Main results

* `InfinityCat.IsLeftTensored.exists_vertArrow_over`: the arrows at the entries.
* `InfinityCat.IsLeftTensored.exists_transformation_over`: the lifted family.
* `InfinityCat.IsLeftTensored.exists_isRestrictionOfScalars`: restriction exists.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MapEdge (component)
open MonoidalClosed (curry uncurry)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- A member of a family of maps is the restriction of its transpose. -/
theorem homVertexEquiv_symm_app_lift {O X : SSet.{u}} (g : L ⟶ (ihom O).obj X) (l : L _⦋0⦌) :
    (homVertexEquiv O X).symm (g.app _ l) = lift (𝟙 O) (SSet.const l) ≫ uncurry g := by
  rw [Equiv.symm_apply_eq, homVertexEquiv_eq_yonedaEquiv, ← Category.assoc,
    show fst O Δ[0] ≫ lift (𝟙 O) (SSet.const l) = O ◁ SSet.const l from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const]),
    MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry, const_comp,
    SSet.yonedaEquiv_const]

/-- A vertex of `N(Δᵒᵖ)` determines its number of entries. -/
theorem NDelta.eq_of_pt_eq {n m : ℕ}
    (h : NDelta.pt.{u} (fun _ : Fin 1 => ⦋n⦌) = NDelta.pt fun _ => ⦋m⦌) : n = m := by
  have h' : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌) = op (DeltaN.of fun _ => ⦋m⦌) :=
    nerveEquiv.symm.injective h
  exact congrArg SimplexCategory.len (congrFun (ULift.up_injective (Opposite.op_injective h')) 0)

/-- A vertical arrow of `A` into a value of `r` over `[n]` is the image of one whose marked
component is invertible, and that one is final over its image. -/
theorem IsLeftTensored.exists_vertArrow_over (hE : IsLeftTensored p r) {n : ℕ}
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsEquivalence
      (lift (fibreMap (p := r ≫ p) (q := p) r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F))
    (t : (vertArrows p (𝟙 A) r) _⦋0⦌)
    (ht : p.app _ ((vertArrows.π₀ p (𝟙 A) r).app _ t) = NDelta.pt fun _ => ⦋n⦌) :
    ∃ z, (arrowImage p r).app _ z = t ∧ IsFinalOver (arrowImage p r) z ∧
      ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌),
        (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
          (F.app _ ⟨vertArrowEdge p r z, h⟩) := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have : InnerFibration p' := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    quasicategory_fibre p' _
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let mt : (Δ[0] : SSet.{u}) ⟶ vertArrows p (𝟙 A) r := SSet.const t
  let W : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ A := vertArrows.arrow mt
  let y : M _⦋0⦌ := (vertArrows.π₁ p (𝟙 A) r).app _ t
  have hW : W ≫ p = SSet.const s := by
    rw [vertArrows.arrow_comp_proj, Category.id_comp, const_comp, comp_const]
    exact congrArg SSet.const ht
  have hy : y ∈ (fibre (r ≫ p) s).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff]
    refine (congrArg (fun φ => φ.app _ t) (vertArrows.π₁_comp_eq (q := p) (f₀ := 𝟙 A)
      (f₁ := r))).trans ?_
    exact ht
  have he : cylinderEdge W o ∈ (fibre p s).obj (op ⦋1⦌) := by
    refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
    rw [← cylinderEdge_comp, hW, cylinderEdge, comp_const]
    exact yonedaEquiv_const_one s
  let eA : (fibre p s : SSet.{u}) _⦋1⦌ := ⟨cylinderEdge W o, he⟩
  let e : Edge ((fibre p s : SSet.{u}).δ 1 eA)
      ((fibreMap (p := r ≫ p) (q := p) r rfl s).app _ ⟨y, hy⟩) :=
    Edge.mk eA rfl (Subtype.ext ((δ_zero_cylinderEdge W o).trans
      ((congrArg (fun φ => φ.app _ o) ((vertArrows.endIncl_one_arrow mt).trans (const_comp _ _))).trans
        (SSet.const_app_vertex _ _))))
  obtain ⟨x', e', he', hi⟩ := hF.exists_edge_over (isIsofibration_fibreMap p r hE.isIsofibration s) e
  let x₀ : (Δ[0] : SSet.{u}) ⟶ M := SSet.const x'.1
  let x₁ : (Δ[0] : SSet.{u}) ⟶ M := SSet.const y
  let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ M :=
    fst _ _ ≫ SSet.yonedaEquiv.symm e'.edge ≫ (fibre (r ≫ p) s).ι
  have hH₀ : endIncl 0 _ ≫ H = x₀ := by
    simp only [H, x₀, lift_fst_assoc, const_comp]
    refine congrArg SSet.const ?_
    rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero]
    exact congrArg Subtype.val e'.src_eq
  have hH₁ : endIncl 1 _ ≫ H = x₁ := by
    simp only [H, x₁, lift_fst_assoc, const_comp]
    refine congrArg SSet.const ?_
    rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_one]
    exact congrArg Subtype.val e'.tgt_eq
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
    x₀ x₁ H (hH₀.trans (Category.comp_id _).symm) (hH₁.trans (Category.comp_id _).symm)
    (by
      simp only [H, x₀, Category.assoc, fibre_ι_comp, comp_const, Category.id_comp, const_comp]
      exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 x'.2).symm)
  let z := m.app _ o
  have hz : vertArrowEdge p r z = e'.edge.1 := by
    rw [vertArrowEdge_app, hma, cylinderEdge, lift_fst_assoc, Category.id_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  have himage : m ≫ arrowImage p r = mt := by
    have hpoint : ∀ {X : SSet.{u}} (G : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ X),
        fst _ _ ≫ SSet.yonedaEquiv.symm (cylinderEdge G o) = G := fun G => by
      rw [cylinderEdge, Equiv.symm_apply_apply, ← Category.assoc,
        show fst Δ[1] (Δ[0] : SSet.{u}) ≫ lift (𝟙 _) (SSet.const o) = 𝟙 _ from
          CartesianMonoidalCategory.hom_ext _ _ (by simp)
            (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
    have hr' : H ≫ r = W := by
      simp only [H, Category.assoc]
      refine (congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)).trans (hpoint W)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg Subtype.val he'
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀, ← hH₀, Category.assoc, hr',
        vertArrows.endIncl_zero_arrow, Category.comp_id]
    · rw [Category.assoc, arrowImage_π₁, hm₁]
      exact (SSet.const_comp _ _).symm
    · rw [arrow_comp_arrowImage, hma, hr']
  have hzs : (r ≫ p).app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z) = s := by
    rw [show (vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z = x'.1 from
      (congrArg (fun φ => φ.app _ o) hm₀).trans (SSet.const_app_vertex _ _)]
    exact (vertex_mem_fibre_iff _ _ _).1 x'.2
  have hzi : ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) s).obj (op ⦋1⦌),
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        (F.app _ ⟨vertArrowEdge p r z, h⟩) := fun h => by
    rwa [show (⟨vertArrowEdge p r z, h⟩ : (fibre (r ≫ p) s : SSet.{u}) _⦋1⦌) = e'.edge from
      Subtype.ext hz]
  exact ⟨z, (congrArg (fun φ => φ.app _ o) himage).trans (SSet.const_app_vertex _ _),
    isFinalOver_arrowImage hE.isIsofibration hE.isDeltaMonoidal.isCoCartesianFibration
      hE.isCoCartesianFibration hE.isCoCartesianEdge_map z hzs hF hzi, hzi⟩

/-- The transpose of a family of modules lies over the projection. -/
theorem uncurry_leftModules_comp (g : L ⟶ (leftModules p r : SSet.{u})) :
    uncurry (g ≫ (leftModules p r).ι) ≫ r ≫ p = fst _ _ := by
  have h := uncurry_sections_comp
    (g ≫ Subcomplex.homOfLE (show leftModules p r ≤ sections (r ≫ p) (𝟙 _) from inf_le_left))
  rwa [Category.assoc, Subcomplex.homOfLE_ι, Category.comp_id] at h

/-- The transpose of a family of algebras lies over the projection. -/
theorem uncurry_algebraObjects_comp (e : L ⟶ algebraObjects p) :
    uncurry (e ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι) ≫ p = fst _ _ := by
  have h := uncurry_sections_comp
    (e ≫ Subcomplex.homOfLE (show DeltaAlg (𝟙 _) p ≤ sections p (𝟙 _) from inf_le_left))
  rwa [Category.assoc, Subcomplex.homOfLE_ι, Category.comp_id] at h

/-- An edge over the entry `[0]` whose marked image is invertible is invertible in the fibre. -/
theorem IsLeftTensored.exists_invertible_of_marked_zero (hE : IsLeftTensored p r)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge 0) F)
    (ε : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋1⦌)
    (h : (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge (F.app _ ε)) :
    SSet.IsInvertibleEdge (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ε := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have := hE.isIsofibration.1
  let v : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨K, ⟨hK, hKc⟩, K₀, K₁⟩ := hF
  have hsq := homMk_component_square K K₀ K₁ (Edge.mk' ε)
  have hov : ∀ w, π.app _ (component K K₀ K₁ w).edge = (NDelta 1).σ 0 v := fun w =>
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc]; exact (congrArg (fun φ => SSet.yonedaEquiv (_ ≫ φ)) hK).trans
            (component_snd_yonedaEquiv_symm _ w))).trans lastVertexEdge_zero_edge
  have hiso : ∀ w, IsIso (HomotopyCategory.homMk (component K K₀ K₁ w).toTruncated) := fun w =>
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      ⟨(IsCoCartesianEdge.invStruct_of_degenerate (p := π) (hKc w) (hov w)).some⟩
  have := hiso ((fibre (r ≫ p) v : SSet.{u}).δ 1 ε)
  have := hiso ((fibre (r ≫ p) v : SSet.{u}).δ 0 ε)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk
    ((Edge.mk' ε).map (F ≫ (tensoredUnderlying p r).ι))).1
      (LocalizationExistence.isInvertibleEdge_app (tensoredUnderlying p r).ι h)
  have : IsIso (HomotopyCategory.homMk ((Edge.mk' ε).map (fibre (r ≫ p) v).ι).toTruncated ≫
      HomotopyCategory.homMk
        (component K K₀ K₁ ((fibre (r ≫ p) v : SSet.{u}).δ 0 ε)).toTruncated) := by
    rw [← hsq]
    infer_instance
  have hi : IsIso (HomotopyCategory.homMk ((Edge.mk' ε).map (fibre (r ≫ p) v).ι).toTruncated) :=
    IsIso.of_isIso_comp_right _
      (HomotopyCategory.homMk (component K K₀ K₁ ((fibre (r ≫ p) v : SSet.{u}).δ 0 ε)).toTruncated)
  have : Quasicategory (fibre π v : SSet.{u}) := quasicategory_fibre π v
  obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := π) (s := v)
    ((isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hi))
    ((congrArg (fun φ => φ.app _ ε) (fibre_ι_comp π v)).trans (const_app_one v ε))
  rw [show ε = e from Subtype.ext he.symm]
  exact (isInvertibleEdge_iff_edge _).1 hei

/-- The edge of a cylinder of sections at an entry and a member. -/
noncomputable abbrev sectionEdge (H : NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) ⟶ M)
    (k : (NDelta.{u} 1) _⦋0⦌) (x : L _⦋0⦌) : M _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const k) (lift (SSet.const x) (𝟙 Δ[1])) ≫ H)

/-- A cylinder in `A` of families of sections, with end in the image of `y`, lifts to one with
end `y` whose edges at the entries have invertible marked components. -/
theorem IsLeftTensored.exists_sections_over (hE : IsLeftTensored p r)
    (F : ∀ n : ℕ, (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (hF : ∀ n, IsEquivalence
      (lift (fibreMap (p := r ≫ p) (q := p) r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) (F n)))
    (y : NDelta.{u} 1 ⊗ L ⟶ M) (fA : NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) ⟶ A)
    (hfA : fA ≫ p = fst _ _) (h₁ : NDelta.{u} 1 ◁ ι₁ ≫ fA = y ≫ r) :
    ∃ H : NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) ⟶ M, H ≫ r = fA ∧ NDelta.{u} 1 ◁ ι₁ ≫ H = y ∧
      ∀ n (x : L _⦋0⦌) (h : sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x ∈
          (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌)),
        (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
          ((F n).app _ ⟨sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x, h⟩) := by
  let B : SSet.{u} := NDelta.{u} 1 ⊗ L
  let c : Δ[1] ⊗ B ⟶ NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))
  let d : NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) ⟶ Δ[1] ⊗ B :=
    lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))
  let W : Δ[1] ⊗ B ⟶ A := c ≫ fA
  have hWp : W ≫ p = snd _ _ ≫ fst _ _ := by
    rw [Category.assoc, hfA, lift_fst]
  have hW₁ : endIncl 1 B ≫ W = y ≫ r := by
    have e : endIncl 1 B ≫ c = NDelta.{u} 1 ◁ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [c, B])
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [c, ι₁]) (by simp [c, ι₁, comp_const]))
    rw [reassoc_of% e, h₁]
  obtain ⟨τ, hτ₀, hτ₁, hτa⟩ := vertArrows.exists_lift (q := p) (f₀ := 𝟙 A) (f₁ := r)
    (endIncl 0 B ≫ W) y W (Category.comp_id _).symm hW₁
    (by rw [Category.id_comp, show (endIncl 0 B ≫ W) ≫ p = fst _ _ from
      (Category.assoc _ _ _).trans (by rw [hWp, lift_snd_assoc, Category.id_comp]), hWp])
  have hτs : ∀ b : B _⦋0⦌, p.app _ ((vertArrows.π₀ p (𝟙 A) r).app _ (τ.app _ b)) = b.1 :=
    fun b => congrArg (fun φ => φ.app _ b) (show τ ≫ vertArrows.π₀ p (𝟙 A) r ≫ p = fst _ _ by
      rw [reassoc_of% hτ₀, hWp, lift_snd_assoc, Category.id_comp])
  -- the arrows at the entries
  have hz : ∀ b : B _⦋0⦌, ∃ z, (arrowImage p r).app _ z = τ.app _ b ∧
      IsFinalOver (arrowImage p r) z ∧ ∀ n, b.1 = (NDelta.pt fun _ => ⦋n⦌) →
        ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌),
          (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
            ((F n).app _ ⟨vertArrowEdge p r z, h⟩) := by
    intro b
    obtain ⟨n, hn⟩ := NDelta.exists_pt_eq b.1
    obtain ⟨z, hz₁, hz₂, hz₃⟩ :=
      hE.exists_vertArrow_over (hF n) (τ.app _ b) ((hτs b).trans hn.symm)
    refine ⟨z, hz₁, hz₂, fun m hm => ?_⟩
    obtain rfl := NDelta.eq_of_pt_eq (hn.trans hm)
    exact hz₃
  choose χ hχ hχf hχi using hz
  obtain ⟨f₀, hf₀⟩ := exists_hom_vertexSubcomplex χ
  obtain ⟨m, hmf, hmτ⟩ := IsFinalOver.exists_extension (π := arrowImage p r) (vertexSubcomplex B)
    mem_vertexSubcomplex f₀ τ
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const w
      change (arrowImage p r).app d (f₀.app d _) = τ.app d (B.map _ v)
      refine (congrArg ((arrowImage p r).app d) (NatTrans.naturality_apply f₀
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex B : SSet.{u}) _⦋0⦌))).trans ?_
      rw [hf₀, NatTrans.naturality_apply, hχ]
      exact (NatTrans.naturality_apply τ _ v).symm))
    (fun n b _ _ => by rw [hf₀]; exact hχf _)
  have hm : ∀ b, m.app _ b = χ b := fun b =>
    (congrArg (fun φ : (vertexSubcomplex B : SSet.{u}) ⟶ _ =>
      φ.app _ ⟨b, mem_vertexSubcomplex b⟩) hmf).trans (hf₀ b)
  have hΦr : vertArrows.arrow m ≫ r = W := by rw [← arrow_comp_arrowImage, hmτ, hτa]
  have hΦ₁ : endIncl 1 B ≫ vertArrows.arrow m = y := by
    rw [vertArrows.endIncl_one_arrow, Category.comp_id, ← arrowImage_π₁, reassoc_of% hmτ, hτ₁]
  refine ⟨d ≫ vertArrows.arrow m, ?_, ?_, fun n x => ?_⟩
  · rw [Category.assoc, hΦr, ← Category.assoc]
    exact (congrArg (· ≫ fA) (CartesianMonoidalCategory.hom_ext _ _ (by simp [c, d, B])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [c, d, B]) (by simp [c, d, B])))).trans
        (Category.id_comp _)
  · rw [← hΦ₁, ← Category.assoc]
    exact congrArg (· ≫ vertArrows.arrow m) (CartesianMonoidalCategory.hom_ext _ _
      (by simp [d, B, ι₁, comp_const])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [d, B, ι₁]) (by simp [d, B, ι₁])))
  · have e : sectionEdge (d ≫ vertArrows.arrow m) (NDelta.pt fun _ => ⦋n⦌) x =
        vertArrowEdge p r (χ (NDelta.pt (fun _ => ⦋n⦌), x)) := by
      rw [← hm (NDelta.pt (fun _ => ⦋n⦌), x)]
      refine Eq.trans ?_ (vertArrowEdge_app p r m _).symm
      change SSet.yonedaEquiv (_ ≫ _) = SSet.yonedaEquiv (_ ≫ _)
      rw [← Category.assoc]
      refine congrArg SSet.yonedaEquiv (congrArg (· ≫ vertArrows.arrow m) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [d]) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [d, B]
        exact (SSet.const_comp (Y := NDelta.{u} 1 ⊗ L) (NDelta.pt (fun _ => ⦋n⦌), x)
          (fst (NDelta.{u} 1) L)).symm
      · simp [d, B]
        exact (SSet.const_comp (Y := NDelta.{u} 1 ⊗ L) (NDelta.pt (fun _ => ⦋n⦌), x)
          (snd (NDelta.{u} 1) L)).symm
    rw [e]
    exact hχi (NDelta.pt (fun _ => ⦋n⦌), x) n rfl

/-- The starts of a cylinder of sections with module ends, algebra starts in `A` and invertible
marked components are modules. -/
theorem IsLeftTensored.isLeftModule_start (hE : IsLeftTensored p r)
    (F : ∀ n : ℕ, (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (hF : ∀ n, IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) (F n))
    (H : NDelta.{u} 1 ⊗ (L ⊗ Δ[1]) ⟶ M) (hH : H ≫ r ≫ p = fst _ _) (x : L _⦋0⦌)
    (ha : IsDeltaAlg (𝟙 _) p ((lift (𝟙 _) (SSet.const x ≫ ι₀) ≫ H) ≫ r))
    (hy : IsLeftModule p r (lift (𝟙 _) (SSet.const x ≫ ι₁) ≫ H))
    (hz : ∀ n (h : sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x ∈
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌)),
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((F n).app _ ⟨sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x, h⟩)) :
    IsLeftModule p r (lift (𝟙 _) (SSet.const x ≫ ι₀) ≫ H) := by
  let T : NDelta.{u} 1 ⊗ Δ[1] ⟶ M := lift (fst _ _) (lift (SSet.const x) (snd _ _)) ≫ H
  have e₀ : ι₀ ≫ T = lift (𝟙 _) (SSet.const x ≫ ι₀) ≫ H := by
    rw [← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₀])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₀, comp_const])
        (by simp [ι₀, comp_const])))
  have e₁ : ι₁ ≫ T = lift (𝟙 _) (SSet.const x ≫ ι₁) ≫ H := by
    rw [← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₁])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₁, comp_const])
        (by simp [ι₁, comp_const])))
  refine hE.isLeftModule_of_transformation T e₀ e₁ ?_ ha hy F hF fun n hn => ?_
  · rw [Category.assoc, hH, lift_fst]
  · have e : (component T e₀ e₁ (NDelta.pt fun _ => ⦋n⦌)).edge =
        sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x := by
      change SSet.yonedaEquiv (_ ≫ T) = _
      rw [sectionEdge, ← Category.assoc]
      exact congrArg SSet.yonedaEquiv (congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _
        (by simp) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))))
    have hn' : sectionEdge H (NDelta.pt fun _ => ⦋n⦌) x ∈
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌) := by rw [← e]; exact hn
    rw [show (⟨_, hn⟩ : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋1⦌) =
      ⟨_, hn'⟩ from Subtype.ext e]
    exact hz n hn'

/-- **A family of algebras lifts from the end.**  The lifted family has the given end and
components that are invertible on underlying objects. -/
theorem IsLeftTensored.exists_transformation_over (hE : IsLeftTensored p r)
    (g : L ⟶ (leftModules p r : SSet.{u})) (e : L ⊗ Δ[1] ⟶ algebraObjects p)
    (he : ι₁ ≫ e = g ≫ leftModulesToAlgebras p r) :
    ∃ h : L ⊗ Δ[1] ⟶ (leftModules p r : SSet.{u}),
      h ≫ leftModulesToAlgebras p r = e ∧ ι₁ ≫ h = g ∧
        IsInvertibleTransformation (h ≫ leftModulesUnderlyingMap p r) := by
  choose F hF hFe using hE.segal
  obtain ⟨H, hHr, hH₁, hHi⟩ := hE.exists_sections_over F hFe
    (uncurry (g ≫ (leftModules p r).ι)) (uncurry (e ≫ (DeltaAlg (𝟙 _) p).ι))
    (uncurry_algebraObjects_comp e)
    (by rw [← MonoidalClosed.uncurry_natural_left, reassoc_of% he, leftModulesToAlgebras,
      Subcomplex.lift_ι, ← Category.assoc, MonoidalClosed.uncurry_natural_right])
  have hHp : H ≫ r ≫ p = fst _ _ := by rw [reassoc_of% hHr, uncurry_algebraObjects_comp]
  obtain ⟨G, hG⟩ := exists_hom_sections (π := r ≫ p) (u := 𝟙 (NDelta.{u} 1)) H
    (by rw [hHp, Category.comp_id])
  let h₀ := G ≫ (sections (r ≫ p) (𝟙 (NDelta.{u} 1))).ι
  have hval : ∀ v, (homVertexEquiv _ M).symm (h₀.app _ v) = lift (𝟙 _) (SSet.const v) ≫ H :=
    fun v => (homVertexEquiv_symm_app_lift h₀ v).trans (by rw [hG])
  have hend : ∀ x : L _⦋0⦌,
      IsLeftModule p r (lift (𝟙 (NDelta.{u} 1)) (SSet.const x ≫ ι₁) ≫ H) := fun x => by
    have e : lift (𝟙 (NDelta.{u} 1)) (SSet.const x ≫ ι₁) ≫ H =
        (homVertexEquiv _ M).symm (g.app _ x).1 :=
      Eq.trans (by rw [← hH₁, ← Category.assoc, lift_whiskerLeft])
        (homVertexEquiv_symm_app_lift (g ≫ (leftModules p r).ι) x).symm
    rw [e]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ x).2.2
  have hmem : ∀ v : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      IsLeftModule p r ((homVertexEquiv _ M).symm (h₀.app _ v)) := by
    rintro ⟨x, ε⟩
    obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective ε
    match i with
    | 1 =>
      refine (congrArg (IsLeftModule p r) ((hval _).trans ?_)).mpr (hend x)
      rw [const_comp]
      congr 3
    | 0 =>
      have e₀ : lift (𝟙 (NDelta.{u} 1)) (SSet.const x ≫ ι₀) =
          lift (𝟙 (NDelta.{u} 1)) (SSet.const ((x, stdSimplex.obj₀Equiv.symm 0) :
            (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) := by
        rw [const_comp]
        congr 2
      refine (congrArg (IsLeftModule p r) ((hval _).trans ?_)).mpr
        (hE.isLeftModule_start F hF H hHp x ?_ (hend x) fun n => hHi n x)
      · rw [e₀]
      · rw [e₀, Category.assoc, hHr]
        exact (congrArg (IsDeltaAlg (𝟙 _) p)
          (homVertexEquiv_symm_app_lift (e ≫ (DeltaAlg (𝟙 _) p).ι) _)).mp
            ((vertex_mem_fullSubcomplex_iff _).1
              (e.app _ ((x, stdSimplex.obj₀Equiv.symm 0) : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌)).2.2)
  have hrange : Subcomplex.range h₀ ≤ leftModules p r := by
    rintro d _ ⟨w, rfl⟩
    refine ⟨(G.app _ w).2, fun v => ?_⟩
    have h := hmem ((L ⊗ Δ[1] : SSet.{u}).map v.op w)
    rwa [NatTrans.naturality_apply] at h
  refine ⟨Subcomplex.lift h₀ hrange, ?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, leftModulesToAlgebras,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, hG, hHr]
  · rw [← cancel_mono (leftModules p r).ι, Category.assoc, Subcomplex.lift_ι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, hG, hH₁]
  · let k₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
    let ε := SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ Subcomplex.lift h₀ hrange ≫ leftModulesUnderlyingMap p r)
    have hε : ε.1 = sectionEdge H k₀ x := by
      have key : Subcomplex.lift h₀ hrange ≫ leftModulesUnderlyingMap p r ≫
          (tensoredUnderlying p r).ι = h₀ ≫ evalVertex M k₀ :=
        (congrArg (Subcomplex.lift h₀ hrange ≫ ·) (Subcomplex.lift_ι _ _)).trans
          (Subcomplex.lift_ι_assoc _ _ _)
      change (tensoredUnderlying p r).ι.app _ ε = _
      refine (SSet.yonedaEquiv_comp _ (tensoredUnderlying p r).ι).symm.trans
        (congrArg SSet.yonedaEquiv ?_)
      simp only [Category.assoc]
      refine (congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·) key).trans ?_
      rw [evalVertex, comp_lift_assoc, comp_lift_assoc, comp_const, comp_const, Category.comp_id,
        ← MonoidalClosed.uncurry_id_eq_ev, ← lift_whiskerLeft_assoc,
        ← MonoidalClosed.uncurry_natural_left, Category.comp_id, hG]
    have hi := hE.exists_invertible_of_marked_zero (hF 0) ε (by
      have hmem : sectionEdge H k₀ x ∈ (fibre (r ≫ p) k₀).obj (op ⦋1⦌) := hε ▸ ε.2
      rw [show ε = (⟨_, hmem⟩ : (fibre (r ≫ p) k₀ : SSet.{u}) _⦋1⦌) from Subtype.ext hε]
      exact hHi 0 x hmem)
    let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
    have : InnerFibration π := hE.isCoCartesianFibration.1
    have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
    exact (isInvertibleEdge_iff_edge _).2 hi

/-- **Restriction of scalars exists.** -/
theorem IsLeftTensored.exists_isRestrictionOfScalars (hE : IsLeftTensored p r)
    {a b : (algebraObjects p) _⦋0⦌} (f : Edge a b) :
    ∃ G : leftModulesOver p r b ⟶ leftModulesOver p r a, IsRestrictionOfScalars f G := by
  have he : ι₁ ≫ snd (leftModulesOver p r b) Δ[1] ≫ SSet.yonedaEquiv.symm f.edge =
      (fibre (leftModulesToAlgebras p r) b).ι ≫ leftModulesToAlgebras p r := by
    rw [ι₁_snd_assoc, const_comp, fibre_ι_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  obtain ⟨h, hθ, h₁, hi⟩ := hE.exists_transformation_over _ _ he
  have h₀ : (ι₀ ≫ h) ≫ leftModulesToAlgebras p r = SSet.const a := by
    rw [Category.assoc, hθ, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, f.src_eq]
  exact ⟨Subcomplex.lift (ι₀ ≫ h) (range_le_fibre _ _ _ h₀), h, hθ,
    (Subcomplex.lift_ι _ _).symm, h₁, hi⟩

end InfinityCat
