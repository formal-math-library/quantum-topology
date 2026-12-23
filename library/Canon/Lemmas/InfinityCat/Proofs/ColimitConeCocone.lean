import Canon.Bridge.Proofs.InfinityCat.NerveCone.CylinderBridge
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Colimit cones over the point give colimit cocones

A colimit cone over the point in a quasicategory, on a diagram that has a colimit cocone, gives a
colimit cocone on the cylinder: it and the cone of the given cocone are the two faces of a cone
on the join with the interval, whose edge between the vertices is invertible.

## Main results

* `InfinityCat.NerveCone.IsColimitOver.isColimitCocone_cylinder`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K]

/-- A vertex of the interval as a map of vertices. -/
abbrev endVertex (j : Fin 2) : Fin (0 + 1) ↪o Fin (1 + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ j)
    fun a b h ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h.ne

/-- The cone at a vertex of the interval in the folded prism. -/
theorem topIncl_foldFirst_endVertex (j : Fin 2) :
    Cyl.topIncl (K := K) (r := 0) ⋙ Cyl.foldFirst ⋙ mapVertices K (endVertex j).toOrderHom =
      (Functor.prod (Functor.prod (𝟭 K) ((Functor.const (Fin (0 + 1))).obj (j : Fin (1 + 1))))
        (𝟭 (Fin 2))) ⋙ Cyl.topIncl ⋙ Cyl.foldFirst := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨⟨k, i⟩, e⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
    have h := leOfHom f.2
    match e, e' with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => rfl

/-- A map on the rim of the interval with given cones at the two vertices. -/
theorem exists_rim_one {X : SSet.{max u v}} (F F' : nerve (Join K (Fin 1)) ⟶ X)
    (h : nerveMap (Join.inclLeft K (Fin 1)) ≫ F = nerveMap (Join.inclLeft K (Fin 1)) ≫ F') :
    ∃ f : (rim K 1 : SSet.{max u v}) ⟶ X, ∀ (j : Fin 2) (d : SimplexCategoryᵒᵖ)
      (y : (nerve (Join K (Fin (0 + 1)))).obj d) hy,
        f.app d ⟨(nerveMap (mapVertices K (endVertex j).toOrderHom)).app d y, hy⟩ =
          (![F, F'] j).app d y := by
  let ε (j : Fin 2) := nerveMap (mapVertices K (endVertex j).toOrderHom)
  have : ∀ j, Mono (ε j) := fun j ↦
    have := fun d ↦ (mono_iff_injective _).2 (nerveMap_mapVertices_injective (K := K) (endVertex j) d)
    NatTrans.mono_of_mono_app _
  let g (j : Fin 2) : (Subcomplex.range (ε j) : SSet.{max u v}) ⟶ X :=
    inv (Subcomplex.toRange (ε j)) ≫ ![F, F'] j
  have hg : ∀ j d y hy, (g j).app d ⟨(ε j).app d y, hy⟩ = (![F, F'] j).app d y := fun j d y hy ↦
    congrArg (fun φ : nerve (Join K (Fin (0 + 1))) ⟶ X ↦ φ.app d y)
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (ε j)) (![F, F'] j))
  have hleft : ∀ (j : Fin 2), Join.inclLeft K (Fin (0 + 1)) ⋙
      mapVertices K (endVertex j).toOrderHom = Join.inclLeft K (Fin (1 + 1)) := fun j ↦
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  obtain ⟨f, hf₀, hf₁⟩ := exists_glue (Subcomplex.range (ε 0)) (Subcomplex.range (ε 1)) (rim K 1)
    (by
      rintro ⟨⟨d⟩⟩ x ⟨l, hl⟩
      have key : ∀ j : Fin 2, j ≠ l → x ∈ (Subcomplex.range (ε j)).obj (op ⦋d⦌) := fun j hj ↦
        exists_comp_mapVertices_eq (endVertex j) x fun i m hm ↦
          ⟨0, by
            have : l ≠ m := fun e ↦ hl i (e ▸ hm)
            change j = m
            clear hm hl
            revert this hj
            revert j m
            revert l
            decide⟩
      rcases eq_or_ne (0 : Fin 2) l with rfl | h0
      · exact Or.inr (key 1 (by decide))
      · exact Or.inl (key 0 h0))
    (g 0) (g 1) fun ⟨⟨d⟩⟩ x ⟨y, hy⟩ ⟨y', hy'⟩ ↦ by
      subst hy
      have hl : ∀ i, ∃ a, (y : ComposableArrows (Join K (Fin (0 + 1))) d).obj i = .left a ∧
          ∃ a', (y' : ComposableArrows (Join K (Fin (0 + 1))) d).obj i = .left a' := fun i ↦ by
        have e := Functor.congr_obj hy' i
        change (mapVertices K _).obj ((y' : ComposableArrows _ d).obj i) =
          (mapVertices K _).obj ((y : ComposableArrows _ d).obj i) at e
        rcases hi : (y : ComposableArrows (Join K (Fin (0 + 1))) d).obj i with a | l <;>
          rcases hi' : (y' : ComposableArrows (Join K (Fin (0 + 1))) d).obj i with a' | l' <;>
          rw [hi, hi'] at e
        · exact ⟨a, rfl, a', rfl⟩
        · exact nomatch e
        · exact nomatch e
        · exact absurd (Join.right.inj e) (show ¬ ((1 : Fin 2) = 0) by decide)
      obtain ⟨y₀, rfl⟩ := exists_comp_inclLeft_eq y fun i ↦ (hl i).imp fun _ h ↦ h.1
      obtain ⟨y₁, rfl⟩ := exists_comp_inclLeft_eq y' fun i ↦ (hl i).choose_spec.2
      obtain rfl : y₁ = y₀ := comp_inclLeft_injective
        ((congrArg (y₁ ⋙ ·) (hleft 1)).symm.trans
          ((hy'.trans rfl).trans (congrArg (y₀ ⋙ ·) (hleft 0))))
      refine (hg 0 _ _ _).trans (Eq.trans ?_ ((congrArg ((g 1).app _)
        (Subtype.ext hy'.symm)).trans (hg 1 _ _ ⟨_, rfl⟩)).symm)
      exact congrArg (fun φ : nerve K ⟶ X ↦ φ.app (op ⦋d⦌) y₁) h
  refine ⟨f, fun j d y hy ↦ ?_⟩
  match j with
  | 0 => exact (hf₀ d _ hy ⟨y, rfl⟩).trans (hg 0 d y _)
  | 1 => exact (hf₁ d _ hy ⟨y, rfl⟩).trans (hg 1 d y _)

/-- **A colimit cone over the point is a colimit cocone** on the cylinder, if its diagram has a
colimit cocone. -/
theorem IsColimitOver.isColimitCocone_cylinder {C : SSet.{max u v}} [Quasicategory C]
    {F : nerve (Join K (Fin 1)) ⟶ C} (hF : IsColimitOver (Limits.terminal.from C) F)
    (hex : ∃ (h : nerve K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      ι₀ ≫ h = nerveMap (Join.inclLeft K (Fin 1)) ≫ F ∧ IsColimitCocone h x) :
    IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) := by
  have : Quasicategory (⊤_ SSet.{max u v}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{max u v})) (𝟙 _)]
    exact innerFibrations.id_mem _
  have : InnerFibration (Limits.terminal.from C) :=
    (quasicategory_iff_innerFibration _).1 inferInstance
  obtain ⟨h, x, hd, hh⟩ := hex
  obtain ⟨F', hd', hx', hF'⟩ := exists_cone h x hh.choose
  have hF'c : IsColimitCocone (cylinder K ≫ F') (F'.app _ (rightVertex K 0 0)) := by
    have := hF' (𝟙 C) (by rwa [Category.comp_id])
    rw [Category.comp_id] at this
    rw [hx']
    exact this
  have hF'o := isColimitOver_of_isColimitCocone Limits.terminalIsTerminal (Limits.terminal.from C) hF'c
  obtain ⟨f, hf⟩ := exists_rim_one F F' (hd.symm.trans hd'.symm)
  have hzero : inclZero K 1 = mapVertices K (endVertex 0).toOrderHom :=
    CategoryTheory.Functor.hext (fun z ↦ by rcases z with a | b <;> rfl)
      fun a b g ↦ by cases g <;> rfl
  have hone : mapVertices K (succVertices 0) = mapVertices K (endVertex 1).toOrderHom :=
    CategoryTheory.Functor.hext (fun z ↦ by
      rcases z with a | b
      · rfl
      · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) b 0
        rfl) fun a b g ↦ by
      cases g with
      | left => rfl
      | right b c g =>
        obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      | edge c d =>
        obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
  obtain ⟨G, hG, -⟩ := hF 0 f (Limits.terminal.from _) (Limits.terminal.hom_ext _ _) (by
    ext d y
    refine (congrArg (f.app d) (Subtype.ext (congrArg
      (fun Φ : Join K (Fin 1) ⥤ Join K (Fin 2) ↦ (nerveMap Φ).app d y) hzero) :
        (toRim 0).app d y = ⟨_, Eq.mp (congrArg (fun Φ : Join K (Fin 1) ⥤ Join K (Fin 2) ↦
      (nerveMap Φ).app d y ∈ (rim K 1).obj d) hzero) (nerveMap_inclZero_mem_rim 0 y)⟩)).trans ?_
    exact hf 0 d y (Eq.mp (congrArg (fun Φ : Join K (Fin 1) ⥤ Join K (Fin 2) ↦
      (nerveMap Φ).app d y ∈ (rim K 1).obj d) hzero) (nerveMap_inclZero_mem_rim 0 y)))
  have hmem : ∀ (j : Fin 2) d (y : (nerve (Join K (Fin (0 + 1)))).obj d),
      (nerveMap (mapVertices K (endVertex j).toOrderHom)).app d y ∈ (rim K 1).obj d :=
    fun j d y ↦ ⟨j.rev, fun i e ↦ by
      change (mapVertices K _).obj ((y : ComposableArrows _ d.unop.len).obj i) = _ at e
      rcases hi : (y : ComposableArrows (Join K (Fin (0 + 1))) d.unop.len).obj i with a | b <;>
        rw [hi] at e
      · exact nomatch e
      · have e' := Join.right.inj e
        change j = j.rev at e'
        clear e hi
        revert e'
        revert j
        decide⟩
  have hGj : ∀ j : Fin 2, nerveMap (mapVertices K (endVertex j).toOrderHom) ≫ G = ![F, F'] j :=
    fun j ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      (congrArg (fun ψ ↦ ψ.app d ⟨_, hmem j d y⟩) hG).trans (hf j d y _)
  let φ := SSet.yonedaEquiv (rightSimplex K 1 ≫ G)
  have hφ : IsCoCartesianEdge (Limits.terminal.from C) φ :=
    IsColimitOver.isCoCartesianEdge G
      (Eq.mpr (congrArg (fun Φ ↦ IsColimitOver (Limits.terminal.from C) (nerveMap Φ ≫ G)) hzero)
        (Eq.mpr (congrArg (IsColimitOver (Limits.terminal.from C)) (hGj 0)) hF))
      (Eq.mpr (congrArg (fun Φ ↦ IsColimitOver (Limits.terminal.from C) (nerveMap Φ ≫ G)) hone)
        (Eq.mpr (congrArg (IsColimitOver (Limits.terminal.from C)) (hGj 1)) hF'o))
  have hT : ∀ {d : SimplexCategoryᵒᵖ} (a b : (⊤_ SSet.{max u v}).obj d), a = b := fun {d} a b =>
    (SSet.yonedaEquiv (n := d.unop)).symm.injective (Limits.terminal.hom_ext _ _)
  obtain ⟨I⟩ := hφ.invStruct_of_degenerate
    (s := (Limits.terminal.from C).app _ x) (hT _ _)
  let m : (nerve K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (nerve K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let S : (nerve K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := m ≫ fat K 1 ≫ G
  have hSj : ∀ j : Fin 2, (lift (𝟙 (nerve K ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm j))) ≫ S =
      cylinder K ≫ ![F, F'] j := fun j ↦ by
    refine Eq.trans ?_ (congrArg (cylinder K ≫ ·) (hGj j))
    ext ⟨⟨d⟩⟩ ⟨σ, e⟩
    refine congrArg (G.app _) ?_
    exact (congrArg (fun Φ : (K × Fin 1) × Fin 2 ⥤ Join K (Fin 2) ↦
        ((σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
          ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor
            ).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor ⋙ Φ :
          ComposableArrows _ d)) (topIncl_foldFirst_endVertex (K := K) j)).symm
  have hS₀ : ι₀ ≫ S = cylinder K ≫ F := hSj 0
  have hS₁ : ι₁ ≫ S = cylinder K ≫ F' := hSj 1
  let L : SSet.Homotopy (cylinder K ≫ F) (cylinder K ≫ F') :=
    SSet.Homotopy.ofCylinder S hS₀ hS₁
  let a : Edge (C.δ 1 φ) (C.δ 0 φ) := Edge.mk' φ
  have ha : IsEquivalenceEdge_o a := ⟨I⟩
  have hstart : ι₀ ▷ Δ[1] ≫ S = fst _ _ ≫ nerveMap (Join.inclLeft K (Fin 2)) ≫ G := by
    ext ⟨⟨d⟩⟩ ⟨σ, s⟩
    exact congrArg (G.app _) (congrArg (fun Φ : K × Fin 2 ⥤ Join K (Fin 2) ↦
      (σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor ⋙ Φ :
        ComposableArrows _ d)) (zeroSect_topIncl_foldFirst (K := K) (r := 1)))
  have hend : ι₁ ▷ Δ[1] ≫ S = snd _ _ ≫ SSet.yonedaEquiv.symm a.edge := by
    rw [show (SSet.yonedaEquiv.symm a.edge : Δ[1] ⟶ C) = rightSimplex K 1 ≫ G from
      SSet.yonedaEquiv.symm_apply_apply _]
    ext ⟨⟨d⟩⟩ ⟨σ, s⟩
    exact congrArg (G.app _) (congrArg (fun Φ : K × Fin 2 ⥤ Join K (Fin 2) ↦
      (σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor ⋙ Φ :
        ComposableArrows _ d)) (oneSect_topIncl_foldFirst (K := K) (r := 1)))
  have hv₀ : C.δ 1 φ = F.app _ (rightVertex K 0 0) := by
    refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app _ (rightVertex K 0 0)) (hGj 0))
    exact ((SSet.yonedaEquiv_comp _ _).symm ▸ (NatTrans.naturality_apply G _ _).symm).trans
      (congrArg (G.app _) (ComposableArrows.ext₀ rfl))
  have hv₁ : C.δ 0 φ = F'.app _ (rightVertex K 0 0) := by
    refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app _ (rightVertex K 0 0)) (hGj 1))
    exact ((SSet.yonedaEquiv_comp _ _).symm ▸ (NatTrans.naturality_apply G _ _).symm).trans
      (congrArg (G.app _) (ComposableArrows.ext₀ rfl))
  rw [← hv₀]
  rw [← hv₁] at hF'c
  exact isColimitCocone_iff_isColimitCylinder.2 ((SSet.IsColimitCylinder.iff_of_homotopy L
    (SSet.Homotopy.isInvertible_of_ends L ha hstart hend) a ha hend).2
      (isColimitCocone_iff_isColimitCylinder.1 hF'c))

end InfinityCat.NerveCone
