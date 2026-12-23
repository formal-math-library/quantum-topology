import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting
import Canon.Lemmas.InfinityCat.SectionsSmall.CoCartesianSectionClasses

/-!
# CoCartesian edges along an equivalence over a quasicategory

Let `p : P ⟶ A` be an inner fibration over a quasicategory and `E : M ⟶ P` an equivalence of
quasicategories such that `E ≫ p` is an inner fibration too.  An edge of `M` is coCartesian for
`E ≫ p` exactly when its image is coCartesian for `p`: this is the invariance of coCartesian edges
of inner fibrations under equivalence (Lurie, *Higher topos theory*, Remark 2.4.1.12).  Neither map
need be an isofibration: an inverse of `E` and a homotopy are chosen so that the homotopy on `M`
lies over the one on `P`, and horns are moved along them.

## Main results

* `FoundationalLemmas.exists_inverseOver`: the inverse and the two homotopies.
* `FoundationalLemmas.exists_liftAlong`: lifting through `E` strictly over `A`.
* `FoundationalLemmas.isCoCartesianEdge_app_iff`: the invariance.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FoundationalLemmas

variable {M P A : SSet.{u}} {E : M ⟶ P} {p : P ⟶ A}

section TwoCategory

attribute [local instance] TwoCells.homCategoryQCat

/-- A transformation that composes with an invertible one to the identity is invertible. -/
theorem isInvertibleTransformation_of_prism_right {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (v w : C.obj ⊗ Δ[1] ⟶ D.obj) (v₀ : ι₀ ≫ v = f.hom) (v₁ : ι₁ ≫ v = g.hom)
    (w₀ : ι₀ ≫ w = g.hom) (w₁ : ι₁ ≫ w = f.hom) (hw : IsInvertibleTransformation w)
    (σ : C.obj ⊗ Δ[2] ⟶ D.obj) (h₂ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = v)
    (h₀ : (C.obj ◁ stdSimplex.δ 0) ≫ σ = w)
    (h₁ : (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ f.hom) :
    IsInvertibleTransformation v := by
  have e := (TwoCells.twoCell_comp_twoCell_iff v w (fst C.obj Δ[1] ≫ f.hom) v₀ v₁ w₀ w₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).2 ⟨σ, h₂, h₀, h₁⟩
  rw [TwoCells.twoCell_fst] at e
  have := TwoCells.isIso_twoCell w w₀ w₁ hw
  have hv : IsIso (TwoCells.twoCell v v₀ v₁) := IsIso.of_isIso_fac_right e
  exact @TwoCells.isInvertibleTransformation_of_isIso_twoCell _ _ _ _ v v₀ v₁ hv

end TwoCategory

/-- An equivalence `E` over a quasicategory has an inverse `G` and invertible homotopies
`id ⟶ E ≫ G` and `id ⟶ G ≫ E`, the first lying over the second. -/
theorem exists_inverseOver [InnerFibration (E ≫ p)] [Quasicategory A] (h : IsEquivalence E) :
    ∃ (G : P ⟶ M) (u : M ⊗ Δ[1] ⟶ M) (c : P ⊗ Δ[1] ⟶ P),
      ι₀ ≫ u = 𝟙 M ∧ ι₁ ≫ u = E ≫ G ∧ ι₀ ≫ c = 𝟙 P ∧ ι₁ ≫ c = G ≫ E ∧
        IsInvertibleTransformation u ∧ IsInvertibleTransformation c ∧
          u ≫ E ≫ p = (E ▷ Δ[1]) ≫ c ≫ p := by
  obtain ⟨hM, hP, -⟩ := id h
  let C : SSet.QCat.{u} := ⟨M, hM⟩
  let D : SSet.QCat.{u} := ⟨P, hP⟩
  obtain ⟨G, u, c', d, ⟨u₀, u₁, hu⟩, ⟨d₀, d₁⟩, ⟨c'₀, c'₁, hc'i⟩, ⟨σ, hσ₂, hσ₀, hσ₁⟩,
    τ, hτ₂, hτ₀, hτ₁⟩ := exists_inverse_prisms (C := C) (D := D)
      (E := ObjectProperty.homMk E) h
  change ι₀ ≫ d = 𝟙 P at d₀
  change ι₁ ≫ d = G ≫ E at d₁
  change ι₀ ≫ c' = G ≫ E at c'₀
  change ι₁ ≫ c' = 𝟙 P at c'₁
  change ι₀ ≫ u = 𝟙 M at u₀
  change ι₁ ≫ u = E ≫ G at u₁
  have := hP
  have hd : IsInvertibleTransformation d :=
    isInvertibleTransformation_of_prism_right (C := D) (D := D) (f := 𝟙 D)
      (g := ObjectProperty.homMk (G ≫ E)) d c' d₀ d₁ c'₀ c'₁ hc'i τ hτ₂ hτ₀ hτ₁
  have a₀ : ι₀ ≫ u ≫ E = E := by rw [← Category.assoc, u₀, Category.id_comp]
  have a₁ : ι₁ ≫ u ≫ E = E ≫ G ≫ E := by rw [← Category.assoc, u₁, Category.assoc]
  have b₀ : ι₀ ≫ (E ▷ Δ[1]) ≫ c' = E ≫ G ≫ E := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, c'₀]
  have b₁ : ι₁ ≫ (E ▷ Δ[1]) ≫ c' = E := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, c'₁, Category.comp_id]
  have e₀ : ι₀ ≫ (E ▷ Δ[1]) ≫ d = E := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, d₀, Category.comp_id]
  have e₁ : ι₁ ≫ (E ▷ Δ[1]) ≫ d = E ≫ G ≫ E := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, d₁]
  -- the two homotopies from `E` have one class
  have huc : MapEdge.cls _ a₀ a₁ ≫ MapEdge.cls _ b₀ b₁ = 𝟙 _ := by
    rw [← MapEdge.cls_fst E (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    exact (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, hσ₂, hσ₀, hσ₁⟩
  have hdc : MapEdge.cls _ e₀ e₁ ≫ MapEdge.cls _ b₀ b₁ = 𝟙 _ := by
    rw [← MapEdge.cls_fst E (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(E ▷ Δ[2]) ≫ τ, ?_, ?_, ?_⟩
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact congrArg _ hτ₂
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact congrArg _ hτ₀
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact (congrArg _ hτ₁).trans (whiskerRight_fst_assoc _ _ _ |>.trans (by
        erw [Category.comp_id]))
  have := MapEdge.isIso_cls _ b₀ b₁ fun k => by
    have he : lift (SSet.const k) (𝟙 Δ[1]) ≫ (E ▷ Δ[1]) ≫ c' =
        lift (SSet.const (E.app _ k)) (𝟙 Δ[1]) ≫ c' := by
      rw [lift_whiskerRight_assoc, const_comp]
    rw [he]
    exact hc'i _
  have heq : MapEdge.cls _ e₀ e₁ = MapEdge.cls _ a₀ a₁ :=
    (cancel_mono (MapEdge.cls _ b₀ b₁)).1 (hdc.trans huc.symm)
  obtain ⟨σ', hσ'₂, hσ'₀, hσ'₁⟩ :=
    (MapEdge.cls_comp_cls_iff (fst M Δ[1] ≫ E) _ _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      a₀ a₁ e₀ e₁).1 (by rw [MapEdge.cls_fst, Category.id_comp, heq])
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_prism_over (q := E ≫ p) (fst M Δ[1]) u
    (by rw [ι₁_fst, u₀]) (σ' ≫ p)
    (by rw [← Category.assoc, hσ'₂, Category.assoc])
    (by rw [← Category.assoc, hσ'₀, Category.assoc])
  have v₀ : ι₀ ≫ (M ◁ stdSimplex.δ 1) ≫ ρ = 𝟙 M := by
    have h2 : ι₀ ≫ (M ◁ stdSimplex.δ 2) ≫ ρ = 𝟙 M := by rw [hρ₂, ι₀_fst]
    rw [← Category.assoc] at h2 ⊢
    refine Eq.trans (congrArg (· ≫ ρ) ?_) h2
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ q i
    rfl
  have v₁ : ι₁ ≫ (M ◁ stdSimplex.δ 1) ≫ ρ = E ≫ G := by
    rw [← u₁, ← hρ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ q i
    rfl
  refine ⟨G, (M ◁ stdSimplex.δ 1) ≫ ρ, d, v₀, v₁, d₀, d₁, ?_, hd, ?_⟩
  · exact isInvertibleTransformation_of_prism (C := C) (D := C) (f := 𝟙 C)
      (g := ObjectProperty.homMk (E ≫ G)) u _ u₀ u₁ v₀ v₁ hu ρ
      (hρ₂.trans (Category.comp_id _).symm) hρ₀ rfl
  · rw [Category.assoc, hρ, ← Category.assoc, hσ'₁, Category.assoc]

/-- The component at `a` of a homotopy read before the interval and moved along `f`. -/
theorem component_braiding {X Y Z : SSet.{u}} (f : X ⟶ Y) (c : Y ⊗ Δ[1] ⟶ Z) (a : X _⦋0⦌) :
    lift (𝟙 Δ[1]) (SSet.const a) ≫ (β_ Δ[1] X).hom ≫ (f ▷ Δ[1]) ≫ c =
      lift (SSet.const (f.app _ a)) (𝟙 Δ[1]) ≫ c := by
  rw [lift_braiding_hom_assoc, lift_whiskerRight_assoc, const_comp]

/-- An end of a homotopy read before the interval. -/
theorem end_braiding {X Y : SSet.{u}} (ε : Fin 2) (c : X ⊗ Δ[1] ⟶ Y) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 X) ≫ (β_ Δ[1] X).hom ≫ c =
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ c := by
  rw [lift_braiding_hom_assoc]

/-- A simplex given on a subset with all the vertices, in `M`, and extended in `P` extends in `M`
over the same simplex of `A`. -/
theorem exists_liftAlong [InnerFibration (E ≫ p)] [Quasicategory A] (h : IsEquivalence E)
    {V : SSet.{u}} (U : V.Subcomplex) (hU : ∀ v : V _⦋0⦌, v ∈ U.obj (op ⦋0⦌))
    (f : (U : SSet.{u}) ⟶ M) (w : V ⟶ P) (hfw : f ≫ E = U.ι ≫ w) :
    ∃ l : V ⟶ M, U.ι ≫ l = f ∧ l ≫ E ≫ p = w ≫ p := by
  obtain ⟨G, u, c, u₀, u₁, c₀, c₁, hu, hc, hup⟩ := exists_inverseOver (E := E) (p := p) h
  have := h.1
  obtain ⟨L, hL, -, hLr⟩ := exists_lift_homotopy_one (p := E ≫ p) U hU
    ((β_ Δ[1] (U : SSet.{u})).hom ≫ (f ▷ Δ[1]) ≫ u) (w ≫ G)
    ((β_ Δ[1] V).hom ≫ (w ▷ Δ[1]) ≫ c ≫ p)
    (by
      rw [end_braiding]
      change ι₁ ≫ (f ▷ Δ[1]) ≫ u = _
      rw [← Category.assoc, ι₁_comp, Category.assoc, u₁, reassoc_of% hfw])
    (by
      simp only [Category.assoc, hup]
      rw [← comp_whiskerRight_assoc, hfw, comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [end_braiding]
      change _ = ι₁ ≫ (w ▷ Δ[1]) ≫ c ≫ p
      rw [← Category.assoc ι₁, ι₁_comp]
      simp only [Category.assoc, reassoc_of% c₁])
    (fun n b _ _ => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hu (f.app _ ⟨_, hU _⟩))
      exact ⟨I.ofEq (congrArg SSet.yonedaEquiv (component_braiding f u _).symm)⟩)
  refine ⟨(lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 V)) ≫ L, ?_, ?_⟩
  · have h₀ := (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (U : SSet.{u}))) ≫= hL
    rw [lift_whiskerLeft_assoc, Category.id_comp, end_braiding] at h₀
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    refine h₀.trans ?_
    change ι₀ ≫ (f ▷ Δ[1]) ≫ u = f
    rw [← Category.assoc, ι₀_comp, Category.assoc, u₀, Category.comp_id]
  · rw [Category.assoc, hLr, end_braiding]
    change ι₀ ≫ (w ▷ Δ[1]) ≫ c ≫ p = w ≫ p
    rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, reassoc_of% c₀]

/-- Every vertex lies in an outer horn of dimension at least two. -/
theorem mem_hornZero (n : ℕ) (v : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    v ∈ (horn (n + 2) (0 : Fin (n + 3))).obj (op ⦋0⦌) := by
  rw [horn_obj_eq_univ _ _ (by omega)]
  exact Set.mem_univ _

/-- An edge with coCartesian image is coCartesian for the composite with the equivalence. -/
theorem isCoCartesianEdge_comp_of_app [InnerFibration (E ≫ p)] [Quasicategory A]
    (h : IsEquivalence E) {e : M _⦋1⦌} (he : IsCoCartesianEdge p (E.app _ e)) :
    IsCoCartesianEdge (E ≫ p) e := fun n σ₀ τ hσ hd => by
  obtain ⟨w, hw, hwp⟩ := he n (σ₀ ≫ E) τ ((Category.assoc _ _ _).trans hσ)
    (congrArg (E.app _) hd)
  obtain ⟨l, hl, hlp⟩ := exists_liftAlong (p := p) h _ (mem_hornZero n) σ₀ w hw.symm
  exact ⟨l, hl, hlp.trans hwp⟩

/-- The image of an edge coCartesian for the composite with the equivalence is coCartesian. -/
theorem isCoCartesianEdge_app_of_comp [InnerFibration p] [InnerFibration (E ≫ p)]
    [Quasicategory A] (h : IsEquivalence E) {e : M _⦋1⦌} (he : IsCoCartesianEdge (E ≫ p) e) :
    IsCoCartesianEdge p (E.app _ e) := fun n σ₀ τ hσ hd => by
  obtain ⟨G, u, c, u₀, u₁, c₀, c₁, hu, hc, hup⟩ := exists_inverseOver (E := E) (p := p) h
  have := h.1
  have := h.2.1
  let Λ₀ : (Δ[n + 2] : SSet.{u}).Subcomplex := horn (n + 2) (0 : Fin (n + 3))
  let g : Δ[1] ⊗ (Λ₀ : SSet.{u}) ⟶ P := (β_ _ _).hom ≫ (σ₀ ▷ Δ[1]) ≫ c
  have g₀ : (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Λ₀ : SSet.{u}))) ≫
      g = σ₀ := by
    rw [end_braiding]
    change ι₀ ≫ (σ₀ ▷ Δ[1]) ≫ c = _
    rw [← Category.assoc, ι₀_comp, Category.assoc, c₀, Category.comp_id]
  have g₁ : (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Λ₀ : SSet.{u}))) ≫
      g = σ₀ ≫ G ≫ E := by
    rw [end_braiding]
    change ι₁ ≫ (σ₀ ▷ Δ[1]) ≫ c = _
    rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]
  -- move the simplex of the base along the homotopy of the horn
  obtain ⟨v, hv, v₀⟩ := exists_extension_zero_of_invertible (X := A) Λ₀ (mem_hornZero n)
    (g ≫ p) τ (by rw [← Category.assoc, g₀]; exact hσ) fun m b _ _ => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hc (σ₀.app _ ⟨_, mem_hornZero n _⟩))
      refine ⟨(I.map p).ofEq ?_⟩
      exact (SSet.yonedaEquiv_comp _ p).symm.trans ((congrArg SSet.yonedaEquiv
        (congrArg (· ≫ p) (component_braiding σ₀ c _).symm)).trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ g p)))
  -- the moved horn starts with an edge homotopic to the given one
  have hG : IsCoCartesianEdge (E ≫ p) (G.app _ (E.app _ e)) := by
    have hu₀ : IsCoCartesianEdge (E ≫ p) ((ι₀ ≫ u).app _ e) := by rw [u₀]; exact he
    have := isCoCartesianEdge_app_of_invertible_homotopy (q := E ≫ p) inferInstance (L := u)
      (fun k => IsInvertibleEdge.nonempty_invStruct (hu k)) hu₀
    rwa [u₁] at this
  obtain ⟨w, hw, hwp⟩ := hG n (σ₀ ≫ G)
    ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[n + 2] : SSet.{u}))) ≫ v)
    (by
      have h₁ := lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Λ₀ : SSet.{u})) ≫= hv
      rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc _ g, g₁] at h₁
      rw [← Category.assoc Λ₀.ι, comp_lift, comp_const, Category.comp_id, h₁]
      simp only [Category.assoc])
    (congrArg (G.app _) hd)
  obtain ⟨L, hL, -, hLp⟩ := exists_lift_homotopy_one (p := p) Λ₀ (mem_hornZero n) g (w ≫ E) v
    (by rw [g₁, reassoc_of% hw]) hv.symm (by rw [Category.assoc, hwp]) (fun m b _ _ => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hc (σ₀.app _ ⟨_, mem_hornZero n _⟩))
      exact ⟨I.ofEq (congrArg SSet.yonedaEquiv (component_braiding σ₀ c _).symm)⟩)
  refine ⟨(lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[n + 2] : SSet.{u}))) ≫
      L, ?_, by rw [Category.assoc, hLp, v₀]⟩
  have h₀ := (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Λ₀ : SSet.{u}))) ≫= hL
  rw [lift_whiskerLeft_assoc, Category.id_comp, g₀] at h₀
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
  exact h₀

/-- **CoCartesian edges are invariant under equivalence over a quasicategory.** -/
theorem isCoCartesianEdge_app_iff [InnerFibration p] [InnerFibration (E ≫ p)] [Quasicategory A]
    (h : IsEquivalence E) (e : M _⦋1⦌) :
    IsCoCartesianEdge p (E.app _ e) ↔ IsCoCartesianEdge (E ≫ p) e :=
  ⟨isCoCartesianEdge_comp_of_app h, isCoCartesianEdge_app_of_comp h⟩

end FoundationalLemmas
