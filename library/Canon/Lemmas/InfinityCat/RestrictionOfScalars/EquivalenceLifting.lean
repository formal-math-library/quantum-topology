import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.SectionConservative
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Lifting along a map that is equivalent to a projection

Let `E = (r, F) : M ⟶ A ⊗ N` be an equivalence of quasicategories whose first component `r` is
an isofibration.  Then an inverse of `E` and a homotopy can be chosen over `A`, so that lifting
problems against `r` with a prescribed second component are solved whenever the given part
contains all the vertices, and an edge of `A` into the image of an object lifts with invertible
second component.

## Main results

* `InfinityCat.IsEquivalence.exists_inverse_over`: the inverse and the homotopy over `A`.
* `InfinityCat.IsEquivalence.exists_lift_over`: the lifting.
* `InfinityCat.IsEquivalence.exists_edge_over`: the lifts of edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {K M A N : SSet.{u}} {r : M ⟶ A}

section TwoCategory

attribute [local instance] TwoCells.homCategoryQCat

variable {C D : SSet.QCat.{u}}

/-- An equivalence has an inverse in the homotopy 2-category whose two isomorphisms satisfy a
triangle identity, with representatives. -/
theorem exists_inverse_prisms {E : C ⟶ D} (h : IsEquivalence E.hom) :
    ∃ (G : D.obj ⟶ C.obj) (u : C.obj ⊗ Δ[1] ⟶ C.obj) (c d : D.obj ⊗ Δ[1] ⟶ D.obj),
      (ι₀ ≫ u = 𝟙 C.obj ∧ ι₁ ≫ u = E.hom ≫ G ∧ IsInvertibleTransformation u) ∧
      (ι₀ ≫ d = 𝟙 D.obj ∧ ι₁ ≫ d = G ≫ E.hom) ∧
      (ι₀ ≫ c = G ≫ E.hom ∧ ι₁ ≫ c = 𝟙 D.obj ∧ IsInvertibleTransformation c) ∧
      (∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, (C.obj ◁ stdSimplex.δ 2) ≫ σ = u ≫ E.hom ∧
        (C.obj ◁ stdSimplex.δ 0) ≫ σ = (E.hom ▷ Δ[1]) ≫ c ∧
        (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ E.hom) ∧
      ∃ τ : D.obj ⊗ Δ[2] ⟶ D.obj, (D.obj ◁ stdSimplex.δ 2) ≫ τ = d ∧
        (D.obj ◁ stdSimplex.δ 0) ≫ τ = c ∧
        (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ 𝟙 D.obj := by
  obtain ⟨-, -, g, ⟨u, u₀, u₁, hu⟩, k, k₀, k₁, hk⟩ := h
  let G : D ⟶ C := ObjectProperty.homMk g
  have hu' := TwoCells.isIso_twoCell (f := 𝟙 C) (g := E ≫ G) u u₀ u₁ hu
  have hk' := TwoCells.isIso_twoCell (f := G ≫ E) (g := 𝟙 D) k k₀ k₁ hk
  obtain ⟨⟨u', hu₁, hu₂⟩⟩ := hu'
  obtain ⟨⟨k', hk₁, hk₂⟩⟩ := hk'
  let η : 𝟙 C ≅ E ≫ G := ⟨TwoCells.twoCell u u₀ u₁, u', hu₁, hu₂⟩
  let ε : G ≫ E ≅ 𝟙 D := ⟨TwoCells.twoCell k k₀ k₁, k', hk₁, hk₂⟩
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨c, c₀, c₁, hc⟩ := TwoCells.exists_twoCell_eq e.counit.hom
  obtain ⟨d, d₀, d₁, hd⟩ := TwoCells.exists_twoCell_eq e.counit.inv
  have hl : Bicategory.leftZigzag (TwoCells.twoCell (f := 𝟙 C) (g := E ≫ G) u u₀ u₁)
      (TwoCells.twoCell c c₀ c₁) =
        (Bicategory.leftUnitor E).hom ≫ (Bicategory.rightUnitor E).inv :=
    (congrArg (Bicategory.leftZigzag _) hc).trans e.left_triangle_hom
  have hdc : TwoCells.twoCell d d₀ d₁ ≫ TwoCells.twoCell c c₀ c₁ =
      TwoCells.twoCell (fst D.obj Δ[1] ≫ 𝟙 D.obj) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) :=
    ((congrArg₂ (· ≫ ·) hd hc).trans e.counit.inv_hom_id).trans
      (TwoCells.twoCell_fst (𝟙 D) _ _).symm
  have hiso : IsIso (TwoCells.twoCell c c₀ c₁) :=
    ⟨e.counit.inv, (congrArg (· ≫ e.counit.inv) hc).trans e.counit.hom_inv_id,
      (congrArg (e.counit.inv ≫ ·) hc).trans e.counit.inv_hom_id⟩
  exact ⟨g, u, c, d, ⟨u₀, u₁, hu⟩, ⟨d₀, d₁⟩,
    ⟨c₀, c₁, @TwoCells.isInvertibleTransformation_of_isIso_twoCell _ _ _ _ c c₀ c₁ hiso⟩,
    (TwoCells.leftZigzag_twoCell_iff (F := E) (G := G) u c u₀ u₁ c₀ c₁).1 hl,
    (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).1 hdc⟩

/-- A side of a prism whose other side is constant is invertible with the third. -/
theorem isInvertibleTransformation_of_prism {f g : C ⟶ D} (u v : C.obj ⊗ Δ[1] ⟶ D.obj)
    (u₀ : ι₀ ≫ u = f.hom) (u₁ : ι₁ ≫ u = g.hom) (v₀ : ι₀ ≫ v = f.hom) (v₁ : ι₁ ≫ v = g.hom)
    (hu : IsInvertibleTransformation u) (σ : C.obj ⊗ Δ[2] ⟶ D.obj)
    (h₂ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = fst C.obj Δ[1] ≫ f.hom)
    (h₀ : (C.obj ◁ stdSimplex.δ 0) ≫ σ = u) (h₁ : (C.obj ◁ stdSimplex.δ 1) ≫ σ = v) :
    IsInvertibleTransformation v := by
  have e := (TwoCells.twoCell_comp_twoCell_iff (fst C.obj Δ[1] ≫ f.hom) u v (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) u₀ u₁ v₀ v₁).2 ⟨σ, h₂, h₀, h₁⟩
  rw [TwoCells.twoCell_fst, Category.id_comp] at e
  have := TwoCells.isIso_twoCell u u₀ u₁ hu
  rw [e] at this
  exact @TwoCells.isInvertibleTransformation_of_isIso_twoCell _ _ _ _ v v₀ v₁ this

end TwoCategory

/-- An equivalence has an inverse with a homotopy to the identity that lies, after the first
component, over the homotopy of the other composite. -/
theorem IsEquivalence.exists_inverse_over {F : M ⟶ N} [InnerFibration r] [Quasicategory A]
    (h : IsEquivalence (lift r F)) :
    ∃ (G : A ⊗ N ⟶ M) (u : M ⊗ Δ[1] ⟶ M) (c : (A ⊗ N) ⊗ Δ[1] ⟶ A ⊗ N),
      ι₀ ≫ u = 𝟙 M ∧ ι₁ ≫ u = lift r F ≫ G ∧ ι₀ ≫ c = 𝟙 (A ⊗ N) ∧ ι₁ ≫ c = G ≫ lift r F ∧
        IsInvertibleTransformation u ∧ u ≫ r = (lift r F ▷ Δ[1]) ≫ c ≫ fst A N := by
  obtain ⟨hM, hAN, -⟩ := id h
  let C : SSet.QCat.{u} := ⟨M, hM⟩
  let D : SSet.QCat.{u} := ⟨A ⊗ N, hAN⟩
  obtain ⟨G, u, c', d, ⟨u₀, u₁, hu⟩, ⟨d₀, d₁⟩, ⟨c'₀, c'₁, hc'i⟩, ⟨σ, hσ₂, hσ₀, hσ₁⟩,
    τ, hτ₂, hτ₀, hτ₁⟩ := exists_inverse_prisms (C := C) (D := D)
      (E := ObjectProperty.homMk (lift r F)) h
  change ι₀ ≫ d = 𝟙 (A ⊗ N) at d₀
  change ι₁ ≫ d = G ≫ lift r F at d₁
  change ι₀ ≫ c' = G ≫ lift r F at c'₀
  change ι₁ ≫ c' = 𝟙 (A ⊗ N) at c'₁
  change ι₀ ≫ u = 𝟙 M at u₀
  change ι₁ ≫ u = lift r F ≫ G at u₁
  have := hAN
  have a₀ : ι₀ ≫ u ≫ lift r F = lift r F := by rw [← Category.assoc, u₀, Category.id_comp]
  have a₁ : ι₁ ≫ u ≫ lift r F = lift r F ≫ G ≫ lift r F := by
    rw [← Category.assoc, u₁, Category.assoc]
  have b₀ : ι₀ ≫ (lift r F ▷ Δ[1]) ≫ c' = lift r F ≫ G ≫ lift r F := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, c'₀]
  have b₁ : ι₁ ≫ (lift r F ▷ Δ[1]) ≫ c' = lift r F := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, c'₁, Category.comp_id]
  have e₀ : ι₀ ≫ (lift r F ▷ Δ[1]) ≫ d = lift r F := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, d₀, Category.comp_id]
  have e₁ : ι₁ ≫ (lift r F ▷ Δ[1]) ≫ d = lift r F ≫ G ≫ lift r F := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, d₁]
  -- the two homotopies have the same inverse
  have huc : MapEdge.cls _ a₀ a₁ ≫ MapEdge.cls _ b₀ b₁ = 𝟙 _ := by
    rw [← MapEdge.cls_fst (lift r F) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    exact (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, hσ₂, hσ₀, hσ₁⟩
  have hdc' : MapEdge.cls _ e₀ e₁ ≫ MapEdge.cls _ b₀ b₁ = 𝟙 _ := by
    rw [← MapEdge.cls_fst (lift r F) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨(lift r F ▷ Δ[2]) ≫ τ, ?_, ?_, ?_⟩
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact congrArg _ hτ₂
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact congrArg _ hτ₀
    · rw [← Category.assoc, whisker_exchange, Category.assoc]
      exact (congrArg _ hτ₁).trans (whiskerRight_fst_assoc _ _ _ |>.trans (by
        erw [Category.comp_id]))
  have := MapEdge.isIso_cls _ b₀ b₁ fun k => by
    have he : lift (SSet.const k) (𝟙 Δ[1]) ≫ (lift r F ▷ Δ[1]) ≫ c' =
        lift (SSet.const ((lift r F).app _ k)) (𝟙 Δ[1]) ≫ c' := by
      rw [← Category.assoc]
      refine congrArg (· ≫ c') (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, const_comp]
      · simp
    rw [he]
    exact hc'i _
  have heq : MapEdge.cls _ e₀ e₁ = MapEdge.cls _ a₀ a₁ :=
    (cancel_mono (MapEdge.cls _ b₀ b₁)).1 (hdc'.trans huc.symm)
  obtain ⟨σ', hσ'₂, hσ'₀, hσ'₁⟩ :=
    (MapEdge.cls_comp_cls_iff (fst M Δ[1] ≫ lift r F) _ _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      a₀ a₁ e₀ e₁).1 (by rw [MapEdge.cls_fst, Category.id_comp, heq])
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_prism_over (q := r) (fst M Δ[1]) u
    (by rw [ι₁_fst, u₀]) (σ' ≫ fst A N)
    (by rw [← Category.assoc, hσ'₂, Category.assoc, lift_fst])
    (by rw [← Category.assoc, hσ'₀, Category.assoc]; exact congrArg (u ≫ ·) (lift_fst r F))
  have v₀ : ι₀ ≫ (M ◁ stdSimplex.δ 1) ≫ ρ = 𝟙 M := by
    have h2 : ι₀ ≫ (M ◁ stdSimplex.δ 2) ≫ ρ = 𝟙 M := by rw [hρ₂, ι₀_fst]
    rw [← Category.assoc] at h2 ⊢
    refine Eq.trans (congrArg (· ≫ ρ) ?_) h2
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ p i
    rfl
  have v₁ : ι₁ ≫ (M ◁ stdSimplex.δ 1) ≫ ρ = lift r F ≫ G := by
    rw [← u₁, ← hρ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ p i
    rfl
  refine ⟨G, (M ◁ stdSimplex.δ 1) ≫ ρ, d, v₀, v₁, d₀, d₁, ?_, ?_⟩
  · exact isInvertibleTransformation_of_prism (C := C) (D := C) (f := 𝟙 C)
      (g := ObjectProperty.homMk (lift r F ≫ G)) u _ u₀ u₁ v₀ v₁ hu ρ
      (hρ₂.trans (Category.comp_id _).symm) hρ₀ rfl
  · rw [Category.assoc, hρ, ← Category.assoc, hσ'₁, Category.assoc]

/-- A map given on a simplicial subset with all the vertices extends over prescribed components
in the target of an equivalence, strictly in the first one. -/
theorem IsEquivalence.exists_lift_over {F : M ⟶ N} [InnerFibration r] [Quasicategory A]
    (h : IsEquivalence (lift r F)) {V : SSet.{u}} (U : V.Subcomplex)
    (hU : ∀ v : V _⦋0⦌, v ∈ U.obj (op ⦋0⦌)) (f : (U : SSet.{u}) ⟶ M) (w : V ⟶ A) (wN : V ⟶ N)
    (hfr : f ≫ r = U.ι ≫ w) (hfF : f ≫ F = U.ι ≫ wN) :
    ∃ l : V ⟶ M, U.ι ≫ l = f ∧ l ≫ r = w := by
  obtain ⟨G, u, c, u₀, u₁, c₀, c₁, hu, hur⟩ := h.exists_inverse_over
  have := h.1
  have hfE : f ≫ lift r F = U.ι ≫ lift w wN := by rw [comp_lift, comp_lift, hfr, hfF]
  have hend : ∀ (ε : Fin 2) {X : SSet.{u}},
      endIncl ε X ≫ (β_ Δ[1] X).hom =
        lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε X => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨L, hL, -, hLr⟩ := exists_lift_homotopy_one (p := r) U hU
    ((β_ Δ[1] (U : SSet.{u})).hom ≫ (f ▷ Δ[1]) ≫ u) (lift w wN ≫ G)
    ((β_ Δ[1] V).hom ≫ (lift w wN ▷ Δ[1]) ≫ c ≫ fst A N)
    (by
      rw [reassoc_of% hend 1]
      change ι₁ ≫ (f ▷ Δ[1]) ≫ u = _
      rw [← Category.assoc, ι₁_comp, Category.assoc, u₁, reassoc_of% hfE])
    (by
      simp only [Category.assoc, hur]
      rw [← comp_whiskerRight_assoc, hfE, comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [reassoc_of% hend 1]
      change _ = ι₁ ≫ (lift w wN ▷ Δ[1]) ≫ c ≫ fst A N
      rw [← Category.assoc ι₁, ι₁_comp, Category.assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (lift w wN ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst A N) c₁).trans (by rw [Category.assoc, lift_fst]))))).symm)
    (fun n b _ _ => by
      have hk := hu (f.app _ ⟨V.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hU _⟩)
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hk
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ u) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, whiskerRight_fst, braiding_hom_fst_assoc,
          lift_snd_assoc]
        exact (SSet.const_comp (Y := (U : SSet.{u})) _ _).symm
      · simp)
  refine ⟨endIncl 0 V ≫ L, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, hL, reassoc_of% hend 0]
    change ι₀ ≫ (f ▷ Δ[1]) ≫ u = f
    rw [← Category.assoc, ι₀_comp, Category.assoc, u₀, Category.comp_id]
  · rw [Category.assoc, hLr, reassoc_of% hend 0]
    change ι₀ ≫ (lift w wN ▷ Δ[1]) ≫ c ≫ fst A N = w
    rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, reassoc_of% c₀, lift_fst]

open SSet.Truncated (HomotopyCategory mapHomotopyCategory) in
/-- An edge into the image of an object lifts to an edge with invertible second component. -/
theorem IsEquivalence.exists_edge_over {F : M ⟶ N} (hr : IsIsofibration r) [Quasicategory N]
    (h : IsEquivalence (lift r F)) {x : A _⦋0⦌} {y : M _⦋0⦌} (e : Edge x (r.app _ y)) :
    ∃ (x' : M _⦋0⦌) (e' : Edge x' y),
      r.app _ e'.edge = e.edge ∧ N.IsInvertibleEdge (F.app _ e'.edge) := by
  obtain ⟨hM, hA, hri, hlift⟩ := hr
  have := h.2.1
  have hΦ := isEquivalence_hoFunctor_map h
  let Φ := mapHomotopyCategory ((truncation 2).map (lift r F))
  have : Φ.IsEquivalence := hΦ
  let P := mapHomotopyCategory ((truncation 2).map (fst A N))
  let Q := mapHomotopyCategory ((truncation 2).map (snd A N))
  -- an object with the prescribed components up to isomorphism
  obtain ⟨a, ha⟩ := (Φ.objPreimage (HomotopyCategory.mk
    (V := (truncation 2).obj (A ⊗ N)) ((x, F.app _ y) : (A ⊗ N : SSet.{u}) _⦋0⦌))).mk_surjective
  have hi := Φ.objObjPreimageIso (HomotopyCategory.mk
    (V := (truncation 2).obj (A ⊗ N)) ((x, F.app _ y) : (A ⊗ N : SSet.{u}) _⦋0⦌))
  rw [← ha] at hi
  let pa : (A ⊗ N : SSet.{u}) _⦋0⦌ := (lift r F).app _ a
  let px : (A ⊗ N : SSet.{u}) _⦋0⦌ := (x, F.app _ y)
  let i : HomotopyCategory.mk (V := (truncation 2).obj (A ⊗ N)) pa ≅ HomotopyCategory.mk px := hi
  obtain ⟨ei, hei⟩ := TwoCells.exists_homMk_eq (E := A ⊗ N) (x := pa) (y := px) i.hom
  -- move it to an object over `x`
  let eA : Edge (r.app _ a) x := Edge.mk ((fst A N).app _ ei.edge)
    (congrArg (fun z => Prod.fst z) ei.src_eq) (congrArg (fun z => Prod.fst z) ei.tgt_eq)
  have heA : HomotopyCategory.homMk eA.toTruncated = P.map i.hom := by
    rw [← hei]
    rfl
  have : IsIso (P.map i.hom) := inferInstance
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk eA (heA ▸ this)
  obtain ⟨x', k, ⟨J⟩, hk⟩ := hlift a x eA ⟨I⟩
  obtain rfl : r.app _ x' = x := by
    rw [← k.tgt_eq, δ_naturality_apply, hk]
    exact eA.tgt_eq
  have := isIso_homMk_of_invStruct J
  let eE : Edge (X := (A ⊗ N : SSet.{u})) (r.app _ x', F.app _ y) (r.app _ y, F.app _ y) :=
    Edge.mk (e.edge, N.σ 0 (F.app _ y)) (Prod.ext e.src_eq (Edge.id _).src_eq)
      (Prod.ext e.tgt_eq (Edge.id _).tgt_eq)
  let g : Φ.obj (HomotopyCategory.mk (V := (truncation 2).obj M) x') ⟶
      Φ.obj (HomotopyCategory.mk y) :=
    inv (Φ.map (HomotopyCategory.homMk k.toTruncated)) ≫ i.hom ≫
      HomotopyCategory.homMk eE.toTruncated
  obtain ⟨m, hm⟩ := Φ.map_surjective g
  obtain ⟨e₀, rfl⟩ := TwoCells.exists_homMk_eq (E := M) (x := x') (y := y) m
  have hPk : P.map (Φ.map (HomotopyCategory.homMk k.toTruncated)) = P.map i.hom := by
    refine Eq.trans ?_ heA
    refine Eq.trans (b := HomotopyCategory.homMk (k.map r).toTruncated) rfl ?_
    exact congrArg HomotopyCategory.homMk (Truncated.Edge.ext hk)
  have hr₀ : HomotopyCategory.homMk (e₀.map r).toTruncated =
      HomotopyCategory.homMk e.toTruncated := by
    refine Eq.trans (b := P.map g) (by rw [← hm]; rfl) ?_
    simp only [g, P.map_comp, P.map_inv]
    refine (IsIso.inv_comp_eq _).2 ?_
    exact (P.map_comp _ _).trans (congrArg₂ (· ≫ ·) hPk.symm rfl)
  have hF₀ : IsIso (HomotopyCategory.homMk (e₀.map F).toTruncated) := by
    have h₁ : Q.map g = HomotopyCategory.homMk (e₀.map F).toTruncated := by
      rw [← hm]
      rfl
    have h₂ : Q.map (HomotopyCategory.homMk eE.toTruncated) = 𝟙 _ :=
      (congrArg HomotopyCategory.homMk (Truncated.Edge.ext rfl)).trans
        (HomotopyCategory.homMk_id (V := (truncation 2).obj N) (F.app _ y))
    rw [← h₁]
    have : IsIso (Q.map (HomotopyCategory.homMk eE.toTruncated)) :=
      ⟨𝟙 _, (congrArg (· ≫ _) h₂).trans (Category.id_comp _),
        (congrArg (_ ≫ ·) h₂).trans (Category.id_comp _)⟩
    have i₁ : IsIso (Q.map (inv (Φ.map (HomotopyCategory.homMk k.toTruncated)))) := inferInstance
    have i₂ : IsIso (Q.map i.hom) := inferInstance
    refine (congrArg IsIso ((Q.map_comp _ _).trans (congrArg _ (Q.map_comp _ _)))).mpr ?_
    exact @IsIso.comp_isIso' _ _ _ _ _ _ _ i₁ (@IsIso.comp_isIso' _ _ _ _ _ _ _ i₂ this)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (E := A) (Edge.id (r.app _ x')) (e₀.map r) e).2
    (by
      rw [hr₀]
      exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over r (Edge.id x').edge e₀.edge
    ((Edge.id x').tgt_eq.trans e₀.src_eq.symm) s.simplex
    (by rw [s.d₂, Edge.id_edge, Edge.id_edge, σ_naturality_apply]) (by rw [s.d₀]; rfl)
  let e' : Edge x' y := Edge.mk (M.δ 1 σ)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans
      ((congrArg (M.δ 1) hσ₂).trans (Edge.id x').src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans
      ((congrArg (M.δ 0) hσ₀).trans e₀.tgt_eq))
  refine ⟨x', e', (δ_naturality_apply r 1 σ).trans ((congrArg (A.δ 1) hσ).trans s.d₁), ?_⟩
  let t : Edge.CompStruct (Edge.id x') e₀ e' := Edge.CompStruct.mk σ hσ₂ hσ₀ rfl
  have ht := HomotopyCategory.homMk_comp_homMk (t.map F).toTruncated
  refine (SSet.isInvertibleEdge_iff_isIso_homMk (e'.map F)).2 ?_
  rw [← ht]
  have hid : HomotopyCategory.homMk ((Edge.id x').map F).toTruncated = 𝟙 _ :=
    (congrArg HomotopyCategory.homMk (Truncated.Edge.ext (by
      exact congrArg Edge.edge (Edge.map_id x' F)))).trans
      (HomotopyCategory.homMk_id (V := (truncation 2).obj N) (F.app _ x'))
  refine (congrArg IsIso ?_).mpr hF₀
  exact (congrArg (· ≫ _) hid).trans (Category.id_comp _)

end InfinityCat
