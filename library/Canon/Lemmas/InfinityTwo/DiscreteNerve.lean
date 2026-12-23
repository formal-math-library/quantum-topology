import Canon.CategoryTheory.InfinityOne.Spaces
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

universe u

namespace AdditionalLemmas.DiscreteNerve

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

/-- The discrete simplicial set on `S`: every simplex set is `S`, every operator the identity. -/
abbrev discreteSSet (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- Two maps into a simplicial set with at most one simplex in each degree are equal. -/
theorem hom_ext_of_subsingleton {Z K : SSet.{u}} [∀ n, Subsingleton (Z.obj n)] (f g : K ⟶ Z) :
    f = g := by
  ext n x
  exact Subsingleton.elim _ _

/-- A family of paths in the mapping space from `a` to `b` starts at `a` and ends at `b`. -/
theorem pathCond {X K : SSet.{u}} {a b : X _⦋0⦌} (w : K ⟶ X.homSpace a b) :
    w ≫ pullback.fst _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X = SSet.const a ∧
      w ≫ pullback.fst _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X = SSet.const b := by
  unfold SSet.homSpace at w
  have h' := w ≫= pullback.condition
  constructor
  · have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  · have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this

/-- At a point over the vertex `i` of `Δ¹`, an uncurried family of paths is its value at `i`. -/
theorem comp_uncurry_path {X K : SSet.{u}} (p : K ⟶ (ihom Δ[1]).obj X) (x : Δ[0] ⟶ Δ[1] ⊗ K)
    (i : Fin 2) (hx : x ≫ fst _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :
    x ≫ MonoidalClosed.uncurry p = (x ≫ snd _ _) ≫ p ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  have hx' : x = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (x ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [hx, Nat.reduceAdd, SSet.stdSimplex.obj₀Equiv_symm_apply, lift_fst, lift_snd]
  rw [hx']
  simp only [MonoidalClosed.uncurry_eq, lift_snd, ← Category.assoc, lift_whiskerLeft, comp_lift,
    SSet.comp_const, Category.comp_id]

/-- Evaluating a curried map at a vertex `v` of `Δ¹` is restricting it to `{v} × K`. -/
theorem curry_comp_eval {X K : SSet.{u}} (g : Δ[1] ⊗ K ⟶ X) (v : Δ[1] _⦋0⦌) :
    MonoidalClosed.curry g ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      lift (SSet.const v) (𝟙 K) ≫ g := by
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    ← Category.id_comp (MonoidalClosed.curry g), ← lift_whiskerLeft, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

/-- The constant path at `a`, as a vertex of `homSpace X a a`. -/
noncomputable def homSpaceSelf {X : SSet.{u}} (a : X _⦋0⦌) : (X.homSpace a a) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (MonoidalClosed.curry (fst _ _ ≫ SSet.const a)) (𝟙 Δ[0]) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      rw [curry_comp_eval, lift_fst_assoc, SSet.comp_const]
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      rw [curry_comp_eval, lift_fst_assoc, SSet.comp_const]) : Δ[0] ⟶ X.homSpace a a)

/-- If maps into `X` are determined by their values on vertices, the mapping spaces of `X` are
levelwise subsingletons. -/
theorem subsingleton_homSpace {X : SSet.{u}}
    (hX : ∀ {K : SSet.{u}} (f g : K ⟶ X), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (a b : X _⦋0⦌) (n : SimplexCategoryᵒᵖ) : Subsingleton ((X.homSpace a b).obj n) := by
  obtain ⟨n⟩ := n
  refine ⟨fun σ τ => SSet.yonedaEquiv.symm.injective ?_⟩
  refine pullback.hom_ext ?_ SSet.stdSimplex.ext₀
  apply MonoidalClosed.uncurry_injective
  apply hX
  intro x
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, x ≫ fst _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :=
    ⟨SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (x ≫ fst _ _)), by
      rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  rw [comp_uncurry_path _ x i hi, comp_uncurry_path _ x i hi]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · exact (congrArg ((x ≫ snd _ _) ≫ ·) (pathCond (SSet.yonedaEquiv.symm σ)).1).trans
      (congrArg ((x ≫ snd _ _) ≫ ·) (pathCond (SSet.yonedaEquiv.symm τ)).1).symm
  · exact (congrArg ((x ≫ snd _ _) ≫ ·) (pathCond (SSet.yonedaEquiv.symm σ)).2).trans
      (congrArg ((x ≫ snd _ _) ≫ ·) (pathCond (SSet.yonedaEquiv.symm τ)).2).symm

/-- A map between simplicial sets whose maps in are determined by vertices, with inhabited mapping
spaces, is a monomorphism of spaces on every mapping space. -/
theorem isMonomorphismOfSpaces_of {Z W : SSet.{u}}
    (hZ : ∀ {K : SSet.{u}} (f g : K ⟶ Z), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (hW : ∀ {K : SSet.{u}} (f g : K ⟶ W), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (hne : ∀ p q : Z _⦋0⦌, Nonempty ((Z.homSpace p q) _⦋0⦌)) (φ : Z ⟶ W) :
    SSet.IsMonomorphismOfSpaces φ := by
  intro p q
  have := subsingleton_homSpace hZ p q
  have := subsingleton_homSpace hW (φ.app _ p) (φ.app _ q)
  refine ⟨SSet.const (hne p q).some, ?_, ?_⟩
  · rw [hom_ext_of_subsingleton (SSet.homSpace.map φ p q ≫ SSet.const _) (𝟙 _)]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · rw [hom_ext_of_subsingleton (SSet.const _ ≫ SSet.homSpace.map φ p q) (𝟙 _)]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- A map between simplicial sets whose maps in are determined by vertices is 1-fully faithful. -/
theorem isOneFullyFaithful_of {D C : SSet.{u}}
    (hD : ∀ {K : SSet.{u}} (f g : K ⟶ D), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (hC : ∀ {K : SSet.{u}} (f g : K ⟶ C), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (F : D ⟶ C) : SSet.IsOneFullyFaithful F := by
  intro d₁ d₂
  have := subsingleton_homSpace hD d₁ d₂
  have := subsingleton_homSpace hC (F.app _ d₁) (F.app _ d₂)
  refine isMonomorphismOfSpaces_of (fun f g _ => hom_ext_of_subsingleton f g)
    (fun f g _ => hom_ext_of_subsingleton f g) (fun p q => ?_) _
  rw [Subsingleton.elim q p]
  exact ⟨homSpaceSelf p⟩

/-- The faces of the edge of a vertex of a mapping space are its values at the ends of `Δ¹`. -/
theorem homSpace_edge_δ_eq {X : SSet.{u}} {x y : X _⦋0⦌} (v : (X.homSpace x y) _⦋0⦌)
    (i : Fin 2) : X.δ i (SSet.homSpace.edgeOf v) = SSet.yonedaEquiv
      ((SSet.yonedaEquiv.symm v ≫ pullback.fst _ _) ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 - i))) (𝟙 _) ≫
          (ihom.ev Δ[1]).app X) := by
  rw [SSet.homSpace.edgeOf, SimplicialObject.δ, SSet.yonedaEquiv_naturality, comp_lift_assoc,
    comp_lift_assoc, SSet.comp_const, SSet.comp_const, Category.comp_id, Category.comp_id]
  simp only [SSet.yonedaEquiv_symm_zero]
  congr 3
  · fin_cases i
    · exact SSet.stdSimplex.δ_zero_eq_const
    · exact SSet.stdSimplex.δ_one_eq_const
  · exact (SSet.const_comp _ _).symm

/-- The edge of a vertex of the mapping space from `x` to `y` goes from `x` to `y`. -/
theorem homSpace_edge_δ {X : SSet.{u}} {x y : X _⦋0⦌} (v : (X.homSpace x y) _⦋0⦌) :
    X.δ 1 (SSet.homSpace.edgeOf v) = x ∧ X.δ 0 (SSet.homSpace.edgeOf v) = y := by
  have hc := pathCond (SSet.yonedaEquiv.symm v)
  rw [homSpace_edge_δ_eq, homSpace_edge_δ_eq]
  exact ⟨(congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans hc.1)).trans
      (SSet.yonedaEquiv_const x),
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans hc.2)).trans
      (SSet.yonedaEquiv_const y)⟩

/-- Maps into a discrete simplicial set are determined by their values on vertices. -/
theorem discrete_hom_ext {A : Type u} {K : SSet.{u}} (f g : K ⟶ discreteSSet A)
    (h : ∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) : f = g := by
  ext n k
  have := congrArg SSet.yonedaEquiv
    (h (SSet.yonedaEquiv.symm (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op k)))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact this

/-- Maps into the nerve of a partial order are determined by their values on vertices. -/
theorem nerve_hom_ext {α : Type u} [PartialOrder α] {K : SSet.{u}} (f g : K ⟶ nerve α)
    (h : ∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) : f = g := by
  ext m k i
  have := congrArg SSet.yonedaEquiv
    (h (SSet.yonedaEquiv.symm (K.map (SimplexCategory.const ⦋0⦌ m.unop i).op k)))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact congrArg (fun s : ComposableArrows α 0 => s.obj 0) this

/-- An edge of the nerve of a preorder goes up. -/
theorem nerve_le_of_edge {α : Type u} [Preorder α] {x y : (nerve α) _⦋0⦌}
    (e : SSet.Edge x y) : x.obj 0 ≤ y.obj 0 := by
  have h₁ := congrArg (fun s : ComposableArrows α 0 => s.obj 0) e.src_eq
  have h₀ := congrArg (fun s : ComposableArrows α 0 => s.obj 0) e.tgt_eq
  simp only at h₁ h₀
  rw [← h₁, ← h₀]
  exact leOfHom (e.edge.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

/-- An invertible edge of the nerve of a partial order is a loop. -/
theorem nerve_eq_of_invStruct {α : Type u} [PartialOrder α] {x y : (nerve α) _⦋0⦌}
    {e : SSet.Edge x y} (I : e.InvStruct) : x = y :=
  ComposableArrows.ext₀ (le_antisymm (nerve_le_of_edge e) (nerve_le_of_edge I.inv))

/-- A map from a discrete simplicial set to the nerve of a partial order, injective on vertices,
is 1-replete: an invertible arrow of a partial order is an identity. -/
theorem isOneReplete_discrete_nerve {A α : Type u} [PartialOrder α]
    (F : discreteSSet A ⟶ nerve α) (hF : Function.Injective (F.app (op ⦋0⦌))) :
    SSet.IsOneReplete F := by
  refine ⟨isOneFullyFaithful_of discrete_hom_ext nerve_hom_ext F, ?_⟩
  rintro d₁ d₂ v ⟨I⟩
  obtain ⟨h₁, h₀⟩ := homSpace_edge_δ v
  have h : d₁ = d₂ := hF (h₁.symm.trans ((nerve_eq_of_invStruct I).trans h₀))
  subst h
  have := subsingleton_homSpace nerve_hom_ext (F.app _ d₁) (F.app _ d₁) (op ⦋0⦌)
  exact ⟨homSpaceSelf d₁, congrArg SSet.π₀.mk (Subsingleton.elim _ _)⟩

end AdditionalLemmas.DiscreteNerve
