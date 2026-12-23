import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# Products with the nerve of a codiscrete category

The nerve `N(B̃)` of the codiscrete category on a type `B` (one morphism between any two objects)
is a contractible Kan complex: a map into it is determined by its values on vertices, and every
horn in it can be filled. For a simplicial set `X` this file studies the projection
`X × N(B̃) → X` and its sections `x ↦ (x, b)`:

* `SSet.hom_ext_nerve_codiscrete`: maps into `N(B̃)` that agree on vertices are equal;
* `SSet.exists_horn_extension_nerve_codiscrete`: every horn `Λ[n + 2, i] → N(B̃)` extends to the
  simplex;
* `SSet.quasicategory_prod_nerve_codiscrete`: `X × N(B̃)` is a quasi-category when `X` is one;
* `SSet.isCocartesianEdge_fst_comp`: an edge of `X × N(B̃)` is coCartesian over a map `p` out of
  `X` as soon as its first component is `p`-coCartesian;
* `SSet.isInertOver_lift_id_const`, `SSet.innerFibrations_lift_id_const`: the section
  `x ↦ (x, b)` preserves inert edges and is an inner fibration;
* `SSet.not_isIsofibration_lift_id_const`: it is not an isofibration when `X` has a vertex and `B`
  a second point: the edge from `(x, b)` to `(x, b')` is invertible and has no lift.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SSet

variable {B : Type u}

/-- Two maps into the nerve of a codiscrete category that agree on vertices are equal. -/
theorem hom_ext_nerve_codiscrete {X : SSet.{u}} {f g : X ⟶ nerve (Codiscrete B)}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext n x
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  rename_i k
  have key : ∀ φ : X ⟶ nerve (Codiscrete B), (φ.app _ x).obj k =
      (φ.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op x)).obj 0 := fun φ => by
    rw [NatTrans.naturality_apply]
    rfl
  change ((f.app _ x).obj k).as = ((g.app _ x).obj k).as
  rw [key f, key g, h]

/-- Every vertex of the simplex `Δ[n + 2]` lies in each of its horns. -/
theorem exists_horn_const_eq {n : ℕ} (i : Fin (n + 3)) (y : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    ∃ k, (horn.const n i k (op ⦋0⦌)).1 = y :=
  ⟨stdSimplex.obj₀Equiv y, stdSimplex.obj₀Equiv.symm_apply_apply y⟩

/-- Every horn `Λ[n + 2, i] → N(B̃)` in the nerve of a codiscrete category extends to the
simplex: the simplex with the same vertices. -/
theorem exists_horn_extension_nerve_codiscrete {n : ℕ} (i : Fin (n + 3))
    (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve (Codiscrete B)) :
    ∃ l : Δ[n + 2] ⟶ nerve (Codiscrete B), Λ[n + 2, i].ι ≫ l = σ := by
  refine ⟨yonedaEquiv.symm (Codiscrete.equivFun.symm fun k =>
    Codiscrete.equivFun (σ.app _ (horn.const n i k (op ⦋0⦌))) 0),
    hom_ext_nerve_codiscrete fun v => ?_⟩
  obtain ⟨k, hk⟩ := exists_horn_const_eq i v.1
  obtain rfl : horn.const n i k (op ⦋0⦌) = v := Subtype.ext hk
  apply Codiscrete.equivFun.injective
  funext j
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  rfl

/-- The product of a quasi-category with the nerve of a codiscrete category is a quasi-category. -/
theorem quasicategory_prod_nerve_codiscrete (X : SSet.{u}) [Quasicategory X] :
    Quasicategory (X ⊗ nerve (Codiscrete B)) := by
  constructor
  intro n i σ h0 hn
  obtain ⟨l₁, hl₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst X (nerve (Codiscrete B)))
  obtain ⟨l₂, hl₂⟩ := exists_horn_extension_nerve_codiscrete i (σ ≫ snd X (nerve (Codiscrete B)))
  refine ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, lift_fst]
    exact hl₁
  · rw [Category.assoc, lift_snd]
    exact hl₂.symm

/-- An edge of `X × N(B̃)` whose first component is coCartesian over `p : X ⟶ S` is coCartesian
over the composite `X × N(B̃) → X → S`: the second component of a horn always extends. -/
theorem isCocartesianEdge_fst_comp {X S : SSet.{u}} (p : X ⟶ S)
    (e : (X ⊗ nerve (Codiscrete B)) _⦋1⦌)
    (he : IsCocartesianEdge p ((fst X (nerve (Codiscrete B))).app _ e)) :
    IsCocartesianEdge (fst X (nerve (Codiscrete B)) ≫ p) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l₁⟩⟩ := he n (σ ≫ fst _ _) τ (by rw [← hσ]; rfl)
    ⟨by simpa only [Category.assoc] using sq.w⟩
  obtain ⟨l₂, hl₂⟩ := exists_horn_extension_nerve_codiscrete 0 (σ ≫ snd _ _)
  refine ⟨⟨{ l := lift l₁.l l₂, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact l₁.fac_left
    · rw [Category.assoc, lift_snd]
      exact hl₂
  · rw [← Category.assoc, lift_fst]
    exact l₁.fac_right

/-- The section `x ↦ (x, b)` of the projection `X × N(B̃) → X` sends the inert edges of a map
`p : X ⟶ N(Fin∗)` to inert edges of the composite `X × N(B̃) → X → N(Fin∗)`. -/
theorem isInertOver_lift_id_const {X : SSet.{u}} (p : X ⟶ finPointedNerve.{u})
    (b : (nerve (Codiscrete B)) _⦋0⦌) (e : X _⦋1⦌) (he : IsInertOver p e) :
    IsInertOver (fst X (nerve (Codiscrete B)) ≫ p) ((lift (𝟙 X) (const b)).app _ e) :=
  ⟨he.1, isCocartesianEdge_fst_comp p _ he.2⟩

/-- The section `x ↦ (x, b)` of the projection `X × N(B̃) → X` is an inner fibration: a simplex
of `X × N(B̃)` whose vertices all have second component `b` lies in its image. -/
theorem innerFibrations_lift_id_const (X : SSet.{u}) (b : (nerve (Codiscrete B)) _⦋0⦌) :
    innerFibrations (lift (𝟙 X) (const b) : X ⟶ X ⊗ nerve (Codiscrete B)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  have h1 : Λ[_, i].ι ≫ τ ≫ snd _ _ = const b := by
    rw [← Category.assoc, ← sq.w, Category.assoc, lift_snd, comp_const]
  have hsnd : τ ≫ snd _ _ = const b := hom_ext_nerve_codiscrete fun y => by
    obtain ⟨k, rfl⟩ := exists_horn_const_eq i y
    exact congrArg (fun φ => φ.app _ (horn.const _ i k (op ⦋0⦌))) h1
  refine ⟨⟨{ l := τ ≫ fst _ _, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, ← sq.w, Category.assoc, lift_fst, Category.comp_id]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, lift_snd, comp_const, comp_const, hsnd]

/-- In the nerve of a category the edge of an isomorphism is invertible. -/
theorem isInvertibleEdge_nerve_mk₁ {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y)
    [IsIso f] : (nerve C).IsInvertibleEdge (ComposableArrows.mk₁ f) := by
  have h₁ : Nonempty (Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f))
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)
  have h₂ : Nonempty (Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f)
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)
  rw [nerve.edgeMk_id] at h₁ h₂
  exact ⟨Edge.InvStruct.ofEq ⟨nerve.edgeMk (inv f), h₁.some, h₂.some⟩ rfl⟩

/-- The section `x ↦ (x, b)` of the projection `X × N(B̃) → X` is not an isofibration when `X`
has a vertex `x₀` and `B` a second point `b'`: the edge from `(x₀, b)` to `(x₀, b')` is invertible
and starts in the image, but every edge of the image has second component constant at `b`. -/
theorem not_isIsofibration_lift_id_const {X : SSet.{u}} (x₀ : X _⦋0⦌) {b b' : B} (hb : b ≠ b') :
    ¬ IsIsofibration (lift (𝟙 X) (const (ComposableArrows.mk₀ (Codiscrete.mk b))) :
      X ⟶ X ⊗ nerve (Codiscrete B)) := by
  intro h
  have const_app_vertex : ∀ {Y Z : SSet.{u}} (y : Y _⦋0⦌) (z : Z _⦋0⦌),
      (const y : Z ⟶ Y).app _ z = y := fun {Y _} y _ => by
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
    exact Y.map_id_apply _ y
  let κ : (nerve (Codiscrete B)) _⦋1⦌ :=
    ComposableArrows.mk₁ (Codiscrete.iso (Codiscrete.mk b) (Codiscrete.mk b')).hom
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ (Codiscrete.iso (Codiscrete.mk b) (Codiscrete.mk b')).hom
  let j : nerve (Codiscrete B) ⟶ X ⊗ nerve (Codiscrete B) := lift (const x₀) (𝟙 _)
  have hsrc : (X ⊗ nerve (Codiscrete B)).δ 1 (j.app _ κ) =
      (lift (𝟙 X) (const (ComposableArrows.mk₀ (Codiscrete.mk b)))).app _ x₀ :=
    Prod.ext ((NatTrans.naturality_apply (const x₀) _ κ).symm.trans (const_app_vertex x₀ _))
      ((ComposableArrows.ext₀ rfl : (nerve (Codiscrete B)).δ 1 κ = _).trans
        (const_app_vertex _ x₀).symm)
  obtain ⟨e', -, he', -⟩ := h.2 x₀ (j.app _ κ) hsrc ⟨(I.map j).ofEq rfl⟩
  have h1 : (const (ComposableArrows.mk₀ (Codiscrete.mk b)) : X ⟶ nerve (Codiscrete B)).app _ e'
      = κ := congrArg (fun t => (snd X (nerve (Codiscrete B))).app _ t) he'
  exact hb (congrArg (fun t : (nerve (Codiscrete B)) _⦋1⦌ => (t.obj 1).as) h1)

end SSet
