import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.ElementsSymmetry

/-!
# Maps to the two nerves of the category of pointed finite sets

The library has two models of the category of pointed finite sets: `InfinityCat.FinPtd`, whose
maps are partial functions, with nerve `InfinityCat.NFin`, and `CategoryTheory.FinPointed`, a
full subcategory of pointed types, with nerve `SSet.finPointedNerve`. This file compares them and
carries the conditions that make a map to the nerve an ∞-operad from one to the other.

## Main results

* `InfinityCat.nfinIso`: the two nerves are isomorphic; the isomorphism matches the vertices
  `⟨n⟩`, the edges `ρⁱ` and the inert edges.
* `InfinityCat.isCocartesianEdge_of_iso`, `InfinityCat.isCoCartesianEdge_of_iso`,
  `InfinityCat.isDiscreteRelativeLimit_iff_of_iso`: coCartesian edges and relative products are
  invariant under isomorphisms of maps.
* `InfinityCat.inert_lift_iff`, `InfinityCat.relative_product_iff`,
  `InfinityCat.segal_exists_iff`, `InfinityCat.quasicategory_iff_innerFibrations`: the four
  conditions on a map to `N(Fin_*)` to be an ∞-operad hold exactly when they hold for the
  corresponding map to `N(Fin∗)`.
* `InfinityCat.NFin.arrows`: the simplicial subset of `N(Fin_*)` of the simplices all of whose
  arrows lie in a class `W` of maps; `InfinityCat.NFin.arrows.quasicategory_iff` and
  `InfinityCat.NFin.arrows.conditions_iff` read the four conditions for its inclusion in terms
  of `W`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The functor from pointed finite sets with partial functions as maps to pointed finite sets
with pointed functions as maps: it is the identity on the numbers `n` and extends a partial
function by sending the base point to the base point. -/
def FinPtd.toFinPointed : FinPtd.{u} ⥤ FinPointed where
  obj m := FinPointed.of m.card
  map f := FinPointed.ofPartial f
  map_id m := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl))
  map_comp f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl))

/-- The functor from pointed finite sets with pointed functions as maps to pointed finite sets
with partial functions as maps: it restricts a pointed function to the points other than the
base point. -/
def FinPtd.ofFinPointed : FinPointed ⥤ FinPtd.{u} where
  obj n := FinPtd.of n
  map g := fun i => g.hom.toFun (some i)
  map_id n := rfl
  map_comp f g := funext fun i => by
    change g.hom.toFun (f.hom.toFun (some i)) =
      (f.hom.toFun (some i)).bind fun j => g.hom.toFun (some j)
    cases h : f.hom.toFun (some i) with
    | none => exact g.hom.map_point
    | some j => rfl

/-- Restricting a pointed function and extending it again gives it back. -/
theorem FinPtd.toFinPointed_ofFinPointed_map {a b : FinPointed} (g : a ⟶ b) :
    FinPtd.toFinPointed.map (FinPtd.ofFinPointed.{u}.map g) = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => exact g.hom.map_point.symm
    | some i => rfl))

/-- The map from `N(Fin_*)`, the nerve with partial functions, to `N(Fin∗)`. -/
def nfinHom : NFin.{u} ⟶ finPointedNerve.{u} where
  app _ := ↾fun s => ULift.up (s ⋙ FinPtd.toFinPointed)
  naturality _ _ _ := rfl

/-- The map from `N(Fin∗)` to `N(Fin_*)`, the nerve with partial functions. -/
def nfinInv : finPointedNerve.{u} ⟶ NFin.{u} where
  app _ := ↾fun s => s.down ⋙ FinPtd.ofFinPointed
  naturality _ _ _ := rfl

/-- The two nerves of the category of pointed finite sets are isomorphic. -/
def nfinIso : NFin.{u} ≅ finPointedNerve.{u} where
  hom := nfinHom
  inv := nfinInv
  hom_inv_id := by
    ext n s
    change (s ⋙ FinPtd.toFinPointed) ⋙ FinPtd.ofFinPointed = s
    rfl
  inv_hom_id := by
    ext n s
    change ULift.up ((s.down ⋙ FinPtd.ofFinPointed) ⋙ FinPtd.toFinPointed) = s
    refine ULift.ext _ _ ?_
    refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
    simp only [Functor.comp_map]
    exact FinPtd.toFinPointed_ofFinPointed_map _

/-! ### The vertices `⟨n⟩`, the edges `ρⁱ` and the inert edges -/

/-- The isomorphism sends the vertex `⟨n⟩` to the vertex `⟨n⟩`. -/
theorem nfinIso_hom_pt (n : ℕ) : nfinIso.{u}.hom.app _ (NFin.pt n) = finStarVertex n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The isomorphism sends the edge `ρⁱ` to the edge `ρⁱ`. -/
theorem nfinIso_hom_rho (n : ℕ) (i : Fin n) :
    nfinIso.{u}.hom.app _ (NFin.rho n i).edge = finStarEdge (FinPointed.proj n i) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)

/-- A partial function is inert exactly when the pointed function extending it is. -/
theorem inert_toFinPointed_map_iff {a b : FinPtd.{u}} (f : a ⟶ b) :
    FinPointed.inert (FinPtd.toFinPointed.map f) ↔ FinPtd.IsInert f := by
  refine forall_congr' fun j => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hu⟩
    rcases x with _ | i
    · exact absurd hx (by simp [FinPtd.toFinPointed, FinPointed.ofPartial])
    · exact ⟨i, hx, fun i' hi' => Option.some_injective _ (hu (some i') hi')⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨some i, hi, fun x hx => ?_⟩
    rcases x with _ | i'
    · exact absurd hx (by simp [FinPtd.toFinPointed, FinPointed.ofPartial])
    · exact congrArg some (hu i' hx)

/-- An edge of `N(Fin_*)` is inert exactly when its image in `N(Fin∗)` is. -/
theorem inert_nfinIso_hom_iff (g : NFin.{u} _⦋1⦌) :
    FinPointed.inert (nfinIso.{u}.hom.app _ g).down.hom ↔ NFin.IsInertEdge g :=
  inert_toFinPointed_map_iff _

/-! ### Transport along an isomorphism of maps of simplicial sets -/

section Transport

variable {O₁ B₁ O₂ B₂ : SSet.{u}} {q : O₁ ⟶ B₁} {p : O₂ ⟶ B₂} (ψ : O₁ ≅ O₂) (φ : B₁ ≅ B₂)

/-- An isomorphism of maps, read with the inverses. -/
theorem inv_comp_of_hom_comp (w : ψ.hom ≫ p = q ≫ φ.hom) : ψ.inv ≫ q = p ≫ φ.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, w, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- coCartesian edges are carried to coCartesian edges by an isomorphism of maps. -/
theorem isCocartesianEdge_of_iso (w : ψ.hom ≫ p = q ≫ φ.hom) {e : O₁ _⦋1⦌}
    (he : IsCoCartesianEdge q e) : SSet.IsCocartesianEdge p (ψ.hom.app _ e) := by
  have w' := inv_comp_of_hom_comp ψ φ w
  intro n σ τ hσ sq
  obtain ⟨ℓ, h1, h2⟩ := he n (σ ≫ ψ.inv) (τ ≫ φ.inv)
    (by rw [Category.assoc, w', ← Category.assoc, sq.w, Category.assoc])
    (by
      change ψ.inv.app _ (σ.app _ _) = e
      rw [show σ.app _ (hornInitialEdge n) = ψ.hom.app _ e from hσ]
      exact congrFun (congrArg (fun f => (f.app (op ⦋1⦌) : O₁ _⦋1⦌ → O₁ _⦋1⦌)) ψ.hom_inv_id) e)
  refine ⟨⟨⟨ℓ ≫ ψ.hom, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, w, ← Category.assoc, h2, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- An edge is coCartesian if its image under an isomorphism of maps is. -/
theorem isCoCartesianEdge_of_iso (w : ψ.hom ≫ p = q ≫ φ.hom) {e : O₁ _⦋1⦌}
    (he : SSet.IsCocartesianEdge p (ψ.hom.app _ e)) : IsCoCartesianEdge q e := by
  have w' := inv_comp_of_hom_comp ψ φ w
  intro n σ₀ τ h hσ
  obtain ⟨⟨ℓ, h1, h2⟩⟩ := (he n (σ₀ ≫ ψ.hom) (τ ≫ φ.hom)
    (congrArg (fun y => ψ.hom.app _ y) hσ)
    ⟨by rw [Category.assoc, w, ← Category.assoc, h, Category.assoc]⟩).exists_lift
  refine ⟨ℓ ≫ ψ.inv, ?_, ?_⟩
  · rw [← Category.assoc, h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, w', ← Category.assoc, h2, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- An isomorphism of simplicial sets followed by its inverse, on a simplex. -/
theorem inv_hom_app {n : SimplexCategoryᵒᵖ} (y : O₁.obj n) :
    ψ.inv.app n (ψ.hom.app n y) = y :=
  congrFun (congrArg (fun f => (f.app n : O₁.obj n → O₁.obj n)) ψ.hom_inv_id) y

/-- The inverse of an isomorphism of simplicial sets followed by it, on a simplex. -/
theorem hom_inv_app {n : SimplexCategoryᵒᵖ} (y : O₂.obj n) :
    ψ.hom.app n (ψ.inv.app n y) = y :=
  congrFun (congrArg (fun f => (f.app n : O₂.obj n → O₂.obj n)) ψ.inv_hom_id) y

/-- Relative products are carried to relative products by an isomorphism of maps. -/
theorem isDiscreteRelativeLimit_of_iso (w : ψ.hom ≫ p = q ≫ φ.hom) {x : O₁ _⦋0⦌} {n : ℕ}
    {e : Fin n → O₁ _⦋1⦌} (h : SSet.IsDiscreteRelativeLimit q x e) :
    SSet.IsDiscreteRelativeLimit p (ψ.hom.app _ x) fun i => ψ.hom.app _ (e i) := by
  have w' := inv_comp_of_hom_comp ψ φ w
  intro k ω₀ σ τ₀ τ h1 h2 h3 h4 h5 h6
  obtain ⟨ω, hω1, hω2, hσ⟩ := h k (ω₀ ≫ ψ.inv) (fun i => σ i ≫ ψ.inv) (τ₀ ≫ φ.inv)
    (fun i => τ i ≫ φ.inv)
    (fun v hv => (congrArg (fun y => ψ.inv.app _ y) (h1 v hv)).trans (inv_hom_app ψ x))
    (fun i => (congrArg (fun y => ψ.inv.app _ y) (h2 i)).trans (inv_hom_app ψ (e i)))
    (fun i m s t ht => congrArg (fun y => ψ.inv.app m y) (h3 i m s t ht))
    (by rw [← Category.assoc, h4, Category.assoc, Category.assoc, w'])
    (fun i => by rw [← Category.assoc, h5 i, Category.assoc, Category.assoc, w'])
    (fun i => by rw [← Category.assoc, h6 i])
  refine ⟨ω ≫ ψ.hom, ?_, ?_, fun i => ?_⟩
  · rw [← Category.assoc, hω1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, w, ← Category.assoc, hω2, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · obtain ⟨σ', hσ1, hσ2, hσ3⟩ := hσ i
    refine ⟨σ' ≫ ψ.hom, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hσ1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, w, ← Category.assoc, hσ2, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [← Category.assoc, hσ3]

/-- Edges exhibit a relative product exactly when their images under an isomorphism of maps
do. -/
theorem isDiscreteRelativeLimit_iff_of_iso (w : ψ.hom ≫ p = q ≫ φ.hom) (x : O₁ _⦋0⦌) {n : ℕ}
    (e : Fin n → O₁ _⦋1⦌) :
    SSet.IsDiscreteRelativeLimit q x e ↔
      SSet.IsDiscreteRelativeLimit p (ψ.hom.app _ x) fun i => ψ.hom.app _ (e i) := by
  refine ⟨isDiscreteRelativeLimit_of_iso ψ φ w, fun h => ?_⟩
  have h' := isDiscreteRelativeLimit_of_iso ψ.symm φ.symm
    (inv_comp_of_hom_comp ψ φ w) h
  simp only [Iso.symm_hom, inv_hom_app] at h'
  exact h'

end Transport

/-! ### The three conditions on a map to `N(Fin_*)` and on the corresponding map to `N(Fin∗)` -/

section Conditions

variable {O₁ O₂ : SSet.{u}} {q : O₁ ⟶ NFin.{u}} {p : O₂ ⟶ finPointedNerve.{u}} (ψ : O₁ ≅ O₂)

/-- An isomorphism of maps over `nfinIso`, on a simplex. -/
theorem app_hom_of_comp (w : ψ.hom ≫ p = q ≫ nfinIso.hom) {n : SimplexCategoryᵒᵖ}
    (y : O₁.obj n) : p.app n (ψ.hom.app n y) = nfinIso.hom.app n (q.app n y) :=
  congrArg (fun f => f.app n y) w

/-- An isomorphism of maps over `nfinIso`, read with the inverses, on a simplex. -/
theorem app_inv_of_comp (w : ψ.hom ≫ p = q ≫ nfinIso.hom) {n : SimplexCategoryᵒᵖ}
    (y : O₂.obj n) : q.app n (ψ.inv.app n y) = nfinIso.inv.app n (p.app n y) :=
  congrArg (fun f => f.app n y) (inv_comp_of_hom_comp ψ nfinIso w)

/-- The inverse isomorphism sends the vertex `⟨n⟩` to the vertex `⟨n⟩`. -/
theorem nfinIso_inv_finStarVertex (n : ℕ) :
    nfinIso.{u}.inv.app _ (finStarVertex n) = NFin.pt n := by
  rw [← nfinIso_hom_pt, inv_hom_app]

/-- The inverse isomorphism sends the edge `ρⁱ` to the edge `ρⁱ`. -/
theorem nfinIso_inv_finStarEdge_proj (n : ℕ) (i : Fin n) :
    nfinIso.{u}.inv.app _ (finStarEdge (FinPointed.proj n i)) = (NFin.rho n i).edge := by
  rw [← nfinIso_hom_rho, inv_hom_app]

/-- Inert maps have coCartesian lifts: the condition for `q` and the one for `p`. -/
theorem inert_lift_iff (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    (∀ (x : O₁ _⦋0⦌) (g : NFin.{u} _⦋1⦌), NFin.IsInertEdge g → NFin.δ 1 g = q.app _ x →
      ∃ e : O₁ _⦋1⦌, O₁.δ 1 e = x ∧ q.app _ e = g ∧ IsCoCartesianEdge q e) ↔
    ∀ (x : O₂ _⦋0⦌) (g : finPointedNerve.{u} _⦋1⦌), FinPointed.inert g.down.hom →
      finPointedNerve.δ 1 g = p.app _ x →
        ∃ e : O₂ _⦋1⦌, O₂.δ 1 e = x ∧ p.app _ e = g ∧ IsCocartesianEdge p e := by
  constructor
  · intro h x g hg hx
    obtain ⟨e, he1, he2, he3⟩ := h (ψ.inv.app _ x) (nfinIso.inv.app _ g)
      ((inert_nfinIso_hom_iff _).1 (by rw [hom_inv_app]; exact hg))
      (by rw [← δ_naturality_apply, hx, app_inv_of_comp ψ w])
    refine ⟨ψ.hom.app _ e, ?_, ?_, isCocartesianEdge_of_iso ψ nfinIso w he3⟩
    · rw [← δ_naturality_apply, he1, hom_inv_app]
    · rw [app_hom_of_comp ψ w, he2, hom_inv_app]
  · intro h x g hg hx
    obtain ⟨e, he1, he2, he3⟩ := h (ψ.hom.app _ x) (nfinIso.hom.app _ g)
      ((inert_nfinIso_hom_iff _).2 hg)
      (by rw [← δ_naturality_apply, hx, app_hom_of_comp ψ w])
    refine ⟨ψ.inv.app _ e, ?_, ?_, isCoCartesianEdge_of_iso ψ nfinIso w ?_⟩
    · rw [← δ_naturality_apply, he1, inv_hom_app]
    · rw [app_inv_of_comp ψ w, he2, inv_hom_app]
    · rw [hom_inv_app]; exact he3

/-- Relative products over the maps `ρ^i`: the condition for `q` and the one for `p`. -/
theorem relative_product_iff (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    (∀ (n : ℕ) (x : O₁ _⦋0⦌) (e : Fin n → O₁ _⦋1⦌), q.app _ x = NFin.pt n →
      (∀ i, O₁.δ 1 (e i) = x ∧ q.app _ (e i) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge q (e i)) → SSet.IsDiscreteRelativeLimit q x e) ↔
    ∀ (n : ℕ) (x : O₂ _⦋0⦌) (e : Fin n → O₂ _⦋1⦌), p.app _ x = finStarVertex n →
      (∀ i, O₂.δ 1 (e i) = x ∧ p.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
        IsCocartesianEdge p (e i)) → SSet.IsDiscreteRelativeLimit p x e := by
  constructor
  · intro h n x e hx he
    have h' := h n (ψ.inv.app _ x) (fun i => ψ.inv.app _ (e i))
      (by rw [app_inv_of_comp ψ w, hx, nfinIso_inv_finStarVertex])
      (fun i => ⟨by rw [← δ_naturality_apply, (he i).1],
        by rw [app_inv_of_comp ψ w, (he i).2.1, nfinIso_inv_finStarEdge_proj],
        isCoCartesianEdge_of_iso ψ nfinIso w (by rw [hom_inv_app]; exact (he i).2.2)⟩)
    have h'' := isDiscreteRelativeLimit_of_iso ψ nfinIso w h'
    simp only [hom_inv_app] at h''
    exact h''
  · intro h n x e hx he
    have h' := h n (ψ.hom.app _ x) (fun i => ψ.hom.app _ (e i))
      (by rw [app_hom_of_comp ψ w, hx, nfinIso_hom_pt])
      (fun i => ⟨by rw [← δ_naturality_apply, (he i).1],
        by rw [app_hom_of_comp ψ w, (he i).2.1, nfinIso_hom_rho],
        isCocartesianEdge_of_iso ψ nfinIso w (he i).2.2⟩)
    exact (isDiscreteRelativeLimit_iff_of_iso ψ nfinIso w x e).2 h'

/-- Every family of vertices over `⟨1⟩` is a family of projections: the condition for `q` and
the one for `p`. -/
theorem segal_exists_iff (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    (∀ (n : ℕ) (c : Fin n → O₁ _⦋0⦌), (∀ i, q.app _ (c i) = NFin.pt 1) →
      ∃ (x : O₁ _⦋0⦌) (e : Fin n → O₁ _⦋1⦌), q.app _ x = NFin.pt n ∧ ∀ i, O₁.δ 1 (e i) = x ∧
        O₁.δ 0 (e i) = c i ∧ q.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge q (e i)) ↔
    ∀ (n : ℕ) (c : Fin n → O₂ _⦋0⦌), (∀ i, p.app _ (c i) = finStarVertex 1) →
      ∃ (x : O₂ _⦋0⦌) (e : Fin n → O₂ _⦋1⦌), p.app _ x = finStarVertex n ∧
        ∀ i, O₂.δ 1 (e i) = x ∧ O₂.δ 0 (e i) = c i ∧
          p.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧ IsCocartesianEdge p (e i) := by
  constructor
  · intro h n c hc
    obtain ⟨x, e, hx, he⟩ := h n (fun i => ψ.inv.app _ (c i))
      (fun i => by rw [app_inv_of_comp ψ w, hc i, nfinIso_inv_finStarVertex])
    refine ⟨ψ.hom.app _ x, fun i => ψ.hom.app _ (e i), ?_, fun i => ⟨?_, ?_, ?_,
      isCocartesianEdge_of_iso ψ nfinIso w (he i).2.2.2⟩⟩
    · rw [app_hom_of_comp ψ w, hx, nfinIso_hom_pt]
    · rw [← δ_naturality_apply, (he i).1]
    · rw [← δ_naturality_apply, (he i).2.1, hom_inv_app]
    · rw [app_hom_of_comp ψ w, (he i).2.2.1, nfinIso_hom_rho]
  · intro h n c hc
    obtain ⟨x, e, hx, he⟩ := h n (fun i => ψ.hom.app _ (c i))
      (fun i => by rw [app_hom_of_comp ψ w, hc i, nfinIso_hom_pt])
    refine ⟨ψ.inv.app _ x, fun i => ψ.inv.app _ (e i), ?_, fun i => ⟨?_, ?_, ?_,
      isCoCartesianEdge_of_iso ψ nfinIso w (by rw [hom_inv_app]; exact (he i).2.2.2)⟩⟩
    · rw [app_inv_of_comp ψ w, hx, nfinIso_inv_finStarVertex]
    · rw [← δ_naturality_apply, (he i).1]
    · rw [← δ_naturality_apply, (he i).2.1, inv_hom_app]
    · rw [app_inv_of_comp ψ w, (he i).2.2.1, nfinIso_inv_finStarEdge_proj]

/-- The source of a map to `N(Fin_*)` is a quasicategory exactly when the corresponding map to
`N(Fin∗)` is an inner fibration. -/
theorem quasicategory_iff_innerFibrations (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    Quasicategory O₁ ↔ innerFibrations p := by
  have hq : Quasicategory O₁ ↔ InnerFibration q :=
    ⟨fun _ => innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) q, fun _ =>
      haveI : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
      quasicategory_of_innerFibration q⟩
  rw [hq, innerFibration_iff]
  exact innerFibrations.arrow_mk_iso_iff (Arrow.isoMk ψ nfinIso w)

end Conditions

/-! ### Inert maps -/

namespace FinPtd

namespace IsInert

/-- Identities are inert. -/
protected theorem id (a : FinPtd.{u}) : IsInert (𝟙 a) :=
  fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩

/-- Inert maps are closed under composition. -/
theorem comp {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c} (hf : IsInert f) (hg : IsInert g) :
    IsInert (f ≫ g) :=
  (inert_toFinPointed_map_iff _).1 (by
    rw [Functor.map_comp]
    exact FinPointed.inert_comp _ _ ((inert_toFinPointed_map_iff f).2 hf)
      ((inert_toFinPointed_map_iff g).2 hg))

/-- If `f` and `f ≫ g` are inert, so is `g`. -/
theorem of_comp {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c} (hf : IsInert f)
    (hfg : IsInert (f ≫ g)) : IsInert g :=
  (inert_toFinPointed_map_iff g).1 (FinPointed.inert_of_comp (FinPtd.toFinPointed.map f) _
    ((inert_toFinPointed_map_iff f).2 hf) (by
      rw [← Functor.map_comp]
      exact (inert_toFinPointed_map_iff _).2 hfg))

/-- A map `f` into `⟨n⟩` is inert if every `f ≫ ρⁱ` is inert. -/
theorem of_comp_rho {a : FinPtd.{u}} {n : ℕ} {f : a ⟶ FinPtd.of n}
    (h : ∀ i, IsInert (f ≫ FinPtd.rho n i)) : IsInert f :=
  (inert_toFinPointed_map_iff f).1 (FinPointed.inert_of_comp_proj (FinPtd.toFinPointed.map f)
    fun i => by
      have hi := (inert_toFinPointed_map_iff _).2 (h i)
      rw [Functor.map_comp] at hi
      exact hi)

/-- An inert map out of `⟨0⟩` ends at `⟨0⟩`. -/
theorem card_eq_zero {a b : FinPtd.{u}} {f : a ⟶ b} (hf : IsInert f) (ha : a.card = 0) :
    b.card = 0 := by
  by_contra hb
  obtain ⟨i, -, -⟩ := hf ⟨0, Nat.pos_of_ne_zero hb⟩
  exact absurd i.isLt (by omega)

end IsInert

/-- The map `⟨2⟩ → ⟨1⟩` that sends both points other than the base point to `1` is not inert. -/
theorem not_isInert_fold_two : ¬ IsInert (FinPtd.fold.{u} 2) := fun h => by
  obtain ⟨i, -, hu⟩ := h 0
  exact absurd ((hu 0 rfl).trans (hu 1 rfl).symm) (by decide)

/-- The inert maps together with the maps out of `⟨0⟩`. This class contains the identities and
the inert maps, can be cancelled along the inert maps and contains a map into `⟨n⟩` as soon as
it contains its composites with the maps `ρⁱ`, but it is not closed under composition: the
composite `⟨1⟩ → ⟨0⟩ → ⟨1⟩` is missing. -/
def inertOrFromZero : MorphismProperty FinPtd.{u} := fun a _ f => IsInert f ∨ a.card = 0

/-- Cancellation of `inertOrFromZero` along an inert map. -/
theorem inertOrFromZero_of_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) (hf : IsInert f)
    (hfg : inertOrFromZero (f ≫ g)) : inertOrFromZero g :=
  hfg.elim (fun h => Or.inl (hf.of_comp h)) fun h => Or.inr (hf.card_eq_zero h)

/-- A map into `⟨n⟩` is in `inertOrFromZero` if its composites with the maps `ρⁱ` are. -/
theorem inertOrFromZero_of_comp_rho {a : FinPtd.{u}} {n : ℕ} (f : a ⟶ FinPtd.of n)
    (h : ∀ i, inertOrFromZero (f ≫ FinPtd.rho n i)) : inertOrFromZero f := by
  by_cases ha : a.card = 0
  · exact Or.inr ha
  · exact Or.inl (IsInert.of_comp_rho fun i => (h i).resolve_right ha)

/-- The class `inertOrFromZero` is not closed under composition. -/
theorem not_inertOrFromZero_comp :
    ¬ ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), inertOrFromZero f → inertOrFromZero g →
      inertOrFromZero (f ≫ g) := fun h => by
  have h1 := h (a := FinPtd.of 1) (b := FinPtd.of 0) (c := FinPtd.of 1) (fun _ => none)
    (fun i => i.elim0) (Or.inl fun j => j.elim0) (Or.inr rfl)
  rcases h1 with h1 | h1
  · obtain ⟨i, hi, -⟩ := h1 0
    exact absurd hi (by simp [CategoryStruct.comp])
  · exact absurd h1 (by decide)

/-- The map `⟨1⟩ → ⟨0⟩`. It is inert. -/
def toZero : FinPtd.of.{u} 1 ⟶ FinPtd.of 0 := fun _ => none

/-- The map `⟨1⟩ → ⟨0⟩` is inert. -/
theorem isInert_toZero : IsInert toZero.{u} := fun j => j.elim0

/-- The inert maps together with the maps out of `⟨1⟩` that send its point to the base point.
This class contains the identities and the inert maps, but it cannot be cancelled along the
inert map `⟨1⟩ → ⟨0⟩`: the composite `⟨1⟩ → ⟨0⟩ → ⟨1⟩` is in the class and the map `⟨0⟩ → ⟨1⟩`
is not. -/
def inertOrZeroFromOne : MorphismProperty FinPtd.{u} := fun a _ f =>
  IsInert f ∨ (a.card = 1 ∧ ∀ i, f i = none)

/-- The class `inertOrZeroFromOne` cannot be cancelled along the inert map `⟨1⟩ → ⟨0⟩`. -/
theorem not_inertOrZeroFromOne_cancel_toZero :
    ¬ ∀ {c : FinPtd.{u}} (h : FinPtd.of 0 ⟶ c), inertOrZeroFromOne (toZero ≫ h) →
      inertOrZeroFromOne h := fun H => by
  rcases H (c := FinPtd.of 1) (fun i => i.elim0) (Or.inr ⟨rfl, fun _ => rfl⟩) with h | h
  · obtain ⟨i, -, -⟩ := h 0
    exact i.elim0
  · exact absurd h.1 (by decide)

end FinPtd

end InfinityCat

/-! ### Simplicial subsets of the nerves cut out by a class of maps -/

namespace SSet.arrowsSubcomplex

variable {W : MorphismProperty FinPointed}

/-- The conditions on an ∞-operad other than being an inner fibration, for the simplicial subset
of `N(Fin∗)` of a class `W` of maps containing the identities. Inert maps have coCartesian lifts,
the coCartesian edges over the maps `ρⁱ` exhibit relative products, and every family of vertices
over `⟨1⟩` is a family of projections, exactly when `W` contains the inert maps, can be cancelled
along them, and contains a map into `⟨n⟩` as soon as it contains its composites with the maps
`ρⁱ`. -/
theorem conditions_iff (hid : ∀ a : FinPointed, W (𝟙 a)) :
    ((∀ (x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌) (g : finPointedNerve.{u} _⦋1⦌),
        FinPointed.inert g.down.hom → finPointedNerve.δ 1 g = (arrowsSubcomplex W).ι.app _ x →
        ∃ e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌,
          (arrowsSubcomplex.{u} W : SSet.{u}).δ 1 e = x ∧ (arrowsSubcomplex W).ι.app _ e = g ∧
            IsCocartesianEdge (arrowsSubcomplex W).ι e) ∧
      (∀ (n : ℕ) (x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌)
        (e : Fin n → (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌),
        (arrowsSubcomplex W).ι.app _ x = finStarVertex n →
        (∀ i, (arrowsSubcomplex.{u} W : SSet.{u}).δ 1 (e i) = x ∧
          (arrowsSubcomplex W).ι.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
          IsCocartesianEdge (arrowsSubcomplex W).ι (e i)) →
        IsDiscreteRelativeLimit (arrowsSubcomplex W).ι x e) ∧
      ∀ (n : ℕ) (c : Fin n → (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌),
        (∀ i, (arrowsSubcomplex W).ι.app _ (c i) = finStarVertex 1) →
        ∃ (x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌)
          (e : Fin n → (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌),
          (arrowsSubcomplex W).ι.app _ x = finStarVertex n ∧
          ∀ i, (arrowsSubcomplex.{u} W : SSet.{u}).δ 1 (e i) = x ∧
            (arrowsSubcomplex.{u} W : SSet.{u}).δ 0 (e i) = c i ∧
            (arrowsSubcomplex W).ι.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
            IsCocartesianEdge (arrowsSubcomplex W).ι (e i)) ↔
    (∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f → W f) ∧
      (∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), FinPointed.inert f → W (f ≫ g) → W g) ∧
      ∀ {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n),
        (∀ i, W (f ≫ FinPointed.proj n i)) → W f := by
  constructor
  · rintro ⟨h1, h2, -⟩
    have lift : ∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f →
        ∃ e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌,
          e.1 = ULift.up (ComposableArrows.mk₁ f) ∧ IsCocartesianEdge (arrowsSubcomplex W).ι e :=
      fun {a b} f hf => by
        obtain ⟨e, -, he, hc⟩ := h1
          ⟨ULift.up (ComposableArrows.mk₀ a), vertex_mem hid _⟩
          (ULift.up (ComposableArrows.mk₁ f)) hf (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
        exact ⟨e, he, hc⟩
    refine ⟨fun f hf => ?_, fun f g hf hfg => ?_, fun {a n} f hf => ?_⟩
    · obtain ⟨e, he, -⟩ := lift f hf
      have h := hom_of_mem_one e.2
      rw [he] at h
      exact h
    · obtain ⟨e, he, hc⟩ := lift f hf
      exact cancel_of_isCocartesianEdge hid f e he hc g hfg
    · choose e he hc using fun i => lift (FinPointed.proj n i) (FinPointed.inert_proj n i)
      let x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌ := ⟨finStarVertex n, vertex_mem hid _⟩
      have hx : ∀ i, (arrowsSubcomplex.{u} W : SSet.{u}).δ 1 (e i) = x := fun i =>
        Subtype.ext (show finPointedNerve.δ 1 (e i).1 = finStarVertex n from
          (congrArg (finPointedNerve.δ 1) (he i)).trans
            (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
      exact of_fill_zero hid x e rfl he (h2 n x e rfl (fun i => ⟨hx i, he i, hc i⟩) 0) f hf
  · rintro ⟨hin, hcan, hseg⟩
    refine ⟨fun x g hg hx => ?_, fun n x e hx he k => exists_fill hid k (fun _ => hseg) x e hx
      (fun i => (he i).2.1), fun n c hc => ?_⟩
    · exact ⟨⟨g, (mem_one_iff hid g).2 (hin _ hg)⟩, Subtype.ext hx, rfl,
        isCocartesianEdge_ι hid _ (cancel_of_simplex hcan g hg)⟩
    · refine ⟨⟨finStarVertex n, vertex_mem hid _⟩, fun i =>
        ⟨finStarEdge (FinPointed.proj n i), (mem_one_iff hid _).2
          (hin _ (FinPointed.inert_proj n i))⟩, rfl, fun i =>
        ⟨Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
          Subtype.ext (Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm), rfl,
          isCocartesianEdge_ι hid _ (cancel_of_simplex hcan _ (FinPointed.inert_proj n i))⟩⟩

end SSet.arrowsSubcomplex

namespace InfinityCat

namespace NFin

/-- The simplicial subset of `N(Fin_*)` made of the simplices all of whose arrows lie in `W`. -/
def arrows (W : MorphismProperty FinPtd.{u}) : NFin.{u}.Subcomplex where
  obj n := {s | ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
    W ((s : ComposableArrows FinPtd.{u} n.unop.len).map (homOfLE h))}
  map g _ hs _ _ h := hs _ _ (g.unop.toOrderHom.monotone h)

namespace arrows

variable (W : MorphismProperty FinPtd.{u})

/-- A simplex of `N(Fin_*)` lies in the subset of `W` exactly when its image in `N(Fin∗)` lies in
the subset of the corresponding class of pointed functions. -/
theorem mem_iff {n : SimplexCategoryᵒᵖ} (s : NFin.{u}.obj n) :
    s ∈ (arrows W).obj n ↔
      nfinIso.hom.app n s ∈ (arrowsSubcomplex (W.inverseImage FinPtd.ofFinPointed)).obj n :=
  Iff.rfl

/-- The simplicial subset of `N(Fin_*)` of a class of partial functions is isomorphic to the
simplicial subset of `N(Fin∗)` of the corresponding class of pointed functions. -/
def iso : (arrows W : SSet.{u}) ≅
    (arrowsSubcomplex.{u} (W.inverseImage FinPtd.ofFinPointed) : SSet.{u}) where
  hom := Subcomplex.lift ((arrows W).ι ≫ nfinIso.hom) (by
    rintro n _ ⟨s, rfl⟩
    exact s.2)
  inv := Subcomplex.lift ((arrowsSubcomplex _).ι ≫ nfinIso.inv) (by
    rintro n _ ⟨s, rfl⟩
    refine (mem_iff W _).2 ?_
    have h := hom_inv_app nfinIso.{u} s.1
    exact h ▸ s.2)
  hom_inv_id := by
    ext n s
    exact Subtype.ext (inv_hom_app nfinIso.{u} s.1)
  inv_hom_id := by
    ext n s
    exact Subtype.ext (hom_inv_app nfinIso.{u} s.1)

/-- The isomorphism `iso` lies over the isomorphism of the nerves. -/
theorem iso_hom_ι :
    (iso W).hom ≫ (arrowsSubcomplex (W.inverseImage FinPtd.ofFinPointed)).ι =
      (arrows W).ι ≫ nfinIso.hom :=
  rfl

variable {W}

/-- The pointed functions corresponding to a class of partial functions containing the
identities contain the identities. -/
theorem inverseImage_id (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) (a : FinPointed) :
    (W.inverseImage FinPtd.ofFinPointed) (𝟙 a) :=
  hid (FinPtd.ofFinPointed.obj a)

/-- Every vertex of `N(Fin_*)` lies in the subset, if `W` contains the identities. -/
theorem vertex_mem (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) (x : NFin.{u} _⦋0⦌) :
    x ∈ (arrows W).obj (op ⦋0⦌) :=
  arrowsSubcomplex.vertex_mem (inverseImage_id hid) (nfinIso.hom.app _ x)

/-- An edge of `N(Fin_*)` lies in the subset iff it is a map of `W`, if `W` contains the
identities. -/
theorem mem_one_iff (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) (e : NFin.{u} _⦋1⦌) :
    e ∈ (arrows W).obj (op ⦋1⦌) ↔ W (ComposableArrows.hom e) :=
  arrowsSubcomplex.mem_one_iff (inverseImage_id hid) (nfinIso.hom.app _ e)

/-- The simplicial subset of a class `W` of maps containing the identities is a quasicategory
exactly when `W` is closed under composition. -/
theorem quasicategory_iff (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) :
    Quasicategory (arrows W : SSet.{u}) ↔
      ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g) := by
  constructor
  · intro hq a b c f g hf hg
    have hp : InnerFibration (arrows W).ι :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) (arrows W).ι
    obtain ⟨σ, -, -, hσ⟩ := exists_two_simplex_of_innerFibration hp
      ⟨ComposableArrows.mk₁ f, (mem_one_iff hid _).2 hf⟩
      ⟨ComposableArrows.mk₁ g, (mem_one_iff hid _).2 hg⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (ComposableArrows.mk₂ f g)
      (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g)
    have h := σ.2 0 2 (by decide)
    rw [show σ.1 = ComposableArrows.mk₂ f g from hσ] at h
    exact h
  · intro hcomp
    exact (quasicategory_iff_innerFibrations (iso W) (iso_hom_ι W)).2
      (arrowsSubcomplex.innerFibrations_ι (inverseImage_id hid) fun f g hf hg => by
        change W (FinPtd.ofFinPointed.map (f ≫ g))
        rw [Functor.map_comp]
        exact hcomp _ _ hf hg)

/-- The three closure properties of a class `W` of partial functions that make its simplicial
subset an ∞-operad hold exactly when they hold for the corresponding class of pointed
functions. -/
theorem inverseImage_closure_iff :
    ((∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f →
        (W.inverseImage FinPtd.ofFinPointed) f) ∧
      (∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), FinPointed.inert f →
        (W.inverseImage FinPtd.ofFinPointed) (f ≫ g) → (W.inverseImage FinPtd.ofFinPointed) g) ∧
      ∀ {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n),
        (∀ i, (W.inverseImage FinPtd.ofFinPointed) (f ≫ FinPointed.proj n i)) →
          (W.inverseImage FinPtd.ofFinPointed) f) ↔
    (∀ {a b : FinPtd.{u}} (f : a ⟶ b), FinPtd.IsInert f → W f) ∧
      (∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), FinPtd.IsInert f → W (f ≫ g) → W g) ∧
      ∀ {a : FinPtd.{u}} {n : ℕ} (f : a ⟶ FinPtd.of n),
        (∀ i, W (f ≫ FinPtd.rho n i)) → W f := by
  have hinert : ∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f →
      FinPtd.IsInert (FinPtd.ofFinPointed.{u}.map f) := fun f hf =>
    (inert_toFinPointed_map_iff _).1 (by rw [FinPtd.toFinPointed_ofFinPointed_map]; exact hf)
  constructor
  · rintro ⟨hin, hcan, hseg⟩
    refine ⟨fun f hf => hin (FinPtd.toFinPointed.map f) ((inert_toFinPointed_map_iff f).2 hf),
      fun f g hf hfg => hcan (FinPtd.toFinPointed.map f) (FinPtd.toFinPointed.map g)
        ((inert_toFinPointed_map_iff f).2 hf) ?_,
      fun {a n} f hf => hseg (a := FinPtd.toFinPointed.obj a) (FinPtd.toFinPointed.map f)
        fun i => ?_⟩
    · change W (FinPtd.ofFinPointed.map (FinPtd.toFinPointed.map f ≫ FinPtd.toFinPointed.map g))
      rw [← Functor.map_comp]
      exact hfg
    · change W (FinPtd.ofFinPointed.map
        (FinPtd.toFinPointed.map f ≫ FinPtd.toFinPointed.map (FinPtd.rho n i)))
      rw [← Functor.map_comp]
      exact hf i
  · rintro ⟨hin, hcan, hseg⟩
    refine ⟨fun f hf => hin _ (hinert f hf), fun f g hf hfg => hcan _ _ (hinert f hf) ?_,
      fun {a n} f hf => hseg (a := FinPtd.ofFinPointed.obj a) (FinPtd.ofFinPointed.map f)
        fun i => ?_⟩
    · rw [← Functor.map_comp]
      exact hfg
    · have h : W (FinPtd.ofFinPointed.map (f ≫ FinPointed.proj n i)) := hf i
      rw [Functor.map_comp] at h
      exact h

/-- The conditions on an ∞-operad other than being a quasicategory, for the simplicial subset
of `N(Fin_*)` of a class `W` of maps containing the identities. Inert maps have coCartesian
lifts, the coCartesian edges over the maps `ρⁱ` exhibit relative products, and every family of
vertices over `⟨1⟩` is a family of projections, exactly when `W` contains the inert maps, can be
cancelled along them, and contains a map into `⟨n⟩` as soon as it contains its composites with
the maps `ρⁱ`. -/
theorem conditions_iff (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) :
    ((∀ (x : (arrows W : SSet.{u}) _⦋0⦌) (g : NFin.{u} _⦋1⦌), NFin.IsInertEdge g →
        NFin.δ 1 g = (arrows W).ι.app _ x →
        ∃ e : (arrows W : SSet.{u}) _⦋1⦌, (arrows W : SSet.{u}).δ 1 e = x ∧
          (arrows W).ι.app _ e = g ∧ IsCoCartesianEdge (arrows W).ι e) ∧
      (∀ (n : ℕ) (x : (arrows W : SSet.{u}) _⦋0⦌) (e : Fin n → (arrows W : SSet.{u}) _⦋1⦌),
        (arrows W).ι.app _ x = NFin.pt n →
        (∀ i, (arrows W : SSet.{u}).δ 1 (e i) = x ∧
          (arrows W).ι.app _ (e i) = (NFin.rho n i).edge ∧
          IsCoCartesianEdge (arrows W).ι (e i)) →
        SSet.IsDiscreteRelativeLimit (arrows W).ι x e) ∧
      ∀ (n : ℕ) (c : Fin n → (arrows W : SSet.{u}) _⦋0⦌),
        (∀ i, (arrows W).ι.app _ (c i) = NFin.pt 1) →
        ∃ (x : (arrows W : SSet.{u}) _⦋0⦌) (e : Fin n → (arrows W : SSet.{u}) _⦋1⦌),
          (arrows W).ι.app _ x = NFin.pt n ∧
          ∀ i, (arrows W : SSet.{u}).δ 1 (e i) = x ∧ (arrows W : SSet.{u}).δ 0 (e i) = c i ∧
            (arrows W).ι.app _ (e i) = (NFin.rho n i).edge ∧
            IsCoCartesianEdge (arrows W).ι (e i)) ↔
    (∀ {a b : FinPtd.{u}} (f : a ⟶ b), FinPtd.IsInert f → W f) ∧
      (∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), FinPtd.IsInert f → W (f ≫ g) → W g) ∧
      ∀ {a : FinPtd.{u}} {n : ℕ} (f : a ⟶ FinPtd.of n),
        (∀ i, W (f ≫ FinPtd.rho n i)) → W f :=
  ((and_congr (inert_lift_iff (iso W) (iso_hom_ι W))
    (and_congr (relative_product_iff (iso W) (iso_hom_ι W))
      (segal_exists_iff (iso W) (iso_hom_ι W)))).trans
    (arrowsSubcomplex.conditions_iff (inverseImage_id hid))).trans inverseImage_closure_iff

/-- A larger class of maps cuts out a larger simplicial subset. -/
theorem mono {W' : MorphismProperty FinPtd.{u}} (h : ∀ ⦃a b : FinPtd.{u}⦄ (f : a ⟶ b), W f → W' f) :
    arrows W ≤ arrows W' :=
  fun _ _ hs i j hij => h _ (hs i j hij)

/-- An edge of the simplicial subset of `W` is coCartesian over `N(Fin_*)` if `W` can be
cancelled along its map. -/
theorem isCoCartesianEdge_ι (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) (e : (arrows W : SSet.{u}) _⦋1⦌)
    (hcan : ∀ {c : FinPtd.{u}} (h : _ ⟶ c), W (ComposableArrows.hom e.1 ≫ h) → W h) :
    IsCoCartesianEdge (arrows W).ι e :=
  isCoCartesianEdge_of_iso (iso W) nfinIso (iso_hom_ι W)
    (arrowsSubcomplex.isCocartesianEdge_ι (inverseImage_id hid) _
      (arrowsSubcomplex.cancel_of_simplex
        (P := fun _ _ f => ∀ {c : FinPointed} (g : _ ⟶ c),
          (W.inverseImage FinPtd.ofFinPointed) (f ≫ g) → (W.inverseImage FinPtd.ofFinPointed) g)
        (fun _ g hf hfg => hf g hfg) _ fun g hg => hcan (FinPtd.ofFinPointed.map g)
          ((congrArg (fun f => W f) (FinPtd.ofFinPointed.map_comp
            (FinPtd.toFinPointed.map (ComposableArrows.hom e.1)) g)).mp hg)))

/-- Conversely, along a coCartesian edge of the simplicial subset of `W` over a map `g`, the
class `W` can be cancelled. -/
theorem cancel_of_isCoCartesianEdge (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) {a b : FinPtd.{u}}
    (g : a ⟶ b) (e : (arrows W : SSet.{u}) _⦋1⦌) (he : e.1 = ComposableArrows.mk₁ g)
    (hc : IsCoCartesianEdge (arrows W).ι e) {c : FinPtd.{u}} (h : b ⟶ c) (hgh : W (g ≫ h)) :
    W h :=
  arrowsSubcomplex.cancel_of_isCocartesianEdge (inverseImage_id hid) (FinPtd.toFinPointed.map g)
    ((iso W).hom.app _ e)
    (ULift.ext _ _ (by
      change e.1 ⋙ FinPtd.toFinPointed = _
      rw [he]
      exact ComposableArrows.ext₁ rfl rfl rfl))
    (isCocartesianEdge_of_iso (iso W) nfinIso (iso_hom_ι W) hc) (FinPtd.toFinPointed.map h) (by
      change W (FinPtd.ofFinPointed.map (FinPtd.toFinPointed.map g ≫ FinPtd.toFinPointed.map h))
      rw [← Functor.map_comp]
      exact hgh)

/-- Every edge of the simplicial subset of the inert maps is coCartesian over `N(Fin_*)`. -/
theorem isCoCartesianEdge_isInert
    (e : (arrows (fun _ _ f => FinPtd.IsInert.{u} f) : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (arrows fun _ _ f => FinPtd.IsInert.{u} f).ι e :=
  isCoCartesianEdge_ι FinPtd.IsInert.id e fun _ h =>
    ((mem_one_iff FinPtd.IsInert.id e.1).1 e.2).of_comp h

/-- The edge of the inert map `⟨1⟩ → ⟨0⟩` in the simplicial subset of the class
`inertOrZeroFromOne` is not coCartesian over `N(Fin_*)`. -/
theorem not_isCoCartesianEdge_inertOrZeroFromOne
    (e : (arrows FinPtd.inertOrZeroFromOne.{u} : SSet.{u}) _⦋1⦌)
    (he : e.1 = ComposableArrows.mk₁ FinPtd.toZero.{u}) :
    ¬ IsCoCartesianEdge (arrows FinPtd.inertOrZeroFromOne.{u}).ι e := fun hc =>
  FinPtd.not_inertOrZeroFromOne_cancel_toZero fun h hgh =>
    cancel_of_isCoCartesianEdge (fun a => Or.inl (FinPtd.IsInert.id a)) _ e he hc h hgh

end arrows

end NFin

end InfinityCat

end
