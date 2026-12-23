/-
Subcomplexes that are isomorphic to a strict Segal simplicial set.
-/
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Strict Segal simplicial sets as subcomplexes

A map `φ : X ⟶ Y` of strict Segal simplicial sets, for instance the map of nerves of a functor,
is determined by what it does to vertices and edges.  If `φ` is injective on vertices and on
edges then it is injective on all simplices, and it is an isomorphism onto every subcomplex
`Q` of `Y` that contains its range and all of whose vertices and edges are in its image.

## Main results

* `InfinityCat.app_injective_of_isStrictSegal`: injectivity in all dimensions.
* `InfinityCat.exists_app_eq_of_mem_subcomplex`: every simplex of `Q` is in the image.
* `InfinityCat.isIso_lift_of_isStrictSegal`: the map `X ⟶ Q` induced by `φ` is an isomorphism.
* `InfinityCat.nerveMap_app_injective`: the map of nerves of a faithful functor that is
  injective on objects is injective on simplices.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite SimplexCategory

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A map out of a strict Segal simplicial set that is injective on vertices and on edges is
injective on the simplices of every dimension: a simplex is determined by its spine. -/
theorem app_injective_of_isStrictSegal [X.IsStrictSegal] (φ : X ⟶ Y)
    (h₀ : Function.Injective (φ.app (op ⦋0⦌))) (h₁ : Function.Injective (φ.app (op ⦋1⦌)))
    (m : ℕ) : Function.Injective (φ.app (op ⦋m⦌)) := by
  intro x x' h
  apply (StrictSegal.ofIsStrictSegal X).spineInjective
  change X.spine m x = X.spine m x'
  have hs : (X.spine m x).map φ = (X.spine m x').map φ := by
    rw [spine_map_app, spine_map_app, h]
  apply Path.ext
  · funext i
    exact h₀ (Path.congr_vertex hs i)
  · funext i
    exact h₁ (Path.congr_arrow hs i)

/-- Let `φ : X ⟶ Y` be a map of strict Segal simplicial sets that is injective on vertices, and
`Q` a subcomplex of `Y` all of whose vertices and edges are in the image of `φ`.  Then every
simplex of `Q` is in the image of `φ`: the vertices and edges of its spine lift to a path in
`X`, and the simplex of `X` with that spine is sent to it. -/
theorem exists_app_eq_of_mem_subcomplex [X.IsStrictSegal] [Y.IsStrictSegal] (φ : X ⟶ Y)
    (Q : Y.Subcomplex) (h₀ : Function.Injective (φ.app (op ⦋0⦌)))
    (s₀ : ∀ y ∈ Q.obj (op ⦋0⦌), ∃ x, φ.app _ x = y)
    (s₁ : ∀ y ∈ Q.obj (op ⦋1⦌), ∃ x, φ.app _ x = y) {m : ℕ} (y : Y _⦋m⦌)
    (hy : y ∈ Q.obj (op ⦋m⦌)) : ∃ x, φ.app _ x = y := by
  choose v hv using fun i : Fin (m + 1) =>
    s₀ _ (Q.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op hy)
  choose a ha using fun i : Fin m => s₁ _ (Q.map (mkOfSucc i).op hy)
  have hsrc : ∀ i : Fin m, X.δ 1 (a i) = v i.castSucc := fun i => h₀ (by
    rw [hv]
    refine (NatTrans.naturality_apply φ _ (a i)).trans ?_
    rw [ha]
    exact (Y.spine m y).arrow_src i)
  have htgt : ∀ i : Fin m, X.δ 0 (a i) = v i.succ := fun i => h₀ (by
    rw [hv]
    refine (NatTrans.naturality_apply φ _ (a i)).trans ?_
    rw [ha]
    exact (Y.spine m y).arrow_tgt i)
  let P : Path X m := { vertex := v, arrow := a, arrow_src := hsrc, arrow_tgt := htgt }
  refine ⟨(StrictSegal.ofIsStrictSegal X).spineToSimplex P, ?_⟩
  apply (StrictSegal.ofIsStrictSegal Y).spineInjective
  change Y.spine m _ = Y.spine m y
  rw [← spine_map_app, StrictSegal.spine_spineToSimplex_apply]
  apply Path.ext
  · funext i
    exact hv i
  · funext i
    exact ha i

/-- A map `φ : X ⟶ Y` of strict Segal simplicial sets that is injective on vertices and on
edges is an isomorphism onto every subcomplex `Q` of `Y` that contains its range and all of
whose vertices and edges are in its image. -/
theorem isIso_lift_of_isStrictSegal [X.IsStrictSegal] [Y.IsStrictSegal] (φ : X ⟶ Y)
    (Q : Y.Subcomplex) (hQ : Subcomplex.range φ ≤ Q)
    (h₀ : Function.Injective (φ.app (op ⦋0⦌))) (h₁ : Function.Injective (φ.app (op ⦋1⦌)))
    (s₀ : ∀ y ∈ Q.obj (op ⦋0⦌), ∃ x, φ.app _ x = y)
    (s₁ : ∀ y ∈ Q.obj (op ⦋1⦌), ∃ x, φ.app _ x = y) : IsIso (Subcomplex.lift φ hQ) := by
  have : ∀ Δ : SimplexCategoryᵒᵖ, IsIso ((Subcomplex.lift φ hQ).app Δ) := by
    intro Δ
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    rw [isIso_iff_bijective]
    constructor
    · intro x x' h
      exact app_injective_of_isStrictSegal φ h₀ h₁ m (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := exists_app_eq_of_mem_subcomplex φ Q h₀ s₀ s₁ y hy
      exact ⟨x, Subtype.ext hx⟩
  exact NatIso.isIso_of_isIso_app _

variable {D E : Type u} [Category.{v} D] [Category.{v} E]

/-- Composition with a faithful functor that is injective on objects is injective on
functors. -/
theorem comp_injective_of_faithful (ι : D ⥤ E) (hι : Function.Injective ι.obj) [ι.Faithful]
    {A : Type*} [Category* A] {σ τ : A ⥤ D} (h : σ ⋙ ι = τ ⋙ ι) : σ = τ := by
  have hobj : ∀ a, σ.obj a = τ.obj a := fun a => hι (Functor.congr_obj h a)
  refine CategoryTheory.Functor.ext hobj fun a b f => ι.map_injective ?_
  have := Functor.congr_hom h f
  simpa [eqToHom_map] using this

/-- The map of nerves of a faithful functor that is injective on objects is injective on the
simplices of every dimension. -/
theorem nerveMap_app_injective (ι : D ⥤ E) (hι : Function.Injective ι.obj) [ι.Faithful]
    (Δ : SimplexCategoryᵒᵖ) : Function.Injective ((nerveMap ι).app Δ) :=
  fun _ _ h => comp_injective_of_faithful ι hι h

/-- The nerve of a faithful functor `ι : D ⥤ E` that is injective on objects is an isomorphism
from the nerve of `D` onto every subcomplex of the nerve of `E` that contains its range and
all of whose vertices and edges come from `D`. -/
theorem isIso_lift_nerveMap (ι : D ⥤ E) (hι : Function.Injective ι.obj) [ι.Faithful]
    (Q : (nerve E).Subcomplex) (hQ : Subcomplex.range (nerveMap ι) ≤ Q)
    (s₀ : ∀ y ∈ Q.obj (op ⦋0⦌), ∃ x, (nerveMap ι).app _ x = y)
    (s₁ : ∀ y ∈ Q.obj (op ⦋1⦌), ∃ x, (nerveMap ι).app _ x = y) :
    IsIso (Subcomplex.lift (nerveMap ι) hQ) :=
  isIso_lift_of_isStrictSegal _ Q hQ (nerveMap_app_injective ι hι _)
    (nerveMap_app_injective ι hι _) s₀ s₁

end InfinityCat
