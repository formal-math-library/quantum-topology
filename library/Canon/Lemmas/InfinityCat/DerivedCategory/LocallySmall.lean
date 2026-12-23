import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# The derived infinity-category is locally small

The sets of simplices of a mapping space `Map(a, b)` are small as soon as there is only a small set
of simplices all of whose vertices are `a` or `b`.  A simplex of the differential graded nerve
with given vertices is a countable family of cochains, and cochains between complexes in a locally
small category form small sets; so the derived infinity-category of a locally small abelian
category has small mapping spaces.

## Main results

* `SSet.small_homSpace_obj`: the criterion.
* `InfinityCat.small_homSpace_derived`: the mapping spaces of the derived infinity-category have
  small sets of simplices.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- If the simplices of `X` all of whose vertices are `a` or `b` form small sets, then so do the
simplices of the mapping space from `a` to `b`. -/
theorem small_homSpace_obj {X : SSet.{u}} (a b : X _⦋0⦌)
    (h : ∀ n : ℕ, Small.{w} {σ : X _⦋n⦌ //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ = a ∨
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ = b})
    (d : SimplexCategoryᵒᵖ) : Small.{w} ((homSpace X a b).obj d) := by
  obtain ⟨⟨n⟩⟩ := d
  have hsmall : ∀ m : ℕ, Small.{w} ((Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋m⦌) := fun m => by
    have : Small.{w} ((Δ[1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    have : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := (Δ[1] : SSet.{u}) _⦋m⦌) (β := (Δ[n] : SSet.{u}) _⦋m⦌)
  have hend : ∀ (σ : (homSpace X a b) _⦋n⦌) (z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋0⦌),
      (homSpaceCylinder (yonedaEquiv.symm σ)).app _ z = a ∨
        (homSpaceCylinder (yonedaEquiv.symm σ)).app _ z = b := by
    rintro σ ⟨t, z⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · refine .inl ((congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ X => φ.app _ z)
        (lift_const_zero_homSpaceCylinder (yonedaEquiv.symm σ))).trans ?_)
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => X.map φ.op a) (Subsingleton.elim _ (𝟙 _)) |>.trans
        (by simp)
    · refine .inr ((congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ X => φ.app _ z)
        (lift_const_one_homSpaceCylinder (yonedaEquiv.symm σ))).trans ?_)
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => X.map φ.op b) (Subsingleton.elim _ (𝟙 _)) |>.trans
        (by simp)
  refine small_of_injective (f := fun σ m z =>
    (⟨(homSpaceCylinder (yonedaEquiv.symm σ)).app (op ⦋m⦌) z, fun i => by
      rw [← NatTrans.naturality_apply]
      exact hend σ _⟩ :
      {τ : X _⦋m⦌ // ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op τ = a ∨
        X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op τ = b})) fun σ τ e => ?_
  refine yonedaEquiv.symm.injective (homSpaceCylinder_injective ?_)
  ext ⟨⟨m⟩⟩ z
  exact congrArg Subtype.val (congrFun (congrFun e m) z)

end SSet

namespace InfinityCat

open CochainComplex.HomComplex EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A] [LocallySmall.{w} A]

/-- The elements of given degree of the complex of morphisms between two chain complexes in a
locally small category form a small set. -/
theorem small_hom_chainComplex (M N : ChainComplex A ℤ) (m : ℤ) :
    Small.{w} ((hom (k := ℤ) M N).X m) := by
  have (n : ℤ) : Small.{w} (Triplet n) :=
    small_of_injective (f := fun T => (T.p, T.q)) fun ⟨p, q, _⟩ ⟨p', q', _⟩ e => by
      cases e; rfl
  have (n : ℤ) : Small.{w} (Cochain (reindexUp A M) (reindexUp A N) n) := by
    unfold Cochain
    infer_instance
  exact this _

/-- There is only a small set of simplices of the differential graded nerve of chain complexes
with vertices in a small set of complexes. -/
theorem small_simplex (S : Set (ChainComplex A ℤ)) [Small.{w} S] (n : ℕ) :
    Small.{w} {x : DGNerve.Simplex ℤ (ChainComplex A ℤ) n // ∀ i, x.obj i ∈ S} := by
  let ι := Σ (m : ℕ) (i j : Fin (n + 1)), {c : Fin m → Fin (n + 1) // IsChain i j c}
  have : Small.{w} ι := Countable.toSmall _
  have (m : ℕ) : Small.{w} (Σ (X Y : S), (hom (k := ℤ) X.1 Y.1).X (m : ℤ)) := by
    have (X Y : S) := small_hom_chainComplex X.1 Y.1 (m : ℤ)
    infer_instance
  refine small_of_injective (β := (Fin (n + 1) → S) ×
      ∀ t : ι, Σ (X Y : S), (hom (k := ℤ) X.1 Y.1).X (t.1 : ℤ))
    (f := fun x => (fun i => ⟨x.1.obj i, x.2 i⟩, fun t => ⟨⟨x.1.obj t.2.1, x.2 _⟩,
      ⟨x.1.obj t.2.2.1, x.2 _⟩, x.1.f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2⟩)) ?_
  rintro ⟨⟨o, f, _, _, _, _⟩, ho⟩ ⟨⟨o', f', _, _, _, _⟩, ho'⟩ e
  obtain rfl : o = o' := funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i)
  obtain rfl : f = f' := by
    funext m i j c h
    have e' := congrFun (congrArg Prod.snd e) ⟨m, i, j, c, h⟩
    simpa using e'
  rfl

/-- **The derived infinity-category is locally small**: its mapping spaces have small sets of
simplices. -/
theorem small_homSpace_derived (a b : (derivedInfinityCategory A) _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((SSet.homSpace (derivedInfinityCategory A) a b).obj d) := by
  refine SSet.small_homSpace_obj a b (fun n => ?_) d
  let S : Set (ChainComplex A ℤ) := {derivedUnderlying A a, derivedUnderlying A b}
  have := small_simplex S n
  refine small_of_injective (f := fun σ => (⟨σ.1.1, fun i => ?_⟩ :
    {x : DGNerve.Simplex ℤ (ChainComplex A ℤ) n // ∀ i, x.obj i ∈ S})) fun σ τ e =>
      Subtype.ext (Subtype.ext (congrArg (fun t => t.1) e :))
  obtain h | h := σ.2 i
  · exact .inl (congrArg (fun x => derivedUnderlying A x) h)
  · exact .inr (congrArg (fun x => derivedUnderlying A x) h)

end InfinityCat
