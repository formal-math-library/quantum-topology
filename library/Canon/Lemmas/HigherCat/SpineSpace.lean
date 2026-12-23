import Canon.HigherCat.StrictSegalCondition
import Canon.Lemmas.HigherCat.DiscreteChains
import Canon.Lemmas.HigherCat.OneFold
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ordinary iterated fibre product of the arrows of a simplicial space

The simplicial set `spineSpace Z k` of chains of `k` composable arrows of a simplicial space `Z`
has the universal property of the fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1`: maps into it are
the families of `k` maps into `Z_1` in which the target of each is the source of the next. The
Segal maps are computed for constant simplicial spaces and for simplicial spaces with discrete
levels.

## Main definitions and results

* `HigherCat.spineSpace.arrow`, `HigherCat.spineSpace.lift`, `HigherCat.spineSpace.hom_ext`: the
  projections and the universal property.
* `HigherCat.isPullback_spineSpace_two`: `spineSpace Z 2` is the pullback `Z_1 ×_{Z_0} Z_1`.
* `HigherCat.isIso_strictSegalMap_one`, `HigherCat.isIso_strictSegalMap_const`: Segal maps that are
  isomorphisms.
* `HigherCat.isWeakEquivalence_strictSegalMap_comp_discrete_iff`: with discrete levels, the `k`-th
  Segal map is a weak homotopy equivalence exactly when the spine map is bijective in degree `k`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable (Z : SimplicialObject SSet.{u}) (k : ℕ)

/-- The projection of the fibre product of `k` copies of `Z_1` over `Z_0` to its `i`-th factor:
the `i`-th arrow of a chain. -/
def spineSpace.arrow (i : Fin k) : spineSpace Z k ⟶ Z _⦋1⦌ where
  app _ := ↾fun a => a.1 i
  naturality _ _ _ := rfl

/-- The `i`-th component of the `k`-th Segal map is the restriction to the edge `{i, i + 1}` of
the `k`-simplex. -/
theorem strictSegalMap_comp_arrow (i : Fin k) :
    strictSegalMap Z k ≫ spineSpace.arrow Z k i = Z.map (SimplexCategory.mkOfSucc i).op :=
  rfl

/-- In a chain of composable arrows the target of each arrow is the source of the next one. -/
theorem spineSpace.arrow_comp_δ (i j : Fin k) (h : i.val + 1 = j.val) :
    spineSpace.arrow Z k i ≫ Z.δ 0 = spineSpace.arrow Z k j ≫ Z.δ 1 := by
  ext m a
  exact a.2 i j h

variable {Z k} in
/-- Two maps into the fibre product of `k` copies of `Z_1` over `Z_0` with the same components
are equal. -/
theorem spineSpace.hom_ext {T : SSet.{u}} {f g : T ⟶ spineSpace Z k}
    (h : ∀ i, f ≫ spineSpace.arrow Z k i = g ≫ spineSpace.arrow Z k i) : f = g := by
  ext m t
  exact Subtype.ext (funext fun i => congrArg (fun φ : T ⟶ Z _⦋1⦌ => φ.app m t) (h i))

variable {Z k} in
/-- The map into the fibre product of `k` copies of `Z_1` over `Z_0` given by `k` maps into
`Z_1`, the target of each being the source of the next one. -/
def spineSpace.lift {T : SSet.{u}} (g : Fin k → (T ⟶ Z _⦋1⦌))
    (hg : ∀ i j : Fin k, i.val + 1 = j.val → g i ≫ Z.δ 0 = g j ≫ Z.δ 1) :
    T ⟶ spineSpace Z k where
  app m := ↾fun t => ⟨fun i => (g i).app m t, fun i j h =>
    congrArg (fun φ : T ⟶ Z _⦋0⦌ => φ.app m t) (hg i j h)⟩
  naturality m m' f := by
    ext t
    exact Subtype.ext (funext fun i => NatTrans.naturality_apply (g i) f t)

variable {Z k} in
/-- The components of the map given by a compatible family are the members of the family. -/
theorem spineSpace.lift_comp_arrow {T : SSet.{u}} (g : Fin k → (T ⟶ Z _⦋1⦌))
    (hg : ∀ i j : Fin k, i.val + 1 = j.val → g i ≫ Z.δ 0 = g j ≫ Z.δ 1) (i : Fin k) :
    spineSpace.lift g hg ≫ spineSpace.arrow Z k i = g i :=
  rfl

/-- The fibre product of two copies of `Z_1` over `Z_0` is the pullback of the target map
`d_0` and the source map `d_1` from `Z_1` to `Z_0`. -/
theorem isPullback_spineSpace_two :
    IsPullback (spineSpace.arrow Z 2 0) (spineSpace.arrow Z 2 1) (Z.δ 0) (Z.δ 1) := by
  refine ⟨⟨spineSpace.arrow_comp_δ Z 2 0 1 rfl⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => spineSpace.lift ![s.fst, s.snd] (fun i j h => ?_)) (fun s => rfl) (fun s => rfl)
    (fun s f h₀ h₁ => spineSpace.hom_ext fun i => ?_)⟩⟩
  · obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 1 := Fin.ext (by simpa using h.symm)
    exact s.condition
  · fin_cases i
    · exact h₀
    · exact h₁

/-- The first Segal map, from `Z_1` to the fibre product with the single factor `Z_1`, is an
isomorphism. -/
theorem isIso_strictSegalMap_one : IsIso (strictSegalMap Z 1) := by
  have h : Z.map (SimplexCategory.mkOfSucc (0 : Fin 1)).op = 𝟙 _ := by
    rw [SimplexCategory.mkOfSucc_eq_id, op_id, Z.map_id]
  refine ⟨spineSpace.arrow Z 1 0, (strictSegalMap_comp_arrow Z 1 0).trans h,
    spineSpace.hom_ext fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Category.assoc, strictSegalMap_comp_arrow, h, Category.comp_id, Category.id_comp]

/-- All arrows of a chain in a constant simplicial space are equal. -/
theorem spineSpace.arrow_const_eq (K : SSet.{u}) (i j : Fin k) :
    spineSpace.arrow ((Functor.const SimplexCategoryᵒᵖ).obj K) k i =
      spineSpace.arrow ((Functor.const SimplexCategoryᵒᵖ).obj K) k j := by
  have key : ∀ (a : ℕ) (ha : a < k) (hk : 0 < k),
      spineSpace.arrow ((Functor.const SimplexCategoryᵒᵖ).obj K) k ⟨a, ha⟩ =
        spineSpace.arrow ((Functor.const SimplexCategoryᵒᵖ).obj K) k ⟨0, hk⟩ := by
    intro a
    induction a with
    | zero => intro _ _; rfl
    | succ a ih =>
      intro ha hk
      rw [← ih (by omega) hk]
      exact (spineSpace.arrow_comp_δ ((Functor.const SimplexCategoryᵒᵖ).obj K) k ⟨a, by omega⟩
        ⟨a + 1, ha⟩ rfl).symm
  exact (key i.val i.isLt i.pos).trans (key j.val j.isLt i.pos).symm

/-- For `k > 0` the `k`-th Segal map of a constant simplicial space is an isomorphism. -/
theorem isIso_strictSegalMap_const (K : SSet.{u}) (hk : 0 < k) :
    IsIso (strictSegalMap ((Functor.const SimplexCategoryᵒᵖ).obj K) k) :=
  ⟨spineSpace.arrow _ k ⟨0, hk⟩, rfl, spineSpace.hom_ext fun i => by
    rw [Category.assoc, strictSegalMap_comp_arrow, Category.id_comp]
    exact (Category.comp_id _).trans (spineSpace.arrow_const_eq k K _ _)⟩

/-- In a simplicial space with discrete levels every chain of composable arrows is constant:
each simplex of the fibre product is the degeneracy of exactly one vertex. -/
theorem bijective_spineSpace_comp_discrete_map (Y : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((spineSpace (Y ⋙ discrete) k).map (SimplexCategory.const m.unop ⦋0⦌ 0).op) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun b => ⟨⟨b.1, b.2⟩, rfl⟩⟩

/-- For a simplicial space with discrete levels and `k > 0`, the `k`-th Segal map is a weak
homotopy equivalence exactly when the spine map of the simplicial set of its levels is
bijective in degree `k`. -/
theorem isWeakEquivalence_strictSegalMap_comp_discrete_iff (Y : SSet.{u}) (hk : 0 < k) :
    IsWeakEquivalence (strictSegalMap (Y ⋙ discrete) k) ↔ Function.Bijective (Y.spine k) :=
  (isWeakEquivalence_iff_bijective_app_zero
      (bijective_spineSpace_comp_discrete_map k Y) (strictSegalMap (Y ⋙ discrete) k)).trans
    (bijective_chain_iff_bijective_spine Y hk
      (fun x => (strictSegalMap (Y ⋙ discrete) k).app (op ⦋0⦌) x) fun _ _ => rfl)

end HigherCat
