/-
Functors that are scalar on a triangular family are determined by their values on it.
-/
import Canon.Lemmas.FoamCategories.Invariance.Multiplicity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Uniqueness of scalar functors

* `FoamCat.nonempty_natIso_of_scalar_on_family`: two contravariant linear functors that kill the
  maps between different members of a triangular family and agree on the members are isomorphic
  when every object is a finite sum of members.
-/

namespace FoamCat

open CategoryTheory

universe w v u

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

section Comparison

variable {Y : ℤ → C} (F G : Cᵒᵖ ⥤ ModuleCat.{w} K)

/-- The map from `F` to `G` at an object, through a decomposition of it into members. -/
noncomputable def viaDecomposition (e : ∀ t, F.obj (Opposite.op (Y t)) ⟶ G.obj (Opposite.op (Y t)))
    {M : Type} [Fintype M] [DecidableEq M] {d : M → ℤ} {X : C}
    (D : Decomposition Finset.univ (fun j => Y (d j)) (𝟙 X)) :
    F.obj (Opposite.op X) ⟶ G.obj (Opposite.op X) :=
  ∑ j, F.map (D.incl j).op ≫ e (d j) ≫ G.map (D.proj j).op

variable {F G} [F.Additive] [G.Additive]

omit [Linear K C] in
/-- These maps are natural when they are so between members. -/
theorem viaDecomposition_naturality
    {e : ∀ t, F.obj (Opposite.op (Y t)) ⟶ G.obj (Opposite.op (Y t))}
    (he : ∀ (s t : ℤ) (g : Y s ⟶ Y t), F.map g.op ≫ e s = e t ≫ G.map g.op)
    {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] {d : M → ℤ}
    {d' : M' → ℤ} {X Z : C} (D : Decomposition Finset.univ (fun j => Y (d j)) (𝟙 X))
    (D' : Decomposition Finset.univ (fun j => Y (d' j)) (𝟙 Z)) (f : X ⟶ Z) :
    F.map f.op ≫ viaDecomposition F G e D = viaDecomposition F G e D' ≫ G.map f.op := by
  have hl : ∀ j, D.incl j ≫ f = ∑ l, (D.incl j ≫ f ≫ D'.proj l) ≫ D'.incl l := fun j => by
    simp only [Category.assoc, ← Preadditive.comp_sum, D'.sum_proj_incl, Category.comp_id]
  have hr : ∀ l, f ≫ D'.proj l = ∑ j, D.proj j ≫ (D.incl j ≫ f ≫ D'.proj l) := fun l => by
    simp only [← Category.assoc (D.proj _) (D.incl _), ← Preadditive.sum_comp, D.sum_proj_incl,
      Category.id_comp]
  calc F.map f.op ≫ viaDecomposition F G e D
      = ∑ j, ∑ l, F.map (D'.incl l).op ≫ e (d' l) ≫
          G.map (D.incl j ≫ f ≫ D'.proj l).op ≫ G.map (D.proj j).op := by
        rw [viaDecomposition, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← F.map_comp_assoc, ← op_comp, hl j, op_sum, F.map_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [op_comp, F.map_comp, Category.assoc, reassoc_of% (he (d j) (d' l) _)]
    _ = viaDecomposition F G e D' ≫ G.map f.op := by
        rw [Finset.sum_comm, viaDecomposition, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [← Preadditive.comp_sum, Category.assoc, ← G.map_comp, ← op_comp]
        rw [← G.map_sum, ← op_sum, ← hr l]

omit [Linear K C] in
/-- The maps of inverse families compose to the identity. -/
theorem viaDecomposition_comp
    {e : ∀ t, F.obj (Opposite.op (Y t)) ⟶ G.obj (Opposite.op (Y t))}
    {e' : ∀ t, G.obj (Opposite.op (Y t)) ⟶ F.obj (Opposite.op (Y t))}
    (he : ∀ t, e t ≫ e' t = 𝟙 _) {M : Type} [Fintype M] [DecidableEq M] {d : M → ℤ} {X : C}
    (D : Decomposition Finset.univ (fun j => Y (d j)) (𝟙 X)) :
    viaDecomposition F G e D ≫ viaDecomposition G F e' D = 𝟙 _ := by
  rw [viaDecomposition, viaDecomposition, Preadditive.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (show ∑ j, F.map (D.proj j ≫ D.incl j).op = 𝟙 _ by
      rw [← F.map_sum, ← op_sum, D.sum_proj_incl, op_id, F.map_id])
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp only [Category.assoc]
    rw [← G.map_comp_assoc, ← op_comp, D.incl_proj_self j (Finset.mem_univ _), op_id, G.map_id,
      Category.id_comp, reassoc_of% (he (d j)), ← F.map_comp, ← op_comp]
  · intro l _ hlj
    simp only [Category.assoc]
    rw [← G.map_comp_assoc, ← op_comp,
      D.incl_proj_of_ne l (Finset.mem_univ _) j (Finset.mem_univ _) hlj]
    erw [G.map_zero]
    rw [Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

end Comparison

/-- Functors that are scalar on a triangular family of generators are unique. -/
theorem nonempty_natIso_of_scalar_on_family {Y : ℤ → C} (hY : IsTriangular K Y)
    (hgen : ∀ X : C, ∃ P, HasMultiplicity Y X P) (F G : Cᵒᵖ ⥤ ModuleCat.{w} K)
    [F.Additive] [G.Additive]
    (hFl : ∀ (X Z : C) (r : K) (f : X ⟶ Z), F.map (r • f).op = r • F.map f.op)
    (hGl : ∀ (X Z : C) (r : K) (f : X ⟶ Z), G.map (r • f).op = r • G.map f.op)
    (hF : ∀ ⦃s t : ℤ⦄, s ≠ t → ∀ f : Y s ⟶ Y t, F.map f.op = 0)
    (hG : ∀ ⦃s t : ℤ⦄, s ≠ t → ∀ f : Y s ⟶ Y t, G.map f.op = 0)
    (e : ∀ t, F.obj (Opposite.op (Y t)) ≅ G.obj (Opposite.op (Y t))) :
    Nonempty (F ≅ G) := by
  have he : ∀ (s t : ℤ) (g : Y s ⟶ Y t), F.map g.op ≫ (e s).hom = (e t).hom ≫ G.map g.op := by
    intro s t g
    rcases eq_or_ne s t with rfl | hne
    · obtain ⟨c, rfl⟩ := hY.exists_smul s g
      rw [hFl, hGl, op_id, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Category.comp_id]
    · rw [hF hne, hG hne, Limits.zero_comp, Limits.comp_zero]
  choose P M fM dM d hD hP using fun X => hgen X
  exact ⟨NatIso.ofComponents
    (fun X =>
      { hom := viaDecomposition F G (fun t => (e t).hom) (hD X.unop).some
        inv := viaDecomposition G F (fun t => (e t).inv) (hD X.unop).some
        hom_inv_id := viaDecomposition_comp (fun t => (e t).hom_inv_id) _
        inv_hom_id := viaDecomposition_comp (fun t => (e t).inv_hom_id) _ })
    fun f => viaDecomposition_naturality he _ _ f.unop⟩

end FoamCat
