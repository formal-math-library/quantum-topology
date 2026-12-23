import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Small colimits and quasicategories of functors

A map into a quasicategory of functors with cocomplete target preserves small colimits exactly
when its values at all vertices do, and a small colimit of functors that preserve small colimits
preserves them.  These are the two facts behind functors of two variables preserving colimits in
each variable separately (Lurie, *Higher algebra*, Remark 4.8.1.6).

## Main results

* `InfinityCat.homOfVertex_app_eq`: the map at a vertex of a family of maps.
* `InfinityCat.preservesSmallColimits_into_functors_iff`: preservation is tested at vertices.
* `InfinityCat.preservesSmallColimits_of_isColimitCocone`: colimits of colimit preserving
  functors preserve colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D E K L T : SSet.{u}}

/-- The map at a vertex of a family of maps is the family restricted to that vertex. -/
theorem homOfVertex_app_eq (g : T ⟶ (ihom D).obj E) (t : T _⦋0⦌) :
    homOfVertex (g.app _ t) = lift (𝟙 D) (SSet.const t) ≫ MonoidalClosed.uncurry g := by
  rw [homOfVertex, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

/-- The map at a vertex of a family of maps, read after evaluation. -/
theorem homOfVertex_app_app (g : T ⟶ (ihom D).obj E) (t : T _⦋0⦌) (d : D _⦋0⦌) :
    (homOfVertex (g.app _ t)).app _ d = (g ≫ SSet.evalAt E d).app _ t := by
  rw [homOfVertex_app_eq, comp_evalAt]
  exact app_lift_const_comm _ d t

variable [Quasicategory D] [Quasicategory E]

omit [Quasicategory D] in
/-- **A map into functors preserves small colimits exactly when all its values at vertices
do.** -/
theorem preservesSmallColimits_into_functors_iff [Quasicategory C]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (g : C ⟶ (ihom D).obj E) :
    PreservesSmallColimits.{w} g ↔
      ∀ d : D _⦋0⦌, PreservesSmallColimits.{w} (g ≫ SSet.evalAt E d) := by
  constructor
  · intro hg d
    rw [preservesSmallColimits_iff]
    intro K hK h x hh
    have e := ((preservesSmallColimits_iff g).1 hg K hK h x hh).evalAt (fun k => by
      obtain ⟨c, y, hc, hy⟩ := hE K hK (ι₀ ≫ (h ≫ g) ≫ SSet.evalAt E k)
      exact ⟨c, y, hc, hy⟩) d
    rw [Category.assoc] at e
    exact e
  · intro hg
    rw [preservesSmallColimits_iff]
    intro K hK h x hh
    refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const g hh.1) fun k => ?_
    rw [Category.assoc]
    exact (preservesSmallColimits_iff _).1 (hg k) K hK h x hh

/-- **A small colimit of functors preserving small colimits preserves small colimits.** -/
theorem preservesSmallColimits_of_isColimitCocone
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (hL : ∀ n, Small.{w} (L.obj n)) {h : L ⊗ Δ[1] ⟶ (ihom D).obj E}
    {x : ((ihom D).obj E) _⦋0⦌} (hh : IsColimitCocone h x)
    (hl : ∀ l : L _⦋0⦌, PreservesSmallColimits.{w} (homOfVertex ((ι₀ ≫ h).app _ l))) :
    PreservesSmallColimits.{w} (homOfVertex x) := by
  let H : (L ⊗ D) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ snd L D) (lift (fst _ _ ≫ fst L D) (snd _ _)) ≫ MonoidalClosed.uncurry h
  have H₁ : ι₁ ≫ H = snd L D ≫ homOfVertex x := by
    have e : homOfVertex x = lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
        MonoidalClosed.uncurry (SSet.const x) := by
      rw [homOfVertex, SSet.yonedaEquiv_symm_zero]
    have e' := congrArg MonoidalClosed.uncurry hh.1
    rw [MonoidalClosed.uncurry_natural_left] at e'
    rw [e]
    have e'' : MonoidalClosed.uncurry (SSet.const x : L ⟶ (ihom D).obj E) =
        D ◁ stdSimplex.isTerminalObj₀.from L ≫
          MonoidalClosed.uncurry (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E) := by
      rw [← MonoidalClosed.uncurry_natural_left, comp_const]
    rw [e''] at e'
    ext d ⟨l, y⟩
    exact congrArg (fun φ : D ⊗ L ⟶ E => φ.app d (y, l)) e'
  have hH : ∀ d : D _⦋0⦌, lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H = h ≫ SSet.evalAt E d :=
    fun d => by
      rw [comp_evalAt]
      ext m ⟨l, t⟩
      rfl
  have hcol : ∀ d : D _⦋0⦌,
      IsColimitCocone (lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H) ((homOfVertex x).app _ d) :=
    fun d => by
      have e : (SSet.evalAt E d).app _ x = (homOfVertex x).app _ d := by
        have e' := homOfVertex_app_app (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E)
          (stdSimplex.obj₀Equiv.symm 0) d
        rw [const_comp, SSet.const_app_vertex, SSet.const_app_vertex] at e'
        exact e'.symm
      rw [hH, ← e]
      exact hh.evalAt (fun k => hE L hL _) d
  rw [preservesSmallColimits_iff]
  intro K hK c d₀ hc
  refine isColimitCocone_comp_of_colimitFamily H₁ hcol hc.1 (fun l => ?_) (hE K hK _)
  have e : lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H = homOfVertex ((ι₀ ≫ h).app _ l) := by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left]
    ext m y
    rfl
  rw [e]
  exact (preservesSmallColimits_iff _).1 (hl l) K hK c d₀ hc

end InfinityCat
