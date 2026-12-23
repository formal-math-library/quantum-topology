import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.HoPullbackSquares

/-!
# Total homotopy fibres of squares

The total fibre of a commutative square of spaces, over a point of its corner `W`, is the homotopy
fibre of the map from `W` to the homotopy fibre product of the other three spaces.  It is the
homotopy fibre of a map between the homotopy fibres of two parallel sides of the square.

## Main results

* `HigherCat.isHomotopyPullback_totalFibre`: the total fibre as a homotopy pullback.
* `HigherCat.isWeakEquivalence_totalFibre`: a map of squares that is a weak equivalence on the
  homotopy fibres of two parallel sides is one on total fibres.
-/

universe u

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismSingularities.Pullback

namespace HigherCat

variable {W X Y Z W' X' Y' Z' : SSet.{u}} {u : W ⟶ X} {v : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {u' : W' ⟶ X'} {v' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The homotopy fibre product of `f` and `g` is the fibre product of `f` with the paths from `Z` to
the image of `g`. -/
theorem isPullback_hoPullback_map_id (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (hoPullback.fst f g) (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y)
      (𝟙 Z) rfl (by simp)) f (hoPullback.fst (𝟙 Z) g) := by
  have h : ∀ (f₁ : X ⟶ Z) (e : f₁ = f ≫ 𝟙 Z), IsPullback (hoPullback.fst f₁ g)
      (hoPullback.map (f := f₁) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) (by simp [e])
        (by simp)) f (hoPullback.fst (𝟙 Z) g) := by
    rintro _ rfl
    exact (isPullback_hoPullback_map_fst f (𝟙 Z) g).flip
  exact h f (Category.comp_id f).symm

/-- The inclusion of `Y` into the paths from `Z` to the image of `g`, by constant paths. -/
noncomputable def constantPaths (g : Y ⟶ Z) : Y ⟶ hoPullback (𝟙 Z) g :=
  hoPullback.lift (a := g) (b := 𝟙 Y) (by simp)

/-- The constant path at the image of a point begins there. -/
theorem constantPaths_fst (g : Y ⟶ Z) : constantPaths g ≫ hoPullback.fst (𝟙 Z) g = g :=
  hoPullback.lift_fst _

/-- A square gives for each point of `W` a constant path. -/
theorem lift_map_constantPaths (w : u ≫ f = v ≫ g) :
    hoPullback.lift w ≫ hoPullback.map (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) rfl (by simp) =
      v ≫ constantPaths g := by
  rw [constantPaths, hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ w rfl

section

variable [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- **The total fibre** of a square, over a point `c`, is the homotopy pullback of the map from the
homotopy fibre of `u` to that of `g`, along a map from a contractible space. -/
theorem isHomotopyPullback_totalFibre (w : u ≫ f = v ≫ g) (c : Δ[0] ⟶ W) :
    IsHomotopyPullback
      (hoPullback.map (f := hoPullback.lift w) (g := c ≫ hoPullback.lift w) (f' := u)
        (g' := c ≫ u) (𝟙 W) (𝟙 _) (hoPullback.fst f g) (by simp) (by simp))
      (hoPullback.map (f := hoPullback.lift w) (g := c ≫ hoPullback.lift w) (f' := 𝟙 _)
        (g' := c ≫ v ≫ constantPaths g) (v ≫ constantPaths g) (𝟙 _)
        (hoPullback.map f (𝟙 Y) (𝟙 Z) rfl (by simp))
        (by rw [lift_map_constantPaths, Category.comp_id])
        (by rw [Category.assoc, lift_map_constantPaths, Category.id_comp]))
      (hoPullback.map (f := u) (g := c ≫ u) (f' := hoPullback.fst (𝟙 Z) g) (g' := c ≫ v ≫ g)
        (v ≫ constantPaths g) (𝟙 _) f
        (by rw [Category.assoc, constantPaths_fst, w])
        (by rw [Category.assoc, w, Category.id_comp]))
      (hoPullback.map (f := 𝟙 _) (g := c ≫ v ≫ constantPaths g) (f' := hoPullback.fst (𝟙 Z) g)
        (g' := c ≫ v ≫ g) (𝟙 _) (𝟙 _) (hoPullback.fst (𝟙 Z) g) rfl
        (by rw [Category.assoc, Category.assoc, constantPaths_fst, Category.id_comp])) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback (𝟙 Z) g
  have := fibration_hoPullback_fst (𝟙 Z) g
  have hp := isPullback_hoPullback_map_id f g
  exact IsHomotopyPullback.hoPullback_map
    ((isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp _, isWeakEquivalence_id _⟩)
    ((isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp _, isWeakEquivalence_id _⟩)
    (.of_isWeakEquivalence_lift hp.w
      (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration hp)) _ _ _ _ _ _ _ _

variable [SSet.KanComplex W'] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']

/-- **Total fibres of two squares.** A map of squares that is a weak equivalence from the homotopy
fibre of `u` to that of `u'` and from that of `g` to that of `g'`, over the points given by `c`, is
one on total fibres. -/
theorem isWeakEquivalence_totalFibre (w : u ≫ f = v ≫ g) (w' : u' ≫ f' = v' ≫ g') {ω : W ⟶ W'}
    {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hu : u ≫ α = ω ≫ u') (hv : v ≫ β = ω ≫ v')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') {c : Δ[0] ⟶ W} {c' : Δ[0] ⟶ W'} (hc : c ≫ ω = c')
    {p : Δ[0] ⟶ hoPullback f g} (hp : c ≫ hoPullback.lift w = p) {p' : Δ[0] ⟶ hoPullback f' g'}
    (hp' : c' ≫ hoPullback.lift w' = p') {x : Δ[0] ⟶ X} (hx : c ≫ u = x) {x' : Δ[0] ⟶ X'}
    (hx' : c' ≫ u' = x') {z : Δ[0] ⟶ Z} (hz : c ≫ v ≫ g = z) {z' : Δ[0] ⟶ Z'}
    (hz' : c' ≫ v' ≫ g' = z')
    (h₁ : IsWeakEquivalence (hoPullback.map (f := u) (g := x) (f' := u') (g' := x') ω (𝟙 _) α hu
      (by rw [← hx, ← hx', ← hc, Category.assoc, hu, Category.id_comp, Category.assoc])))
    (h₂ : IsWeakEquivalence (hoPullback.map (f := g) (g := z) (f' := g') (g' := z') β (𝟙 _) γ hg
      (by rw [← hz, ← hz', ← hc]; simp [hg, reassoc_of% hv])))
    (kl : hoPullback.lift w ≫ hoPullback.map α β γ hf hg = ω ≫ hoPullback.lift w')
    (kp : p ≫ hoPullback.map α β γ hf hg = 𝟙 _ ≫ p') :
    IsWeakEquivalence (hoPullback.map ω (𝟙 _) (hoPullback.map α β γ hf hg) kl kp) := by
  subst hc hp hp' hx hx' hz hz'
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback (𝟙 Z) g
  have := kanComplex_hoPullback (𝟙 Z') g'
  let γ' : hoPullback (𝟙 Z) g ⟶ hoPullback (𝟙 Z') g' := hoPullback.map γ β γ (by simp) hg
  have hy : constantPaths g ≫ γ' = β ≫ constantPaths g' := by
    rw [constantPaths, constantPaths, hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hg (by simp)
  have hq : hoPullback.map (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) rfl (by simp) ≫ γ' =
      hoPullback.map α β γ hf hg ≫ hoPullback.map f' (𝟙 Y') (𝟙 Z') rfl (by simp) :=
    hoPullback.hom_ext (by simp [γ', hf]) (by simp [γ']) (by simp [γ'])
  refine (isHomotopyPullback_totalFibre w c).isWeakEquivalence_of_map
    (isHomotopyPullback_totalFibre w' (c ≫ ω)) h₁
    (β := hoPullback.map γ' (𝟙 _) γ' (by simp) (by simp [hy, reassoc_of% hv]))
    (γ := hoPullback.map γ' (𝟙 _) γ (by simp [γ']) (by simp [hg, reassoc_of% hv])) ?_ ?_ ?_ ?_ ?_ ?_
  · have h := isWeakEquivalence_hoPullback_lift_id_left (c ≫ v ≫ constantPaths g)
    refine IsWeakEquivalence.of_comp_left h ?_
    have h' := isWeakEquivalence_hoPullback_lift_id_left ((c ≫ ω) ≫ v' ≫ constantPaths g')
    refine (congrArg IsWeakEquivalence ?_).mpr h'
    rw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ (by simp [hy, reassoc_of% hv]) rfl
  · have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := g) (g := c ≫ v ≫ g)
      (f' := hoPullback.fst (𝟙 Z) g) (g' := c ≫ v ≫ g) (α := constantPaths g) (β := 𝟙 _) (γ := 𝟙 _)
      (isWeakEquivalence_hoPullback_lift_id_left g) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (by simp [constantPaths_fst]) (by simp)
    have h' := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := g')
      (g := (c ≫ ω) ≫ v' ≫ g') (f' := hoPullback.fst (𝟙 Z') g') (g' := (c ≫ ω) ≫ v' ≫ g')
      (α := constantPaths g') (β := 𝟙 _) (γ := 𝟙 _)
      (isWeakEquivalence_hoPullback_lift_id_left g') (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (by simp [constantPaths_fst]) (by simp)
    refine IsWeakEquivalence.of_comp_left h ((congrArg IsWeakEquivalence ?_).mpr (h₂.comp h'))
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.hom_ext (by simp [hy]) (by simp) (by simp)
  · exact hoPullback.hom_ext (by simp) (by simp) (by simp [← Functor.map_comp])
  · exact hoPullback.hom_ext (by simp [hy, reassoc_of% hv]) (by simp)
      (by simp [← Functor.map_comp, hq])
  · exact hoPullback.hom_ext (by simp [hy, reassoc_of% hv]) (by simp)
      (by simp [← Functor.map_comp, hf])
  · exact hoPullback.hom_ext (by simp) (by simp) (by simp [← Functor.map_comp, γ'])

end

end HigherCat
