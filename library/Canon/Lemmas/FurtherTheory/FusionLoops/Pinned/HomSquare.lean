import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackSegal

/-!
# Spaces of arrows inside the step in the first direction

* `isWeakEquivalence_lift_hoPullback_map`: Homotopy fibre products take three homotopy cartesian
  squares to one.
* `isHomotopyPullback_hoPullback_map_snd`: the homotopy fibre product of `f` and of `b` followed by
  `g` is the homotopy pullback along `b` of the second projection of the homotopy fibre product of
  `f` and `g`.
* `map_app_map_app`: Images of a point along composable operators compose, in any universe.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

section Squares

variable {X Y Z X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Z₀}
  {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
  {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}

/-- Homotopy fibre products take three homotopy cartesian squares to one. -/
theorem isWeakEquivalence_lift_hoPullback_map
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X₀]
    [SSet.KanComplex Y₀] [SSet.KanComplex Z₀] [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
    [SSet.KanComplex Z₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex Z₂]
    (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁)
    (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
    (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
    {wX : p₁ ≫ a₁ = p₂ ≫ a₂} {wY : q₁ ≫ b₁ = q₂ ≫ b₂} {wZ : r₁ ≫ c₁ = r₂ ≫ c₂}
    (hX : IsWeakEquivalence (hoPullback.lift wX)) (hY : IsWeakEquivalence (hoPullback.lift wY))
    (hZ : IsWeakEquivalence (hoPullback.lift wZ))
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂) :
    IsWeakEquivalence (hoPullback.lift w) := by
  have h₁ : f ≫ hoPullback.lift wZ =
      hoPullback.lift wX ≫ hoPullback.map f₁ f₂ f₀ hf₁.symm hf₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hp₁ hp₂
  have h₂ : g ≫ hoPullback.lift wZ =
      hoPullback.lift wY ≫ hoPullback.map g₁ g₂ g₀ hg₁.symm hg₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hq₁ hq₂
  have := kanComplex_hoPullback a₁ a₂
  have := kanComplex_hoPullback b₁ b₂
  have := kanComplex_hoPullback c₁ c₂
  have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hX hY hZ h₁ h₂
  rw [← hoPullback.lift_interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm hp₁ hq₁
    hp₂ hq₂ wX wY wZ w h₁ h₂] at h
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h

end Squares

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

/-- The homotopy fibre product of `f` and of `b` followed by `g` is the homotopy pullback along
`b` of the second projection of the homotopy fibre product of `f` and `g`. -/
theorem isHomotopyPullback_hoPullback_map_snd {A B C D : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] [SSet.KanComplex D] (f : A ⟶ C) (g : B ⟶ C)
    (b : D ⟶ B) :
    IsHomotopyPullback
      (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 A) b (𝟙 C)
        (by simp) (by simp))
      (hoPullback.snd f (b ≫ g)) (hoPullback.snd f g) b := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let t : ∀ K : SSet.{u}, K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from
  have ht : ∀ {K : SSet.{u}} (α β : K ⟶ (Δ[0] : SSet.{u})), α = β :=
    fun α β => SSet.stdSimplex.isTerminalObj₀.hom_ext α β
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f (b ≫ g)
  have := kanComplex_hoPullback (𝟙 (Δ[0] : SSet.{u})) (t B)
  have := kanComplex_hoPullback (𝟙 (Δ[0] : SSet.{u})) (t D)
  have hB : IsWeakEquivalence (hoPullback.snd (𝟙 (Δ[0] : SSet.{u})) (t B)) :=
    isWeakEquivalence_hoPullback_snd_of_isIso _ _
  have hD : IsWeakEquivalence (hoPullback.snd (𝟙 (Δ[0] : SSet.{u})) (t D)) :=
    isWeakEquivalence_hoPullback_snd_of_isIso _ _
  have sq : ∀ (K : SSet.{u}) [SSet.KanComplex K] (w : 𝟙 K ≫ t K = t K ≫ 𝟙 _),
      IsWeakEquivalence (hoPullback.lift w) := fun K _ w =>
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id K)
  have sqY : IsWeakEquivalence
      (hoPullback.lift (show b ≫ 𝟙 B = 𝟙 D ≫ b by simp)) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso _ _)
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id D)
  have w : hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 A) b (𝟙 C)
        (by simp) (by simp) ≫
      hoPullback.map (f := f) (g := g) (f' := 𝟙 _) (g' := t B) (t A) (𝟙 B) (t C)
        (ht _ _) (ht _ _) =
      hoPullback.map (f := f) (g := b ≫ g) (f' := 𝟙 _) (g' := t D) (t A) (𝟙 D) (t C)
        (ht _ _) (ht _ _) ≫
      hoPullback.map (f := 𝟙 _) (g := t D) (f' := 𝟙 _) (g' := t B) (𝟙 Δ[0]) b (𝟙 Δ[0])
        rfl (ht _ _) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (ht _ _) (by simp) (ht _ _)
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift w
    (isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _ (sq A (ht _ _)) sqY (sq C (ht _ _)) w)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hD hB ?_ ?_ ?_ ?_ w ?_).1 key
  · simp
  · simp
  · simp
  · simp
  · simp

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable {n : ℕ}

/-- Images of a point along composable operators compose, in any universe. -/
theorem map_app_map_app {N : ℕ} (Z : NUpleSimplicialSpace.{u} N) {a b c : Fin N → SimplexCategory}
    (r : b ⟶ a) (s : c ⟶ b) (z : (Z.obj (op a)) _⦋0⦌) :
    (Z.map s.op).app (op ⦋0⦌) ((Z.map r.op).app (op ⦋0⦌) z) =
      (Z.map (s ≫ r).op).app (op ⦋0⦌) z := by
  rw [op_comp, Z.map_comp]
  rfl

end HigherCat.Bridge

end FurtherTheory.FusionLoops
