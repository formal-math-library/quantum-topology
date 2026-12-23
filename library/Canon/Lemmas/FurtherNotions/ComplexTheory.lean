import Canon.Lemmas.FurtherNotions.ComplexFamily
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Complexifications of field theories

The complexification of a field theory of dimension `1|1` with values in real vector spaces: its
families of complex vector spaces are the complexifications of those of the theory.

## Main definitions

* `Supermanifold.LineFieldTheory.complexification`: the complexification of a field theory.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.LineFieldTheory

open ModuleSheaf LineBordism.Over FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]
  {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯}

/-- **The complexification of a field theory** with values in real vector spaces. -/
def complexification (Φ : LineFieldTheory T I X g) : LineFieldTheory T I X g ℂ where
  obj A := (Φ.obj A).power (Fin 2)
  scalars A := complexScalars (Φ.obj A)
  map φ := complexMap (Φ.map φ)
  map_scalars φ _ c x := complexMap_app (Φ.map φ) c x
  isPullback_map φ := isPullback_complexMap (Φ.isPullback_map φ)
  map_id φ h U x := funext fun i => Φ.map_id φ h U (x i)
  map_comp φ ψ χ h U x := funext fun i => Φ.map_comp φ ψ χ h U (x i)
  map_flip φ h U x := funext fun i => Φ.map_flip φ h U (x i)
  act B := complexAction (Φ.act B)
  act_scalars B _ x c e := complexAction_app (Φ.act B) x c e
  one_act A U x := funext fun i => Φ.one_act A U (x i)
  glue_act k U x₂ x₁ e := funext fun i => Φ.glue_act k U x₂ x₁ (e i)
  map_act φ φ₀ φ₁ h₀ h₁ U x e := funext fun i => Φ.map_act φ φ₀ φ₁ h₀ h₁ U x (e i)
  union w := complexBilinear (Φ.union w)
  isTensor_union w := isTensor_complexBilinear (Φ.isTensor_union w).real
  union_comm w w' h h' U x y p q hx hy := funext fun i => by
    have key (i j : Fin 2) : (Φ.union w).app U (x i) (y j) =
        (-1 : ℤ) ^ (p * q) • (Φ.union w').app U (y j) (x i) :=
      Φ.union_comm w w' h h' U (x i) (y j) p q (congrFun hx i) (congrFun hy j)
    fin_cases i
    · refine (congrArg₂ (· + -·) (key 0 0) (key 1 1)).trans ?_
      exact (congrArg (_ + ·) (smul_neg _ _).symm).trans (smul_add _ _ _).symm
    · refine (congrArg₂ (· + ·) (key 0 1) (key 1 0)).trans ?_
      exact (add_comm _ _).trans (smul_add _ _ _).symm
  union_assoc w₁₂ w w₂₃ w' h₁ h₂ h₃ U x y z := funext fun i => by
    have key (i j k : Fin 2) :
        (Φ.union w).app U ((Φ.union w₁₂).app U (x i) (y j)) (z k) =
          (Φ.union w').app U (x i) ((Φ.union w₂₃).app U (y j) (z k)) :=
      Φ.union_assoc w₁₂ w w₂₃ w' h₁ h₂ h₃ U (x i) (y j) (z k)
    let b := (Φ.union w₁₂).app U
    let c := (Φ.union w₂₃).app U
    fin_cases i
    · change (Φ.union w).app U (b (x 0) (y 0) + -b (x 1) (y 1)) (z 0) +
          -(Φ.union w).app U (b (x 0) (y 1) + b (x 1) (y 0)) (z 1) =
        (Φ.union w').app U (x 0) (c (y 0) (z 0) + -c (y 1) (z 1)) +
          -(Φ.union w').app U (x 1) (c (y 0) (z 1) + c (y 1) (z 0))
      simp only [b, c, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, key]
      abel
    · change (Φ.union w).app U (b (x 0) (y 0) + -b (x 1) (y 1)) (z 1) +
          (Φ.union w).app U (b (x 0) (y 1) + b (x 1) (y 0)) (z 0) =
        (Φ.union w').app U (x 0) (c (y 0) (z 1) + c (y 1) (z 0)) +
          (Φ.union w').app U (x 1) (c (y 0) (z 0) + -c (y 1) (z 1))
      simp only [b, c, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, key]
      abel
  map_union w' w φ ψ χ h h' U x y := funext fun i => by
    have key (i j : Fin 2) : (Φ.map χ).app U ((Φ.union w).app U (x i) (y j)) =
        (Φ.union w').app _ ((Φ.map φ).app U (x i)) ((Φ.map ψ).app U (y j)) :=
      Φ.map_union w' w φ ψ χ h h' U (x i) (y j)
    fin_cases i
    · refine (map_add ((Φ.map χ).app U) _ _).trans (congrArg₂ (· + ·) (key 0 0) ?_)
      exact (map_neg ((Φ.map χ).app U) _).trans (congrArg (-·) (key 1 1))
    · exact (map_add ((Φ.map χ).app U) _ _).trans (congrArg₂ (· + ·) (key 0 1) (key 1 0))
  act_union {_ _ _ _ _ _ _ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U x y e e' p q hy he :=
    funext fun i => by
      have key (i j : Fin 2) : (Φ.act D).app U (((T.pullback g).union w).app U x y)
          ((Φ.union w₀).app U (e i) (e' j)) = (-1 : ℤ) ^ (p * q) •
            (Φ.union w₁).app U ((Φ.act B).app U x (e i)) ((Φ.act C).app U y (e' j)) :=
        Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x y (e i) (e' j) p q hy (congrFun he i)
      fin_cases i
      · refine (map_add ((Φ.act D).app U _) _ _).trans ?_
        refine (congrArg₂ (· + ·) (key 0 0) ((map_neg ((Φ.act D).app U _) _).trans
          (congrArg (-·) (key 1 1)))).trans ?_
        exact (congrArg (_ + ·) (smul_neg _ _).symm).trans (smul_add _ _ _).symm
      · refine (map_add ((Φ.act D).app U _) _ _).trans ?_
        exact (congrArg₂ (· + ·) (key 0 1) (key 1 0)).trans (smul_add _ _ _).symm
  unit A h := (realSection _).app ⊤ (Φ.unit A h)
  isFreeOn_unit A h := isFreeOn_complexScalars (Φ.isFreeOn_unit A h)
  map_unit φ h' h := funext fun i => by
    fin_cases i
    · exact Φ.map_unit φ h' h
    · exact map_zero ((Φ.map φ).app ⊤)
  unit_union {_ A _ _} w h φ hφ U x := funext fun i => by
    have key (i : Fin 2) := Φ.unit_union w h φ hφ U (x i)
    have h₀ (y) : (Φ.union w).app U ((Φ.obj A).restrict le_top 0) y = 0 := by
      rw [map_zero, map_zero, LinearMap.zero_apply]
    fin_cases i
    · refine Eq.trans (congrArg ((Φ.map φ).app U) ?_) (key 0)
      exact (congrArg (_ + -·) (h₀ (x 1))).trans ((congrArg (_ + ·) neg_zero).trans (add_zero _))
    · refine Eq.trans (congrArg ((Φ.map φ).app U) ?_) (key 1)
      exact (congrArg (_ + ·) (h₀ (x 0))).trans (add_zero _)

end Supermanifold.LineFieldTheory

end
