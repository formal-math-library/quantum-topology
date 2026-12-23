/-
Tensors put at two pairs of points, and forms sewn from them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommTensor
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Tensors at two pairs of points

Two tensors of pairs of factors are put at two disjoint pairs of points into a pure tensor, in
either order.  A form which is sewn at a parameter from forms of the surface which is glued takes
on a tensor put at one pair the sum of the values of those forms on the tensors put at two.

## Main results

* `LevelVacua.IsSewnAt.hasSum_insertPair`: the sum.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The sewing tensor is the sewing element, read at `p` and `q`, put there. -/
def sewingElementAt (G : S.Glueing p q g S') (γ : SewingFamily D) (l : S'.points → D.Label)
    (μ : D.Label) (d : ℤ) :
    D.module (pointWeight (m := m) D (G.label l μ) (Sum.inl p)) ⊗[ℂ]
      D.module (pointWeight (m := m) D (G.label l μ) (Sum.inl q)) :=
  TensorProduct.map (moduleCast D (G.label_left l μ).symm).toLinearMap
    (moduleCast D (G.label_right l μ).symm).toLinearMap (γ μ d)

variable {a b : S.points} {a' b' : S'.points}

/-- The tensor of two points of the glued surface, read at the points under them. -/
def underPair (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label)
    (ha : G.collapse a' = a) (hb : G.collapse b' = b) :
    D.module (pointWeight (m := m) D l (Sum.inl a')) ⊗[ℂ]
      D.module (pointWeight (m := m) D l (Sum.inl b')) →ₗ[ℂ]
    D.module (pointWeight (m := m) D (G.label l μ) (Sum.inl a)) ⊗[ℂ]
      D.module (pointWeight (m := m) D (G.label l μ) (Sum.inl b)) :=
  TensorProduct.map (moduleCast D (G.label_collapse l μ a' a ha)).symm.toLinearMap
    (moduleCast D (G.label_collapse l μ b' b hb)).symm.toLinearMap

variable {G : S.Glueing p q g S'} {γ : SewingFamily D} {h : ℂ → ℂ} {t : ℝ}
  {l : S'.points → D.Label} {c : PointedCurve S m}
  {Φ : FormFamily D l}
  {Ψ : ∀ μ, FormFamily D (G.label l μ)}

attribute [local instance 2000] Classical.decEq in
/-- **A sewn form on a tensor put at a pair** is the sum of the values of the forms it is sewn
from on the tensors put at the two pairs. -/
theorem IsSewnAt.hasSum_insertPair (H : IsSewnAt G γ h t l c Φ Ψ) {c' : PointedCurve S' m}
    (hpl : PointedCurve.IsPlumbed G c t c') (ha : G.collapse a' = a) (hb : G.collapse b' = b)
    (hab : (Sum.inl a' : PointIndex S' m) ≠ Sum.inl b')
    (hab' : (Sum.inl a : PointIndex S m) ≠ Sum.inl b) {u' : ∀ i, D.module (pointWeight D l i)}
    {u : ∀ μ i, D.module (pointWeight D (G.label l μ) i)}
    (hu : ∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y))
        (G.label_collapse l μ y x hx) (u μ (Sum.inl x)) =
          u' (Sum.inl y)) (hk : ∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k))
    (T : D.module (pointWeight (m := m) D
        l (Sum.inl a')) ⊗[ℂ]
      D.module (pointWeight (m := m) D l (Sum.inl b'))) :
    HasSum (fun i : D.Label × ℕ => sewingCoefficient h i.1 t i.2 * Ψ i.1 m c
        (insertTwoPairs hab' (fun e => G.isGlueingMap.1 (Sum.inl_injective e))
          (pairsDisjoint_of_collapse G ha hb) (u i.1) (underPair G l i.1 ha hb T)
          (sewingElementAt G γ l i.1 i.2)))
      (Φ m c' (insertPair hab u' T)) := by
  induction T using TensorProduct.induction_on with
  | zero =>
    erw [map_zero]
    refine hasSum_zero.congr_fun fun i => ?_
    erw [map_zero]
    exact mul_zero _
  | add T T' hT hT' =>
    erw [map_add, map_add]
    refine (hT.add hT').congr_fun fun i => ?_
    erw [map_add, map_add, LinearMap.add_apply, map_add, mul_add]
  | tmul x y =>
    erw [insertPair_tmul]
    have hinj : ∀ (z z' : S'.points) (w : S.points), G.collapse z = w → G.collapse z' = w →
        z = z' := fun z z' w h1 h2 => Subtype.ext (G.bijOn_collapse.injOn
      ((G.mem_points_iff _).1 z.2).1 ((G.mem_points_iff _).1 z'.2).1 (h1.trans h2.symm))
    refine (H c' hpl _ (fun μ => Function.update (Function.update (u μ) (Sum.inl a)
      ((moduleCast D (G.label_collapse l μ a' a ha)).symm x))
      (Sum.inl b) ((moduleCast D (G.label_collapse l μ b' b hb)).symm y))
      (fun μ z w hw => ?_) fun μ k => ?_).congr_fun fun i => ?_
    · by_cases hzb : z = b'
      · subst hzb
        obtain rfl : w = b := Subtype.ext (hw.symm.trans hb)
        erw [Function.update_self, Function.update_self]
        exact LinearEquiv.apply_symm_apply _ _
      have hwb : w ≠ b := fun e => hzb (hinj _ _ _ (e ▸ hw) hb)
      erw [Function.update_of_ne (fun e => hwb (Sum.inl_injective e)),
        Function.update_of_ne (fun e => hzb (Sum.inl_injective e))]
      by_cases hza : z = a'
      · subst hza
        obtain rfl : w = a := Subtype.ext (hw.symm.trans ha)
        erw [Function.update_self, Function.update_self]
        exact LinearEquiv.apply_symm_apply _ _
      have hwa : w ≠ a := fun e => hza (hinj _ _ _ (e ▸ hw) ha)
      erw [Function.update_of_ne (fun e => hwa (Sum.inl_injective e)),
        Function.update_of_ne (fun e => hza (Sum.inl_injective e))]
      exact hu μ z w hw
    · erw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl,
        Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
      exact hk μ k
    · simp only [sewnTerm, underPair]
      rfl

end LevelVacua

end
