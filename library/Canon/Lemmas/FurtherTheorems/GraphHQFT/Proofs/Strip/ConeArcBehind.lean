/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Gaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConeArc
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.MiddleSum

/-!
# The cone on the triangles behind an arc

The triangles behind an arc have a common vertex.  The sum over a cone on them brings a new face
behind both sides of the arc, and a sum over all vectors of the arc stays the same.

## Main results

* `FurtherTheory.GraphHQFT.coneSum_behind_arc`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open _root_.FurtherTheorems.GraphHQFT (coneSum coneSum_sum coneWeight coneSum_multilinear_snd isLower
  spokeDegree spokeRank cornerRank)

universe w w' v'' v u' u

noncomputable section

/-- A sum over two labels and over a state for each of them. -/
theorem Fintype.sum_pairs {k J : Type*} [CommSemiring k] (T : Bool → Finset J) (w : J → k)
    (N : Bool → J → Finset ℕ) (P : J → J → Finset ℕ) (f : J → J → ℕ → ℕ → ℕ → k) :
    ∑ μ ∈ Fintype.piFinset T, (∏ b, w (μ b)) * ∑ t ∈ Fintype.piFinset fun b => N b (μ b),
        ∑ n ∈ P (μ true) (μ false), f (μ true) (μ false) (t true) (t false) n =
      ∑ j ∈ T false, w j * ∑ t' ∈ N false j, ∑ i ∈ T true, w i * ∑ n ∈ P i j, ∑ t ∈ N true i,
        f i j t t' n := by
  simp only [Fintype.sum_piFinset_bool, Fintype.prod_bool, cond_true, cond_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum (s := N false j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, mul_comm (w i), mul_assoc]

namespace FurtherTheory.GraphHQFT

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- An arc in front of a face, seen from the other end. -/
theorem frontOf_turnBack (V : D) {J L L' M M' : C} (r : M ⟶ M' ⊗ J) (y : F.obj V ⊗ M' ⟶ L')
    (l : L' ⊗ J ⟶ L) : frontOf r (turnBack F V y) l = turnBack F V (dualFront r y l) := by
  have h : ∀ {V' W : C} (c : 𝟙_ C ⟶ V' ⊗ W) (y : W ⊗ M' ⟶ L'),
      frontOf r ((λ_ M').inv ≫ c ▷ M' ≫ (α_ _ _ _).hom ≫ V' ◁ y) l =
        (λ_ M).inv ≫ c ▷ M ≫ (α_ _ _ _).hom ≫ V' ◁ dualFront r y l := fun {V' W} c y => by
    have h := whisker_exchange c r
    calc
      _ = (λ_ M).inv ≫ (𝟙_ C ◁ r ≫ c ▷ (M' ⊗ J)) ≫ (α_ _ _ _).hom ≫
          V' ◁ ((α_ _ _ _).inv ≫ y ▷ J ≫ l) := by
        simp only [frontOf]
        monoidal
      _ = _ := by
        rw [h, dualFront]
        monoidal
  exact h _ _

/-- A strand in front of a face is linear in the vector of the strand. -/
theorem isLinearMap_frontOf {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {B L M V D E : C} (l : D ⟶ L ⊗ B) (r : M ⊗ B ⟶ E) :
    IsLinearMap k fun y : L ⟶ V ⊗ M => frontOf l y r where
  map_add y y' := by
    simp only [frontOf, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul c y := by
    simp only [frontOf, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Turn

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- The vector of the end `e` of an arc in front of a face, for the labels `x₀` on both sides of the
arc and `x₁` behind it, and the states `s` of the triangles on both sides. -/
def frontMiddle (V : D) (y : Bool × Bool → R.Label) (x₀ x₁ : Bool → R.Label) (s : Bool × Bool → ℕ)
    (n : ℕ) (e : Bool) :
    R.obj (y (e, true)) ⟶ F.obj (signed (e != false) V) ⊗ R.obj (y (e, false)) :=
  frontOf (R.B (x₀ (true == e)) (y (e, true)) (x₁ e) (s (e, true)))
    (fromMiddle k F V n (R.obj (x₀ (true == e))) (R.obj (x₀ (false == e))) e)
    (R.B' (x₀ (false == e)) (y (e, false)) (x₁ e) (s (e, false)))

/-- The sum over the faces on both sides of an arc, in front of a new face behind it. -/
theorem sum_frontMiddle (hγ : γ.IsGFusion k) {V : D} {h : G} (hV : γ.component h (F.obj V))
    (y : Bool × Bool → R.Label) (x₀ x₁ : Bool → R.Label) (s : Bool × Bool → ℕ)
    (φ : ∀ e : Bool, (R.obj (y (e, true)) ⟶
      F.obj (signed (e != false) V) ⊗ R.obj (y (e, false))) →ₗ[k] k) (e : R.Label) :
    ∑ μ ∈ Fintype.piFinset fun a => R.labelsOfDegree ((x₀ a).1 * e.1⁻¹), (∏ a, R.weight (μ a)) *
      ∑ t ∈ Fintype.piFinset fun a => Finset.range (R.rank (μ a) (x₀ a) e),
        ∑ n ∈ Finset.range (Module.finrank k (R.obj (μ true) ⟶ F.obj V ⊗ R.obj (μ false))),
          ∏ b, φ b (frontOf (R.B (x₀ (true == b)) (y (b, true)) (x₁ b) (s (b, true)))
            (frontOf (R.B (μ (true == b)) (x₀ (true == b)) e (t (true == b)))
              (fromMiddle k F V n (R.obj (μ (true == b))) (R.obj (μ (false == b))) b)
              (R.B' (μ (false == b)) (x₀ (false == b)) e (t (false == b))))
            (R.B' (x₀ (false == b)) (y (b, false)) (x₁ b) (s (b, false)))) =
      R.weight e * ∑ n ∈ Finset.range (Module.finrank k
        (R.obj (x₀ true) ⟶ F.obj V ⊗ R.obj (x₀ false))),
          ∏ e, φ e (frontMiddle R F V y x₀ x₁ s n e) := by
  let ψ : (R.obj (x₀ true) ⟶ F.obj V ⊗ R.obj (x₀ false)) →ₗ[k] k := (φ true).comp
    (isLinearMap_frontOf (R.B (x₀ true) (y (true, true)) (x₁ true) (s (true, true)))
      (R.B' (x₀ false) (y (true, false)) (x₁ true) (s (true, false)))).mk'
  let ψ' : (F.obj V ⊗ R.obj (x₀ false) ⟶ R.obj (x₀ true)) →ₗ[k] k := (φ false).comp
    ((isLinearMap_frontOf (R.B (x₀ false) (y (false, true)) (x₁ false) (s (false, true)))
      (R.B' (x₀ true) (y (false, false)) (x₁ false) (s (false, false)))).mk'.comp
        (isLinearMap_turnBack F V).mk')
  have h₁ := (Fintype.sum_pairs (fun a => R.labelsOfDegree ((x₀ a).1 * e.1⁻¹)) R.weight
    (fun a j => Finset.range (R.rank j (x₀ a) e))
    (fun i j => Finset.range (Module.finrank k (R.obj i ⟶ F.obj V ⊗ R.obj j)))
    fun i j t t' n => ψ (frontOf (R.B i (x₀ true) e t)
      (vec k (R.obj i) (F.obj V ⊗ R.obj j) n) (R.B' j (x₀ false) e t')) *
        ψ' (dualFront (R.B j (x₀ false) e t') (covec k (R.obj i) (F.obj V ⊗ R.obj j) n)
          (R.B' i (x₀ true) e t))).trans (sum_gaps R hγ hV ψ ψ')
  refine (Finset.sum_congr rfl fun μ _ => congrArg ((∏ a, R.weight (μ a)) * ·)
    (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun n _ => ?_)).trans
      (h₁.trans (congrArg (R.weight e * ·) (Finset.sum_congr rfl fun n _ =>
        (Fintype.prod_bool fun e => φ e (frontMiddle R F V y x₀ x₁ s n e)).symm)))
  rw [Fintype.prod_bool]
  refine congrArg (_ * ·) (congrArg (φ false) (congrArg (frontOf _ · _) ?_))
  exact frontOf_turnBack F V _ _ _

/-- `coneSum_behind_arc` for a product of linear functions. -/
theorem coneSum_behind_arc_prod (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {V : D} {h g : G}
    (hV : γ.component h (F.obj V)) (y : Bool × Bool → R.Label)
    (x₀ x₁ : Bool → R.Label) (s : Bool × Bool → ℕ) (φ : ∀ e : Bool, (R.obj (y (e, true)) ⟶
      F.obj (signed (e != false) V) ⊗ R.obj (y (e, false))) →ₗ[k] k) :
    coneSum R 1 true (fun i => !i.2) (fun i : Bool × Bool => i.2 == i.1) Prod.fst g y x₀ x₁ s
        (fun μ ν r => ∑ n ∈ Finset.range (Module.finrank k
          (R.obj (μ true) ⟶ F.obj V ⊗ R.obj (μ false))), ∏ e, φ e (frontMiddle R F V y μ ν r n e)) =
      ∑ n ∈ Finset.range (Module.finrank k (R.obj (x₀ true) ⟶ F.obj V ⊗ R.obj (x₀ false))),
        ∏ e, φ e (frontMiddle R F V y x₀ x₁ s n e) := by
  let Θ (μ : Bool → R.Label) : MultilinearMap k (fun e : Bool => ℕ → (R.obj (y (e, true)) ⟶
      F.obj (signed (e != false) V) ⊗ R.obj (y (e, false)))) k :=
    ∑ n ∈ Finset.range (Module.finrank k (R.obj (μ true) ⟶ F.obj V ⊗ R.obj (μ false))),
      (MultilinearMap.mkPiAlgebra k Bool k).compLinearMap fun e => (φ e).comp (LinearMap.proj n)
  have hΘ : ∀ μ z, Θ μ z = ∑ n ∈ Finset.range (Module.finrank k
      (R.obj (μ true) ⟶ F.obj V ⊗ R.obj (μ false))), ∏ e, φ e (z e n) := fun μ z => by
    simp [Θ]
  have key := coneSum_multilinear_snd R 1 true (fun i : Bool × Bool => i.2 == i.1) g y x₀ x₁ s Θ
    fun μ e j p q n => frontOf (R.B (μ (true == e)) (y (e, true)) j p)
      (fromMiddle k F V n (R.obj (μ (true == e))) (R.obj (μ (false == e))) e)
      (R.B' (μ (false == e)) (y (e, false)) j q)
  simp only [hΘ, Finset.sum_apply, Pi.smul_apply, show isLower 1 = (true, false) from rfl,
    spokeDegree, spokeRank, cornerRank] at key
  rw [show (fun a b : Bool => Classical.propDecidable (a = b)) = instDecidableEqBool from
    Subsingleton.elim _ _] at key
  have h₁ : ∀ (e : R.Label) (μ : Bool → R.Label) (t : Bool → ℕ) (n : ℕ) (b : Bool),
      ∑ j ∈ R.labelsOfDegree (e.1 * (x₁ b).1), R.weight j •
        ∑ u ∈ Finset.range (R.rank e j (x₁ b)),
          ∑ p ∈ Finset.range (R.rank (μ (true == b)) (y (b, true)) j),
          ∑ q ∈ Finset.range (R.rank (μ (false == b)) (y (b, false)) j),
            (coneWeight R.gn 1 true e (y (b, true)) (x₀ (true == b)) (x₁ b) (μ (true == b)) j
              (t (true == b)) u (s (b, true)) p *
            coneWeight R.gp 1 true e (y (b, false)) (x₀ (false == b)) (x₁ b) (μ (false == b)) j
              (t (false == b)) u (s (b, false)) q) •
                frontOf (R.B (μ (true == b)) (y (b, true)) j p)
                  (fromMiddle k F V n (R.obj (μ (true == b))) (R.obj (μ (false == b))) b)
                  (R.B' (μ (false == b)) (y (b, false)) j q) =
      frontOf (R.B (x₀ (true == b)) (y (b, true)) (x₁ b) (s (b, true)))
        (frontOf (R.B (μ (true == b)) (x₀ (true == b)) e (t (true == b)))
          (fromMiddle k F V n (R.obj (μ (true == b))) (R.obj (μ (false == b))) b)
          (R.B' (μ (false == b)) (x₀ (false == b)) e (t (false == b))))
        (R.B' (x₀ (false == b)) (y (b, false)) (x₁ b) (s (b, false))) := fun e μ t n b =>
    sum_behind_arc R _
  let Z : k := ∑ n ∈ Finset.range (Module.finrank k
    (R.obj (x₀ true) ⟶ F.obj V ⊗ R.obj (x₀ false))), ∏ e, φ e (frontMiddle R F V y x₀ x₁ s n e)
  have h₂ := fun e => (Finset.sum_congr rfl fun (μ : Bool → R.Label) _ =>
    congrArg ((∏ a, R.weight (μ a)) * ·) (Finset.sum_congr rfl fun (t : Bool → ℕ) _ =>
      Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun b _ =>
        congrArg (φ b) (h₁ e μ t n b))).trans (sum_frontMiddle R F hγ hV y x₀ x₁ s φ e)
  have h₃ : ∑ e ∈ R.labelsOfDegree g, R.weight e * (R.weight e * Z) =
      PivotalCategoryB.categoryDim k (R.S 1) * Z := by
    rw [← R.sum_weight_sq hγ g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  exact key.trans ((congrArg ((PivotalCategoryB.categoryDim k (R.S 1))⁻¹ * ·)
    ((Finset.sum_congr rfl fun e _ => congrArg (R.weight e * ·) (h₂ e)).trans h₃)).trans
      (inv_mul_cancel_left₀ hc _))

/-- A bilinear function of vectors is a sum of products of linear functions. -/
theorem exists_sum_prod (hC : IsNonDegenerate C) {X Y : Bool → C}
    (Θ : MultilinearMap k (fun e => X e ⟶ Y e) k) : ∃ (N : ℕ) (φ : ℕ → ∀ e, (X e ⟶ Y e) →ₗ[k] k),
      ∀ u, Θ u = ∑ i ∈ Finset.range N, ∏ e, φ i e (u e) := by
  refine ⟨Module.finrank k (X true ⟶ Y true), fun i => boolPair
    ((_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) _ _).flip (covec k _ _ i))
      (Θ.toBilinear (vec k _ _ i)), fun u => ?_⟩
  rw [← Θ.toBilinear_apply]
  conv_lhs => rw [← sum_vec (k := k) hC (u true)]
  simp [boolPair, _root_.StateSum.tracePairing_apply]

/-- **The cone on the triangles behind an arc** does not change the sum over all vectors of the arc
of a bilinear function of those at both ends. -/
theorem coneSum_behind_arc (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {V : D} {h g : G} (hV : γ.component h (F.obj V)) (y : Bool × Bool → R.Label)
    (x₀ x₁ : Bool → R.Label) (s : Bool × Bool → ℕ) (Θ : MultilinearMap k (fun e : Bool =>
      R.obj (y (e, true)) ⟶ F.obj (signed (e != false) V) ⊗ R.obj (y (e, false))) k) :
    coneSum R 1 true (fun i => !i.2) (fun i : Bool × Bool => i.2 == i.1) Prod.fst g y x₀ x₁ s
        (fun μ ν r => ∑ n ∈ Finset.range (Module.finrank k
          (R.obj (μ true) ⟶ F.obj V ⊗ R.obj (μ false))), Θ (frontMiddle R F V y μ ν r n)) =
      ∑ n ∈ Finset.range (Module.finrank k (R.obj (x₀ true) ⟶ F.obj V ⊗ R.obj (x₀ false))),
        Θ (frontMiddle R F V y x₀ x₁ s n) := by
  obtain ⟨N, φ, hφ⟩ := exists_sum_prod hγ.isNonDegenerate Θ
  simp only [hφ]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
    coneSum_behind_arc_prod R F hγ hc (g := g) hV y x₀ x₁ s (φ i))
  rw [← coneSum_sum]
  exact congrArg _ (funext fun μ => funext fun ν => funext fun r => Finset.sum_comm)

end FurtherTheory.GraphHQFT

end
