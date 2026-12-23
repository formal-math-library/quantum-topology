/-
The Euler classes of the bundles of the chart at the fixed maps with a given graph.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.InverseEuler
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.GromovWitten.VirtualClass.GraphValue
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.OfMaps
import Canon.Lemmas.GromovWitten.VirtualClass.SidesChart

/-!
# The bundles of the chart of a graph and the obstruction theory of the maps

The stable maps near the fixed maps with one graph are the zeros of the residues in a chart.  The
chart is a bundle of deformations, and the residues are a section of a bundle of obstructions.  The
multiplicative group acts on the vectors at the vertices over `0` by scalars and on those at the
vertices over `∞` by their inverses.  The Euler class of the obstructions over that of the
deformations is the one of the obstruction theory of the maps.

## Main results

* `GromovWitten.VertexChart.transport_eval_euler`: the Euler class of bundles at the vertices.
* `GromovWitten.FixedMaps.eval_euler_graphModel_mul`: the obstruction theory of the maps.
-/

open AlgebraicTopology Finset FurtherNotions Polynomial StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- The value of a polynomial at a scalar, under a homomorphism of algebras. -/
theorem eval_map_algHom {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (p : A[X]) (c : ℂ) :
    (p.map f.toRingHom).eval (algebraMap ℂ B c) = f (p.eval (algebraMap ℂ A c)) := by
  rw [eval_map, ← f.commutes]
  exact eval₂_at_apply f.toRingHom _

namespace VertexChart

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} (hg : ∀ v, 2 < 2 * g v + n v)

/-- **The Euler class of bundles at the vertices**, on whose vectors a scalar acts by itself over
`0` and by its inverse over `∞`. -/
theorem transport_eval_euler [∀ v, Nonempty (SmallModuli (g v) (n v))] {ι : Fin a ⊕ Fin b → Type}
    [∀ v, Fintype (ι v)] {w : ∀ v, ι v → ℕ} (V : ∀ v, CurveBundle (g v) (n v) (w v))
    (hw : ∀ v j, 0 < w v j) (s : ℂ) :
    cohomologyRingTransport ℂ (toSmallSides g n) ((Orbibundle.inverseAction
        (.pi fun i => (V (.inl i)).small (hw _) (hg _))
        (.pi fun i => (V (.inr i)).small (hw _) (hg _))).euler.eval (algebraMap ℂ _ s)) =
      (∏ v, evenPullback ⟨fun x => x v, continuous_apply v⟩ (((V v).evenEuler (hw v) (hg v)).eval
        (algebraMap ℂ _ (if v.isRight then -s else s)))).1 := by
  have h₀ := map_evenPullback_eq (Y := ∀ v, Moduli (g v) (n v))
    (map_eulerOfRank_small (fun i => hg (.inl i)) (fun i => V (.inl i)) fun i => hw _).symm
      ⟨fun x i => x (.inl i), by fun_prop⟩ .fst (toSmallSides g n) rfl
  have h₁ := map_evenPullback_eq (Y := ∀ v, Moduli (g v) (n v))
    (map_eulerOfRank_small (fun i => hg (.inr i)) (fun i => V (.inr i)) fun i => hw _).symm
      ⟨fun x i => x (.inr i), by fun_prop⟩ .snd (toSmallSides g n) rfl
  refine (eval_map_algHom (cohomologyRingTransport ℂ (toSmallSides g n)) _ s).symm.trans ?_
  rw [Orbibundle.euler_inverseAction, Polynomial.map_mul]
  refine (congrArg (eval _) (congrArg₂ (· * ·) h₀ ((map_comp_eq_map_stretch
    ((cohomologyRingTransport ℂ (toSmallSides g n)).comp (ComplexCohomology.pullback .snd))
      (h₁.trans (Polynomial.map_map ..)) (-1)).trans (Polynomial.map_map ..).symm)).symm).trans ?_
  rw [← Polynomial.map_mul]
  refine (eval_map_algHom (evenRing _).val _ s).trans (congrArg Subtype.val ?_)
  rw [eval_mul, eval_comp, eval_mul, eval_C, eval_X, ← map_mul, neg_one_mul,
    eval_map_evenPullback, eval_map_evenPullback, eval_prod, eval_prod, map_prod, map_prod,
    Fintype.prod_sum_type]
  simp only [eval_map_evenPullback, evenPullback_comp]
  rfl

end VertexChart

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} (hd : 0 < d)

/-- **The obstruction theory of a graph**: the bundles of the charts at the vertices and those of
the residues have the Euler classes of the obstruction theory of the maps. -/
theorem eval_euler_graphModel_mul {t : ℂ} (ht : t ≠ 0) :
    have hg := two_lt_numPoints Γ ![]
    let X v := (graphModel Γ hd v).toVertexChart
    let F v := (hodgeBundle (Γ.genus v) (numPoints Γ ![] v)).dual.power d !
    have hF := Nat.mul_pos d.factorial_pos one_pos
    fromSmall Γ ((Orbibundle.inverseAction (.pi fun i => (F (.inl i)).small (fun _ => hF) (hg _))
        (.pi fun i => (F (.inr i)).small (fun _ => hF) (hg _))).euler.eval
          (algebraMap ℂ _ (t / d !))) *
        ((sectionBundle Γ ![] t t 2).moving.eulerClass hg * (defBundle Γ ![] t).eulerClass hg).1 =
      fromSmall Γ ((Orbibundle.inverseAction
          (.pi fun i => (X (.inl i)).bundle.small (X _).weight_pos (hg _))
          (.pi fun i => (X (.inr i)).bundle.small (X _).weight_pos (hg _))).euler.eval
            (algebraMap ℂ _ (t / d !))) *
        ((tangentObstruction Γ ![] t).eulerClass hg * (autBundle Γ ![] t).eulerClass hg).1 := by
  intro hg X F hF
  let c : ℂ := (∑ i, branchNumber Γ (.inl i))! * t ^ (∑ i, branchNumber Γ (.inl i)) *
    ((∑ i, branchNumber Γ (.inr i))! * (-t) ^ (∑ i, branchNumber Γ (.inr i)))
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (pow_ne_zero _ ht)) (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (neg_ne_zero.2 ht)))
  have hW (v : Fin a ⊕ Fin b) : (if v.isRight then -(t / (d ! : ℂ)) else t / (d ! : ℂ)) =
      (if v.isRight then -t else t) / (d ! : ℕ) := by
    split_ifs
    exacts [(neg_div _ _).symm, rfl]
  have hO := VertexChart.transport_eval_euler hg F (fun _ _ => hF) (t / d !)
  have hE := VertexChart.transport_eval_euler hg (fun v => (X v).bundle)
    (fun v => (X v).weight_pos) (t / d !)
  simp only [hW] at hO hE
  simp only [F, CurveBundle.eval_evenEuler_hodgeBundle _ d.factorial_pos] at hO
  refine (congrArg (· * _) hO).trans (.trans ?_ (congrArg (· * _) hE).symm)
  rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul]
  refine congrArg Subtype.val ?_
  refine ((isUnit_iff_ne_zero.2 hc).map (algebraMap ℂ (evenRing _))).mul_left_cancel ?_
  have h1 := VertexChart.eval_sidesEuler_mul X hg d.factorial_pos t
  have h2 := eval_sidesEuler_vertexChart_mul hd d.factorial_pos (degree_dvd_factorial Γ)
    (fun v => isMarkCoordinates_markCoordinates _ _ _) ht
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) h1.symm).trans ?_)
  refine (mul_right_comm _ _ _).trans ((congrArg (· * _) h2).trans ?_)
  exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))

end FixedMaps

end GromovWitten
