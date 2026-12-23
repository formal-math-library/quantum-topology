/-
The connection identity of the sewn series at two points of a pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Connection
import Canon.Lemmas.FurtherProofs.LevelVacua.Factorisation.SewingElements

/-!
# The sewn series solves the connection in the sewing parameter

Let the orders `ℓ k` of a vector field on the plumbed curves lift `r t d/dt` at the two branches:
in the coordinates `ξ`, `η` they are `ξ a(ξ, t / ξ) d/dξ` and `η b(t / η, η) d/dη` with
`a + b = r`.  If their operators take a form `φ` to forms `ψ k`, for a vacuum of the normalised
curve multiples of it or its derivative, the coefficients of the sewn series of `φ` satisfy the
recursion of the equation of the connection, with the energies `Δ + d` times `r`.

## Main results

* `LevelVacua.apply_sum_sewingTensor_connection`: on the sewing tensors.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData}

/-- The transport of a sewing tensor to modules of equal weights keeps the properties of the
Sugawara operators. -/
theorem map_moduleCast_sugawara {w w' v v' : D.Label} (hw : w = v) (hw' : w' = v')
    (z z' : D.module w ⊗[ℂ] D.module w') (n n' : ℤ)
    (h : (sugawaraOperator D w n).rTensor (D.module w') z =
      (sugawaraOperator D w' n').lTensor (D.module w) z') :
    (sugawaraOperator D v n).rTensor (D.module v')
        (TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap z) =
      (sugawaraOperator D v' n').lTensor (D.module v)
        (TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap z') := by
  subst hw hw'
  simpa [moduleCast] using h

/-- The transport of a sewing tensor keeps its energy. -/
theorem map_moduleCast_energy {w w' v v' : D.Label} (hw : w = v) (hw' : w' = v')
    (z : D.module w ⊗[ℂ] D.module w') (e : ℂ)
    (h : (sugawaraOperator D w 0).rTensor (D.module w') z = e • z) :
    (sugawaraOperator D v 0).rTensor (D.module v')
        (TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap z) =
      e • TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap z := by
  subst hw hw'
  simpa [moduleCast] using h

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The operator of a motion is the sum over the points of the operators on the factors. -/
theorem motionOperator_eq_tupleOperator [DecidableEq (PointIndex S m)] (l : S.points → D.Label)
    (ℓ : PointIndex S m → LaurentSeries ℂ) :
    motionOperator D l ℓ = tupleOperator (fun i => D.module (pointWeight D l i))
      (fun i => fieldOperator D (pointWeight D l i) (ℓ i)) := by
  rw [motionOperator, tupleOperator_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, factorMap_tprod]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [@Function.update_of_ne, @Function.update_of_ne] <;> first | exact hj | rfl

open scoped Classical in
/-- **The connection on the sewing tensors.**  The orders `ℓ k` of a field lifting `r t d/dt` at
`p` and `q` take the form `φ` to the forms `ψ k`; then the sums over the other points of their
operators, put into the sewn series of `φ`, give its coefficients multiplied by `r (Δ + d)`, and
those of the series of the `ψ k`. -/
theorem apply_sum_sewingTensor_connection (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) (l : S'.points → D.Label) (μ : D.Label)
    {r : ℂ} (a b : ℕ → ℕ → ℂ) (hab : ∀ i j, a i j + b i j = if i = 0 ∧ j = 0 then r else 0)
    (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
    (hp : ∀ i k : ℕ, (ℓ k (Sum.inl p)).coeff ((i : ℤ) - k + 1) = a i k)
    (hp0 : ∀ k : ℕ, ∀ n < 1 - (k : ℤ), (ℓ k (Sum.inl p)).coeff n = 0)
    (hq : ∀ i k : ℕ, (ℓ k (Sum.inl q)).coeff ((i : ℤ) - k + 1) = b k i)
    (hq0 : ∀ k : ℕ, ∀ n < 1 - (k : ℤ), (ℓ k (Sum.inl q)).coeff n = 0)
    (φ : Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (ψ : ℕ → Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (hφ : ∀ k v, φ (motionOperator D (G.label l μ) (ℓ k) v) = ψ k v)
    (u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ (Finset.univ \ {Sum.inl p, Sum.inl q} : Finset (PointIndex S m)),
          φ (sewingTensor G γ l μ ((d : ℤ) - k) (Function.update u i
            (fieldOperator D (pointWeight D (G.label l μ) i) (ℓ k i) (u i)))) =
      r * ((D.conformalWeight μ : ℂ) + d) * φ (sewingTensor G γ l μ d u) +
        ∑ k ∈ Finset.range (d + 1), ψ k (sewingTensor G γ l μ ((d : ℤ) - k) u) := by
  let w := pointWeight (m := m) D (G.label l μ)
  set c : ℕ → PointIndex S m → LaurentSeries ℂ :=
    fun k i => -(HahnSeries.single (-1 : ℤ) (1 : ℂ) * ℓ k i) with hcdef
  have hcoef : ∀ k i (n : ℤ), (c k i).coeff n = -(ℓ k i).coeff (n + 1) := fun k i n => by
    simp [hcdef, HahnSeries.coeff_single_mul]
  have hop : ∀ k i, fieldOperator D (w i) (ℓ k i) =
      LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero D (w i)) (c k i) :=
    fun k i => (map_neg _ _).symm
  have h0 := apply_sum_insertPair_connection (H := fun i => D.module (w i))
    (fun h => G.isGlueingMap.1 (Sum.inl_injective h))
    (L := fun i => sugawaraOperator D (w i))
    (fun i => exists_sugawaraOperator_apply_eq_zero D (w i))
    (γ := fun d => TensorProduct.map
      (moduleCast D (w' := w (Sum.inl p)) (G.label_left l μ).symm).toLinearMap
      (moduleCast D (w' := w (Sum.inl q)) (G.label_right l μ).symm).toLinearMap (γ μ d))
    (fun d hd => by rw [(hγ μ).1 d hd, map_zero])
    (fun n d => map_moduleCast_sugawara _ _ _ _ _ _ ((hγ μ).sugawara n d))
    (e := fun d => (D.conformalWeight μ : ℂ) + d)
    (fun d => map_moduleCast_energy _ _ _ _ (by simpa using (hγ μ).2.2.1 d))
    (r := -r) (fun i k => -a i k) (fun i k => -b i k)
    (fun i k => by rw [← neg_add, hab]; split_ifs <;> simp)
    c (fun i k => (hcoef _ _ _).trans (congrArg Neg.neg (hp i k)))
    (fun k n hn => (hcoef _ _ _).trans (neg_eq_zero.2 (hp0 k (n + 1) (by omega))))
    (fun i k => (hcoef _ _ _).trans (congrArg Neg.neg (hq i k)))
    (fun k n hn => (hcoef _ _ _).trans (neg_eq_zero.2 (hq0 k (n + 1) (by omega))))
    φ ψ (fun k v => ?_) u d
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_)
      (h0.trans ?_)
    · rw [hop]
      exact congrArg φ (insertPair_congr_decEq _ _ _ _ _)
    · rw [neg_mul, neg_mul, sub_neg_eq_add, add_comm]
      exact congrArg₂ (· + ·)
        (congrArg (_ * ·) (congrArg φ (insertPair_congr_decEq _ _ _ _ _)))
        (Finset.sum_congr rfl fun k _ => congrArg (ψ k) (insertPair_congr_decEq _ _ _ _ _))
  · refine Eq.trans ?_ (hφ k v)
    refine congrArg φ ((LinearMap.congr_fun ?_ v).trans (LinearMap.congr_fun
      (motionOperator_eq_tupleOperator (D := D) _ (ℓ k)).symm v))
    exact congrArg _ (funext fun i => (hop k i).symm)

end LevelVacua

end
