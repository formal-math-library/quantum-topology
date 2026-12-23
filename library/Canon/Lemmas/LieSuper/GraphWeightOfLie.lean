/-
The weight system of a Lie algebra on trivalent graphs.
-/
import Canon.Lemmas.Checks.LieSuper.GraphBasis
import Canon.Lemmas.LieSuper.DiagramTensor
import Canon.Lemmas.Links3.Lie.OfLie

/-!
# The weight system of a Lie algebra on trivalent graphs

For a Lie algebra with a non-degenerate invariant symmetric bilinear form the number of a trivalent
graph is a contraction of tensors: the structure constants go to the vertices and the inverse of the
form to the edges.
-/

open Jacobi Jacobi.Diagram Published3.PurelyEven

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤]
  {B : LinearMap.BilinForm K 𝔤}

/-- A non-degenerate invariant symmetric form metrizes a Lie algebra. -/
theorem isMetrized_ofLie (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) : (ofLie K 𝔤).IsMetrized B where
  nondegenerate := hB
  even x _ y hy := by
    obtain rfl : y = 0 := by simpa [ofLie] using hy
    simp
  supersymmetric i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simpa using hs.eq x y
    · obtain rfl : x = 0 := by simpa [ofLie] using hx
      simp
  invariant := hi

/-- **The weight system of a Lie algebra on trivalent graphs.** In a basis `b` the number of a graph
is the sum over the labellings `s` of its half-edges by vectors of the basis, with a factor from the
inverse matrix of the form for each edge and a structure constant for each vertex. -/
theorem graphWeightSystem_ofLie_of [FiniteDimensional K 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Type*) [CommRing k] [Algebra k K] (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis ι K 𝔤) {n : ℕ}
    (D : Diagram (Fin n) (Fin 0)) :
    (ofLie K 𝔤).graphWeightSystem k B (Space.of k n D) =
      ∑ s : HalfEdge (Fin n) (Fin 0) → ι,
        (∏ x with rank x < rank (D.pair x),
          (LinearMap.BilinForm.toMatrix b B)⁻¹ (s x) (s (D.pair x))) *
        ∏ v, B ⁅b (s (.inl (v, 0))), b (s (.inl (v, 1)))⁆ (b (s (.inl (v, 2)))) := by
  let b' : (ofLie K 𝔤).HomogeneousBasis ι := ⟨b, fun _ => 0, fun i => by simp [ofLie]⟩
  have hn : Even n := by
    have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (Equiv.ext fun x => by simp [sq])
    rw [Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2 (D.pair_ne x)] at h
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact even_iff_two_dvd.2 (by omega)
  rw [Checks.LieSuper.graphWeightSystem_apply k B b', diagramTensor_of_isMetrized k
    (isMetrized_ofLie hB hs hi)]
  let e : (Fin n × Fin 3 → ι) ≃ (HalfEdge (Fin n) (Fin 0) → ι) :=
    ⟨fun s => Sum.elim s Fin.elim0, fun s x => s (.inl x), fun _ => rfl,
      fun _ => funext (Sum.rec (fun _ => rfl) (·.elim0))⟩
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hk : koszul K (edgeRank rank D.pair) rank (fun x => b'.degree (e s x)) = 1 :=
    Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => if_neg fun h =>
      zero_ne_one (α := ZMod 2) h.2.2.1
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (congrArg₂ (· * ·) hk (Finset.prod_filter _ _).symm).trans (one_mul _)
  · rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow, one_mul]
    rfl

end LieSuperalgebraB
