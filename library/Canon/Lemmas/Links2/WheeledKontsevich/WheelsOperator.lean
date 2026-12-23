import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Jacobi.CompletedDiffOpStrut
import Canon.Lemmas.Jacobi.InverseWheels
import Canon.Lemmas.Jacobi.WheelsPairing.Lens

/-!
# Composites of the operators of series of wheels

For series of diagrams with as many legs as trivalent vertices, such as the wheels element and its
inverse, the diagrammatic differential operator of a product is the composite of the operators.

## Main results

* `Published2.WheeledKontsevich.completedDiffOp_mul`: the operator of a product.
* `Published2.WheeledKontsevich.completedDiffOp_wheels_inverse`: the operators of the wheels element
  and of its inverse undo each other.
* `Published2.WheeledKontsevich.component_one_completedDiffOp_inverse`: the operator of the inverse
  in degree one.
* `Published2.WheeledKontsevich.seriesPairing_wheels_ne_one`: `⟨Ω, Ω⟩` is not `1`.
* `Published2.WheeledKontsevich.completedDiffOp_wheels`: such an operator multiplies the wheels
  element by a series of trivalent graphs.
-/

noncomputable section

namespace Published2.WheeledKontsevich

open Jacobi Jacobi.FullOpenSpace GradedCompletion

section ring

variable {R : Type*} [CommRing R]

/-- A combination of graphs with `m` legs acts by zero on the graphs of degree `n`, which have at
most `2 n` legs, if `m` is larger. -/
theorem diffOp_eq_zero_of_lt {m n : ℕ} {c x : FullOpenSpace R} (hc : c ∈ wheelsPart R m)
    (hx : x ∈ degreePart R n) (h : 2 * n < m) : diffOp R c x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, D, hab, rfl⟩ := hx
    exact diffOp_eq_zero_of_mem_wheelsPart hc D (by omega)
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- For series of diagrams with as many legs as trivalent vertices the operator of a product is the
composite of the operators. -/
theorem completedDiffOp_mul (A B C : strutlessSeries R) (hC : C.1 = A.1 * B.1)
    (hA : ∀ m, component (degreePart R) m A.1 ∈ wheelsPart R m)
    (hB : ∀ m, component (degreePart R) m B.1 ∈ wheelsPart R m) (D : Completed R) :
    completedDiffOp R C D = completedDiffOp R A (completedDiffOp R B D) := by
  have hAB : ∀ p : ℕ × ℕ, component (degreePart R) p.1 A.1 * component (degreePart R) p.2 B.1 ∈
      wheelsPart R (p.1 + p.2) := fun p => SetLike.GradedMul.mul_mem (hA p.1) (hB p.2)
  have hC' : ∀ m, component (degreePart R) m C.1 ∈ wheelsPart R m := fun m => by
    rw [hC, component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    exact hAB p
  refine GradedCompletion.ext fun n => ?_
  rw [component_completedDiffOp_of_wheelsPart C hC', component_completedDiffOp_of_wheelsPart A hA,
    component_completedDiffOp_of_wheelsPart B hB]
  simp only [map_sum, hC, component_mul, LinearMap.sum_apply]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_of_injOn Sigma.snd ?_ ?_ ?_ ?_
  · rintro ⟨m, p⟩ h ⟨m', p'⟩ h' rfl
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h h'
    obtain rfl := h.2.symm.trans h'.2
    rfl
  · rintro ⟨m, p⟩ h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    omega
  · rintro p - hp
    rw [← FullOpenSpace.diffOp_mul]
    refine diffOp_eq_zero_of_lt (hAB p) (component_mem n D) ?_
    by_contra hlt
    exact hp ⟨⟨p.1 + p.2, p⟩, by simp; omega, rfl⟩
  · intro _ _
    exact FullOpenSpace.diffOp_mul _ _ _

end ring

variable (k : Type*) [Field k] [CharZero k]

/-- The operator of the wheels element undoes that of its inverse. -/
theorem completedDiffOp_wheels_inverse (D : Completed k) :
    completedDiffOp k ⟨wheels k, wheels_mem_strutlessSeries k⟩
      (completedDiffOp k ⟨GradedCompletion.exp (-wheelSeries k),
        exp_neg_wheelSeries_mem_strutlessSeries k⟩ D) = D := by
  have h := completedDiffOp_mul ⟨wheels k, wheels_mem_strutlessSeries k⟩
    ⟨GradedCompletion.exp (-wheelSeries k), exp_neg_wheelSeries_mem_strutlessSeries k⟩
    ⟨1, one_mem_strutlessSeries⟩ (exp_mul_exp_neg (component_zero_wheelSeries k)).symm
    (component_wheels_mem k) (FullOpenSpace.component_exp_neg_wheelSeries_mem k) D
  rw [← h, completedDiffOp_one]

/-- In degree one the operator of the inverse of the wheels element takes the strut to the strut
minus `θ / 24`. -/
theorem component_one_completedDiffOp_inverse {D : Completed k} {c : k}
    (hD : component (degreePart k) 1 D = c • FullOpenSpace.of k 0 2 OpenGraph.strut) :
    component (degreePart k) 1 (completedDiffOp k ⟨GradedCompletion.exp (-wheelSeries k),
        exp_neg_wheelSeries_mem_strutlessSeries k⟩ D) =
      c • (FullOpenSpace.of k 0 2 OpenGraph.strut -
        (1 / 24 : k) • FullOpenSpace.of k 2 0 OpenGraph.theta) := by
  have h0 : component (degreePart k) 0 (GradedCompletion.exp (-wheelSeries k)) = 1 :=
    component_zero_exp _
  have h1 : component (degreePart k) 1 (GradedCompletion.exp (-wheelSeries k)) = 0 := by
    rw [component_one_exp, map_neg, component_wheelSeries, modifiedBernoulli_one, map_zero,
      zero_smul, neg_zero]
  have h2 : component (degreePart k) 2 (GradedCompletion.exp (-wheelSeries k)) =
      (-1 / 48 : k) • FullOpenSpace.wheel k 2 := by
    rw [component_two_exp (by rw [map_neg, component_wheelSeries, modifiedBernoulli_zero, map_zero,
      zero_smul, neg_zero]), map_neg, map_neg, component_wheelSeries, component_wheelSeries,
      modifiedBernoulli_one, modifiedBernoulli_two, map_zero, zero_smul, neg_zero, zero_mul,
      smul_zero, add_zero, ← neg_smul]
    congr 1
    norm_num
  have hC := FullOpenSpace.component_exp_neg_wheelSeries_mem k
  have h := congrArg (component (degreePart k) 1) (completedDiffOp_strut
    ⟨GradedCompletion.exp (-wheelSeries k), exp_neg_wheelSeries_mem_strutlessSeries k⟩
    (-1 / 48 : k) h0 h1 h2 hC)
  rw [component_completedDiffOp_of_wheelsPart _ hC, map_add, map_smul, component_diagram,
    component_diagram, if_pos rfl, if_pos rfl, cls_fin, cls_fin] at h
  rw [component_completedDiffOp_of_wheelsPart _ hC, hD]
  simp only [map_smul]
  rw [← Finset.smul_sum, h, sub_eq_add_neg, ← neg_smul]
  norm_num

/-- The trivalent graphs among all open diagrams, as a homomorphism of algebras. -/
def ofClosed : Space k Empty →ₐ[k] FullOpenSpace k :=
  AlgHom.ofLinearMap (ofSpace k Empty) ofSpace_empty_one ofSpace_empty_mul

omit [CharZero k] in
/-- A trivalent graph keeps its degree among the open diagrams. -/
theorem ofClosed_mem_degreePart (d : ℕ) (a : Space k Empty) (ha : a ∈ Space.degreePart k d) :
    ofClosed k a ∈ degreePart k d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, rfl⟩ := ha
    change ofSpace k Empty (Space.of k (2 * d) D) ∈ _
    rw [← Diagram.cls_fin, ofSpace_cls]
    exact cls_mem_degreePart (by simp) D
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- A series of trivalent graphs among the series of open diagrams. -/
def closedSeries : Space.Completed k →ₐ[k] Completed k :=
  GradedCompletion.map (ofClosed k) (ofClosed_mem_degreePart k)

omit [CharZero k] in
/-- A series of trivalent graphs is determined by the series of open diagrams. -/
theorem closedSeries_injective : Function.Injective (closedSeries k) := fun x y h => by
  refine GradedCompletion.ext fun n => ?_
  have hn := congrArg (fun z => closedPart k (component (degreePart k) n z)) h
  simp only [closedSeries, component_map] at hn
  exact (closedPart_ofSpace _).symm.trans (hn.trans (closedPart_ofSpace _))

/-- The terms of the pairing of the wheels element with a series of diagrams with as many legs as
trivalent vertices. -/
theorem component_seriesPairing_wheels {A : Completed ℂ}
    (hA : ∀ m, component (degreePart ℂ) m A ∈ wheelsPart ℂ m) (n : ℕ) :
    component (Space.degreePart ℂ) n (Aarhus.seriesPairing (wheels ℂ) A) =
      closedPart ℂ (FullOpenSpace.diffOp ℂ (component (degreePart ℂ) n A)
        (component (degreePart ℂ) n (wheels ℂ))) := by
  have hΩ := component_wheels_mem ℂ
  rw [Aarhus.component_seriesPairing hΩ fun d => Aarhus.wheelsPart_le_leggyPart d (hA d),
    Finset.sum_eq_single n
      (fun i _ hi => by rw [(Aarhus.innerProduct_wheelsPart (hΩ i) (hA n)).1 hi, map_zero])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    innerProduct_eq_closedPart_diffOp (hΩ n) (hA n),
    Space.vertexProj_of_mem ℂ _ (closedPart_diffOp_mem (hA n) (hΩ n))]

/-- The operator of a series of diagrams with as many legs as trivalent vertices multiplies the
wheels element by its pairing with that series. -/
theorem completedDiffOp_wheels (A : strutlessSeries ℂ)
    (hA : ∀ m, component (degreePart ℂ) m A.1 ∈ wheelsPart ℂ m) :
    completedDiffOp ℂ A (wheels ℂ) =
      wheels ℂ * closedSeries ℂ (Aarhus.seriesPairing (wheels ℂ) A.1) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_completedDiffOp_of_wheelsPart A hA, mul_comm (wheels ℂ), component_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (4 * n + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub fun m _ hm => by
    rw [diffOp_component_wheels_of_mem (hA m), if_neg (by simpa using hm)]]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  rw [diffOp_component_wheels_of_mem (hA m), if_pos hm', closedSeries, component_map,
    component_seriesPairing_wheels hA, mul_comm]
  rfl

/-- The pairing of the wheels element with its inverse is the inverse of its pairing with itself. -/
theorem seriesPairing_wheels_inverse_mul :
    Aarhus.seriesPairing (wheels ℂ) (GradedCompletion.exp (-wheelSeries ℂ)) *
      Aarhus.seriesPairing (wheels ℂ) (wheels ℂ) = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_mul, component_one, ← sum_inverseWheelsNorm_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_seriesPairing_wheels (FullOpenSpace.component_exp_neg_wheelSeries_mem ℂ),
    component_seriesPairing_wheels (component_wheels_mem ℂ)]
  rfl

/-- The pairing of the wheels element with itself is not `1`, and neither is its square. -/
theorem seriesPairing_wheels_ne_one :
    Aarhus.seriesPairing (wheels ℂ) (wheels ℂ) ≠ 1 ∧
      Aarhus.seriesPairing (wheels ℂ) (wheels ℂ) *
        Aarhus.seriesPairing (wheels ℂ) (wheels ℂ) ≠ 1 := by
  obtain ⟨hI0, hI1, hI2⟩ := Aarhus.component_inverse_wheelsPairing
  set P := Aarhus.seriesPairing (wheels ℂ) (wheels ℂ)
  have hN : (-1 / 1152 : ℂ) • Diagram.necklace.cls ℂ ≠ 0 :=
    smul_ne_zero (by norm_num) (cls_necklace_ne_zero ℂ)
  refine ⟨fun h => hN ?_, fun h => hN ?_⟩
  · rw [← hI2, h, Ring.inverse_one, component_one, if_neg two_ne_zero]
  · have hP : Ring.inverse P = P := Ring.inverse_unit ⟨P, P, h, h⟩
    have h2 := congrArg (component (Space.degreePart ℂ) 2) h
    rw [hP] at hI0 hI1 hI2
    rw [component_mul, component_one, if_neg two_ne_zero, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h2
    simp only [zero_add, hI0, hI1, one_mul, mul_one, mul_zero, Nat.reduceAdd, hI2] at h2
    rw [← two_smul ℂ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Published2.WheeledKontsevich

end
