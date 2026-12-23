import Canon.Lemmas.Jacobi.GaussianParts.GluedIntegral
import Canon.Lemmas.Jacobi.WheelsPairing.Product

/-!
# Eliminating colours from a glued series

The series of a strutless diagram glued with wheels elements changes by invertible factors when
a colour joined to one other is eliminated, and not at all when a colour joined to none is
dropped.

## Main results

* `Jacobi.GaussianParts.glueSeries_recolourHom`: a change of colours pulls the weights back.
* `Jacobi.GaussianParts.glueSeries_mul_of_rows_eq_zero`: a factor joined to nothing is dropped.
* `Jacobi.GaussianParts.glueSeries_wheelsColour_mul`: the elimination of one colour.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

/-- The pairing after a change of colours is the pairing with the weights pulled back. -/
theorem strutPairing_recolourHom (A : Matrix (Colour q) (Colour q) k) (f : Colour p → Colour q)
    (x : TangleSpace k (colourKinds p)) :
    strutPairing A (recolourHom f x) = strutPairing (A.submatrix f f) x := by
  refine LinearMap.congr_fun (f := (strutPairing A).comp (recolourHom f).toLinearMap)
    (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolourHom, AlgHom.ofLinearMap_apply,
    recolour_of, strutPairing_openClass_cls, if_pos D.linked_leg, strutPairing,
    TangleSpace.lift_of]
  simp only [glueThroughStruts, Matrix.submatrix_apply]

/-- **A change of colours pulls the weights back.** -/
theorem glueSeries_recolourHom (A : Matrix (Colour q) (Colour q) k) (f : Colour p → Colour q)
    (G : GradedCompletion (degreePart k (colourKinds p))) (x : TangleSpace k (colourKinds p)) :
    glueSeries (strutPairing A) (GradedCompletion.map (recolourHom f)
        (recolourHom_mem_degreePart f) G) (recolourHom f x) =
      glueSeries (strutPairing (A.submatrix f f)) G x := by
  refine GradedCompletion.ext fun a => ?_
  simp only [component_glueSeries, GradedCompletion.component_map, ← map_mul,
    strutPairing_recolourHom]

/-- The terms of the series of a strutless diagram glued with a strutless series. -/
theorem component_glueSeries_of_mem (A : Matrix (Colour q) (Colour q) k) {S T : Set (Colour q)}
    {G : GradedCompletion (degreePart k (colourKinds q))}
    (hG : ∀ d, GradedCompletion.component _ d G ∈ strutlessPart k S d) {v : ℕ}
    {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutlessPart k T v) (a : ℕ) :
    GradedCompletion.component (Space.degreePart k) a (glueSeries (strutPairing A) G x) =
      if v ≤ 2 * a then strutPairing A (GradedCompletion.component _ (2 * a - v) G * x) else 0 := by
  have hm : ∀ n, strutPairing A (GradedCompletion.component _ n G * x) ∈
      Space.trivalentPart k Empty (n + v) := fun n => strutPairing_mem_trivalentPart A
    (mul_mem_strutlessPart (strutlessPart_mono (Set.subset_union_left (t := T)) _ (hG n))
      (strutlessPart_mono (Set.subset_union_right (s := S)) _ hx))
  rw [component_glueSeries]
  split_ifs with h
  · rw [Finset.sum_eq_single (2 * a - v)]
    · refine Space.vertexProj_of_mem k _ ?_
      have := hm (2 * a - v)
      rwa [Nat.sub_add_cancel h] at this
    · exact fun n _ hn => Space.vertexProj_of_mem_ne k (by omega) (hm n)
    · exact fun h' => absurd (Finset.mem_range.mpr (by omega)) h'
  · exact Finset.sum_eq_zero fun n _ => Space.vertexProj_of_mem_ne k (by omega) (hm n)

/-- A diagram at colours that are joined to nothing pairs with anything to zero. -/
theorem strutPairing_mul_eq_zero_of_rows {A : Matrix (Colour q) (Colour q) k} (hA : A.IsSymm)
    {S : Set (Colour q)} (hS : ∀ c ∈ S, ∀ c', A c c' = 0) {i : ℕ} (hi : i ≠ 0)
    {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutlessPart k S i)
    (y : TangleSpace k (colourKinds q)) : strutPairing A (x * y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, -, hV, hsD, rfl⟩ := hx
    induction y using TangleSpace.induction_on with
    | hof E =>
      rw [of_eq_openClass D, of_eq_openClass E, ← openClass_union, Space.union_cls_cls,
        strutPairing_openClass_cls]
      obtain ⟨v⟩ : Nonempty D.V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨l, -⟩ := D.linked_leg v
      split_ifs
      · exact glueThroughStruts_eq_zero _ _ (l := Sum.inl l)
          (fun c => ⟨hS _ (hsD l) c, (hA.apply _ _).trans (hS _ (hsD l) c)⟩) _
      · rfl
    | h0 => simp
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | hsmul c a ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

/-- **A factor at colours joined to nothing is dropped.** -/
theorem glueSeries_mul_of_rows_eq_zero {A : Matrix (Colour q) (Colour q) k} (hA : A.IsSymm)
    {S : Set (Colour q)} (hS : ∀ c ∈ S, ∀ c', A c c' = 0)
    {H G : GradedCompletion (degreePart k (colourKinds q))}
    (hH : ∀ d, GradedCompletion.component _ d H ∈ strutlessPart k S d)
    (h0 : GradedCompletion.component _ 0 H = 1) (x : TangleSpace k (colourKinds q)) :
    glueSeries (strutPairing A) (H * G) x = glueSeries (strutPairing A) G x := by
  refine GradedCompletion.ext fun a => ?_
  simp only [component_glueSeries, GradedCompletion.component_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single (0, n)]
  · rw [h0, one_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [mul_assoc, strutPairing_mul_eq_zero_of_rows hA hS (fun hi => hne ?_) (hH i), map_zero]
    rw [Finset.mem_antidiagonal] at hij
    exact Prod.ext hi (by simp only at hi hij ⊢; omega)
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add _)) h

open GradedCompletion in
/-- **The elimination of a colour joined to one other**: the pairing of the two wheels elements
and the exponential of `-A u u / 48` times `θ` split off. -/
theorem glueSeries_wheelsColour_mul {A : Matrix (Colour q) (Colour q) k} (hA : A.IsSymm)
    {u w : Colour q} {S : Set (Colour q)}
    {R : GradedCompletion (degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) {v : ℕ}
    {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutlessPart k S v)
    (hu : ∀ c ∈ S, A u c = 0) (E : Space.Completed k)
    (hE : ∀ s, component (Space.degreePart k) s E =
      ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) • Diagram.theta.cls k ^ s) :
    glueSeries (strutPairing A) (wheelsColour k u * (wheelsColour k w * R)) x =
      E * (wheelsPairing k (A u w) *
        glueSeries (strutPairing A) (wheelsColour k w * R) x) := by
  classical
  have h₁ : ∀ d, component _ d (wheelsColour k w * R) ∈ strutlessPart k (insert w S) d :=
    component_wheelsColour_mul_mem hR
  have h₂ : ∀ d, component _ d (wheelsColour k u * (wheelsColour k w * R)) ∈
      strutlessPart k (insert u (insert w S)) d :=
    component_wheelsColour_mul_mem h₁
  refine GradedCompletion.ext fun n => ?_
  simp only [component_mul, hE, component_wheelsPairing, component_glueSeries_of_mem A h₁ hx,
    component_glueSeries_of_mem A h₂ hx, Finset.sum_mul, Finset.mul_sum, map_sum, mul_assoc,
    mul_ite, mul_zero]
  simp only [strutPairing_component_wheelsColour_mul hA hu (mul_mem_strutlessPart (hR _) hx),
    ← Finset.sum_filter, smul_mul_assoc, mul_smul_comm, smul_smul]
  by_cases hv : v ≤ 2 * n
  swap
  · rw [if_neg hv]
    refine (Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp hp'
    omega
  rw [if_pos hv, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨⟨(x.2, n - x.2), x.1.1.1 - 2 * x.2, n - x.2 - (x.1.1.1 - 2 * x.2)⟩,
      x.1.2.1 - (x.1.1.1 - 2 * x.2), x.1.2.2⟩)
    (fun y _ => ⟨⟨(2 * y.1.1.1 + y.1.2.1, 2 * n - v - (2 * y.1.1.1 + y.1.2.1)),
      y.1.2.1 + y.2.1, y.2.2⟩, y.1.1.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hy ⊢
    omega
  · rintro ⟨⟨⟨s, r⟩, l, m⟩, j, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hy ⊢
    omega
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨⟨s, r⟩, l, m⟩, j, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
    omega
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ _
    simp only [mul_assoc]
    congr 1
    ring

end GaussianParts

end Jacobi

end
