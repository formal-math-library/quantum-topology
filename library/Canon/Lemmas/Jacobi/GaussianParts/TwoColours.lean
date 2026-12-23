import Canon.Lemmas.Jacobi.GaussianParts.GlueSteps
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse

/-!
# Gluing one open diagram with wheels

An open diagram at the colour `w`, glued with a wheels element at the colour `u` through struts,
sees the weight from `u` to `w` as a scaling of the wheels element and the weight from `u` to
itself as an exponential of `θ`.

## Main definitions and results

* `Jacobi.GaussianParts.scaledWheelsColour s c`: the wheels element at `c` with the term of
  degree `d` multiplied by `s ^ d`.
* `Jacobi.GaussianParts.glueSeries_wheelsColour_single`: the change of the weights.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- The wheels element at a colour with its term of degree `d` multiplied by `s ^ d`. -/
def scaledWheelsColour (s : k) (c : Colour q) :
    GradedCompletion (degreePart k (colourKinds q)) :=
  GradedCompletion.mk _ fun d =>
    ⟨s ^ d • component _ d (wheelsColour k c),
      Submodule.smul_mem _ _ (component_mem d _)⟩

/-- The terms of the scaled wheels element. -/
theorem component_scaledWheelsColour (s : k) (c : Colour q) (d : ℕ) :
    component _ d (scaledWheelsColour s c) = s ^ d • component _ d (wheelsColour k c) :=
  component_mk _ d

/-- The scaled wheels element is balanced. -/
theorem scaledWheelsColour_mem_balancedSeries (s : k) (c : Colour q) :
    scaledWheelsColour s c ∈ balancedSeries k q := fun d => by
  rw [component_scaledWheelsColour]
  exact Submodule.smul_mem _ _ (wheelsColour_mem_balancedSeries c d)

/-- The terms of the scaled wheels element are strutless, at its colour. -/
theorem component_scaledWheelsColour_mem (s : k) (c : Colour q) (d : ℕ) :
    component _ d (scaledWheelsColour s c) ∈ strutlessPart k {c} d := by
  rw [component_scaledWheelsColour]
  exact Submodule.smul_mem _ _ (component_wheelsColour_mem c d)

open scoped TensorProduct in
/-- The scaled wheels element is group-like. -/
theorem scaledWheelsColour_mem_groupLikeSeries (s : k) (c : Colour q) :
    scaledWheelsColour s c ∈ groupLikeSeries k q := by
  have hG : PowerSeries.mapAlgHom (splitHom k q) (wheelsColour k c).1 =
      PowerSeries.mapAlgHom (leftCopy k q) (wheelsColour k c).1 *
        PowerSeries.mapAlgHom (rightCopy k q) (wheelsColour k c).1 :=
    wheelsColour_mem_groupLikeSeries c
  refine PowerSeries.ext fun d => ?_
  have h := congrArg (PowerSeries.coeff d) hG
  have hd : ∀ n, PowerSeries.coeff n (scaledWheelsColour s c).1 =
      s ^ n • PowerSeries.coeff n (wheelsColour k c).1 := component_scaledWheelsColour s c
  simp only [PowerSeries.coeff_mul, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    RingHom.coe_coe, hd, map_smul] at h ⊢
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hx]

/-- A change of colours of the scaled wheels element. -/
theorem map_recolourHom_scaledWheelsColour {p : ℕ} (f : Colour p → Colour q) (s : k)
    (c : Colour p) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) (scaledWheelsColour s c) =
      scaledWheelsColour s (f c) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_scaledWheelsColour, component_map, component_scaledWheelsColour, map_smul,
    ← map_recolourHom_wheelsColour f c, component_map]

omit [CharZero k] in
/-- Every diagram on one colour without struts is an open diagram at that colour. -/
theorem exists_eq_atColour_of_legsOnVertices [Invertible (2 : k)] (D : TangleDiagram (Colour 1))
    (hD : D.graph.LegsOnVertices) : ∃ (j : ℕ) (y : OpenSpace k),
      y ∈ OpenSpace.wheelsSpan k j ∧ of k (colourKinds 1) D = atColour k 0 y := by
  refine ⟨Fintype.card D.V, of k _ D.forgetColours,
    Submodule.subset_span ⟨D.forgetColours, hD, rfl, rfl⟩, ?_⟩
  rw [atColour, AlgHom.ofLinearMap_apply, recolour_of, of_eq_openClass]
  exact congrArg (fun s => openClass k s (D.graph.cls k))
    (funext fun l => Subsingleton.elim (α := Fin 1) _ _)

/-- Linear maps that agree on open diagrams at the colour agree on all strut-free combinations
of one colour. -/
theorem eqOn_strutFreePart_one {M : Type*} [AddCommGroup M] [Module k M]
    {T T' : TangleSpace k (colourKinds 1) →ₗ[k] M}
    (h : ∀ j, ∀ y ∈ OpenSpace.wheelsSpan k j, T (atColour k 0 y) = T' (atColour k 0 y))
    {x : TangleSpace k (colourKinds 1)} (hx : x ∈ strutFreePart k 1) : T x = T' x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨j, y, hy, e⟩ := exists_eq_atColour_of_legsOnVertices (k := k) D hD
    rw [e]
    exact h j y hy
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

omit [CharZero k] in
/-- An open diagram at a colour, carried to another colour. -/
theorem recolourHom_atColour [Invertible (2 : k)] {p : ℕ} (f : Colour p → Colour q) (c : Colour p)
    (y : OpenSpace k) : recolourHom f (atColour k c y) = atColour k (f c) y :=
  recolour_recolour unitKinds_eq (fun _ => c) f y

/-- Open diagrams at a colour are strutless at it. -/
theorem atColour_mem_strutlessPart (c : Colour q) {j : ℕ} {y : OpenSpace k}
    (hy : y ∈ OpenSpace.wheelsSpan k j) : atColour k c y ∈ strutlessPart k {c} j := by
  rw [← union_one_eq_atColour]
  exact union_mem_strutlessPart c hy

variable {A A' : Matrix (Colour q) (Colour q) k} {u w : Colour q}

/-- The pairing of two open diagrams at two colours. -/
theorem strutPairing_atColour_mul (hA : A.IsSymm) {i j : ℕ} {g y : OpenSpace k}
    (hg : g ∈ OpenSpace.wheelsSpan k i) (hy : y ∈ OpenSpace.wheelsSpan k j) :
    strutPairing A (atColour k u g * atColour k w y) =
      glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k)
        (FullOpenSpace.diffOp k (selfGlue (-A u u) (-A u w) (FullOpenSpace.ofOpen k g))
          (FullOpenSpace.ofOpen k y)) := by
  have h := strutPairing_union_mul (u := u) (w := w) hA (D := TangleDiagram.empty (Colour q))
    (fun l => l.elim) (fun l => l.elim) hg hy
  rwa [← colouredOpenAlgebra.one_def, mul_one, union_one_eq_atColour, union_one_eq_atColour] at h

omit [CharZero k] in
/-- Gluing with nothing beside depends on one weight only. -/
theorem glueWith_empty_congr (h : A w w = A' w w) (z : FullOpenSpace k) :
    glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k) z =
      glueWith A' w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k) z := by
  induction z using FullOpenSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]
  | hof n m D =>
    rw [← FullOpenSpace.cls_fin, ← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, glueWith_ofSpace]
    simp only [glueThroughStruts]
    have hs : ∀ l : Fin m ⊕ (TangleDiagram.empty (Colour q)).L,
        Sum.elim (fun _ => w) (TangleDiagram.empty (Colour q)).site l = w := by
      rintro (l | l)
      · rfl
      · exact l.elim
    simp only [hs, h]

/-- A factor without legs splits off what is glued. -/
theorem glueWith_empty_ofSpace_mul (b : Space k Empty) {i j : ℕ} {g y : OpenSpace k}
    (hg : g ∈ OpenSpace.wheelsSpan k i) (hy : y ∈ OpenSpace.wheelsSpan k j) :
    glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k)
        (FullOpenSpace.ofSpace k Empty b *
          FullOpenSpace.diffOp k (FullOpenSpace.ofOpen k g) (FullOpenSpace.ofOpen k y)) =
      b * glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k)
        (FullOpenSpace.diffOp k (FullOpenSpace.ofOpen k g) (FullOpenSpace.ofOpen k y)) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨C, hC, -, rfl⟩ := hg
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, -, rfl⟩ := hy
      rw [FullOpenSpace.ofOpen_of, FullOpenSpace.ofOpen_of, FullOpenSpace.diffOp_cls_cls,
        Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun φ _ => glueWith_ofSpace_mul (fun l => l.elim) A w _ b
        ((hC.sum hE).glue (matching_matching φ) _)
    | zero => simp
    | add a c _ _ ha hc => simp only [map_add, mul_add, ha, hc]
    | smul r a _ ha => simp only [map_smul, mul_smul_comm, ha]
  | zero => simp
  | add a c _ _ ha hc => simp only [map_add, LinearMap.add_apply, mul_add, ha, hc]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, ha]

/-- The term of a wheels element glued with an open diagram. -/
theorem strutPairing_component_wheelsColour_mul_atColour (hA : A.IsSymm) (hA' : A'.IsSymm)
    (huu : A' u u = 0) (huw : A' u w = -1) (hww : A' w w = A w w) (i : ℕ) {j : ℕ}
    {y : OpenSpace k} (hy : y ∈ OpenSpace.wheelsSpan k j) :
    strutPairing A (component _ i (wheelsColour k u) * atColour k w y) =
      ∑ s ∈ Finset.range (i / 2 + 1),
        ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) • (Diagram.theta.cls k ^ s *
          strutPairing A'
            (component _ (i - 2 * s) (scaledWheelsColour (-A u w) u) * atColour k w y)) := by
  have hΩ := OpenSpace.component_wheelsElement_mem_wheelsSpan k
  have hone : ∀ n, strutPairing A' (component _ n (wheelsColour k u) * atColour k w y) =
      glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k)
        (FullOpenSpace.diffOp k (FullOpenSpace.ofOpen k (component _ n (wheelsElement k)))
          (FullOpenSpace.ofOpen k y)) := fun n => by
    rw [component_wheelsColour, union_one_eq_atColour, strutPairing_atColour_mul hA' (hΩ n) hy,
      huu, huw, neg_zero, neg_neg, FullOpenSpace.ofOpen_component_wheelsElement,
      selfGlue_component_wheels, Finset.sum_eq_single 0 (fun s _ hs => by simp [hs])
        (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h),
      glueWith_empty_congr hww]
    simp [FullOpenSpace.ofSpace_empty_one]
  rw [component_wheelsColour, union_one_eq_atColour, strutPairing_atColour_mul hA (hΩ i) hy,
    FullOpenSpace.ofOpen_component_wheelsElement, selfGlue_component_wheels]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [component_scaledWheelsColour, smul_mul_assoc, map_smul, hone, mul_smul_comm, smul_smul,
    mul_comm _ (FullOpenSpace.ofSpace k Empty _), FullOpenSpace.diffOp_mul,
    FullOpenSpace.diffOp_ofSpace_empty, ← FullOpenSpace.ofOpen_component_wheelsElement,
    glueWith_empty_ofSpace_mul _ (hΩ _) hy, div_mul_eq_mul_div]

/-- **The weights of a colour joined to one other**: they scale the wheels element and split off
an exponential of `θ`. -/
theorem glueSeries_wheelsColour_single (hA : A.IsSymm) (hA' : A'.IsSymm)
    (huu : A' u u = 0) (huw : A' u w = -1) (hww : A' w w = A w w) {j : ℕ}
    {y : OpenSpace k} (hy : y ∈ OpenSpace.wheelsSpan k j) (E : Space.Completed k)
    (hE : ∀ s, component (Space.degreePart k) s E =
      ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) • Diagram.theta.cls k ^ s) :
    glueSeries (strutPairing A) (wheelsColour k u) (atColour k w y) =
      E * glueSeries (strutPairing A') (scaledWheelsColour (-A u w) u) (atColour k w y) := by
  classical
  have hx := atColour_mem_strutlessPart w hy
  refine GradedCompletion.ext fun n => ?_
  simp only [component_mul, hE,
    component_glueSeries_of_mem A (component_wheelsColour_mem u) hx,
    component_glueSeries_of_mem A' (component_scaledWheelsColour_mem _ u) hx,
    strutPairing_component_wheelsColour_mul_atColour hA hA' huu huw hww _ hy, smul_mul_assoc,
    mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  split_ifs with hv
  · refine Finset.sum_bij' (fun s _ => (s, n - s)) (fun x _ => x.1) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal] at hs ⊢
      omega
    · rintro ⟨s, m⟩ hs
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal] at hs ⊢
      omega
    · exact fun s _ => rfl
    · rintro ⟨s, m⟩ hs
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hs
      exact Prod.ext rfl (by simp only; omega)
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [show 2 * (n - s) - j = 2 * n - j - 2 * s by omega]
  · exact (Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.mp hx)
      (by simp only [Finset.mem_antidiagonal]; omega)).symm

end GaussianParts

end Jacobi

end
