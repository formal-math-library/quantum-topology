import Canon.Lemmas.Jacobi.GaussianParts.GlueSeries
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation

/-!
# The Gaussian integral after the operator of a series

When the operator of a balanced series is applied to a series without struts times a balanced
series and the exponential of a quadratic, the formal Gaussian integral is the sum, over the terms
of the series without struts, of their series glued with the balanced series in the first stage.

## Main results

* `Jacobi.GaussianParts.component_gaussianIntegral_of_colouredDiffOp`: the identity, term by term.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

omit [CharZero k] in
/-- A change of colours keeps the vertices and makes no struts. -/
theorem recolourHom_mem_strutlessPart (f : Colour p → Colour q) {d : ℕ}
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ strutlessPart k Set.univ d) :
    recolourHom f x ∈ strutlessPart k Set.univ d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hV, -, rfl⟩ := hx
    rw [recolourHom, AlgHom.ofLinearMap_apply, recolour_of, openClass_cls,
      openValue_of_linked _ D.linked_leg]
    exact Submodule.subset_span ⟨_, hD, hV, fun _ => Set.mem_univ _, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
/-- Diagrams without struts of a degree are strutless diagrams of that degree. -/
theorem mem_strutlessDegreePart {e : ℕ} {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ strutFreePart k p) (he : x ∈ degreePart k (colourKinds p) e) :
    x ∈ strutlessDegreePart k p 0 e := by
  have h : ∀ y ∈ strutFreePart k p, degreeTerm e y ∈ strutlessDegreePart k p 0 e := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      rw [degreeTerm, TangleSpace.lift_of]
      split_ifs with hd
      · exact Submodule.subset_span ⟨D, hD, Nat.zero_le _, hd, rfl⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  have := h x hx
  rwa [degreeTerm_of_mem he, if_pos rfl] at this

omit [CharZero k] in
/-- The numbers of vertices and the degrees add up in a product. -/
theorem mul_mem_strutlessDegreePart {v w i j : ℕ} {x y : TangleSpace k (colourKinds p)}
    (hx : x ∈ strutlessDegreePart k p v i) (hy : y ∈ strutlessDegreePart k p w j) :
    x * y ∈ strutlessDegreePart k p (v + w) (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hv, hi, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, hw, hj, rfl⟩ := hy
      rw [colouredOpenAlgebra.of_mul_of]
      refine Submodule.subset_span ⟨_, hD.sum hE, ?_, ?_, rfl⟩
      · exact (add_le_add hv hw).trans_eq Fintype.card_sum.symm
      · have h₁ := D.two_dvd_card
        have h₂ := E.two_dvd_card
        have hi' : (Fintype.card D.V + Fintype.card D.L) / 2 = i := hi
        have hj' : (Fintype.card E.V + Fintype.card E.L) / 2 = j := hj
        change (Fintype.card (D.V ⊕ E.V) + Fintype.card (D.L ⊕ E.L)) / 2 = i + j
        rw [Fintype.card_sum, Fintype.card_sum]
        omega
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

variable {Λ : Matrix (Colour p) (Colour p) k}

/-- The parts with `2 a` vertices of the pairings of the terms of the first stage. -/
theorem sum_vertexProj_degreeTerm (A : Matrix (Colour p) (Colour p) k) {i v e : ℕ}
    {b c : TangleSpace k (colourKinds p)} (hc : c ∈ balancedPart k p i)
    (hb : b ∈ strutlessDegreePart k p v e) (a : ℕ) :
    (∑ d ∈ Finset.range (4 * a + 1), Space.vertexProj k Empty (2 * a)
        (strutPairing A (degreeTerm d (firstStageMap Λ (barPlain c b))))) =
      Space.vertexProj k Empty (2 * a) (strutPairing A (firstStageMap Λ (barPlain c b))) ∧
    (2 * a < i + v ∨ 4 * a < e →
      Space.vertexProj k Empty (2 * a) (strutPairing A (firstStageMap Λ (barPlain c b))) = 0) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨E, hE, hv, he, rfl⟩ := hb
    have hy : firstStageMap Λ (barPlain c (of k _ E)) ∈
        strutlessPart k Set.univ (i + Fintype.card E.V) :=
      firstStageMap_mem_strutlessPart Λ (mul_mem_strutlessPart
        (recolourHom_mem_strutlessPart _ (balancedPart_le_strutlessPart i hc))
        (recolourHom_mem_strutlessPart _
          (Submodule.subset_span ⟨E, hE, rfl, fun _ => Set.mem_univ _, rfl⟩)))
    by_cases h : i + Fintype.card E.V = 2 * a
    · refine ⟨?_, fun hh => ?_⟩
      · rw [← map_sum, ← map_sum, sum_degreeTerm (by omega) hy]
      · exfalso
        have hle := hE.card_le
        have he' : (Fintype.card E.V + Fintype.card E.L) / 2 = e := he
        omega
    · refine ⟨?_, fun _ => Space.vertexProj_of_mem_ne k h (strutPairing_mem_trivalentPart A hy)⟩
      rw [Space.vertexProj_of_mem_ne k h (strutPairing_mem_trivalentPart A hy)]
      exact Finset.sum_eq_zero fun d _ => Space.vertexProj_of_mem_ne k h
        (strutPairing_mem_trivalentPart A (degreeTerm_mem_strutlessPart hy d))
  | zero => simp [barPlain]
  | add x y _ _ hx hy =>
    simp only [barPlain, map_add, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    exact ⟨by rw [hx.1, hy.1], fun h => by rw [hx.2 h, hy.2 h, add_zero]⟩
  | smul r x _ hx =>
    simp only [barPlain, map_smul, mul_smul_comm, ← Finset.smul_sum] at hx ⊢
    exact ⟨by rw [hx.1], fun h => by rw [hx.2 h, smul_zero]⟩

/-- **The integral after the operator of a balanced series** on a series without struts times a
balanced series and the exponential of the quadratic. -/
theorem component_gaussianIntegral_of_colouredDiffOp (hΛ : Λ.IsSymm)
    {C B F W : GradedCompletion (degreePart k (colourKinds p))} (hC : C ∈ balancedSeries k p)
    (hF : F ∈ balancedSeries k p)
    (hB : ∀ e, GradedCompletion.component _ e B ∈ strutFreePart k p)
    (hW : ∀ d, GradedCompletion.component _ d W = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp k (GradedCompletion.component _ i C)
        (GradedCompletion.component _ d (quadraticExp Λ * (F * B)))) (a : ℕ) :
    GradedCompletion.component (Space.degreePart k) a (gaussianIntegral Λ W) =
      ∑ e ∈ Finset.range (4 * a + 1), GradedCompletion.component (Space.degreePart k) a
        (glueSeries ((strutPairing Λ⁻¹).comp (firstStageMap Λ)) (barPlainSeries C F)
          (recolourHom (Fin.natAdd p) (GradedCompletion.component _ e B))) := by
  have hterm : ∀ j e, GradedCompletion.component _ j F * GradedCompletion.component _ e B ∈
      strutlessDegreePart k p j (j + e) := fun j e => by
    have h := mul_mem_strutlessDegreePart (balancedPart_le_strutlessDegreePart j (hF j))
      (mem_strutlessDegreePart (hB e) (GradedCompletion.component_mem e B))
    rwa [add_zero] at h
  set Y : ℕ → ℕ → ℕ → Space k Empty := fun i j e => Space.vertexProj k Empty (2 * a)
    (strutPairing Λ⁻¹ (firstStageMap Λ (barPlain (GradedCompletion.component _ i C)
      (GradedCompletion.component _ j F * GradedCompletion.component _ e B))))
  have hY : ∀ i j e, 2 * a < i + j ∨ 4 * a < j + e → Y i j e = 0 := fun i j e h =>
    (sum_vertexProj_degreeTerm Λ⁻¹ (hC i) (hterm j e) a).2 h
  have hFB : ∀ n, GradedCompletion.component _ n (F * B) ∈ strutlessDegreePart k p 0 n :=
    fun n => by
    rw [GradedCompletion.component_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.mem_antidiagonal.mp hx]
    refine Submodule.span_mono ?_ (hterm x.1 x.2)
    rintro _ ⟨D, hD, -, hd, rfl⟩
    exact ⟨D, hD, Nat.zero_le _, hd, rfl⟩
  have hP := component_gaussianPerturbation_of_colouredDiffOp C (F * B) W hΛ hC (v := fun _ => 0)
    hFB hW
  have hL : GradedCompletion.component (Space.degreePart k) a (gaussianIntegral Λ W) =
      ∑ i ∈ Finset.range (8 * a + 1), ∑ n ∈ Finset.range (4 * a + 1),
        Space.vertexProj k Empty (2 * a) (strutPairing Λ⁻¹ (firstStageMap Λ (barPlain
          (GradedCompletion.component _ i C) (GradedCompletion.component _ n (F * B))))) := by
    rw [gaussianIntegral_eq_pairingSeries, component_pairingSeries, map_sum]
    simp only [hP, map_sum]
    refine Eq.trans (b := ∑ d ∈ Finset.range (4 * a + 1), ∑ i ∈ Finset.range (8 * a + 1),
      ∑ n ∈ Finset.range (4 * a + 1), Space.vertexProj k Empty (2 * a) (strutPairing Λ⁻¹
        (degreeTerm d (firstStageMap Λ (barPlain (GradedCompletion.component _ i C)
          (GradedCompletion.component _ n (F * B))))))) ?_ ?_
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      refine Eq.trans (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_)
        (Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.range_mono (by omega))
          fun n _ hn => ?_)
      · refine Finset.sum_eq_zero fun n _ => ?_
        rw [degreeTerm_firstStageMap_eq_zero hΛ (hC i) (hFB n) (Or.inr ?_), map_zero, map_zero]
        simp only [Finset.mem_range] at hi
        omega
      · rw [degreeTerm_firstStageMap_eq_zero hΛ (hC i) (hFB n) (Or.inl ?_), map_zero, map_zero]
        simp only [Finset.mem_range] at hn
        omega
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => (sum_vertexProj_degreeTerm Λ⁻¹ (hC i) (hFB n) a).1
  have hsplit : ∀ i n, Space.vertexProj k Empty (2 * a) (strutPairing Λ⁻¹ (firstStageMap Λ
      (barPlain (GradedCompletion.component _ i C) (GradedCompletion.component _ n (F * B))))) =
      ∑ x ∈ Finset.antidiagonal n, Y i x.1 x.2 := fun i n => by
    rw [GradedCompletion.component_mul]
    simp only [barPlain, map_sum, Finset.mul_sum]
    rfl
  have hR : ∀ e, GradedCompletion.component (Space.degreePart k) a
      (glueSeries ((strutPairing Λ⁻¹).comp (firstStageMap Λ)) (barPlainSeries C F)
        (recolourHom (Fin.natAdd p) (GradedCompletion.component _ e B))) =
      ∑ i ∈ Finset.range (2 * a + 1), ∑ j ∈ Finset.range (2 * a + 1), Y i j e := fun e => by
    rw [component_glueSeries]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_)
      (GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (2 * a)
        (fun x => Y x.1 x.2 e) fun x hx => hY _ _ _ (Or.inl hx))
    simp only [GradedCompletion.component_mul, GradedCompletion.component_map, Finset.sum_mul,
      map_sum, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Y, barPlain, map_mul, mul_assoc]
  rw [hL]
  simp only [hsplit, hR]
  rw [Finset.sum_comm (s := Finset.range (4 * a + 1)) (t := Finset.range (2 * a + 1))]
  rw [← Finset.sum_subset (Finset.range_mono (show 2 * a + 1 ≤ 8 * a + 1 by omega))
    fun i _ hi => Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun x _ =>
      hY _ _ _ (Or.inl (by simp only [Finset.mem_range] at hi; omega))]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (4 * a)
    (fun x => Y i x.1 x.2) fun x hx => hY _ _ _ (Or.inr hx)).trans ?_
  rw [← Finset.sum_subset (Finset.range_mono (show 2 * a + 1 ≤ 4 * a + 1 by omega))
    fun j _ hj => Finset.sum_eq_zero fun e _ =>
      hY _ _ _ (Or.inl (by simp only [Finset.mem_range] at hj; omega))]
  exact Finset.sum_comm

end GaussianParts

end Jacobi

end
