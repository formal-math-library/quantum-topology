import Canon.Lemmas.Jacobi.GaussianParts.IntegralParts

/-!
# Gluing a diagram together with a series

For a linear map `φ` from coloured open diagrams to trivalent graphs and a series `G`, a diagram
`x` is sent to the series whose term of degree `a` is the part with `2 a` vertices of the values
of `φ` on the products of `x` with the terms of `G` of degree at most `2 a`. For a balanced `G`, a
diagram without struts and a pairing `φ` the later terms have no such part. When `G` is group-like
and `φ` is the pairing with both stages of gluing, this series is the split sum of the series of the
first stage and of the series of the second.

## Main definitions and results

* `Jacobi.GaussianParts.glueSeries φ G`: the linear map.
* `Jacobi.GaussianParts.vertexProj_strutPairing_component_mul`: when no term is left out.
* `Jacobi.GaussianParts.glueSeries_stages`: the splitting of the two stages.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

/-- The linear map to the series whose term of degree `a` is the part with `2 a` trivalent vertices
of the sum of the values of `φ` on the products of a diagram with the terms of `G` of degree at most
`2 a`.  The terms of `G` of higher degree do not enter it, whether or not their values have such a
part. -/
def glueSeries (φ : TangleSpace k (colourKinds q) →ₗ[k] Space k Empty)
    (G : GradedCompletion (degreePart k (colourKinds q))) :
    TangleSpace k (colourKinds q) →ₗ[k] Space.Completed k :=
  (GradedCompletion.equivPi (Space.degreePart k)).symm.toLinearMap.comp <|
    LinearMap.pi fun a => LinearMap.codRestrict (Space.degreePart k a)
      (∑ n ∈ Finset.range (2 * a + 1), (Space.vertexProj k Empty (2 * a)).comp
        (φ.comp (LinearMap.mulLeft k (GradedCompletion.component _ n G))))
      fun x => by
        simp only [LinearMap.sum_apply, LinearMap.comp_apply]
        exact Submodule.sum_mem _ fun n _ => Space.vertexProj_mem k (2 * a) _

omit [CharZero k] in
/-- The terms of the series of a diagram glued with a series. -/
theorem component_glueSeries (φ : TangleSpace k (colourKinds q) →ₗ[k] Space k Empty)
    (G : GradedCompletion (degreePart k (colourKinds q))) (x : TangleSpace k (colourKinds q))
    (a : ℕ) :
    GradedCompletion.component (Space.degreePart k) a (glueSeries φ G x) =
      ∑ n ∈ Finset.range (2 * a + 1),
        Space.vertexProj k Empty (2 * a) (φ (GradedCompletion.component _ n G * x)) := by
  rw [glueSeries, LinearMap.comp_apply]
  refine (GradedCompletion.component_mk _ a).trans ?_
  simp

/-- For a balanced series, a pairing and a combination without struts `glueSeries` leaves nothing
out: the terms of the series of degree above `2 a` give no part with `2 a` vertices. -/
theorem vertexProj_strutPairing_component_mul (A : Matrix (Colour q) (Colour q) k)
    {G : GradedCompletion (degreePart k (colourKinds q))} (hG : G ∈ balancedSeries k q) {a n : ℕ}
    (hn : 2 * a < n) {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutFreePart k q) :
    Space.vertexProj k Empty (2 * a)
      (strutPairing A (GradedCompletion.component _ n G * x)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact Space.vertexProj_of_mem_ne k (e := n + Fintype.card D.V) (by omega)
      (strutPairing_mem_trivalentPart A (mul_mem_strutlessPart
        (balancedPart_le_strutlessPart n (hG n))
        (Submodule.subset_span ⟨D, hD, rfl, fun _ => Set.mem_univ _, rfl⟩)))
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, map_add, map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [mul_smul_comm, map_smul, map_smul, hu, smul_zero]

omit [CharZero k] in
/-- A trivalent graph without legs has an even number of vertices. -/
theorem eq_zero_of_mem_trivalentPart_of_odd {m : ℕ} (hm : Odd m) {u : Space k Empty}
    (hu : u ∈ Space.trivalentPart k Empty m) : u = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨D, rfl⟩ := hu
    have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (by ext x; simp [sq])
    rw [Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.mpr (D.pair_ne x),
      Finset.card_univ] at h
    simp only [HalfEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_empty, add_zero] at h
    obtain ⟨r, rfl⟩ := hm
    omega
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | smul c a _ ha => rw [ha, smul_zero]

omit [CharZero k] in
/-- The part with `2 a` vertices of a product of combinations with given numbers of vertices. -/
theorem vertexProj_mul {m n : ℕ} {u v : Space k Empty} (hu : u ∈ Space.trivalentPart k Empty m)
    (hv : v ∈ Space.trivalentPart k Empty n) (a : ℕ) :
    Space.vertexProj k Empty (2 * a) (u * v) =
      ∑ x ∈ Finset.antidiagonal a,
        Space.vertexProj k Empty (2 * x.1) u * Space.vertexProj k Empty (2 * x.2) v := by
  have huv := Space.mul_mem_trivalentPart k hu hv
  by_cases h : m + n = 2 * a
  · rcases Nat.even_or_odd m with ⟨i, hi⟩ | hm
    · rw [Finset.sum_eq_single (i, a - i)]
      · rw [Space.vertexProj_of_mem k _ (h ▸ huv), Space.vertexProj_of_mem k _
          (show u ∈ Space.trivalentPart k Empty (2 * i) by rwa [two_mul, ← hi]),
          Space.vertexProj_of_mem k _ (show v ∈ Space.trivalentPart k Empty (2 * (a - i)) by
            rwa [show 2 * (a - i) = n by omega])]
      · rintro ⟨i', j'⟩ hij hne
        rw [Finset.mem_antidiagonal] at hij
        rw [Space.vertexProj_of_mem_ne k (e := m) (fun e => hne
          (Prod.ext (by simp only at e ⊢; omega) (by simp only at e hij ⊢; omega))) hu, zero_mul]
      · exact fun h' => absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
    · simp [eq_zero_of_mem_trivalentPart_of_odd hm hu]
  · rw [Space.vertexProj_of_mem_ne k h huv]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases ne_or_eq m (2 * x.1) with h₁ | h₁
    · rw [Space.vertexProj_of_mem_ne k h₁ hu, zero_mul]
    · rw [Space.vertexProj_of_mem_ne k (fun h₂ => h (by omega)) hv, mul_zero]

omit [CharZero k] in
/-- The numbers of trivalent vertices of the two parts of a diagram add up. -/
theorem card_part_add_card_part (D : TangleDiagram (Colour q)) (c : D.V ⊕ D.L → Fin 2)
    (hc : D.IsNodeColoring c) :
    Fintype.card (D.part c hc 0).V + Fintype.card (D.part c hc 1).V = Fintype.card D.V := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (partVertexEquiv D c hc)

omit [CharZero k] in
/-- Splitting a product with a term of a group-like series. -/
theorem splitMap_component_mul {M : Type*} [AddCommGroup M] [Module k M]
    (β : TangleSpace k (colourKinds q) →ₗ[k] TangleSpace k (colourKinds q) →ₗ[k] M)
    {G : GradedCompletion (degreePart k (colourKinds q))} (hG : G ∈ groupLikeSeries k q) (n : ℕ)
    (y : TangleSpace k (colourKinds q)) :
    splitMap colourKinds_ne_circledAsterisk β (GradedCompletion.component _ n G * y) =
      ∑ x ∈ Finset.antidiagonal n, splitMap colourKinds_ne_circledAsterisk
        (β.compl₁₂ (LinearMap.mulLeft k (GradedCompletion.component _ x.1 G))
          (LinearMap.mulLeft k (GradedCompletion.component _ x.2 G))) y := by
  have hβ : (TensorProduct.mk k _ _).compr₂ (TensorProduct.lift β) = β := by
    ext a b
    simp
  have h : ∀ z, splitMap colourKinds_ne_circledAsterisk β z =
      TensorProduct.lift β (splitTensor k q z) := fun z => by
    rw [splitTensor, map_splitMap, hβ]
  have hn : splitTensor k q (GradedCompletion.component _ n G) =
      ∑ x ∈ Finset.antidiagonal n,
        GradedCompletion.component _ x.1 G ⊗ₜ[k] GradedCompletion.component _ x.2 G := by
    rw [splitTensor, splitMap_component_of_mem _ hG]
    rfl
  rw [h, splitTensor_mul, hn, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize GradedCompletion.component _ x.1 G = u
  generalize GradedCompletion.component _ x.2 G = v
  refine LinearMap.congr_fun (f := (TensorProduct.lift β).comp
    ((LinearMap.mulLeft k (u ⊗ₜ[k] v)).comp (splitTensor k q))) (TangleSpace.hom_ext fun D => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, splitTensor,
    splitMap_of, splitMap_of]
  simp only [splitSum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · simp [Algebra.TensorProduct.tmul_mul_tmul]
  · simp

open Classical in
omit [CharZero k] in
/-- **The second factor of a split product is determined** when the first factor is invertible at
the empty diagram. -/
theorem eq_of_splitMap_mul_eq {R : Type*} [CommRing R] [Algebra k R]
    {V T T' : TangleSpace k (colourKinds q) →ₗ[k] R} (hV : IsUnit (V 1))
    (h : ∀ x ∈ strutFreePart k q,
      splitMap colourKinds_ne_circledAsterisk ((LinearMap.mul k R).compl₁₂ V T) x =
        splitMap colourKinds_ne_circledAsterisk ((LinearMap.mul k R).compl₁₂ V T') x)
    {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutFreePart k q) : T x = T' x := by
  suffices key : ∀ n, ∀ D : TangleDiagram (Colour q), D.graph.LegsOnVertices →
      Fintype.card D.V = n → T (of k _ D) = T' (of k _ D) by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      exact key _ D hD rfl
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul c u _ hu => rw [map_smul, map_smul, hu]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD hn
    have hone : D.IsNodeColoring fun _ => (1 : Fin 2) := fun _ => rfl
    have hsum := h _ (Submodule.subset_span ⟨D, hD, rfl⟩)
    rw [splitMap_of, splitMap_of, splitSum, splitSum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ => (1 : Fin 2)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ => (1 : Fin 2))] at hsum
    have hrest : ∀ c ∈ (Finset.univ.erase fun _ => (1 : Fin 2) : Finset (D.V ⊕ D.L → Fin 2)),
        (if hc : D.IsNodeColoring c then
          (LinearMap.mul k R).compl₁₂ V T (of k _ (D.part c hc 0)) (of k _ (D.part c hc 1))
        else 0) = if hc : D.IsNodeColoring c then
          (LinearMap.mul k R).compl₁₂ V T' (of k _ (D.part c hc 0)) (of k _ (D.part c hc 1))
        else 0 := fun c hc => by
      by_cases hcc : D.IsNodeColoring c
      swap
      · simp [hcc]
      rw [dif_pos hcc, dif_pos hcc]
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      refine congrArg _ (ih _ ?_ _ (legsOnVertices_part D hD c hcc 1) rfl)
      obtain ⟨a, ha⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hc)
      obtain ⟨v, hv⟩ : ∃ v, c (Sum.inl v) ≠ 1 := by
        rcases a with v | l
        · exact ⟨v, ha⟩
        · obtain ⟨⟨v, i⟩, hv⟩ := hD l
          have h' := hcc (Sum.inr l)
          rw [hv] at h'
          exact ⟨v, fun e => ha (h'.symm.trans e)⟩
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun w => c (Sum.inl w) = 1) hv
    rw [Finset.sum_congr rfl hrest] at hsum
    have hmain := add_right_cancel hsum
    simp only [dif_pos hone, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at hmain
    rw [of_part_of_forall_eq D _ hone 1 (fun _ => rfl),
      of_part_of_forall_ne D _ hone 0 (fun _ => by decide), ← colouredOpenAlgebra.one_def] at hmain
    exact hV.mul_left_cancel hmain

variable {Λ A : Matrix (Colour p) (Colour p) k}

/-- **The two stages split**: gluing a strutless diagram with a group-like series in both stages
is the split sum of the first stage alone and the second stage after the first. -/
theorem glueSeries_stages {G : GradedCompletion (degreePart k (colourKinds (p + p)))}
    (hG : G ∈ balancedSeries k (p + p)) (hg : G ∈ groupLikeSeries k (p + p))
    {x : TangleSpace k (colourKinds (p + p))} (hx : x ∈ strutFreePart k (p + p)) :
    glueSeries (strutPairing (firstMatrix Λ + secondMatrix Λ A)) G x =
      splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul k (Space.Completed k)).compl₁₂
          (glueSeries (strutPairing (firstMatrix Λ)) G)
          (glueSeries ((strutPairing A).comp (firstStageMap Λ)) G)) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    refine GradedCompletion.ext fun a => ?_
    rw [component_glueSeries, splitMap_of, splitSum, map_sum]
    have hsl : ∀ {E : TangleDiagram (Colour (p + p))}, E.graph.LegsOnVertices →
        of k (colourKinds (p + p)) E ∈ strutlessPart k Set.univ (Fintype.card E.V) := fun hE =>
      Submodule.subset_span ⟨_, hE, rfl, fun _ => Set.mem_univ _, rfl⟩
    have hGD : ∀ {E : TangleDiagram (Colour (p + p))}, E.graph.LegsOnVertices → ∀ i,
        GradedCompletion.component _ i G * of k _ E ∈
          strutlessPart k Set.univ (i + Fintype.card E.V) := fun hE i =>
      mul_mem_strutlessPart (balancedPart_le_strutlessPart i (hG i)) (hsl hE)
    have hstages : ∀ {d : ℕ} {z : TangleSpace k (colourKinds (p + p))},
        z ∈ strutlessPart k Set.univ d → strutPairing (firstMatrix Λ + secondMatrix Λ A) z =
          splitMap colourKinds_ne_circledAsterisk (vacuumSplit Λ A) z := fun hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨E, hE, -, -, rfl⟩ := hz
        rw [strutPairing_eq_splitSum Λ A E hE, splitMap_of]
      | zero => simp
      | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
      | smul c u _ hu => rw [map_smul, map_smul, hu]
    simp only [hstages (hGD hD _), splitMap_component_mul _ hg, splitMap_of, splitSum, map_sum]
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    swap
    · simp [hc]
    simp only [dif_pos hc, LinearMap.compl₁₂_apply, LinearMap.mulLeft_apply, vacuumSplit,
      LinearMap.comp_apply, LinearMap.mul_apply']
    have h₀ := legsOnVertices_part D hD c hc 0
    have h₁ := legsOnVertices_part D hD c hc 1
    have hcard := card_part_add_card_part D c hc
    set u : ℕ → Space k Empty := fun i =>
      strutPairing (firstMatrix Λ) (GradedCompletion.component _ i G * of k _ (D.part c hc 0))
    set v : ℕ → Space k Empty := fun j => strutPairing A
      (firstStageMap Λ (GradedCompletion.component _ j G * of k _ (D.part c hc 1)))
    have hu : ∀ i, u i ∈ Space.trivalentPart k Empty (i + Fintype.card (D.part c hc 0).V) :=
      fun i => strutPairing_mem_trivalentPart _ (hGD h₀ i)
    have hv : ∀ j, v j ∈ Space.trivalentPart k Empty (j + Fintype.card (D.part c hc 1).V) :=
      fun j => strutPairing_mem_trivalentPart _ (firstStageMap_mem_strutlessPart Λ (hGD h₁ j))
    set U : ℕ → ℕ → Space k Empty := fun b i => Space.vertexProj k Empty (2 * b) (u i)
    set W : ℕ → ℕ → Space k Empty := fun b j => Space.vertexProj k Empty (2 * b) (v j)
    have hU : ∀ b i, 2 * b < i → U b i = 0 := fun b i h =>
      Space.vertexProj_of_mem_ne k (by omega) (hu i)
    have hW : ∀ b j, 2 * b < j → W b j = 0 := fun b j h =>
      Space.vertexProj_of_mem_ne k (by omega) (hv j)
    rw [GradedCompletion.component_mul]
    simp only [component_glueSeries, LinearMap.comp_apply]
    change ∑ n ∈ Finset.range (2 * a + 1), ∑ x ∈ Finset.antidiagonal n,
        Space.vertexProj k Empty (2 * a) (u x.1 * v x.2) =
      ∑ y ∈ Finset.antidiagonal a, (∑ i ∈ Finset.range (2 * y.1 + 1), U y.1 i) *
        ∑ j ∈ Finset.range (2 * y.2 + 1), W y.2 j
    simp only [vertexProj_mul (hu _) (hv _)]
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_antidiagonal] at hy
    refine (GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (2 * a)
      (fun z => U y.1 z.1 * W y.2 z.2) fun z hz => ?_).trans ?_
    · rcases lt_or_ge (2 * y.1) z.1 with h | h
      · rw [hU _ _ h, zero_mul]
      · rw [hW _ _ (by omega), mul_zero]
    rw [← Finset.sum_mul_sum]
    congr 1 <;> symm <;> refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    · exact hU _ _ (by simpa using hi)
    · exact hW _ _ (by simpa using hi)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul c u _ hu => rw [map_smul, map_smul, hu]

end GaussianParts

end Jacobi

end
