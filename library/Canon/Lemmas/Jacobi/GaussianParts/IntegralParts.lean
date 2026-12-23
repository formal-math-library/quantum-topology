/-
The two stages of gluing on a group-like series.
-/
import Canon.Lemmas.Jacobi.GaussianParts.StrutAction
import Canon.Lemmas.Jacobi.GaussianParts.Vacuum
import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.WheelsPairing.Parts

/-!
# Integration by parts on a group-like series

For a group-like series `G` of balanced diagrams on the barred and plain colours, the pairing with
the weights of both stages is the product of the pairing in the first stage alone and the Gaussian
integral of the first stage. The weights of both stages vanish at the barred colours, so for a
product of a barred and a plain series it is the pairing of the plain one.

## Main results

* `Jacobi.GaussianParts.gaussianIntegral_mul_pairingSeries_of_perturbation`: the factorisation.
* `Jacobi.GaussianParts.pairingSeries_stages`: the pairing with both stages.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram Matrix GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

omit [CharZero k] in
/-- Balanced diagrams have no struts. -/
theorem balancedPart_le_strutlessPart (d : ℕ) :
    balancedPart k q d ≤ strutlessPart k Set.univ d :=
  Submodule.span_le.mpr fun _ ⟨D, hD, hV, _, hx⟩ =>
    Submodule.subset_span ⟨D, hD, hV, fun _ => Set.mem_univ _, hx⟩

omit [CharZero k] in
/-- The first stage keeps the vertices and makes no struts. -/
theorem firstStageMap_mem_strutlessPart (Λ : Matrix (Colour p) (Colour p) k) {d : ℕ}
    {x : TangleSpace k (colourKinds (p + p))} (hx : x ∈ strutlessPart k Set.univ d) :
    firstStageMap Λ x ∈ strutlessPart k Set.univ d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hV, -, rfl⟩ := hx
    simp only [firstStageMap_of, firstStage, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ ?_)
    rw [Space.contract_cls_of_legsOnVertices hD m.2, openClass_cls]
    by_cases h : AllLinked (D.graph.glue m.1 (D.graph.glueValid_of_involutive m.2))
    · rw [openValue_of_linked b h]
      exact Submodule.subset_span
        ⟨colouredTangle _ b h, hD.glue m.2 _, hV, fun _ => Set.mem_univ _, rfl⟩
    · rw [openValue_of_not_linked b h]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
/-- A part of a given degree of a strutless combination is strutless. -/
theorem degreeTerm_mem_strutlessPart {d : ℕ} {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ strutlessPart k Set.univ d) (n : ℕ) :
    degreeTerm n x ∈ strutlessPart k Set.univ d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hV, hs, rfl⟩ := hx
    rw [degreeTerm, TangleSpace.lift_of]
    split_ifs
    · exact Submodule.subset_span ⟨D, hD, hV, hs, rfl⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
/-- A strutless combination has no part of degree less than half the number of its vertices. -/
theorem degreeTerm_eq_zero_of_lt {d n : ℕ} (hn : 2 * n + 1 < d) {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ strutlessPart k Set.univ d) : degreeTerm n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, -, hV, -, rfl⟩ := hx
    rw [degreeTerm, TangleSpace.lift_of, if_neg fun h => ?_]
    rw [TangleDiagram.degree] at h
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

omit [CharZero k] in
/-- A strutless combination with `d` vertices is the sum of its parts of degree at most `2 d`. -/
theorem sum_degreeTerm {d N : ℕ} (hN : 2 * d < N) {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ strutlessPart k Set.univ d) : ∑ n ∈ Finset.range N, degreeTerm n x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hV, -, rfl⟩ := hx
    have hle := hD.card_le
    simp only [degreeTerm, TangleSpace.lift_of]
    rw [Finset.sum_ite_eq, if_pos]
    rw [Finset.mem_range, TangleDiagram.degree]
    omega
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp only [map_smul, ← Finset.smul_sum, hx]

/-- Diagrams with an odd number of legs pair to zero. -/
theorem strutPairing_balanced_of_odd (A : Matrix (Colour q) (Colour q) k) {d : ℕ} (hd : Odd d)
    {x : TangleSpace k (colourKinds q)} (hx : x ∈ balancedPart k q d) :
    strutPairing A x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, -, -, hL, rfl⟩ := hx
    have : IsEmpty (Fin (Fintype.card D.L / 2) × Bool ≃ D.L) := ⟨fun e => by
      have h := Fintype.card_congr e
      simp at h
      obtain ⟨r, rfl⟩ := hd
      omega⟩
    rw [strutPairing, TangleSpace.lift_of, glueThroughStruts]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The components without legs split off, for combinations of balanced diagrams. -/
theorem strutPairing_stages_eq_splitMap (Λ : Matrix (Colour p) (Colour p) k) {d : ℕ}
    {x : TangleSpace k (colourKinds (p + p))} (hx : x ∈ balancedPart k (p + p) d) :
    strutPairing (firstMatrix Λ + secondMatrix Λ Λ⁻¹) x =
      splitMap colourKinds_ne_circledAsterisk (vacuumSplit Λ Λ⁻¹) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, -, -, rfl⟩ := hx
    rw [strutPairing_eq_splitSum Λ Λ⁻¹ D hD, splitMap_of]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **The integral of the first stage times the pairing in the first stage** is the pairing in
both stages. -/
theorem gaussianIntegral_mul_pairingSeries_of_perturbation {Λ : Matrix (Colour p) (Colour p) k}
    {W : GradedCompletion (degreePart k (colourKinds p))}
    {G : GradedCompletion (degreePart k (colourKinds (p + p)))}
    (hG : G ∈ balancedSeries k (p + p)) (hg : G ∈ groupLikeSeries k (p + p))
    (hW : ∀ d, GradedCompletion.component _ d (gaussianPerturbation Λ W) =
      ∑ n ∈ Finset.range (2 * d + 1),
        degreeTerm d (firstStageMap Λ (GradedCompletion.component _ n G))) :
    gaussianIntegral Λ W * pairingSeries (firstMatrix Λ) G =
      pairingSeries (firstMatrix Λ + secondMatrix Λ Λ⁻¹) G := by
  have hG' : ∀ d, component _ d G ∈ strutlessPart k Set.univ d := fun d =>
    balancedPart_le_strutlessPart d (hG d)
  set y := fun n => firstStageMap Λ (component _ n G)
  have hy : ∀ n, y n ∈ strutlessPart k Set.univ n := fun n =>
    firstStageMap_mem_strutlessPart Λ (hG' n)
  have hI : ∀ a, component (Space.degreePart k) a (gaussianIntegral Λ W) =
      strutPairing Λ⁻¹ (y (2 * a)) := fun a => by
    have hterm : ∀ d, Space.vertexProj k Empty (2 * a)
        (strutPairing Λ⁻¹ (component _ d (gaussianPerturbation Λ W))) =
          strutPairing Λ⁻¹ (degreeTerm d (y (2 * a))) := fun d => by
      have hm : ∀ n, strutPairing Λ⁻¹ (degreeTerm d (y n)) ∈ Space.trivalentPart k Empty n :=
        fun n => strutPairing_mem_trivalentPart _ (degreeTerm_mem_strutlessPart (hy n) d)
      rw [hW, map_sum, map_sum]
      rcases lt_or_ge (2 * d) (2 * a) with h | h
      · rw [degreeTerm_eq_zero_of_lt (by omega) (hy _), map_zero]
        refine Finset.sum_eq_zero fun n hn => Space.vertexProj_of_mem_ne k ?_ (hm n)
        have := Finset.mem_range.mp hn
        omega
      · rw [Finset.sum_eq_single (2 * a)]
        · exact Space.vertexProj_of_mem k _ (hm _)
        · exact fun n _ hn => Space.vertexProj_of_mem_ne k hn (hm n)
        · exact fun h' => absurd (Finset.mem_range.mpr (by omega)) h'
    rw [gaussianIntegral_eq_pairingSeries, component_pairingSeries, map_sum,
      Finset.sum_congr rfl fun d _ => hterm d, ← map_sum, sum_degreeTerm (by omega) (hy _)]
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem _ hG', strutPairing_stages_eq_splitMap Λ (hG _),
    splitMap_component_of_mem _ hg, component_mul]
  set g : ℕ × ℕ → ℕ × ℕ := fun x => (2 * x.2, 2 * x.1) with hgdef
  rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image g)
      (s₂ := Finset.antidiagonal (2 * n))
    ?_ ?_, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hI, component_pairingSeries_of_mem _ hG', vacuumSplit, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', mul_comm]
  · intro x _ x' _ h
    simp only [hgdef, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := Finset.mem_antidiagonal.mp hx
    exact Finset.mem_antidiagonal.mpr (by simp only [hgdef]; omega)
  · rintro ⟨i, j⟩ hij hnot
    have hij' := Finset.mem_antidiagonal.mp hij
    have hi : Odd i := by
      by_contra hi
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hi
      refine hnot (Finset.mem_image.mpr ⟨(n - r, r), Finset.mem_antidiagonal.mpr (by omega), ?_⟩)
      exact Prod.ext (by simp only [hgdef]; omega) (by simp only [hgdef]; omega)
    rw [vacuumSplit, LinearMap.compl₁₂_apply, strutPairing_balanced_of_odd _ hi (hG i), map_zero,
      LinearMap.zero_apply]

omit [CharZero k] in
/-- Gluing legs one of which has only zero weights gives zero. -/
theorem glueThroughStruts_eq_zero {L : Type} [Fintype L] [DecidableEq L]
    (A : Matrix (Colour q) (Colour q) k) (col : L → Colour q) {l : L}
    (h : ∀ c, A (col l) c = 0 ∧ A c (col l) = 0) (x : Space k L) :
    glueThroughStruts A col x = 0 := by
  rw [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro e _
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective l
  rw [LinearMap.smul_apply, Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
  cases b
  · exact (h _).1
  · exact (h _).2

variable {Λ : Matrix (Colour p) (Colour p) k}

/-- A product with a diagram at the barred colours pairs to zero in both stages. -/
theorem strutPairing_barred_mul_eq_zero (hΛ : Λ.IsSymm) (hu : IsUnit Λ.det) {i : ℕ} (hi : i ≠ 0)
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ balancedPart k p i)
    (y : TangleSpace k (colourKinds p)) :
    strutPairing (firstMatrix Λ + secondMatrix Λ Λ⁻¹)
      (recolourHom (Fin.castAdd p) x * recolourHom (Fin.natAdd p) y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, -, -, hL, rfl⟩ := hx
    induction y using TangleSpace.induction_on with
    | hof E =>
      rw [recolourHom, recolourHom, AlgHom.ofLinearMap_apply, AlgHom.ofLinearMap_apply,
        recolour_of, recolour_of, ← openClass_union, Space.union_cls_cls,
        strutPairing_openClass_cls]
      obtain ⟨l⟩ : Nonempty D.L := Fintype.card_pos_iff.mp (by omega)
      split_ifs
      · refine glueThroughStruts_eq_zero _ _ (l := Sum.inl l) (fun c => ?_) _
        rw [secondMatrix, firstMatrix_add_substMatrix_mul hΛ hu, Sum.elim_inl]
        induction c using Fin.addCases <;>
          simp only [submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
            fromBlocks_apply₂₁, Matrix.zero_apply, and_self]
      · rfl
    | h0 => simp
    | hadd a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, mul_smul_comm, map_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_mul, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, smul_mul_assoc, map_smul, ha, smul_zero]

/-- A diagram at the plain colours pairs in both stages as with `Λ⁻¹`. -/
theorem strutPairing_plain (hΛ : Λ.IsSymm) (hu : IsUnit Λ.det)
    (x : TangleSpace k (colourKinds p)) :
    strutPairing (firstMatrix Λ + secondMatrix Λ Λ⁻¹) (recolourHom (Fin.natAdd p) x) =
      strutPairing Λ⁻¹ x := by
  refine LinearMap.congr_fun (f := (strutPairing _).comp (recolourHom (Fin.natAdd p)).toLinearMap)
    (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolourHom, AlgHom.ofLinearMap_apply,
    recolour_of, strutPairing_openClass_cls, if_pos D.linked_leg, secondMatrix,
    firstMatrix_add_substMatrix_mul hΛ hu, strutPairing, TangleSpace.lift_of]
  simp only [glueThroughStruts, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂]

/-- **The pairing with both stages** of a barred series times a plain one is the pairing with
`Λ⁻¹` of the plain one. -/
theorem pairingSeries_stages (hΛ : Λ.IsSymm) (hu : IsUnit Λ.det)
    {C F : GradedCompletion (degreePart k (colourKinds p))} (hC : C ∈ balancedSeries k p)
    (hF : F ∈ balancedSeries k p) (hC0 : GradedCompletion.component _ 0 C = 1) :
    pairingSeries (firstMatrix Λ + secondMatrix Λ Λ⁻¹)
        (GradedCompletion.map (recolourHom (Fin.castAdd p)) (recolourHom_mem_degreePart _) C *
          GradedCompletion.map (recolourHom (Fin.natAdd p)) (recolourHom_mem_degreePart _) F) =
      pairingSeries Λ⁻¹ F := by
  have hb : ∀ d, component _ d
      (GradedCompletion.map (recolourHom (Fin.castAdd p)) (recolourHom_mem_degreePart _) C *
        GradedCompletion.map (recolourHom (Fin.natAdd p)) (recolourHom_mem_degreePart _) F) ∈
      strutlessPart k Set.univ d := fun d => balancedPart_le_strutlessPart d
    ((balancedSeries k (p + p)).mul_mem (map_recolourHom_mem_balancedSeries _ hC)
      (map_recolourHom_mem_balancedSeries _ hF) d)
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem _ hb,
    component_pairingSeries_of_mem _ fun d => balancedPart_le_strutlessPart d (hF d),
    component_mul, map_sum, Finset.sum_eq_single (0, 2 * n)]
  · simp only [component_map]
    rw [hC0, map_one, one_mul, strutPairing_plain hΛ hu]
  · rintro ⟨i, j⟩ hij hne
    have hij' := Finset.mem_antidiagonal.mp hij
    simp only [component_map]
    exact strutPairing_barred_mul_eq_zero hΛ hu
      (fun h => hne (Prod.ext h (by simp only at hij' ⊢; omega))) (hC i) _
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add _)) h

end GaussianParts

end Jacobi

end
