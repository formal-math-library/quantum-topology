import Canon.Lemmas.Jacobi.GaussianParts.StrutAction

/-!
# The perturbation after a differential operator

When the operator of a series of balanced diagrams is applied, degree by degree, to a series
without struts times the exponential of a quadratic, its perturbation is the first stage of the
products of the terms of the two series on the barred and the plain colours. For two balanced
series the result is Gaussian for the same quadratic.

## Main results

* `Jacobi.GaussianParts.component_gaussianPerturbation_of_colouredDiffOp`: the perturbation, term
  by term, for a series without struts.
* `Jacobi.GaussianParts.gaussianPerturbation_of_colouredDiffOp`: the perturbation for two balanced
  series.
* `Jacobi.GaussianParts.isGaussian_of_colouredDiffOp`: the series is Gaussian.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} {Λ : Matrix (Colour p) (Colour p) k}

omit [CharZero k] in
/-- Balanced diagrams have no struts. -/
theorem balancedPart_le_strutFreePart {q : ℕ} (d : ℕ) :
    balancedPart k q d ≤ strutFreePart k q :=
  Submodule.span_mono fun _ ⟨D, hD, _, _, hx⟩ => ⟨D, hD, hx⟩

/-- The product of the classes on the barred and on the plain colours. -/
abbrev barPlain (a b : TangleSpace k (colourKinds p)) : TangleSpace k (colourKinds (p + p)) :=
  recolourHom (Fin.castAdd p) a * recolourHom (Fin.natAdd p) b

variable (k p) in
/-- The span of the diagrams of degree `e` without struts that have at least `v` trivalent
vertices. -/
def strutlessDegreePart (v e : ℕ) : Submodule k (TangleSpace k (colourKinds p)) :=
  Submodule.span k {z | ∃ D : TangleDiagram (Colour p), D.graph.LegsOnVertices ∧
    v ≤ Fintype.card D.V ∧ D.degree = e ∧ z = of k (colourKinds p) D}

omit [CharZero k] in
/-- Balanced diagrams with `e` vertices have degree `e`. -/
theorem balancedPart_le_strutlessDegreePart (e : ℕ) :
    balancedPart k p e ≤ strutlessDegreePart k p e e := by
  refine Submodule.span_mono ?_
  rintro _ ⟨D, hD, hV, hL, rfl⟩
  refine ⟨D, hD, hV.ge, ?_, rfl⟩
  change (Fintype.card D.V + Fintype.card D.L) / 2 = e
  omega

/-- The operator of balanced combinations on strutless ones of a degree times the quadratic
exponential. -/
theorem colouredDiffOp_balanced (hΛ : Λ.IsSymm) {i e : ℕ} {a b : TangleSpace k (colourKinds p)}
    (ha : a ∈ balancedPart k p i) {v : ℕ} (hb : b ∈ strutlessDegreePart k p v e) (J : ℕ) :
    colouredDiffOp k a (b * GradedCompletion.component _ J (quadraticExp Λ)) =
      ∑ u ∈ Finset.range (J + 1), degreeTerm (e + u) (firstStageMap Λ (barPlain a b)) *
        GradedCompletion.component _ (J - u) (quadraticExp Λ) := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, hC, hV, hL, rfl⟩ := hy
    induction hb using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨E, hE, -, he, rfl⟩ := hz
      exact colouredDiffOp_mul_quadraticExp Λ hΛ C E hC (hV.trans hL.symm) hE he J
    | zero => simp [barPlain]
    | add x z _ _ hx hz =>
      simp only [barPlain, map_add, add_mul, mul_add, Finset.sum_add_distrib] at hx hz ⊢
      rw [hx, hz]
    | smul c x _ hx =>
      simp only [barPlain, map_smul, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum] at hx ⊢
      rw [hx]
  | zero => simp [barPlain]
  | add x z _ _ hx hz =>
    simp only [barPlain, map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib] at hx hz ⊢
    rw [hx, hz]
  | smul c x _ hx =>
    simp only [barPlain, map_smul, LinearMap.smul_apply, smul_mul_assoc, ← Finset.smul_sum] at hx ⊢
    rw [hx]

open Classical in
/-- The parts of small degree of the first stage vanish. -/
theorem degreeTerm_firstStageMap_eq_zero (hΛ : Λ.IsSymm) {i e n v : ℕ}
    {a b : TangleSpace k (colourKinds p)} (ha : a ∈ balancedPart k p i)
    (hb : b ∈ strutlessDegreePart k p v e) (h : n < e ∨ 2 * n < i + v) :
    degreeTerm n (firstStageMap Λ (barPlain a b)) = 0 := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, hC, hV, hL, rfl⟩ := hy
    induction hb using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨E, hE, hv, he, rfl⟩ := hz
      rw [barPlain, firstStageMap_mul Λ C E hC hE, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : CrossValid m
      swap
      · rw [stageOpen_eq_zero Λ _ _ _ _ hΛ hm, map_zero]
      rw [degreeTerm_of_mem (stageOpen_mem_degreePart Λ C.graph E.graph C.site E.site m),
        if_neg]
      have h1 := card_add_card_fixed m hm
      have h2 := E.two_dvd_card
      have h3 : (Fintype.card E.V + Fintype.card E.L) / 2 = e := he
      rw [Fintype.card_sum, hV]
      rw [hL] at h1
      omega
    | zero => simp [barPlain]
    | add x z _ _ hx hz =>
      simp only [barPlain, map_add, mul_add] at hx hz ⊢
      rw [hx, hz, add_zero]
    | smul c x _ hx =>
      simp only [barPlain, map_smul, mul_smul_comm] at hx ⊢
      rw [hx, smul_zero]
  | zero => simp [barPlain]
  | add x z _ _ hx hz =>
    simp only [barPlain, map_add, add_mul] at hx hz ⊢
    rw [hx, hz, add_zero]
  | smul c x _ hx =>
    simp only [barPlain, map_smul, smul_mul_assoc] at hx ⊢
    rw [hx, smul_zero]

omit [CharZero k] in
/-- Terms of the first stage are combinations of diagrams without struts. -/
theorem degreeTerm_firstStageMap_mem_strutFreePart {n : ℕ}
    {x : TangleSpace k (colourKinds (p + p))} (hx : x ∈ strutFreePart k (p + p)) :
    degreeTerm n (firstStageMap Λ x) ∈ strutFreePart k p := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [firstStageMap_of, firstStage]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ ?_)
    rw [Space.contract_cls_of_legsOnVertices hD m.2, openClass_cls]
    by_cases h : AllLinked (D.graph.glue m.1 (glueValid_of_involutive _ m.2))
    · rw [openValue_of_linked b h, degreeTerm, TangleSpace.lift_of]
      split_ifs
      · exact Submodule.subset_span ⟨_, hD.glue m.2 _, rfl⟩
      · exact Submodule.zero_mem _
    · rw [openValue_of_not_linked b h, map_zero]
      exact Submodule.zero_mem _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hy

omit [CharZero k] in
/-- The term of a degree lies in that degree. -/
theorem degreeTerm_mem_degreePart (n : ℕ) (x : TangleSpace k (colourKinds p)) :
    degreeTerm n x ∈ degreePart k (colourKinds p) n := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [degreeTerm, TangleSpace.lift_of]
    split_ifs with h
    · exact h ▸ of_mem_degreePart k (colourKinds p) D
    · exact Submodule.zero_mem _
  | hadd y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | hsmul c y hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- The exponentials of a quadratic and of its negative are inverse. -/
theorem quadraticExp_neg_mul (Λ : Matrix (Colour p) (Colour p) k) :
    quadraticExp (-Λ) * quadraticExp Λ = 1 := by
  have h : ∀ d, GradedCompletion.component _ d (quadraticExp (-Λ)) =
      GradedCompletion.component _ d (GradedCompletion.exp (-GradedCompletion.ofHomogeneous
        (degreePart k (colourKinds p)) 1 ⟨(2 : k)⁻¹ • ∑ x, ∑ y, Λ x y • colouredStrut k x y,
          Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
            Submodule.smul_mem _ _ (colouredStrut_mem_degreePart k x y))⟩)) := fun d => by
    refine congrArg _ (congrArg GradedCompletion.exp ?_)
    rw [← map_neg]
    refine congrArg _ (Subtype.ext ?_)
    simp [Matrix.neg_apply]
  rw [GradedCompletion.ext h]
  have hz : GradedCompletion.component (degreePart k (colourKinds p)) 0
      (-GradedCompletion.ofHomogeneous _ 1 ⟨(2 : k)⁻¹ • ∑ x, ∑ y, Λ x y • colouredStrut k x y,
          Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
            Submodule.smul_mem _ _ (colouredStrut_mem_degreePart k x y))⟩) = 0 := by
    rw [map_neg, GradedCompletion.component_ofHomogeneous]
    simp
  have := GradedCompletion.exp_mul_exp_neg hz
  rwa [neg_neg] at this

/-- The Gaussian perturbation of the exponential of the quadratic times a series is the
series. -/
theorem gaussianPerturbation_quadraticExp_mul (Λ : Matrix (Colour p) (Colour p) k)
    (G : GradedCompletion (degreePart k (colourKinds p))) :
    gaussianPerturbation Λ (quadraticExp Λ * G) = G := by
  rw [gaussianPerturbation, ← mul_assoc, quadraticExp_neg_mul, one_mul]

variable (C F W : GradedCompletion (degreePart k (colourKinds p)))

/-- The product of a series on the barred and one on the plain colours. -/
abbrev barPlainSeries : GradedCompletion (degreePart k (colourKinds (p + p))) :=
  GradedCompletion.map (recolourHom (Fin.castAdd p)) (recolourHom_mem_degreePart _) C *
    GradedCompletion.map (recolourHom (Fin.natAdd p)) (recolourHom_mem_degreePart _) F

/-- **The perturbation after the operator of a balanced series** applied to a series without
struts times the exponential of the quadratic, term by term. -/
theorem component_gaussianPerturbation_of_colouredDiffOp (hΛ : Λ.IsSymm)
    (hC : C ∈ balancedSeries k p) {v : ℕ → ℕ}
    (hF : ∀ e, GradedCompletion.component _ e F ∈ strutlessDegreePart k p (v e) e)
    (hW : ∀ d, GradedCompletion.component _ d W = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp k (GradedCompletion.component _ i C)
        (GradedCompletion.component _ d (quadraticExp Λ * F))) (d : ℕ) :
    GradedCompletion.component _ d (gaussianPerturbation Λ W) =
      ∑ i ∈ Finset.range (2 * d + 1), ∑ e ∈ Finset.range (d + 1), degreeTerm d (firstStageMap Λ
        (barPlain (GradedCompletion.component _ i C) (GradedCompletion.component _ e F))) := by
  set X : ℕ → ℕ → ℕ → TangleSpace k (colourKinds p) := fun i e n =>
    degreeTerm n (firstStageMap Λ
      (barPlain (GradedCompletion.component _ i C) (GradedCompletion.component _ e F))) with hX
  set P : GradedCompletion (degreePart k (colourKinds p)) := GradedCompletion.mk _ fun d =>
    ⟨∑ i ∈ Finset.range (2 * d + 1), ∑ e ∈ Finset.range (d + 1), X i e d,
      Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun e _ =>
        degreeTerm_mem_degreePart d _⟩ with hP
  suffices h : W = quadraticExp Λ * P by
    rw [h, gaussianPerturbation_quadraticExp_mul, hP, GradedCompletion.component_mk]
  have hzero : ∀ i e n, n < e ∨ 2 * n < i → X i e n = 0 := fun i e n h =>
    degreeTerm_firstStageMap_eq_zero hΛ (hC i) (hF e) (by omega)
  have hterm : ∀ n, GradedCompletion.component _ n P = ∑ a ∈ Finset.range (2 * n + 1),
      ∑ b ∈ Finset.range (n + 1), X a b n := fun n => GradedCompletion.component_mk _ n
  refine GradedCompletion.ext fun m => ?_
  rw [hW, GradedCompletion.component_mul, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      GradedCompletion.component _ a (quadraticExp Λ) * GradedCompletion.component _ b P) m,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      GradedCompletion.component _ a (quadraticExp Λ) * GradedCompletion.component _ b F) m]
  simp only [map_sum, colouredOpenAlgebra.mul_comm k p (GradedCompletion.component _ _
    (quadraticExp Λ)), colouredDiffOp_balanced hΛ (hC _) (hF _)]
  refine Eq.trans (b := ∑ i ∈ Finset.range (2 * m + 1), ∑ J ∈ Finset.range (m + 1),
    ∑ u ∈ Finset.range (J + 1), X i (m - J) (m - J + u) *
      GradedCompletion.component _ (J - u) (quadraticExp Λ)) rfl ?_
  have hR : ∀ N ∈ Finset.range (m + 1),
      GradedCompletion.component _ (m - N) P * GradedCompletion.component _ N (quadraticExp Λ) =
        ∑ i ∈ Finset.range (2 * m + 1), ∑ e ∈ Finset.range (m - N + 1),
          X i e (m - N) * GradedCompletion.component _ N (quadraticExp Λ) := fun N _ => by
    rw [hterm, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hzero i e _ (Or.inr ?_), zero_mul]
    simp only [Finset.mem_range, not_lt] at hi
    omega
  rw [Finset.sum_congr rfl hR]
  rw [Finset.sum_comm (s := Finset.range (m + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 - x.2, m - x.1⟩) (fun y => ⟨m - y.2, m - y.1 - y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, u⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨N, e⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨J, u⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨N, e⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨J, u⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    rw [show m - (J - u) = m - J + u by omega]

/-- **The perturbation after the operator of a series.** -/
theorem gaussianPerturbation_of_colouredDiffOp (hΛ : Λ.IsSymm) (hC : C ∈ balancedSeries k p)
    (hF : F ∈ balancedSeries k p)
    (hW : ∀ d, GradedCompletion.component _ d W = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp k (GradedCompletion.component _ i C)
        (GradedCompletion.component _ d (quadraticExp Λ * F))) (d : ℕ) :
    GradedCompletion.component _ d (gaussianPerturbation Λ W) =
      ∑ n ∈ Finset.range (2 * d + 1), degreeTerm d
        (firstStageMap Λ (GradedCompletion.component _ n (barPlainSeries C F))) := by
  have hF' := fun e => balancedPart_le_strutlessDegreePart e (hF e)
  rw [component_gaussianPerturbation_of_colouredDiffOp C F W hΛ hC hF' hW]
  set X : ℕ → ℕ → TangleSpace k (colourKinds p) := fun i e =>
    degreeTerm d (firstStageMap Λ
      (barPlain (GradedCompletion.component _ i C) (GradedCompletion.component _ e F)))
  have hzero : ∀ i e, d < e ∨ 2 * d < i + e → X i e = 0 := fun i e h =>
    degreeTerm_firstStageMap_eq_zero hΛ (hC i) (hF' e) h
  simp only [GradedCompletion.component_mul, GradedCompletion.component_map, map_sum]
  symm
  refine (Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range X (2 * d)
    fun a b _ hab => hzero a b (Or.inr hab)).trans ?_
  refine Finset.sum_congr rfl fun a _ => (Finset.sum_subset (Finset.range_mono (by omega))
    fun b _ hb => hzero a b (Or.inl ?_)).symm
  simpa using hb

/-- **The series is Gaussian.** -/
theorem isGaussian_of_colouredDiffOp (hΛ : Λ.IsSymm) (hC : C ∈ balancedSeries k p)
    (hF : F ∈ balancedSeries k p)
    (hW : ∀ d, GradedCompletion.component _ d W = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp k (GradedCompletion.component _ i C)
        (GradedCompletion.component _ d (quadraticExp Λ * F))) :
    IsGaussian Λ W := by
  refine ⟨hΛ, fun d => ?_⟩
  rw [gaussianPerturbation_of_colouredDiffOp C F W hΛ hC hF hW]
  exact Submodule.sum_mem _ fun n _ => degreeTerm_firstStageMap_mem_strutFreePart
    (balancedPart_le_strutFreePart n
      ((balancedSeries k (p + p)).mul_mem (map_recolourHom_mem_balancedSeries _ hC)
        (map_recolourHom_mem_balancedSeries _ hF) n))

end GaussianParts

end Jacobi

end
